module

public import OAI.CategoryTheory.Langlands.DenseBuild.DenseDraft
public import OAI.NumberTheory.Langlands.DensityExtension
import OAI.CategoryTheory.Langlands.DenseBuild.Laws.DenseDescent
import OAI.CategoryTheory.Langlands.DenseBuild.DenseCart
import OAI.NumberTheory.Langlands.AF.SubquotDense.DenseParam
import OAI.NumberTheory.Langlands.TensorPP.PPBasic
import OAI.NumberTheory.Langlands.ATBasic

/-!
# Building the biexact product

Starting with an interchange tensor predicate structure on the subobjects
of a subquotient-dense functor, we extend tensor product to a biexact
product on the abelian category.

* Cylinder on the right slot defines predicates in that slot, giving
  a first extension (passive × abelian → abelian) by density.
* Each condition in the left slot defines a strict subfunctor of this action.
  Here we use interchange for images on the right.
* At each object of the abelian category these conditions satisfy all
  predicate laws in the left slot. We first restrict to a wire subobject
  (using interchange for images on the left), then descend to a quotient.
* This gives the second extension (abelian × abelian → abelian). Exactness
  in slot two follows from strictness of all the conditions.
-/

namespace OAI.CategoryTheory.Langlands.DenseBuild

open NumberTheory.Langlands

open scoped Ac

universe u
variable {C D : Ac.{u}} [Abel D] {F : AF C D}

private lemma subfunctor (H : AF C D) (s : ∀ X, Sb (H X))
    (nat : ∀ {X Y} (f : Mor X Y), (H.map f).push (s X) ≤ s Y) :
    ∃ (K : AF C D) (k : AT K H), (∀ X, (k.app X).Monic) ∧ ∀ X, (k.app X).range = s X := by
  have hs {X Y} (f : Mor X Y) : (H.map f).Sends (s X) (s Y) :=
    Mor.sends_iff_push.mpr (nat f)
  let K : AF C D := {
    obj X := (s X).obj
    map f := (hs f).restrict
    map_aid X := by
      apply (s X).incl_monic.cancel.mp
      rw [Mor.Sends.restrict_incl, H.map_aid, Mor.seq_aid, Mor.aid_seq]
    map_seq {X Y Z} f g := by
      apply (s Z).incl_monic.cancel.mp
      rw [Mor.Sends.restrict_incl, Mor.seq_assoc, Mor.Sends.restrict_incl,
        ← Mor.seq_assoc _ (s Y).incl, Mor.Sends.restrict_incl, Mor.seq_assoc, H.map_seq]
    map_add {X Y} f g := by
      apply (s Y).incl_monic.cancel.mp
      rw [Mor.add_seq, Mor.Sends.restrict_incl, Mor.Sends.restrict_incl,
        Mor.Sends.restrict_incl, H.map_add, Mor.seq_add]
  }
  exact ⟨K, ⟨fun X => (s X).incl, fun f => (hs f).restrict_incl⟩,
    fun X => (s X).incl_monic, fun X => (s X).range_incl⟩

private lemma strict [HasDenseExtensions.{u}] (d : F.SubquotDense)
    (A : AF D D) (e : A.Exact) (H : AF C D)
    (a : AI (F.seq A) H) (m : F.pp.Hom H.pp)
    (ma : ∀ {X} (p : Sb (F X)), (a.app X).hom.push (A.sub p) = m p)
    (s : ∀ X, Sb (H X))
    (nat : ∀ {X Y} (f : Mor X Y), (H.map f).push (s X) ≤ s Y)
    (inter : ∀ {X Y} (f : Mor X Y) (p),
      (H.map f).push (m p ⊓ s X) = m (F.pp.map f p) ⊓ s Y) :
    ∃ t, Strict A t ∧ ∀ X, (a.app X).hom.push (t (F X)) = s X := by
  obtain ⟨K, k, mono, range⟩ := subfunctor H s nat
  have hk : Laws F.pp K (fun {X} p => (k.app X).pull (m p)) := by
    apply (Laws.of_hom m).sub k mono (fun _ => rfl)
    intro X Y f p
    rw [range, range]
    exact inter f p
  obtain ⟨B, e', b, mb⟩ := d.exists_extension hk.hom
  have eq {X} (p : Sb (F X)) :
      (b.app X).hom.push (B.sub p) =
        (k.app X).pull ((a.app X).hom.push (A.sub p)) := by
    rw [ma]
    exact mb p
  obtain ⟨i, hi⟩ := d.transport_at e' e b a k
    (fun p => Mor.push_le_iff.mpr (eq p).le)
  have c : Cart i :=
    Cart.dense d e' e i (fun p => pull_of_iso _ _ (hi _) (eq p))
  refine ⟨_, c.strict e' e, fun X => ?_⟩
  rw [← Mor.range_seq, hi, (b.app X).hom_epic.range_seq, range]

/-- Second extension, given a first extension and strict predicates. -/
private lemma double [HasDenseExtensions.{u}] (d : F.SubquotDense)
    (A : BiAF C D D) (e : ∀ X, (A.left X).Exact)
    (s : ∀ V, F.pp.Hom (A.right V).pp)
    (hs : ∀ {X} (p : Sb (F X)), Strict (A.left X) (fun V => s V p)) :
    ∃ m : BiAF D D D, m.Exact ∧ ∃ b : BiAI (m.pre F (.id D)) A,
      (∀ V {X} (p : Sb (F X)), (b.app X V).hom.push ((m.right V).sub p) = s V p) ∧
      ∀ X {V} (q : Sb V), (b.app X V).hom.push ((m.left (F X)).sub q) =
        (A.left X).sub q := by
  obtain ⟨m, r, b, push⟩ := d.exists_bi_extension A s (fun g _ p => (hs p).nat g)
  let u (X) : AI (m.left (F X)) (A.left X) := ⟨b.app X, by
    intro V W f
    change m.map (aid (F X)) f ≫ₐ _ = _
    rw [← F.map_aid X]
    exact b.natural _ f⟩
  have wire (X) : (m.left (F X)).Exact := (e X).of_iso (u X).symm
  have c {V W} {f : Mor V W} (hf : f.Monic) : Cart (m.rightAT f) := by
    apply Cart.dense d (r _) (r _)
    intro X p
    apply pull_of_iso (b.app X V) (b.app X W) ((u X).natural f)
    rw [push, push]
    exact (hs p).pull hf
  have k {V W} {f : Mor V W} (hf : f.Epic) : Cocart (m.rightAT f) := by
    apply Cocart.dense d (r _) (r _)
    intro X p
    apply push_of_iso (b.app X V) (b.app X W) ((u X).natural f)
    rw [push, push]
    exact (hs p).push hf
  have l (U) : (m.left U).Exact := by
    intro _ _ _ _ _ t
    exact dense_short d (r _) (r _) (r _) _ _ (c t.monic) (k t.epic)
      (fun X => (wire X t).exact) U
  exact ⟨m, { left := l, right := r }, b, push, fun X _ q => (u X).push_sub q⟩

variable [Tensor C] {T : TensorPP F.pp.toRawPP}

section

variable [HasDenseExtensions.{u}] (d : F.SubquotDense) (i : T.Interchange)
    (A : BiAF C D D) (e : ∀ X, (A.left X).Exact)
    (a : BiAI (A.pre (.id C) F) ((tensorBi C).post F))
    (ma : ∀ X {Y} (q : Sb (F Y)),
      (a.app X Y).hom.push ((A.left X).sub q) = T.lcyl X q)

include d i e ma

/-- Strict predicates satisfying all laws. -/
private lemma predicates :
    ∃ s : ∀ V, F.pp.Hom (A.right V).pp,
      (∀ {X} (p : Sb (F X)), Strict (A.left X) (fun V => s V p)) ∧
      ∀ Y {X} (p : Sb (F X)), (a.app X Y).hom.push (s (F Y) p) = T.cyl Y p := by
  let B := (tensorBi C).post F
  have start (X) (p : Sb (F X)) :
      ∃ t, Strict (A.left X) t ∧
        ∀ Y, (a.app X Y).hom.push (t (F Y)) = T.cyl Y p := by
    let u : AI (F.seq (A.left X)) (B.left X) :=
      ⟨a.app X, fun f => a.natural (aid X) f⟩
    refine strict d _ (e X) _ u (T.lcylHom X) (ma X) (fun Y => T.cyl Y p)
      (fun g => T.cyl_nat g p) ?_
    intro Y Z g q
    rw [inf_comm _ (T.cyl Y p), inf_comm _ (T.cyl Z p)]
    exact i.right g p q
  choose t strict_t push using @start
  have sub {V Y} (g : Mor V (F Y)) (hg : g.Monic) :
      Laws F.pp (A.right V) (fun {X} p => t X p V) := by
    let z : AT (A.right (F Y)) (B.right Y) :=
      ⟨fun X => (a.app X Y).hom, by
        intro X X' f
        change A.map f (aid (F Y)) ≫ₐ _ = _
        rw [← F.map_aid Y]
        exact a.natural f _⟩
    let k := (A.rightAT g).seq z
    have m (X) : (k.app X).Monic :=
      ((e X).map_monic hg).seq (a.app X Y).hom_monic
    have r (X) : (k.app X).range = T.lcyl X g.range := by
      change ((A.left X).map g ≫ₐ (a.app X Y).hom).range = _
      rw [Mor.range_seq, ← (e X).sub_range, ma]
    have ht : Laws F.pp (B.right Y) (fun p => T.cyl Y p) :=
      Laws.of_hom (P := F.pp) (G := B.right Y) (T.cylHom Y)
    refine ht.sub k m ?_ ?_
    · intro X p
      change t X p V = ((A.left X).map g ≫ₐ (a.app X Y).hom).pull (T.cyl Y p)
      rw [Mor.seq_pull, ← push, (a.app X Y).hom_monic.pull_push]
      exact (strict_t X p).pull hg
    · intro X X' f p
      rw [r, r]
      exact i f p g.range
  have all (V) : Laws F.pp (A.right V) (fun {X} p => t X p V) := by
    obtain ⟨Y, W, f, g, hf, hg⟩ := d V
    have hk := g.ker.incl_monic
    refine (sub _ (hk.seq hf)).quotient (sub _ hf) (A.rightAT g.ker.incl) (A.rightAT g)
      (fun X => e X ⟨hk, g.exact_ker, hg⟩) (fun p => (strict_t _ p).pull hk)
      (fun p => (strict_t _ p).push hg)
  exact ⟨fun V => (all V).hom, fun p => strict_t _ p, fun Y _ p => push _ p Y⟩

end

public theorem exists_product [HasDenseExtensions.{u}] (d : F.SubquotDense)
    (i : T.Interchange) :
    ∃ (m : BiAF D D D) (c : BiAI (m.pre F F) ((tensorBi C).post F)), Fit T c := by
  let B := (tensorBi C).post F
  obtain ⟨A', e, a', ma⟩ := d.exists_bi_extension B.flip (fun X => T.lcylHom X)
    (fun f _ q => T.lcyl_nat f q)
  let A := A'.flip
  let a : BiAI (A.pre (.id C) F) B :=
    ⟨fun X Y => a'.app Y X, fun f g => a'.natural g f⟩
  obtain ⟨s, hs, w⟩ := predicates d i A e a ma
  obtain ⟨m, me, b, r, l⟩ := double d A e s hs
  let c : BiAI (m.pre F F) B := ⟨fun X Y => (b.app X (F Y)).trans (a.app X Y), by
    intro X X' Y Y' f g
    change (m.pre F (.id D)).map f (F.map g) ≫ₐ (b.app _ _).hom ≫ₐ _ =
      ((b.app _ _).hom ≫ₐ _) ≫ₐ _
    rw [← Mor.seq_assoc, b.natural, Mor.seq_assoc, Mor.seq_assoc]
    congr 1
    exact a.natural f g⟩
  refine ⟨m, c, me, ?_, ?_⟩
  · intro Y X p
    change ((b.app X _).hom ≫ₐ _).push _ = _
    rw [Mor.seq_push, r]
    exact w Y p
  · intro X Y q
    change ((b.app X _).hom ≫ₐ _).push _ = _
    rw [Mor.seq_push, l]
    exact ma X q

end OAI.CategoryTheory.Langlands.DenseBuild
