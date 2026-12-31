module

public import OAI.NumberTheory.Langlands.AG.ChartBuild.Atlas
public import OAI.NumberTheory.Langlands.AG.InvSystem.Spreading

/-! # Charted perfect spaces admit no long affine approximations -/

public section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG.ChartBuild

open Langlands
open Space InvSystem

variable {k : Type} [Field k] {X Y S L : Space k}

lemma lfp_qp (X : Space k) [QP X] : LocallyFinitePresentation (toPt X) := by
  refine Locally.of_local (representable _) (fun x => ?_)
  obtain ⟨c, hc⟩ := Chart.cover x
  rw [← c.range_ptMap] at hc
  refine ⟨_, _, c.openImm, hc, ?_⟩
  have hf := ((c.openImm.locally _).comp (QP.finiteType X).locallyFiniteType).comp
    ((OpenImm.of_isIso (ptIso k).hom).locally _)
  change LocallyFiniteType (toPt _ ≫ _) at hf
  rw [← spec_fromBase] at hf
  have h : LocallyFinitePresentation (Spec.map (fromBase c.A)) := by
    refine locally_spec.mpr ?_
    change (algebraMap k c.A).FinitePresentation
    exact RingHom.finitePresentation_algebraMap.mpr <|
      Algebra.FinitePresentation.of_finiteType.mp (RingHom.finiteType_algebraMap.mp hf.spec)
  exact h.comp ((OpenImm.of_isIso (ptIso k).inv).locally _)

lemma etale_fp {f : X ⟶ Y} [QcqsScheme X] [QcqsScheme Y] (hf : Etale f) :
    FinitePresentation f :=
  ⟨hf.smooth.locallyFinitePresentation, (qcqsMap f).qc, (qcqsMap f).qs⟩

lemma etale_open {f : X ⟶ Y} (hf : Etale f) : IsOpenMap (ptMap f) :=
  hf.smooth.flat.isOpenMap hf.smooth.locallyFinitePresentation

variable [Covers k] (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p]

lemma etale_perfect [IsPerfect p Y] {f : X ⟶ Y} (hf : Etale f) : IsPerfect p X :=
  ⟨(Space.isIso_iff_bijective _).mp (Covers.root p hf).isIso_snd_of_isIso⟩

private lemma retract_dense [IsScheme S] [IsPerfect p S] [QcSepScheme L]
    {f : Y ⟶ S} (hf : Etale f) (hs : Function.Surjective (ptMap f))
    {a : X ⟶ Y} {g : X ⟶ L} {b : L ⟶ S} (sq : IsPullback a g f b)
    (hb : DenseRange (ptMap b)) (r : Y ⟶ L) (hr : a ≫ r = g) :
    ∃ t, b ≫ t = 𝟙 L := by
  let d := pb.fst f f ≫ f
  have hd : Etale d := (hf.base (pb.isPullback ..).flip).comp hf
  have := hd.representable.scheme
  have := etale_perfect p hd
  have e : pb.fst f f ≫ r = pb.snd f f ≫ r := by
    have H (u : pb f f ⟶ Y) (hu : u ≫ f = d) : pb.fst d b ≫ u ≫ r = pb.snd d b := by
      obtain ⟨l, hl, hl'⟩ := sq.exists_lift (pb.fst d b ≫ u) (pb.snd d b)
        (by rw [Category.assoc, hu, pb.condition])
      rw [← Category.assoc, ← hl, Category.assoc, hr, hl']
    refine QcSepScheme.separated.ext_dense (reduced p) rfl (pb.fst d b) ?_
      ((H _ rfl).trans (H _ (pb.condition ..).symm).symm)
    rw [DenseRange, (pb.isPullback ..).range_ptMap]
    exact hb.preimage (etale_open hd)
  have h := Covers.surj hf hs
  obtain ⟨t, ht⟩ := h.joint.exists_desc (fun _ => r) (fun _ _ _ x y q =>
    congrArg (·.app ⟨(x, y), q⟩) e)
  refine ⟨t, (h.base sq).joint.hom_ext ?_⟩
  intro i
  rw [← Category.assoc, ← sq.w, Category.assoc, ht i, hr, Category.comp_id]

variable {ι : Type} [Preorder ι] [Nonempty ι] [IsDirectedOrder ι] {s : InvSystem k ι}
variable {π : ∀ i, L ⟶ s.obj i} [AffineSpreadLaw]

omit [Covers k] in
lemma descend_etale (h : s.IsAffineLimit π) {g : X ⟶ L} [QcqsScheme X]
    (hg : Etale g) (hs : Function.Surjective (ptMap g)) :
    Descends s π (fun f => Etale f ∧ Function.Surjective (ptMap f)) g := by
  have := h.law.qcqs
  obtain ⟨i, _, a, f, sq, fp, hf⟩ :=
    AffineSpreadLaw.descend h (etale_fp hg) AffineSpreadLaw.etale hg
  have hh : ∀ x, ptMap (π i) x ∈ Set.range (ptMap f) := by
    intro x
    obtain ⟨y, rfl⟩ := hs x
    exact ⟨_, sq.pt_comm y⟩
  obtain ⟨j, e, hj⟩ := h.law.detectOpen i _ (etale_open hf).isOpen_range hh
  have t := pb.isPullback f (s.map e)
  obtain ⟨_, u, -⟩ := splitPB sq t _ (h.comm e)
  refine ⟨j, _, _, _, u, fp.base t, hf.base t, ?_⟩
  rw [← Set.range_eq_univ, t.flip.range_ptMap]
  exact Set.eq_univ_of_forall hj

/-- A separated charted limit of perfect qcqs schemes assumed dense
in each stage must be a retract of one of them. -/
lemma retract [AmpleAPI] [Basics k] [QcSepScheme L] (hl : Charted L)
    (h : s.IsAffineLimit π) (hp : ∀ i, IsPerfect p (s.obj i))
    (hd : ∀ i, DenseRange (ptMap (π i))) :
    ∃ i t, π i ≫ t = 𝟙 L := by
  obtain ⟨X, g, hg, hs⟩ := hl.atlas
  have := scheme hg.domain
  obtain ⟨i, Y, a, f, sq, fp, hf, hs⟩ := descend_etale h hg.etale hs
  obtain ⟨Z, _, ⟨e⟩⟩ := hg.domain.exists_model p
  have := h.stage i
  obtain ⟨j, _, W, _, q, d, l, u, v, -, el, -⟩ :=
    h.step_lift fp.qcqsMap.scheme sq (lfp_qp Z) (e.hom ≫ perfection.proj p Z) (toPt _) rfl
  have := hp j
  have := h.stage j
  have := etale_perfect p (hf.base u)
  have := perfect p hg.domain
  refine ⟨j, retract_dense p (hf.base u) (surj_base u hs) v (hd j)
    (perfection.homLift p l ≫ e.inv ≫ g) ?_⟩
  have e' : d ≫ perfection.homLift p l = e.hom :=
    perfection.hom_ext p (by rw [Category.assoc, perfection.homLift_proj, el])
  rw [← Category.assoc, e', Iso.hom_inv_id_assoc]

end OAI.NumberTheory.Langlands.AG.ChartBuild

namespace OAI.NumberTheory.Langlands.AG.ChartBuild
open Space

variable {k : Type} [Field k]

private lemma dense_inc {A B : CommAlgCat.{0} k} (φ : A ⟶ B)
    (hinj : Function.Injective φ) : DenseRange (ptMap (Spec.map φ)) := by
  have h := (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical φ.hom.toRingHom).mpr
    (by rw [(RingHom.injective_iff_ker_eq_bot φ.hom.toRingHom).mp hinj]; exact bot_le)
  have h' := (ptSpec A).symm.surjective.denseRange.comp h (ptSpec A).symm.continuous
  refine h'.mono ?_
  rintro _ ⟨x, rfl⟩
  exact ⟨(ptSpec B).symm x, (ptSpec A).injective (by simp; rfl)⟩

variable (A : CommAlgCat.{0} k)
variable (B : Finset A → Subalgebra k A) (hm : Monotone B)

private abbrev obj (s : Finset A) := CommAlgCat.of k (B s)

private def inc (s : Finset A) : obj A B s ⟶ A :=
  CommAlgCat.ofHom (B s).val

include hm in
private def system : InvSystem k (Finset A) where
  obj s := Spec (obj A B s)
  map h := Spec.map (CommAlgCat.ofHom (Subalgebra.inclusion (hm h)))
  map_refl _ := rfl
  map_trans _ _ := rfl

private lemma system_lim (hs : ∀ x : A, x ∈ B {x}) :
    (system A B hm).IsAffineLimit (fun s => Spec.map (inc A B s)) where
  stage _ := inferInstanceAs (QcqsScheme (Spec _))
  transition _ := affine_spec _
  comm _ := rfl
  uniq f g h := CommAlgCat.hom_ext (AlgHom.ext fun x =>
    ConcreteCategory.congr_hom (h {x}) ⟨x, hs x⟩)
  lift {C} f hf := by
    classical
    change ∀ s, obj A B s ⟶ C at f
    let g (x : A) := f {x} ⟨x, hs x⟩
    have eq (x : A) (s : Finset A) (hx : x ∈ B s) : g x = f s ⟨x, hx⟩ := by
      obtain ⟨_, a, b⟩ := exists_ge_ge ({x} : Finset A) s
      exact (ConcreteCategory.congr_hom (hf a) ⟨x, hs x⟩).symm.trans
        (ConcreteCategory.congr_hom (hf b) ⟨x, hx⟩)
    refine ⟨CommAlgCat.ofHom {
      toFun := g
      map_one' := map_one (f {1}).hom
      map_zero' := map_zero (f {0}).hom
      map_mul' := ?_
      map_add' := ?_
      commutes' := fun x => (f {algebraMap k A x}).hom.commutes x
    }, fun s => CommAlgCat.hom_ext (AlgHom.ext fun x => eq x.1 s x.2)⟩
    all_goals
      intro x y
      obtain ⟨s, a, b⟩ := exists_ge_ge ({x} : Finset A) {y}
      have hx := hm a (hs x)
      have hy := hm b (hs y)
      rw [eq _ s hx, eq _ s hy]
    · rw [eq _ s ((B s).mul_mem hx hy)]
      exact map_mul (f s).hom ⟨x, hx⟩ ⟨y, hy⟩
    · rw [eq _ s ((B s).add_mem hx hy)]
      exact map_add (f s).hom ⟨x, hx⟩ ⟨y, hy⟩

variable (p : ℕ) [Fact p.Prime] [CharP k p]

private def sat (S : Subalgebra k A) : Subalgebra k A where
  carrier := {x | ∃ n : ℕ, x ^ p ^ n ∈ S}
  add_mem' := by
    rintro x y ⟨i, hi⟩ ⟨j, hj⟩
    refine ⟨i + j, ?_⟩
    have e : (x + y) ^ p ^ (i + j) = x ^ p ^ (i + j) + y ^ p ^ (i + j) := by
      nontriviality A
      have := ZeroCast.charP A p
      exact add_pow_char_pow ..
    rw [e]
    apply S.add_mem
    · rw [pow_add, pow_mul]; exact S.pow_mem hi _
    · rw [add_comm, pow_add, pow_mul]; exact S.pow_mem hj _
  mul_mem' := by
    rintro x y ⟨i, hi⟩ ⟨j, hj⟩
    refine ⟨i + j, ?_⟩
    rw [mul_pow]
    apply S.mul_mem
    · rw [pow_add, pow_mul]; exact S.pow_mem hi _
    · rw [add_comm, pow_add, pow_mul]; exact S.pow_mem hj _
  algebraMap_mem' x := ⟨0, S.pow_mem (S.algebraMap_mem x) _⟩

private lemma sat_perfect (S : Subalgebra k A) [PerfectRing A p] : PerfectRing (sat A p S) p := by
  refine ⟨⟨fun x y e => Subtype.ext ((pfrobEquiv A p).injective (congrArg Subtype.val e)),
    fun ⟨x, n, hx⟩ => ?_⟩⟩
  obtain ⟨y, hy⟩ := (pfrobEquiv A p).surjective x
  change y ^ p = x at hy
  exact ⟨⟨y, n + 1, by rw [pow_succ', pow_mul, hy]; exact hx⟩, Subtype.ext hy⟩

public lemma pfg [Covers k] [PerfectRing k p] [AmpleAPI] [Basics k] [AffineSpreadLaw]
    (h : Charted (Spec A)) :
    ∃ s : Set A, s.Finite ∧ ∀ x : A, ∃ n : ℕ, x ^ p ^ n ∈ Algebra.adjoin k s := by
  classical
  have := (isPerfect_spec p A).mp (perfectC p h)
  let B (s : Finset A) := sat A p (Algebra.adjoin k (s : Set A))
  have hm : Monotone B := fun _ _ h _ ⟨n, hn⟩ => ⟨n, Algebra.adjoin_mono h hn⟩
  have hs (x : A) : x ∈ B {x} := ⟨0, by simp⟩
  obtain ⟨i, t, e⟩ := retract p h (system_lim A B hm hs)
    (fun _ => (isPerfect_spec p _).mpr (sat_perfect ..))
    (fun _ => dense_inc _ Subtype.val_injective)
  let g : A ⟶ obj A B i := t.app (𝟙 _)
  have eg : Spec.map g = t := ext_spec rfl
  rw [← eg] at e
  refine ⟨i, i.finite_toSet, fun x => ?_⟩
  have eq : g ≫ inc A B i = 𝟙 A := congrArg (·.app (𝟙 _)) e
  have ex : (g x).val = x := ConcreteCategory.congr_hom eq x
  rw [← ex]
  exact (g x).property

end OAI.NumberTheory.Langlands.AG.ChartBuild
