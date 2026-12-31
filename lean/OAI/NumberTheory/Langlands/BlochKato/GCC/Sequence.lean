module

public import OAI.NumberTheory.Langlands.BlochKato.GCC.Projection
import OAI.NumberTheory.Langlands.FRep.ScalarOp
import OAI.NumberTheory.Langlands.FRep.UnitaryCriterion
import OAI.NumberTheory.Langlands.URep.Class.Terms
import OAI.NumberTheory.Langlands.PeterWeylDual

/-! # Building weighted displays -/

@[expose] public section
set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.GCC

variable {p : ℕ} [Fact p.Prime]

open scoped RoomTopology
open Window

variable [PeriodRings] {ι : QpBar p ≃+* ℂ}


open LAG Function

variable (ι) in
/-- All slots up to isomorphism have a countable chain covering them. -/
def Enumerated : Prop :=
  ∃ f : ℕ → Slot ι ℚ, ∀ s : Slot ι ℚ, ∃ n, (f n).1.Iso s.1

variable (ι) in
structure Sequence where
  w : ℕ → Window ι
  good : ∀ n, (w n).Good
  step : ∀ n, Project (w (n+1)) (w n)
  cofinal : ∀ v, ∃ n, Nonempty (Project (w n) v)

lemma Enumerated.sequence [GeoAPI] (h : Enumerated ι) :
    Nonempty (Sequence ι) := by
  obtain ⟨f,hf⟩ := h
  let w : ℕ → Window ι := fun n =>
    ⟨Option (Fin n), fun i => Option.elim i (gold ι) (fun i : Fin n => f i)⟩
  have step n : Nonempty (Project (w (n+1)) (w n)) := by
    apply Project.of_iso
    rintro (_|i)
    · exact ⟨none,.refl _⟩
    · exact ⟨some i.castSucc,.refl _⟩
  refine ⟨⟨w,fun _ => ⟨none,rfl⟩, fun n => (step n).some,fun v => ?_⟩⟩
  choose n hn using fun j => hf (v.x j)
  obtain ⟨m,hm⟩ := (Set.finite_range n).bddAbove
  exact ⟨m+1,Project.of_iso _ _ (fun j =>
    ⟨some ⟨n j,Nat.lt_succ_of_le (hm (Set.mem_range_self j))⟩, hn j⟩)⟩

namespace Sequence

omit [PeriodRings] in
lemma choose_seq {X : ℕ → Type} (R : ∀ n, X n → X (n+1) → Prop)
    (h : ∀ n x, ∃ y, R n x y) (x : X 0) :
    ∃ f : ∀ n, X n, (∀ n, R n (f n) (f (n+1))) ∧ f 0 = x := by
  choose g hg using h
  exact ⟨Nat.rec x g,fun n => hg n _, rfl⟩

omit [PeriodRings] in
lemma through {X : ℕ → Type} (d : ∀ n, X (n+1) → X n)
    (h : ∀ n, Surjective (d n)) (m) (x : X m) :
    ∃ f : ∀ n, X n, (∀ n, d n (f (n+1)) = f n) ∧ f m = x := by
  induction m generalizing X with
  | zero => exact choose_seq (fun n a b => d n b = a) h x
  | succ m ih =>
    obtain ⟨f,hf,e⟩ := ih (X := fun n => X (n+1)) (fun n => d (n+1)) (fun n => h (n+1)) x
    refine ⟨(fun n => Nat.casesOn (motive := X) n (d _ (f 0)) f),?_,e⟩
    rintro (_|n)
    · rfl
    · exact hf n

variable (S : Sequence ι)

structure Bundle where
  H : ∀ n, Subgroup (S.w n).Room
  form : ∀ n, (S.w n).MaxForm .weighted (H n)
  compat : ∀ n, (H (n+1)).map (S.step n).send = H n

lemma exists_bundle [CompactAPI] : Nonempty S.Bundle := by
  let X := fun n => {H // (S.w n).MaxForm .weighted H}
  let R := fun n (x : X n) (y : X (n+1)) => y.val.map (S.step n).send = x.val
  have h : ∀ n x, ∃ y, R n x y := by
    rintro n ⟨H,k⟩
    obtain ⟨L,l,g⟩ := k.lift (S.step n).send (S.step n).regular (S.step n).onto
    exact ⟨⟨L,l⟩,g⟩
  obtain ⟨H,k⟩ := (S.w 0).exists_max
  obtain ⟨f,hf,-⟩ := choose_seq R h ⟨H,k⟩
  exact ⟨fun n => (f n).val, fun n => (f n).property, hf⟩

def ofFolio [CompactAPI] (P : Folio ι .weighted) : S.Bundle where
  H n := P.H (S.w n) (S.good n)
  form _ := P.form _ _
  compat _ := P.map ..

namespace Bundle

variable {S} (B : S.Bundle)

def down (n) : B.H (n+1) →ₜ* B.H n where
  toMonoidHom :=
    ((S.step n).send.comp (B.H _).subtype).codRestrict _ fun x => by
      nth_rw 1 [← B.compat n]
      exact ⟨_,x.property,rfl⟩
  continuous_toFun := ((S.step n).regular.continuous.comp continuous_subtype_val).subtype_mk _

lemma down_surjective (n) : Surjective (B.down n) := by
  rintro ⟨x,hx⟩
  rw [← B.compat n] at hx
  obtain ⟨y,hy,rfl⟩ := hx
  exact ⟨⟨y,hy⟩,rfl⟩

def group : Subgroup (∀ n, B.H n) where
  carrier := {f | ∀ n, B.down n (f (n+1)) = f n}
  one_mem' _ := map_one _
  mul_mem' := fun hf hg n => by rw [Pi.mul_apply, Pi.mul_apply, map_mul, hf, hg]
  inv_mem' := fun hf n => by rw [Pi.inv_apply, Pi.inv_apply, map_inv, hf]

instance : CompactSpace B.group := by
  have h (n) : CompactSpace (B.H n) := isCompact_iff_compactSpace.mp (B.form n).compact
  apply isCompact_iff_compactSpace.mp
  apply IsClosed.isCompact
  change IsClosed {f : ∀ n, B.H n | ∀ n, B.down n (f (n+1)) = f n}
  rw [Set.ofPred_forall]
  exact isClosed_iInter (fun n => isClosed_eq ((B.down n).continuous.comp (continuous_apply _))
    (continuous_apply _))

def eval (n) : B.group →ₜ* (S.w n).Room where
  toMonoidHom :=
    ((B.H n).subtype.comp (Pi.evalMonoidHom _ n)).comp B.group.subtype
  continuous_toFun :=
    (continuous_subtype_val.comp (continuous_apply n)).comp continuous_subtype_val

lemma range (n) : (B.eval n).range = B.H n := by
  ext x; constructor
  · rintro ⟨f,rfl⟩; exact (f.1 n).2
  · intro hx
    obtain ⟨f,hf,e⟩ := through (X := fun n => B.H n) (fun n => B.down n) (B.down_surjective) n ⟨x,hx⟩
    exact ⟨⟨f,hf⟩,congrArg Subtype.val e⟩

lemma raise {v : Window ι} {n m} (p : Project (S.w n) v) (le : n ≤ m) :
    ∃ q : Project (S.w m) v, ∀ g, q.send (B.eval m g) = p.send (B.eval n g) := by
  induction m,le using Nat.le_induction with
  | base => exact ⟨p,fun _ => rfl⟩
  | succ m _ ih =>
    obtain ⟨q,h⟩ := ih
    exact ⟨q.comp (S.step m),fun g =>
      (congrArg q.send (congrArg Subtype.val (g.2 m))).trans (h g)⟩

lemma uniq {v : Window ι} {n m} (p : Project (S.w n) v) (q : Project (S.w m) v) (g) :
    p.send (B.eval n g) = q.send (B.eval m g) := by
  obtain ⟨r,h⟩ := B.raise p (le_max_left n m)
  obtain ⟨t,k⟩ := B.raise q (le_max_right n m)
  rw [← h, ← k]
  exact r.uniq t ((B.form _).le_mono (g.1 _).2)

lemma exists_display :
    ∃ D : Display ι B.group, ∀ (v : Window ι) n (q : Project (S.w n) v),
      (D.pack v).range = (B.H n).map q.send := by
  choose n hn using fun s => S.cofinal (single s)
  let r s := (hn s).some
  let a (s) : B.group →ₜ* Box s :=
    { toMonoidHom := (Pi.evalMonoidHom _ ()).comp
        ((r s).send.comp (B.eval (n s)).toMonoidHom)
      continuous_toFun := (continuous_apply ()).comp
        ((r s).regular.continuous.comp (B.eval _).continuous) }
  have eq (v : Window ι) n' (q : Project (S.w n') v) g i :
      a (v.x i) g = q.send (B.eval n' g) i :=
    congrFun (B.uniq (r (v.x i)) ((Project.atSlot v i).comp q) g) ()
  have sep (g) (h : ∀ s, a s g = 1) : g = 1 :=
    Subtype.ext (funext fun j => Subtype.ext (funext fun i =>
      (eq _ j (.id (S.w j)) g i).symm.trans (h _)))
  refine ⟨⟨a,sep⟩,fun v m q => ?_⟩
  rw [← B.range]
  ext; constructor
  · rintro ⟨g,rfl⟩
    exact ⟨_,⟨g,rfl⟩, (funext (eq v m q g)).symm⟩
  · rintro ⟨_,⟨g,rfl⟩,rfl⟩
    exact ⟨g,funext (eq v m q g)⟩

end Bundle
end Sequence

open TopologicalSpace

lemma second {w : Window ι} {H : Subgroup w.Room} (c : IsCompact (H : Set w.Room)) :
    SecondCountableTopology H := by
  let b i := Module.finBasis ℂ (Module.End ℂ (w.x i).1)
  let f := fun g : H => fun i j => (b i).coord j (g.val i).val
  have hf : Continuous f :=
    continuous_pi fun i => continuous_pi fun j =>
      (regular_dual _).continuous.comp
        (Units.continuous_val.comp ((continuous_apply i).comp continuous_subtype_val))
  have := isCompact_iff_compactSpace.mp c
  have hi : Injective f :=
    fun _ _ e => Subtype.ext (funext fun i =>
      Units.ext ((b i).repr.injective (Finsupp.ext (congrFun (congrFun e i)))))
  exact (hf.isClosedEmbedding hi).isEmbedding.secondCountableTopology

variable [CompactAPI] [GeoAPI]

lemma Enumerated.folio (h : Enumerated ι) : Nonempty (Folio ι .weighted) := by
  obtain ⟨S⟩ := h.sequence
  obtain ⟨B⟩ := S.exists_bundle
  obtain ⟨D,hD⟩ := B.exists_display
  refine ⟨D.toFolio fun w _ => ?_⟩
  obtain ⟨n,⟨q⟩⟩ := S.cofinal w
  rw [hD w n q]
  exact (B.form n).map q.send q.regular q.onto

lemma Enumerated.model (h : Enumerated ι) (P : Folio ι .weighted) :
    ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G)
      (_ : IsTopologicalGroup G) (_ : T2Space G) (_ : CompactSpace G)
      (_ : SecondCountableTopology G)
      (D : Display ι G), D.Models P := by
  obtain ⟨S⟩ := h.sequence
  let B := S.ofFolio P
  obtain ⟨D,hD⟩ := B.exists_display
  have snd (n) : SecondCountableTopology (B.H n) :=
    second (B.form n).compact
  refine ⟨B.group,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    Topology.IsEmbedding.subtypeVal.secondCountableTopology,D,fun w hw => ?_⟩
  obtain ⟨n,⟨q⟩⟩ := S.cofinal w
  exact (hD w n q).trans (P.map (S.good n) q hw)


omit [CompactAPI] in
lemma Accurate.enumerated {G : Type} [Group G] [TopologicalSpace G]
    [GalCompact G] [SecondCountableTopology G] {A : Label p G}
    (h : Accurate ι A) : Enumerated ι := by
  let H := KF G (.id ℚ)
  have : SecondCountableTopology H := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have : Countable (URep.Class H) := (URep.Class.termsEquiv H).injective.countable
  choose U hU using fun s : Slot ι ℚ => (h.continuous (.id ℚ) s.2).unitary
  let c := fun s => (U s).cl
  have : Nonempty (Set.range c) := ⟨⟨_,Set.mem_range_self (gold ι)⟩⟩
  obtain ⟨e,he⟩ := exists_surjective_nat (Set.range c)
  choose f hf using fun n => (e n).property
  refine ⟨f,fun s => ?_⟩
  obtain ⟨n,hn⟩ := he ⟨_,Set.mem_range_self s⟩
  have a := URep.cl_eq_iff.mp ((hf n).trans (congrArg Subtype.val hn))
  have b := (h.iso_iff _ (f n).2 s.2).mp
    ((hU (f n)).trans (a.trans (hU s).symm))
  exact ⟨n,(round_trip _ ι.symm).symm.trans ((b.map _).trans (round_trip _ ι.symm))⟩

end OAI.NumberTheory.Langlands.BlochKato.GCC
