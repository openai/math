module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Job
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.BatchPerm
import OAI.NumberTheory.Langlands.AcBasic

/-!
# Price-preserving packing calculus
-/

public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed

open scoped Ac IsoA
open Tensor (Format)

variable {C : Ac.{0}} [Tensor C]

open Envelope

variable {H : Type} [Zero H] {p : Price C H} {good : C → Prop}
  {A B X Y : Ports C} {x : Job H A B} {y : Job H X Y}


namespace Price.BaseRules

variable (hp : p.BaseRules good)
include hp

lemma pack_ok (a : A.Good good) (b : B.Good good) {r : Shape} {x : r.pos → Job H A B}
    (hx : ∀ i, (x i).Ok good) : (Job.pack r x).Ok good := by
  refine ⟨hp.good_pow a r, hp.good_pow b r, ?_, fun j => Runs.batch fun i => (hx i).runs _⟩
  simp only [Job.pack, finsum_eq_sum_of_fintype]
  classical
  generalize (Finset.univ : Finset r.pos) = u
  induction u using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .const _
  | @insert i u h ih =>
    simp only [Finset.sum_insert h]
    exact .add ((hx i).scores.comp _ fun z => ⟨z, fun _ _ e => e i⟩) ih

lemma pow_ok (hx : x.Ok good) (r : Shape) : (x.pow r).Ok good :=
  hp.pack_ok hx.source hx.target fun _ => hx

lemma mirror_leaf {x : Shape.leaf.pos → Job H A B} (hx : (x ()).Ok good) :
    Mirror p (x ()) (Job.pack .leaf x) (Equiv.piUnique (fun i => (x i).L)).symm := by
  refine hp.mirror_via hx (hp.good_pow hx.source _) (hp.good_pow hx.target _)
    A.fuses_zipLeaf.symm B.fuses_zipLeaf ?_ ?_ ?_
  · intro z i j
    exact ⟨fun h => h (), fun h _ => h⟩
  · intro i
    exact finsum_eq_single _ () fun _ h => (h rfl).elim
  · intro i
    exact batch_single ..

omit hp in
private lemma split_sum {M : Type} [AddCommMonoid M] {s t : Shape} (f : (s.pair t).pos → M) :
    ∑ᶠ i, f i = (∑ᶠ i, f (.inl i)) + ∑ᶠ i, f (.inr i) := by
  simp only [finsum_eq_sum_of_fintype]
  exact Fintype.sum_sum_type _

lemma mirror_pair (a : A.Good good) (b : B.Good good)
    {s t : Shape} {x : (s.pair t).pos → Job H A B} (hx : ∀ i, (x i).Ok good) :
    Mirror p
      ((Job.pack s fun i => x (.inl i)).tensor (Job.pack t fun i => x (.inr i)))
      (Job.pack (s.pair t) x) (Equiv.sumPiEquivProdPi (fun i => (x i).L)).symm := by
  refine hp.mirror_via
    ((hp.pack_ok a b fun i => hx (.inl i)).tensor (hp.pack_ok a b fun i => hx (.inr i)))
    (hp.good_pow a _) (hp.good_pow b _) (A.fuses_zip s t).symm (B.fuses_zip s t) ?_ ?_ ?_
  · intro z i j
    refine ⟨fun h => ⟨fun k => h (.inl k), fun k => h (.inr k)⟩, ?_⟩
    rintro h (k|k)
    · exact h.1 k
    · exact h.2 k
  · intro i
    exact split_sum _
  · intro i
    exact batch_pair ..

lemma pack_val (a : A.Good good) (b : B.Good good)
    {r : Shape} {x : r.pos → Job H A B} (hx : ∀ i, (x i).Ok good) :
    (Job.pack r x).val p = ∑ᶠ i, (x i).val p := by
  induction r with
  | one =>
    let y : Job H (Ports.one (X := C)) .one :=
      ⟨Unit, .triv, 0, fun _ => aid (tUnit C)⟩
    have m : Mirror p y (Job.pack .one x) (Equiv.ofUnique ..) := by
      refine hp.mirror_via ⟨.one, .one, .const _, fun _ => .id _⟩
        (hp.good_pow a _) (hp.good_pow b _) A.fuses_zipEmpty.symm B.fuses_zipEmpty ?_ ?_ ?_
      · rintro _ ⟨⟩ ⟨⟩; simp
      · intro i
        simp [Job.pack, y, finsum_of_isEmpty]
      · intro i
        simp [Job.pack, y, batch_empty]
    rw [m.val, finsum_of_isEmpty]
    exact hp.unit
  | leaf =>
    exact (hp.mirror_leaf (hx ())).val.trans
      (finsum_eq_single (fun i => (x i).val p) () fun _ h => (h rfl).elim).symm
  | pair s t ih jh =>
    let u i := x (.inl i)
    let v i := x (.inr i)
    have hu (i) : (u i).Ok good := hx _
    have hv (i) : (v i).Ok good := hx _
    rw [(hp.mirror_pair a b hx).val, split_sum]
    exact (hp.tensor (hp.pack_ok a b hu) (hp.pack_ok a b hv)).trans
      (congrArg₂ _ (ih hu) (jh hv))

lemma pow_val (hx : x.Ok good) (r : Shape) :
    (x.pow r).val p = Nat.card r.pos • x.val p := by
  refine (hp.pack_val hx.source hx.target (r := r) fun _ => hx).trans ?_
  simp [finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card]

lemma mirror_permute (hx : x.Ok good) {s t : Shape} (e : s.pos ≃ t.pos) :
    Mirror p (x.pow t) (x.pow s) (e.symm.arrowCongr (Equiv.refl _)) := by
  refine hp.mirror_via (hp.pow_ok hx t) (hp.good_pow hx.source _) (hp.good_pow hx.target _)
    (A.fuses_permute e) (B.fuses_permute e).symm ?_ ?_ ?_
  · intro z j k
    change (∀ i, x.F.eqAt z (j (e i)) (k (e i))) ↔ ∀ i, x.F.eqAt z (j i) (k i)
    symm
    exact e.surjective.forall
  · intro j
    exact finsum_eq_of_bijective e e.bijective fun _ => rfl
  · intro j
    simpa using congrArg (· ≫ₐ (B.permute e).inv)
      (batch_permute A B e (fun i => x.f (j i)))

lemma mirror_tensor (hx : x.Ok good) (hy : y.Ok good) (r : Shape) :
    Mirror p ((x.pow r).tensor (y.pow r)) ((x.tensor y).pow r)
      (Equiv.arrowProdEquivProdArrow _ _ _).symm := by
  refine hp.mirror_reindex ((hp.pow_ok hx r).tensor (hp.pow_ok hy r)) ?_ ?_ ?_
  · intro z j k
    exact ⟨fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩, fun h i => ⟨h.1 i,h.2 i⟩⟩
  · intro j
    exact finsum_add_distrib (Set.toFinite _) (Set.toFinite _)
  · intro j
    exact batch_tensor ..

lemma mirror_seq {y : Job H B Y} (hx : x.Ok good) (hy : y.Ok good) (r : Shape) :
    Mirror p ((x.pow r).seq (y.pow r)) ((x.seq y).pow r)
      (Equiv.arrowProdEquivProdArrow _ _ _).symm := by
  refine hp.mirror_reindex ((hp.pow_ok hx r).seq (hp.pow_ok hy r)) ?_ ?_ ?_
  · intro z j k
    exact ⟨fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩, fun h i => ⟨h.1 i,h.2 i⟩⟩
  · intro j
    exact finsum_add_distrib (Set.toFinite _) (Set.toFinite _)
  · intro j
    exact batch_seq ..

end Price.BaseRules

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed
