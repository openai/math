module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Verdict
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Phase
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Events.Screen
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Corner

/-!
# Spin ↔ events; determinacy
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open BSD.SharedCat
open _root_.CategoryTheory CategoryTheory Limits Filter Topology
attribute [-simp] End.one_def End.mul_def
open scoped RankMetric

variable {C : Type*} [Category* C] [Abelian C] [Length C] {X Y : C}

variable {p : Nat.Primes}

def Spin.toEvents (S : Spin len p X) : Events (Phase p) (End X) :=
  ⟨S.proj, S.null, S.univ, S.compl, S.inter⟩

lemma Spin.isCountablyAdditive (S : Spin len p X) : S.toEvents.IsCountablyAdditive := by
  intro s hs hm
  rw [tendsto_iff_dist_tendsto_zero]
  simp_rw [dist_comm _ (S.toEvents (⋃ i, s i))]
  exact S.countable s hs hm

def Spin.ofEvents (E : Events (Phase p) (End X)) (h : E.IsCountablyAdditive) :
    Spin len p X where
  proj := E
  univ := E.univ
  compl := E.compl
  inter := E.inter
  null := E.not_measurable
  countable s hs hm := by
    change Tendsto (fun n ↦ dist (E (⋃ i, s i)) (E (s n))) atTop (𝓝 0)
    simp_rw [dist_comm _ (E (s _))]
    exact tendsto_iff_dist_tendsto_zero.mp (h hs hm)

@[ext] lemma Spin.ext {S T : Spin len p X} (h : ∀ s, S.proj s = T.proj s) : S = T := by
  cases S; cases T; cases funext h; rfl

lemma Spin.idempotent (S : Spin len p X) (s) : IsIdempotentElem (S.proj s) :=
  S.toEvents.idempotent s

/-- Test against a bit (signed to make the two tests complementary). -/
def reject {A : Type*} [Ring A] (b : Bool) (z : A) : A :=
  cond b (1-z) z

section
variable {A : Type*} [Ring A]

lemma reject_not (b : Bool) (z : A) : reject (!b) z = 1 - reject b z := by
  cases b <;> simp [reject]

lemma commute_reject {x y : A} (b : Bool) (h : Commute x y) : Commute (reject b x) y := by
  cases b
  · exact h
  · exact (Commute.one_left y).sub_left h

lemma unit_opposite_iff (b : Bool) (z : A) :
    IsUnit (z - (1 - (b.toNat : A))) ↔ IsUnit (reject (!b) z) := by
  cases b
  · simp [reject]
    constructor <;> intro h <;> simpa only [neg_sub] using h.neg
  · simp [reject]
end

omit [Length C] in
lemma reject_square {x : End X} {y : End Y} {f : X ⟶ Y} (b : Bool)
    (h : x.coeHom ≫ f = f ≫ y.coeHom) :
    (reject b x).coeHom ≫ f = f ≫ (reject b y).coeHom := by
  cases b
  · exact h
  · simp [reject, Preadditive.sub_comp, Preadditive.comp_sub, h]

variable [Length.Complete C]

lemma live_sub_bit (z : End X) (b : Bool) :
    live (z - (b.toNat : End X)) = live (reject b z) := by
  cases b
  · simp [reject]
  · simp only [reject, Bool.cond_true, Bool.toNat_true, Nat.cast_one]
    rw [← live_neg, neg_sub]

lemma Spin.reads_iff (S : Spin len p X) (z : End X) (B : Bool → Set (Phase p)) :
    S.Reads z B ↔
      (∀ s, Commute z (S.proj s)) ∧ ∀ b, live (reject b z) * S.proj (B b) = 0 := by
  unfold Reads
  refine and_congr_right (fun hc ↦ forall_congr' fun b ↦ ?_)
  let e := S.proj (B b)
  have he : IsIdempotentElem e := S.idempotent _
  have hc' (d : Bool) : Commute (z - (d.toNat : End X)) e :=
    (hc _).sub_left (Nat.cast_commute _ _)
  have hl := tendsto_rk_pow_mul_zero_iff he (hc' b)
  rw [live_sub_bit] at hl
  refine ⟨fun h ↦ hl.mp h.1, fun h ↦ ⟨hl.mpr h, ?_⟩⟩
  rw [show (1 - (b.toNat : End X)) = (!b).toNat by cases b <;> simp,
    isUnit_patch he (hc' _), live_sub_bit, reject_not]
  let x := reject b z
  have hy : (1-live x)*e = e := by rw [sub_mul, one_mul, show live x * e = 0 from h, sub_zero]
  change live (1-x)*e = e
  calc
    _ = live (1-x) * ((1-live x)*e) := by rw [hy]
    _ = _ := by rw [← mul_assoc, live_one_sub, hy]

lemma Spin.Reads.screens {S : Spin len p X} {z : End X} {B : Bool → Set (Phase p)}
    (h : S.Reads z B) (b : Bool) (hb : MeasurableSet (B b)) :
    S.toEvents.Screens (B b) (reject b z) := by
  rw [Events.screens_iff hb]
  obtain ⟨hc,hl⟩ := (S.reads_iff _ _).mp h
  exact ⟨hl _, (live_commute (commute_reject b (hc _))).eq.symm.trans (hl _)⟩

theorem determinacy (p : Nat.Primes) : Determinacy (len (C := C)) p := by
  intro X Y S T f h
  apply Events.intertwines_of_screens S.isCountablyAdditive T.isCountablyAdditive
  intro q q' ne
  obtain ⟨B,hB,⟨b,hq,hq'⟩,x,y,hx,hy,e⟩ := h q q' ne
  exact ⟨_,_,_,_,hB _,hq,hB _,hq',hx.screens b (hB b).measurableSet,
    reject_not b y ▸ hy.screens _ (hB _).measurableSet, reject_square b e⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb
