module

public import OAI.NumberTheory.Langlands.BlochKato.Family.Works
public import OAI.NumberTheory.Langlands.EN.Em.EmitterDefs
public import Mathlib.Topology.MetricSpace.Isometry
import OAI.NumberTheory.Langlands.BlochKato.JointGrade
import OAI.NumberTheory.Langlands.BlochKato.Family.WorksBasic
import OAI.NumberTheory.Langlands.DegreesRestrict
import OAI.NumberTheory.Langlands.ConeContraction
import OAI.NumberTheory.Langlands.EntropyGeoMetric
import OAI.NumberTheory.Langlands.EntropySplit
import Mathlib.Tactic.LinearCombination

/-!
# Optimization with passive factors

Paper 9 SW Lemma `sw:R3:max`. Allow passive coordinates. Shear
invariance at the constrained optimum transfers from references,
via split projection on the doubled register.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.BlochKato.Family

open Lab EN

variable {K : LabelKit} {G : Geo K}

/-- Conditions on the enrollment map from the active to the full register.
Used for padding (or no passive register). -/
structure Eligible (f : Family G) (A L : ALab K)
    (e : State G A.lab → State G L.lab) : Prop where
  iso : Isometry e
  zero : e 0 = 0
  lon (x) : lon (e x) = lon x
  anchor (s) :
    e (EN.anchor G A.lab s) ∈ (f L.lab).dom ∧ f L.lab (e (EN.anchor G A.lab s)) = 0
  split (x y) :
    EN.split (push (shear L (.id _)) (e x ⊗ₑ e y)) =
      Prod.map e e (EN.split (push (shear A (.id _)) (x ⊗ₑ y)))

variable {A L : ALab K}


/-- Optimality condition for the enrolled homogeneous objective. -/
structure Winner (f : Family G) (T : Test G) {U V : Lab K}
    (e : State G U → State G V) (z : T.Refs V) (c : ℝ) (x : State G U) : Prop where
  mem : e x ∈ (f V).dom
  eq : f.aug T z (e x) - c * lon x = dist x 0 ^ 2
  bound {y} : e y ∈ (f V).dom → f.aug T z (e y) - c * lon y ≤ pairing x y

namespace Works

open Langlands

variable {f : Family G} {T : Test G} {e : State G A.lab → State G L.lab}

theorem eligible_id (h : f.Works T) (A) : f.Eligible A A id :=
  ⟨isometry_id, rfl, fun _ => rfl, h.law.anchor _, fun _ _ => rfl⟩


theorem eligible_pad [Split G] (h : f.Works T) (A B) :
    f.Eligible A (A.prod B) (fun x => x ⊗ₑ (0 : State G B.lab)) where
  iso := Isometry.of_dist_eq (fun _ _ => dist_tens_tens_right ..)
  zero := zero_tens_zero ..
  lon _ := by rw [lon_tens, lon_zero, add_zero]
  anchor s := by
    obtain ⟨ha,ha'⟩ := h.law.anchor A.lab s
    have hb := h.law.zero_mem B.lab
    exact ⟨(h.adds.dom ..).mpr ⟨ha,hb⟩, (h.adds.value ha hb).trans (by rw [ha', h.law.zero, add_zero])⟩
  split x y := by
    have e : shear (A.prod B) (.id _) =
        (Gate.shuffle A.lab B.lab A.lab B.lab).trans
          (((shear A (.id _)).prod (shear B (.id _))).trans (Gate.shuffle ..)) :=
      Gate.ext (fun _ => rfl)
    rw [e, push_trans, push_trans, push_shuffle, push_prod, zero_tens_zero, push_zero,
      Split.grouped, split_zero]
    rfl

variable (h : f.Works T) (he : f.Eligible A L e)
include h he

theorem exists_winner [IsCone G] (z : T.Refs L.lab) (c : ℝ) :
    ∃ x : State G A.lab, f.Winner T e z c x := by
  have hm : e 0 ∈ (f.aug T z).dom := by rw [he.zero]; exact h.law.zero_mem _
  let g := (f.aug T z).comap he.iso ⟨0,hm⟩
  let a := anchor G A.lab (-c)
  let x := g.prox 1 a
  have hx := g.prox_mem one_pos a
  have gap y (hy : e y ∈ (f L.lab).dom) :
      f.aug T z (e y) - c * lon y ≤
        pairing x y - dist x 0 ^ 2 + (f.aug T z (e x) - c * lon x) := by
    have t : dist x y ^ 2 + 2 * 1 * (f.aug T z (e y) - f.aug T z (e x)) +
        dist a x ^ 2 ≤ dist a y ^ 2 := g.gap' one_pos a (y := y) hy
    rw [dist_comm a, dist_comm a, dist_anchor_sq, dist_anchor_sq, dist_sq_eq x y] at t
    linear_combination t/2
  have eq : f.aug T z (e x) - c * lon x = dist x 0 ^ 2 := by
    have h2 : (0 : ℝ) ≤ 2 := by norm_num
    have hx2 : e (dilate 2 x) ∈ (f L.lab).dom := by
      rw [he.iso.dilate he.zero]
      exact (h.law.map_dilate hx h2).1

    apply le_antisymm
    · have t := gap _ hx2
      rw [he.iso.dilate he.zero, h.aug_dilate z hx h2, lon_dilate _ h2,
        pairing_dilate_right _ _ h2, pairing_self] at t
      linear_combination t
    · have t := gap 0 hm
      rw [he.zero, h.aug_zero, lon_zero, pairing_zero] at t
      linear_combination t
  exact ⟨x,hx,eq,fun hy => (gap _ hy).trans (by rw [eq, sub_add_cancel])⟩

variable {z w : T.Refs L.lab} {c : ℝ} {x y : State G A.lab}

theorem winner_emits [IsCone G] (hx : f.Winner T e z c x) (hy : f.Winner T e w c y)
    (hz : ∀ i, Emits L (z i) (w i)) : Emits A x y := by
  let p := x ⊗ₑ y
  let r := push (shear A (.id _)) p
  have t : dist p 0 ^ 2 ≤ pairing p (splitProj r) := by
    let g := shear L (.id _)
    have eg : T.push g (T.tens z w) = T.tens z w := funext hz
    have mem := (h.adds.dom ..).mpr ⟨hx.mem, hy.mem⟩
    obtain ⟨h1,h2,k⟩ := h.aug_split z w ((h.law.push_mem g _).mpr mem)
    rw [he.split] at h1 h2 k
    have v := h.aug_push g (T.tens z w) mem
    rw [eg, h.aug_tens z w hx.mem hy.mem] at v
    rw [v] at k
    calc
      _ = f.aug T z (e x) + f.aug T w (e y) - c * lon r := by
        unfold p r
        rw [dist_tens_zero_sq, lon_push, lon_tens, mul_add, add_sub_add_comm, hx.eq, hy.eq]
      _ ≤ (f.aug T z (e (split r).1) - c * lon (split r).1) +
          (f.aug T w (e (split r).2) - c * lon (split r).2) := by
            rw [← lon_split r, mul_add, ← add_sub_add_comm]
            exact sub_le_sub_right k _
      _ ≤ _ := by
        rw [splitProj, pairing_tens]
        exact add_le_add (hx.bound h1) (hy.bound h2)

  have d : dist r 0 = dist p 0 := by simp [r]
  have k : dist r (splitProj r) ^ 2 + dist p (splitProj r) ^ 2 ≤ 0 := by
    have h := dist_splitProj_sq_add r
    rw [d] at h
    rw [dist_sq_eq p]
    linear_combination h + 2 * t
  have a : dist r (splitProj r) = 0 := by nlinarith only [k]
  have b : dist p (splitProj r) = 0 := by nlinarith only [k]
  exact (dist_eq_zero.mp a).trans (dist_eq_zero.mp b).symm

theorem winner_anchor (s : T.ι → ℝ) (c : ℝ) :
    f.Winner T e (fun i => anchor (T.H i) _ (s i)) c
      (anchor G A.lab ((∑ i, T.w i * s i) - c)) := by
  let z : T.Refs L.lab := fun i => anchor (T.H i) _ (s i)
  let b := ∑ i, T.w i * s i
  let x := anchor G A.lab (b-c)
  have eq y : f.aug T z (e y) - c * lon y = f L.lab (e y) + pairing x y := by
    have hv : T.value z (e y) = b * lon y := by
      rw [show b = _ from rfl, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold z
      rw [(h.testLaw.law i).at_anchor_right, he.lon, mul_assoc]
    rw [h.aug_apply, hv, pairing_comm, pairing_anchor, sub_mul, add_sub_assoc]
  exact {
    mem := (he.anchor _).1
    eq := (eq x).trans (by rw [pairing_self, (he.anchor _).2, zero_add])
    bound := fun hy => (eq _).le.trans (add_le_of_nonpos_left (h.law.nonpos hy))
  }

variable [IsCone G]

theorem winner_low (hx : f.Winner T e z c x)
    (s : T.ι → ℝ) (hl : ∀ i, Emits L (z i) (anchor (T.H i) _ (s i))) :
    Emits A x (anchor G _ ((∑ i, T.w i * s i) - c)) :=
  h.winner_emits he hx (h.winner_anchor he s c) hl


theorem winner_high (hx : f.Winner T e z c x)
    (s : T.ι → ℝ) (hl : ∀ i, Emits L (anchor (T.H i) _ (s i)) (z i)) :
    Emits A (anchor G _ ((∑ i, T.w i * s i) - c)) x :=
  h.winner_emits he (h.winner_anchor he s c) hx hl

theorem winner_capped (hx : f.Winner T e z c x)
    (hz : ∀ i, Capped L (z i)) : Capped A x := by
  choose l u hu using hz
  refine ⟨_,_,?_, h.winner_low he hx l (fun i => (hu i).low),
    h.winner_high he hx u (fun i => (hu i).high)⟩
  exact sub_le_sub_right (Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (hu i).le (h.testLaw.nonneg i)) _

end Works
end OAI.NumberTheory.Langlands.BlochKato.Family
