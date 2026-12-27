module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Selvage.Frame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Selvage.Decay
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Selvage.Cone
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.CtrlTwist
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SwitchCtrl

/-!
# Tail decay
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Filter
open scoped ENNReal

namespace BSD.P3.Selvage
open P2 SharedCat
open scoped Cut

variable {I P : Type*} [Fintype I] [LinearOrder I]
  [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P] [Apart P] [Mass P ℝ]
  [Controls P] [HasOrdinary P] [RefinesPole P]
  {A : Type*} [Category* A] [Abelian A] [LengthInf A]

local notation "T" => Twist I P Seam

open Topology _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound
open scoped NNReal

-- We keep uniform parameter constraints corresponding to our frame setting.

section Uniform

variable {κ : Type}

local notation "Bounded" => Ctrl (0 : κ → ℝ)

theorem bounded_real (x : Bounded ℝ) : ∃ C, ∀ t, x t ≤ C := by
  obtain ⟨c,_,h⟩ := ExpLin.bound x.controlled
  simp at h
  exact ⟨_,fun t => (le_abs_self _).trans (h t)⟩

/-- Switch allowances stay bounded on uniformly controlled seams. -/
theorem bounded_fits {I : Type*} [Fintype I] [LinearOrder I] {κ : Type}
    (s : Finset I) (U : SeamTuple I (Ctrl (0 : κ → ℝ) Seam)) :
    ∃ C : ℝ, ∀ t, (U.atIndex t).Fits s (fun _ => C) := by
  obtain ⟨a,h⟩ := U.exists_fits
  choose b hb using fun i => bounded_real (a i)
  obtain ⟨C,hC⟩ := Finite.exists_le b
  refine ⟨C,fun t => ?_⟩
  have u : (U.atIndex t).Fits s (fun i => a i t) :=
    (h.subset (Set.subset_univ _)).map (GeoMap.eval Seam Seam 0 t)
  exact u.mono (fun i _ => (hb i t).trans (hC i))

theorem bounded_budget {I P : Type*} [Fintype I] [LinearOrder I]
    [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P] [Apart P] [Mass P ℝ]
    [Controls P] [HasOrdinary P] [RefinesPole P] {κ : Type}
    (s : Finset I) {D : κ → Twist I P Seam} {l : Filter κ} {w : I → ℝ}
    (hw : ∀ i, Tendsto (fun t => (D t).width i) l (𝓝 (w i)))
    (U : SeamTuple I (Ctrl (0 : κ → ℝ) Seam)) (hU : ∀ t, (D t).seam = U.atIndex t) :
    ∀ᶠ B : ℝ in atTop, ∀ᶠ t in l, Budget s (D t) (D t).width B := by
  obtain ⟨a,ha⟩ := Finite.exists_le (fun i => |w i|)
  obtain ⟨c,hc⟩ := bounded_fits s U
  filter_upwards [eventually_gt_atTop a, eventually_ge_atTop c] with B h₁ h₂
  have k : ∀ᶠ t in l, ∀ i, |(D t).width i| < B :=
    eventually_all.mpr fun i => (hw i).abs.eventually (gt_mem_nhds ((ha i).trans_lt h₁))
  filter_upwards [k] with t ht
  refine ⟨fun _ _ => rfl, fun i _ => (ht i).le, ?_⟩
  rw [hU t]
  exact (hc t).mono (fun _ _ => h₂)

variable {s : Finset I} {c : ℝ} {X : Sh I (Twist I P Seam) A}

theorem decay (wx : Fund s X c) {p : κ → Cut T} {l : Filter κ}
    (hw : ∀ i, Tendsto (fun t => (p t).val.width i) l (𝓝 0))
    (hp : ∀ t, Touch s (p t).val)
    (U : SeamTuple I (Bounded Seam)) (hU : ∀ t, (p t).val.seam = U.atIndex t) :
    Decay (LengthInf.std A) (RΓ X) p l := by
  intro D
  have hw' (i) : Tendsto (fun t => (D+(p t).val).width i) l (𝓝 (D.width i)) := by
    simpa using ((hw i).const_add (D.width i))
  have b := bounded_budget s (l := l) (D := fun _ => D) (fun _ => tendsto_const_nhds)
    (D.seam.const 0) (fun _ => rfl)
  have b' := bounded_budget s hw' (D.seam.const 0 + U) (fun t => by simp [hU])
  obtain ⟨B,hB,b,b'⟩ := ((eventually_ge_atTop (1 : ℝ)).and (b.and b')).exists
  have cost : Tendsto (fun t => (3:ℝ≥0∞)^s.card * ENNReal.ofReal
      (c * (2*(5*B))^s.card * ∑ i ∈ s, |(p t).val.width i|)) l (𝓝 0) := by
    have h := (tendsto_finsetSum s (fun i _ => (hw i).abs)).const_mul
      (c * (2*(5*B))^s.card)
    simpa using ENNReal.Tendsto.const_mul (a := 3^s.card) (ENNReal.tendsto_ofReal h)
      (Or.inr (by finiteness))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds cost
    (Eventually.of_forall (fun _ => zero_le)) ?_
  filter_upwards [b,b'] with t h h'
  exact wx.slot_bound hB _ (hp t) rfl h h'

end Uniform

variable {s : Finset I} {c : ℝ} {X : Sh I (Twist I P Seam) A}

public theorem Fund.decay_pin (wx : Fund s X c) {i} (hi : i ∈ s) (v) :
    Decay (LengthInf.std A) (RΓ X) (fun t : ℝ≥0 => unaryCut i (RefinesPole.pinCut P v t))
      (𝓝[>] 0) := by
  refine decay wx ?_ (fun t => Touch.unary hi _) 0 (by simp)
  intro j
  simp only [coe_unaryCut,Twist.width_unary,RefinesPole.mass_pinCut]
  split
  · exact NNReal.tendsto_coe.mpr (tendsto_id'.mpr (nhdsWithin_le_nhds (a := (0 : ℝ≥0))))
  · exact tendsto_const_nhds

public theorem Fund.decay_seam (wx : Fund s X c) {i j} (hi : i ∈ s ∨ j ∈ s)
    (q : Cut Seam) :
    Decay (LengthInf.std A) (RΓ X) (fun t => seamCut i j (fringe q t)) atTop := by
  have cq := Controlled.const (0 : ℝ → ℝ) q.val
  let u : Ctrl (0 : ℝ → ℝ) Seam := ⟨fun t => (fringe q t).val, cq.sub (cq.cut id)⟩
  refine decay wx ?_ (fun t => Touch.pair hi _) (SeamTuple.pair i j u) ?_
  · intro k
    change Tendsto (fun t => (Twist.pair (P := P) i j (q.val - q.val.cut t)).width k) _ _
    by_cases e : i = j
    · simp [e]
    simp only [Twist.width_pair e, map_sub, Seam.mass_rev]
    split
    · simpa using! q.val.tendsto_mu_cut.const_sub q.val.mu
    split
    · simpa using q.val.tendsto_nu_cut.const_sub q.val.nu
    · exact tendsto_const_nhds
  · intro t
    rw [SeamTuple.atIndex_pair]; rfl

end BSD.P3.Selvage

end OAI.NumberTheory.BirchSwinnertonDyer
