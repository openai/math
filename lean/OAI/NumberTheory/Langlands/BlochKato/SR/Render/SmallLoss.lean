module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Fasten
public import OAI.NumberTheory.Langlands.BlochKato.Pin
public import OAI.NumberTheory.Langlands.BlochKato.SR.Broadcast

/-!
# Locking meter pins for rendered objectives
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Cal EN Lab _root_.Filter _root_.MeasureTheory
open scoped Topology

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n m : ℕ} {B : Movie K n m} {S : Roll K} {T : Screen B S} {a : T.R}

namespace Render

open Analysis.Langlands

variable (r : Render a) (i : T.I)

/-- Lock a single meter at its baseline center. -/
def Pick.fix {r : Render a} {d : r.Tag} (p : r.Pick d) (i : T.I) : r.World i → r.World i :=
  (p.skip i).lock (T.batch i |>.piece (r.meter d))

theorem Pick.baseline {r : Render a} {d : r.Tag} (p : r.Pick d) (y) :
    (p.skip i).merge (y ⊗ₑ p.seat i 0) ((T.batch i).piece (r.meter d)) = r.engage i y := by
  -- Radius at baseline.
  have e := p.skip_ins i y 0
  simp only [Screen.piece,tuned,Pi.zero_apply,sub_zero] at e
  exact e

/-- Meter costs. -/
def Loads (f : Concave (r.World i)) (L : r.Tag → ℝ) : Prop :=
  ∀ (d : r.Tag) (p : r.Pick d) (x : r.World i), x ∈ f.dom →
    p.fix i x ∈ f.dom ∧ f x ≤ f (p.fix i x) + L d * dist x (p.fix i x)


variable {r i} {f : Concave (r.World i)} {L : r.Tag → ℝ}

theorem Loads.locks (h : r.Loads i f L) (y) {κ : ℝ} (hk : 0 ≤ κ) :
    Batch.Locks (Y := (T.reg i a).lab) r.meter (T.batch i) f.dom
      (fun x => κ * f x - dist (r.engage i y) x ^ 2 / 2)
      (fun d => κ ^ 2 * L d ^ 2) := by
  intro d b j hj x hx
  let p : r.Pick d := ⟨b,j,hj⟩
  obtain ⟨hm,he⟩ := h d p x hx
  have pen := (p.skip i).lock_penalty (y ⊗ₑ p.seat i 0) ((T.batch i).piece (r.meter d)) x
  rw [p.baseline] at pen
  let z := p.fix i x
  change dist _ z ^ 2 + dist x z ^ 2 / 2 ≤ _ at pen
  refine ⟨hm, ?_⟩
  change _ ≤ κ * f z - dist _ z ^ 2 / 2 + _
  linear_combination κ * he + pen / 2 + sq_nonneg (κ * L d - dist x z / 2)


theorem Loads.restricts [Split (T.E i).X] (h : r.Loads i f L) (g : Concave (T.W i a))
    (dom : ∀ y, r.engage i y ∈ f.dom ↔ y ∈ g.dom)
    (val : ∀ y ∈ g.dom, f (r.engage i y) = g y) :
    Restricts (r.engage i) f g (∑ d, L d ^ 2) where
  nonneg := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  isometry := engage_iso _ _
  dom := dom
  val := val
  cost y _ hk x hx := by
    obtain ⟨z,hz,le⟩ := Batch.Locks.all _ _ _ _ _ (h.locks y hk.le) x hx
    rw [← ins_batch] at hz le
    have gz := (dom _).mp hz
    rw [show r.ins i z 0 = r.engage i z from rfl,val _ gz,
      r.engage_iso i |>.dist_eq, ← Finset.mul_sum] at le
    exact ⟨z,gz,by linarith only [le]⟩


variable (r)

/-- Nominal loads, excluding baseline slope errors. -/
def charge (u v : ℝ) : r.Tag → ℝ
| .inl (b,j) => (if b then v else u) * (stakeW r.A.s.C j.1 / r.N)
| .inr (.inl j) => r.q.speed j * (u * Age.H (r.q.ages j) + v * Age.V (r.q.ages j))
| .inr (.inr _) => 0

theorem charge_stake (u v b j) : r.charge u v (r.stake b j) =
    (if b then v else u) * (r.A.s.P * (r.L b).w (.inl j) * r.A.s.d) := by
  change _ * (stakeW _ _ / _) = _ * (_ * (r.A.s.π _ / _) * _)
  rw [← r.A.s.charge]
  ring

theorem charge_bill (u v) : ∑ d, r.charge u v d ^ 2 = r.tax u v := by
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,tax, add_comm (r.q.tax u v)]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type,charge,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul]
    rw [Fintype.sum_bool, ← Finset.sum_add_distrib, Stakes.tax, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [Bool.false_eq_true, ↓reduceIte]
    field_simp
    ring
  · simp [Edit.tax, charge,mul_pow]


theorem total_limit (u v) {errors : T.I → r.Tag → ℝ}
    (h : ∀ d, Tendsto (errors · d) T.U.f (𝓝 0)) :
    Tendsto (fun i => ∑ d, (r.charge u v d + errors i d)^2) T.U.f (𝓝 (r.tax u v)) := by
  rw [← charge_bill]
  apply tendsto_finsetSum
  intro d hd
  rw [show r.charge u v d ^ 2 = (r.charge u v d + 0) ^ 2 from by simp]
  exact (tendsto_const_nhds.add (h _)).pow _

theorem tax_nonneg (u v) : 0 ≤ r.tax u v :=
  r.charge_bill u v ▸ Finset.sum_nonneg (fun _ _ => sq_nonneg _)

end Render
end OAI.NumberTheory.Langlands.BlochKato.SR
