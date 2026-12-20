module
public import OAI.NumberTheory.EllipticRank.SAM.Ray

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : HX.Sig G} {C : HX G kx} {V : C.Obj}
open scoped Clock
variable {c : Clock G} {P : ℝˢ} {I : NSA.Obj.{0}}

structure OK (c : Clock G) (P : ℝˢ) : Prop where
  low : 2 ≤ P
  mod : P ≼ₐ[(c.q : ℝˢ)] 1

theorem OK.modG (v : OK c P) : G.Mod P := by rtrop [v.mod]

theorem OK.res (v : OK c P) : 2 ≤ G.res P ∧ G.res P ≼ₐ[c.d] 1 := by
  rtrop [v.low,v.mod]

@[trop_unfold]
def initial (P : ℝˢ) := 10 * P^2

theorem OK.initial_room (v : OK c P) : Room c (initial P) := by
  refine ⟨?_,by rtrop only [v.mod]⟩
  unfold initial
  nlinarith only [v.low]

@[internal]
def readout (c : Clock G) (P : ℝˢ) (i : I) (off : ℝˢ) : Meter I :=
  ★[M:=c.M](fun x => ⌊2*P*M * (x i + off)⌋₊)

/-- Coordinate meter, with offsets to avoid negative values; reading
within 1 (after interpretation, inputs on bounded pages) controls
input coordinate within 1/P. -/
@[internal]
def seedRay (c : Clock G) (P : ℝˢ) : I ⟶ᵢ Ray I :=
  ★[M:=c.M](fun i =>
    (fun x => ⌊2*P*M * (x i + 2*P)⌋₊, fun x => ⌊2*P*M * (x i + P)⌋₊))

theorem seed_eq (i : I) :
    seedRay c P i = ipair (readout c P i (2*P)) (readout c P i P) := by
  standardize; rfl

namespace OK
variable (v : OK c P) (i : I) {x y z : Page I} {off : ℝˢ}
include v

theorem bills (hx : fits P x) (l : P ≤ off) (r : off ≤ 2*P) :
    0 ≤ 2*P*c.M * (x i + off) - (readout c P i off x : ℝˢ) ∧
    2*P*c.M * (x i + off) - (readout c P i off x : ℝˢ) ≤ 1 ∧
    (readout c P i off x : ℝˢ) ≤ initial P * c.M := by
  have a := abs_le.mp (fits_iff.mp hx i)
  have p := v.low
  unfold initial
  standardize with p a l r
  dsimp only
  push_cast at *
  have z : 0 ≤ P := by linarith
  have n : 0 ≤ 2*P*capture * (x i + off) :=
    mul_nonneg (by positivity) (by linarith)
  refine ⟨sub_nonneg.mpr (Nat.floor_le n), sub_le_iff_le_add'.mpr (Nat.lt_floor_add_one _).le,
    (Nat.floor_le n).trans ?_⟩
  calc
    _ ≤ 2*P*capture * (5*P) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by ring

theorem pose : Pose c P (initial P) (seedRay c P i) := by
  rw [seed_eq]
  have p := v.low
  have l : P ≤ 2*P := by linarith
  constructor
  · intro x hx; simpa using (v.bills i hx l le_rfl).2.2
  · intro x hx; simpa using (v.bills i hx le_rfl l).2.2
  intro x y z hx hy hz gap
  have e := mul_le_mul_of_nonneg_left (gap i) (show 0 ≤ 2*P*c.M by rtrop)
  rw [unit,mul_assoc (2*P) (c.M:ℝˢ) (c.M:ℝˢ)⁻¹,
    mul_inv_cancel₀ (by rtrop),mul_one,←abs_of_nonneg (show 0 ≤ 2*P*c.M by rtrop),
    ←abs_mul] at e
  have b : 2*P+2 ≤ initial P := by unfold initial; nlinarith only [p]
  simp
  rw [abs_le]; constructor <;> linarith only [abs_le.mp e,b,
    v.bills i hx l le_rfl,v.bills i hy le_rfl l,v.bills i hz le_rfl l]

theorem resolution (hx : fits P x) (hy : fits P y)
    (e : ifst (seedRay c P i) x ≤ ifst (seedRay c P i) y + c.M) :
    x i - y i ≤ P⁻¹ := by
  rw [seed_eq] at e; simp at e
  have r := (hnatCast_le (α:=ℝ)).mpr e
  rw [hnatCast_add] at r
  have p := v.low
  apply (mul_le_mul_iff_right₀ (show 0 < 2*P*c.M by rtrop)).mp
  rw [mul_right_comm (2*P) _ P⁻¹,mul_assoc 2 P P⁻¹,mul_inv_cancel₀ (by rtrop)]
  have l : P ≤ 2*P := by linarith
  linarith only [r,v.bills i hx l le_rfl,v.bills i hy l le_rfl,
    show 1 ≤ (c.M : ℝˢ) by rtrop]
end OK
end OAI.NumberTheory.EllipticRank.SAM
