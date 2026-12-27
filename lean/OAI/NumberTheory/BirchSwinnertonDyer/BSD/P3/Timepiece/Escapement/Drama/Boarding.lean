module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Depth
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Parcel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Drama.Carrier
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Ramp.Carrier.Writer

/-!
# Aligned pages and physical boards
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Timepiece.Escapement

open Refinement P2

variable {R : Realization} {p c : Nat.Primes} {z : ℝ} {n : ℕ}
variable {I J : Type}

open BSDSpec.Timepiece.Comb Trio Ramp Filter
open scoped Topology
open SharedCat.FM

variable [R.World] {K : Type}

namespace Drama

variable (A : Drama R z c p n) (charts : K → Fob p)
variable (a : Bool ↪ Axis z) (k : Bool → K)

local notation "F" => charts ∘ k
local notation "B" => AxBlock.of a
local notation "w" => paints R F
local notation "carr" => A.carrier charts a k
local notation "P" => A.frame charts a k

theorem read_crop_cov (v : Series Bool (W R c n)) {Q j}
    (cov : ∀ i, (panel R F Q i).covers (j i)) :
    ap ((carr).read Q j) ((carr).crop Q v) = v j := by
  have eq := (carr).send_read Q j j
  have fact : (carr).send Q j ≫ (carr).read Q j = 𝟙 _ :=
    (A.send_read B w cov).trans (ite_eq_left rfl)
  rw [ite_eq_left rfl] at eq
  rw [Carrier.read_crop, (P).geo.act_cut, proj_box, ← eq, fact, ap_id]

/-- Pass from a crop on a pair board to the page load of the same series. -/
theorem load_of_crop
    (H : ∀ s, El (A.sheet B w s) → Prop)
    (b d) (v : Series Bool (W R c n))
    (h : ∀ Q, panel R F Q = parcel b d → Q.lo = start (P).geo.c b →
      H (panel R F Q) ((carr).crop Q v)) :
    H (parcel b d) (A.load B w b d v) := by
  let S i := (parcel b d i).scale _ (((F) i).kappa_pos R)
  let Q : Quad := ⟨S false, S true⟩
  have e : panel R F Q = parcel b d := by
    funext i
    cases i <;> exact Seg.scale_div ..
  have lo : Q.lo = start (P).geo.c b := by
    funext i
    cases i <;> exact mul_comm _ _
  have lift (s : Bool → Seg) (x : El (A.sheet B w s)) (es : s = parcel b d)
      (read : ∀ j, (∀ i, (s i).covers (j i)) → ap (A.read B w s j) x = v j)
      (hx : H s x) : H (parcel b d) (A.load B w b d v) := by
    subst s
    have ex : x = A.load B w b d v := A.parcel_ext B w (fun j hj =>
      (read j hj.covers).trans (A.read_load B w v hj).symm)
    rwa [ex] at hx
  exact lift _ ((carr).crop Q v) e (fun _ => A.read_crop_cov charts a k v) (h Q e lo)

variable {A charts a k}
variable {r : ℝ} {U : Slot (A.frame charts a k) r}

theorem write_above {D} (μ : (carr).Match D U) (i : Bool)
    {v : Series Bool (W R c n)} {b} (hv : v.Above b) :
    ((U.write i (start (P).geo.c b i)).act v).Above b := by
  rw [μ.write, (P).geo.above_iff]
  exact (carr).write_ortho μ.regular ((P).geo.above_iff.mp hv) i

theorem write_fit (D : ∀ s, Subobject (A.sheet B w s))
    (μ : (carr).Match (fun Q => D (panel R F Q)) U)
    {v : Series Bool (W R c n)} {b} (hv : v.Above b)
    {i t} (hz : (U.write i t).act v = 0) (d) :
    A.load B w b d v ∈ D (parcel b d) := by
  apply A.load_of_crop charts a k (fun s x => x ∈ D s)
  intro Q _ lo
  rw [μ.write] at hz
  apply ((carr).write_zero_iff μ.regular i t).mp hz Q
  rw [lo]
  exact (P).geo.above_iff.mp hv

end Drama

end BSD.P3.Timepiece.Escapement

end OAI.NumberTheory.BirchSwinnertonDyer
