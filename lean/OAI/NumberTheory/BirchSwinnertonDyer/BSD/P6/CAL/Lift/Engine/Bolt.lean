module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Lift.Engine.Mirror

/-!
# Factorization of the kernel lattice at the CM point
-/

@[expose] public section
noncomputable section

set_option maxHeartbeats 40000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Lift.Engine

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Filter Asymptotics Set MeasureTheory UpperHalfPlane
open CongruenceSubgroup
open scoped Topology ComplexConjugate ModularForm MatrixGroups Manifold Real
local notation "ii" => Complex.I

namespace Braid

def yarn : L := ⟨-6,-1⟩
def hook : L := ⟨-5,1⟩
def peg : L := hook-yarn

theorem yarn_wt : wt yarn = 32 := by decide
theorem hook_wt : wt hook = 32 := by decide
theorem peg_wt : wt peg = 7 := by decide

theorem peg_inj : Function.Injective (peg * ·) :=
  cancel_wt (by rw [peg_wt]; decide)

theorem yarn_eta : eb yarn = eta := by simp [eb_eq,yarn,eta]; ring

theorem hook_eta : eb hook = conj eta := by rw [← yarn_eta,← eb_star]; rfl

theorem eta_norm : ‖eta‖^2 = 32 := by
  rw [← yarn_eta, ← wt_eb,yarn_wt]; norm_num

theorem eta_conj : eta * conj eta = 32 := by
  rw [Complex.mul_conj, ← Complex.sq_norm,eta_norm,Complex.ofReal_ofNat]

theorem cm_scaled : 32 * (cm : ℂ) = conj eta := by
  rw [coe_cm, ← div_eq_mul_inv,div_eq_iff eta_ne_zero,mul_comm,eta_conj]

theorem cm_size : scale cm = 7/32^2 := by
  have e : cm.im = √7/64 := by
    rw [← coe_im,coe_cm,Complex.inv_im,← Complex.sq_norm,eta_norm]
    simp [eta,root_im]
    ring
  rw [scale,e]
  linear_combination (1/32^2) * (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 7))

abbrev Cord := L × L

def spindle (c : Cord) : Rack :=
  let C := c.1
  let T := c.2 + C
  ⟨!![T.re - 6*T.im, -T.im; 32*C.im, C.re + 5*C.im],dvd_mul_right ..⟩

def fetch (M : Rack) : Cord :=
  let n := M.val 1 0 / 32
  let C : L := ⟨M.val 1 1 - 5*n,n⟩
  let T : L := ⟨M.val 0 0 - 6*M.val 0 1,-M.val 0 1⟩
  (C,T-C)

def threads : Cord ≃ Rack where
  toFun := spindle
  invFun := fetch
  left_inv x := by
    ext <;> simp [spindle,fetch]
    omega
  right_inv M := by
    refine Subtype.ext (Matrix.ext fun i j => ?_)
    have h : 32 ∣ M.val 1 0 := M.2
    fin_cases i <;> fin_cases j <;> simp [spindle,fetch]
    omega

def wind (c : Cord) : Cord :=
  (hook*c.2 + peg*c.1,c.2)

def bolt : Set Cord := {c | peg ∣ c.1 - hook*c.2}

theorem wind_bij : BijOn wind univ bolt := by
  refine ⟨fun c _ => ⟨c.1,add_sub_cancel_left ..⟩, ?_, ?_⟩
  · rintro ⟨a,b⟩ _ ⟨c,d⟩ _ h
    obtain ⟨e,rfl⟩ := Prod.mk.inj h
    exact Prod.ext (peg_inj (add_left_cancel e)) rfl
  · rintro ⟨a,b⟩ ⟨c,h⟩
    exact ⟨(c,b), trivial, Prod.ext (eq_add_of_sub_eq' h).symm rfl⟩

variable (c : Cord)

theorem spindle_bot : botRow (spindle c) = eb c.1 := by
  have e : conj eta = -5 + root := by rw [← hook_eta]; simp [hook,eb_eq]
  simp [botRow,spindle,eb_eq]
  linear_combination (c.1.im : ℂ) * (cm_scaled + e)

theorem spindle_top : topRow (spindle c) * eta = eb (c.2+c.1) := by
  rw [topRow,add_mul,mul_assoc,coe_cm,inv_mul_cancel₀ eta_ne_zero]
  simp [spindle,eta,eb_eq]
  ring

theorem spindle_back :
    eb (wind c).2 = strain (spindle c) cm * eta := by
  rw [strain,sub_mul,spindle_top,map_add,spindle_bot,mul_right_comm,coe_cm,
    inv_mul_cancel₀ eta_ne_zero,one_mul,add_sub_cancel_right]
  rfl

theorem spindle_front :
    eb (wind c).1 = strain (spindle c) (conj (cm : ℂ)) * 32 := by
  have h : 32 * conj (cm : ℂ) = eta := by
    simpa [map_ofNat] using congrArg (starRingEnd ℂ) cm_scaled
  rw [strain,sub_mul, mul_right_comm (conj _),mul_comm (conj _),h,spindle_bot,
      ← eta_conj, ← mul_assoc, spindle_top,map_add]
  change eb (hook*c.2 + peg*c.1) = _
  rw [map_add,map_mul,map_mul,peg,map_sub,hook_eta,yarn_eta]
  ring

theorem spindle_R : R (spindle c) cm = 32 * wt (wind c).2 / 7 := by
  rw [R,cm_size,wt_eb,spindle_back,norm_mul,mul_pow,eta_norm]
  ring

theorem spindle_S : S (spindle c) cm = wt (wind c).1 / 7 := by
  rw [S,cm_size,wt_eb,spindle_front,norm_mul,mul_pow,Complex.norm_ofNat]
  ring

theorem spindle_odd : Odd (spindle c).val.det ↔ Odd (wt (wind c).1) := by
  have h : (wt (wind c).1 : ℝ) - 32*wt (wind c).2 = 7 * (spindle c).val.det := by
    rw [← S_sub_R _ cm,spindle_R,spindle_S]; ring
  have h' : (wt (wind c).1 : ℤ) - 32*wt (wind c).2 = 7 * (spindle c).val.det := by exact_mod_cast h
  rw [Int.odd_iff,Nat.odd_iff]
  omega

def braidPhase (d : Cord) (u : ℂ) :=
  wt d.1*u - 32*wt d.2*conj u

def string (u : ℂ) (d : Cord) : ℂ :=
  if Odd (wt d.1) then beat (braidPhase d u) else 0

theorem spindle_phase (z : ℍ) :
    phase (spindle c) cm z = braidPhase (wind c) ((z : ℂ)/7) := by
  rw [phase,spindle_R,spindle_S,braidPhase,map_div₀,map_ofNat]
  push_cast
  ring

theorem string_restrict {s : Set Cord} {j : Cord → Cord} (h : BijOn j univ s)
    {f : Cord → ℂ} {a : ℂ} (k : HasSum (f ∘ j) a) :
    HasSum (s.indicator f) a := by
  apply hasSum_subtype_iff_indicator.mp
  apply (h.equiv j).hasSum_iff.mp
  have e := (Equiv.Set.univ Cord).hasSum_iff.mpr k
  exact e

theorem on_rack (z : ℍ) :
    HasSum (fun M : Rack => if Odd M.val.det then beat (phase M cm z) else 0)
      (choir .tone cm z / z.im) := by
  apply (hasSum_subtype_iff_indicator (s := {M | level M})
    (f := fun M => if Odd M.det then beat (phase M cm z) else 0)).mpr
  have h : HasSum ({M | live M}.indicator (fun M => atom .tone M cm z))
      (choir .tone cm z) :=
    hasSum_subtype_iff_indicator.mp (choir_sum ..)
  refine (h.div_const _).congr_fun (fun M => ?_)
  by_cases l : level M <;> by_cases o : Odd M.det <;>
    simp [live,l,o,atom,coeff]
  rw [eq_div_iff (im_c_ne _),mul_comm]

theorem on_bolt (z : ℍ) :
    HasSum (bolt.indicator (string ((z : ℂ)/7))) (choir .tone cm z / z.im) := by
  apply string_restrict wind_bij
  refine (threads.hasSum_iff.mpr (on_rack z)).congr_fun (fun d => ?_)
  change string _ _ = if Odd (spindle d).val.det then beat (phase (spindle d) cm z) else 0
  simp [spindle_odd,spindle_phase,string]

attribute [local instance] seven_prime

def third : Turn (ZMod 7) := ⟨3, by decide⟩
def dye : L →+* ZMod 7 := rd third

theorem dye_eq (x : L) : dye x = x.re + 3 * x.im := by
  rw [dye,rd_eq,mul_comm]; rfl

theorem dye_zero (x : L) : dye x = 0 ↔ peg ∣ x := by
  refine prime_generate third peg_wt (by decide) ?_ x
  change dye peg = _
  rw [dye_eq]; decide

theorem dye_sq (x : L) : (wt x : ZMod 7) = (dye x)^2 := by
  have k : dye (star x) = dye x := by
    simp [dye_eq]
    have z : (7 : ZMod 7) = 0 := by decide
    linear_combination -(x.im : ZMod 7) * z
  change _ = dye x ^ 2
  rw [sq,wt_rd x third]
  change dye x * dye (star x) = _
  rw [k]

theorem dye_hook : dye hook ≠ 0 := by rw [dye_eq]; decide

def across : Equiv.Perm Cord := Equiv.prodCongr (Equiv.refl _) (Equiv.neg _)

def boltBack : Set Cord := across ⁻¹' bolt

theorem bolt_iff :
    c ∈ bolt ↔ dye c.1 = dye hook * dye c.2 := by
  rw [bolt, _root_.Set.mem_ofPred_eq, ← dye_zero,map_sub,map_mul, sub_eq_zero]

theorem back_iff :
    c ∈ boltBack ↔ dye c.1 = -(dye hook * dye c.2) := by
  change (c.1,-c.2) ∈ bolt ↔ _
  simp [bolt_iff]

def note (d : Cord) : ℤ := wt d.1 - 32 * (wt d.2 : ℤ)

theorem either_iff :
    c ∈ bolt ∪ boltBack ↔ (note c : ZMod 7) = 0 := by
  have k : (32 : ZMod 7) = (dye hook)^2 := by rw [← dye_sq,hook_wt]; rfl
  rw [mem_union,bolt_iff,back_iff, ← sq_eq_sq_iff_eq_or_eq_neg,note]
  push_cast
  rw [dye_sq,dye_sq,k,← mul_pow,sub_eq_zero]

theorem both_iff :
    c ∈ bolt ∩ boltBack ↔ peg ∣ c.1 ∧ peg ∣ c.2 := by
  rw [mem_inter_iff,bolt_iff,back_iff,← dye_zero,← dye_zero]
  constructor
  · rintro ⟨a,b⟩
    have k : 2 * (dye hook * dye c.2) = 0 := by linear_combination b-a
    have e := (mul_eq_zero.mp k).resolve_left (by decide)
    exact ⟨a.trans e,(mul_eq_zero.mp e).resolve_left dye_hook⟩
  · rintro ⟨a,b⟩; simp [a,b]

theorem across_string (u : ℂ) : string u (across c) = string u c := by
  change string u (c.1,-c.2) = _
  simp [string,braidPhase,wt_neg]

theorem on_back (z : ℍ) :
    HasSum (boltBack.indicator (string ((z : ℂ)/7))) (choir .tone cm z / z.im) := by
  refine (across.hasSum_iff.mpr (on_bolt z)).congr_fun (fun d => ?_)
  classical
  simp [boltBack,Set.indicator,across_string]

def hitch (d : Cord) : Cord := (peg*d.1,peg*d.2)

theorem hitch_bij : BijOn hitch univ (bolt ∩ boltBack) := by
  refine ⟨fun d _ => (both_iff (hitch d)).mpr ⟨dvd_mul_right ..,dvd_mul_right ..⟩,
    fun _ _ _ _ h => Prod.ext (peg_inj (congrArg Prod.fst h)) (peg_inj (congrArg Prod.snd h)), ?_⟩
  rintro ⟨a,b⟩ h
  have : peg ∣ a ∧ peg ∣ b := (both_iff _).mp h
  obtain ⟨⟨x,rfl⟩,⟨y,rfl⟩⟩ := this
  exact ⟨(x,y), trivial, rfl⟩

theorem hitch_string (u : ℂ) : string (u/7) (hitch c) = string u c := by
  have e : braidPhase (hitch c) (u/7) = braidPhase c u := by
    simp [braidPhase,hitch,wt_mul,peg_wt,map_ofNat]
    ring
  rw [string,string,e]
  have h : Odd (7 : ℕ) := by decide
  simp [hitch,wt_mul,peg_wt, Nat.odd_mul,h]

end Braid
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Lift.Engine
