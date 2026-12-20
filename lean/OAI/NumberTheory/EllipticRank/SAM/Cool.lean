module
public import OAI.NumberTheory.EllipticRank.SAM.Balance
public import OAI.NumberTheory.RankCircuits.NSA.MeasureOps
public import OAI.NumberTheory.RankCircuits.NSA.RSumMore

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally
set_option synthInstance.maxSize 4096

variable {G : Scale}

namespace Cool

namespace Std
variable {k : ℕ}
local notation "I" => Fin (k+1)
variable (p : ℝ) (l : 0 ≤ p) (u : p ≤ 1)

def mix {J : Type} (p : ℝ) (x y : FProb J) : FProb J :=
  let a := min 1 (max 0 p)
  ⟨x.toFMeasure.scale (1-a) + y.toFMeasure.scale a, by
    change max (1-a) 0 * x.mass + max a 0 * y.mass = 1
    rw [x.2,y.2]
    unfold a; grind⟩

def prev (i : I) : I := ⟨i.val - 1,by omega⟩

def flow (p : ℝ) : ℕ → I → FProb I
| 0, i => .dirac i
| n+1, i => mix p (flow p n i) (flow p n (prev i))

theorem semigroup (m n : ℕ) (i : I) :
    flow p (m+n) i = (flow p m i).bind (flow p n) := by
  induction m generalizing i with
  | zero => rw [zero_add,flow]; rfl
  | succ m ih =>
    rw [Nat.succ_add,flow,flow,ih,ih]
    rfl

include l u
theorem step (n : ℕ) (i : I) (f : I → ℝ) :
    (flow p (n+1) i).eval f =
    (1-p) * (flow p n i).eval f + p * (flow p n (prev i)).eval f := by
  rw [flow]
  change max (1-min 1 (max 0 p)) 0 * _ + max (min 1 (max 0 p)) 0 * _ = _
  grind

theorem no_weight (n : ℕ) (i j : I) (e : i.val < j.val) :
    (flow p n i).weight j = 0 := by
  induction n generalizing i with
  | zero =>
    rw [flow,FMeasure.weight]
    exact ite_eq_right (by omega : j ≠ i)
  | succ n ih =>
    rw [FMeasure.weight,step p l u, ←FMeasure.weight,←FMeasure.weight,
      ih _ e, ih _ (by unfold prev; simp; omega)]
    ring

private theorem pen (x : ℝ) :
    (1-p) * max x 0 ^ 2 + p * max (x-1) 0 ^ 2 ≤ max (x-p) 0 ^ 2 + 1 := by
  let y := max (x-p) 0
  have major (a : ℝ) : max (x-p+a) 0 ^ 2 ≤ (y+a)^2 := by
    rcases le_total (x-p+a) 0 with h|h
    · rw [max_eq_right h]; simpa using sq_nonneg (y+a)
    rw [max_eq_left h]; exact pow_le_pow_left₀ h (add_le_add (le_max_left ..) le_rfl) 2
  have r := add_le_add
    (mul_le_mul_of_nonneg_left (major p) (sub_nonneg.mpr u))
    (mul_le_mul_of_nonneg_left (major (p-1)) l)
  rw [show x-p+p=x by ring, show x-p+(p-1)=x-1 by ring] at r
  apply r.trans
  change _ ≤ y^2+1
  nlinarith

theorem tail (n : ℕ) (i : I) :
    (flow p n i).eval (fun j => (j.val:ℝ)^2) ≤ max ((i.val:ℝ)-p*n) 0 ^ 2 + n := by
  induction n generalizing i with
  | zero =>
    rw [flow]; change (i.val:ℝ)^2 ≤ _
    simp
  | succ n ih =>
    rw [step p l u]
    apply (add_le_add (mul_le_mul_of_nonneg_left (ih _) (sub_nonneg.mpr u))
      (mul_le_mul_of_nonneg_left (ih _) l)).trans
    have e : max (((prev i).val:ℝ)-p*n) 0 = max ((i.val:ℝ)-p*n-1) 0 := by
      unfold prev; dsimp
      cases i.val with
      | zero => have : 0 ≤ p*n := by positivity
                simp; grind
      | succ _ => simp; ring_nf
    rw [e,Nat.cast_succ,mul_add p _ 1,mul_one,←sub_sub]
    linarith only [pen p l u ((i.val:ℝ)-p*n)]

end Std
end Cool

/-- Prefix lengths. -/
abbrev Stop (k : ℕˢ) := HFin (k+1)

variable {k : ℕˢ}

@[internal] def finalStop (k : ℕˢ) : Stop k := ★(Fin.last k)
@[internal] def prev (i : Stop k) : Stop k := ★(Cool.Std.prev i)
@[simp] theorem val_finalStop : hval (finalStop k) = k := by standardize; rfl
theorem stop_le (i : Stop k) : hval i ≤ k := by standardize; omega
@[simp] theorem val_prev (i : Stop k) : hval (prev i) = hval i - 1 := by standardize; rfl

theorem mod_fin (G : Scale) (n : ℕˢ) [G.Small (HFin n)] : G.Mod n :=
  hcard_hFin n ▸ G.small_mod (HFin n)

instance [G.Small (HFin k)] : G.Small (Stop k) :=
  Scale.small_hFin (by push_cast; trop only [mod_fin G k])

/-- From i, do n steps, each time decrement with probability p (assuming
p in [0,1]), staying at zero if reached. -/
@[internal] def cool (p : ℝˢ) (n : ℕˢ) (i : Stop k) : HDist (Stop k) :=
  ★(Cool.Std.flow p n i)

theorem cool_support {p : ℝˢ} (l : 0 ≤ p) (u : p ≤ 1) (n : ℕˢ) (i j : Stop k) :
    j ∈ HMeasure.supp (HDist.measure (cool p n i)) → hval j ≤ hval i := by
  standardize with l u
  rw [FMeasure.mem_supp_iff]
  intro h; exact not_lt.mp fun e => h (Cool.Std.no_weight p l u n i j e)

variable [Testable (Stop k)]

theorem cool_zero (p) (i : Stop k) (f : Stop k → G.R) (hf : Legal f := by legal) :
    rexpect (cool p 0 i) f = f i := by
  rw [show cool p 0 i = HDist.dirac i by standardize; rw [Cool.Std.flow]]
  exact rexpect_dirac i hf

theorem cool_add (p) (m n) (i : Stop k) (f : Stop k → G.R) (hf : Legal f := by legal) :
    rexpect (cool p (m+n) i) f =
    rexpect (cool p m i) fun j => rexpect (cool p n j) f := by
  rw [←rexpect_bind _ (by legal) hf]
  congr 1; standardize
  exact Cool.Std.semigroup ..

theorem cool_one {p} (l : 0 ≤ p) (u : p ≤ 1) (i : Stop k) (f : Stop k → G.R)
    (hf : Legal f := by legal) :
    rexpect (cool p 1 i) f = (1-G.res p) * f i + G.res p * f (prev i) := by
  obtain ⟨a,ha⟩ := hf.approxRes
  have t := reval_approx (HDist.measure (cool p 1 i)) (by legal) ha
  have e : hexpect (cool p 1 i) (fun j => a j) =
      (1-p) * a i + p * a (prev i) := by
    standardize with l u
    simpa only [Cool.Std.flow,FProb.dirac,FMeasure.eval_dirac] using Cool.Std.step p l u 0 i a
  unfold hexpect at e; rw [e] at t
  unfold rexpect
  have val j : f j = G.res (a j) := by rtrop only [ha j]
  rw [val i,val (prev i),show 1-G.res p = G.res (1-p) by rtrop only [l,u],
    ←Scale.res_mul, ←Scale.res_mul,←Scale.res_add]
  all_goals rtrop only [t,l,u,ha i,ha (prev i)]

variable [G.Small (HFin k)]

omit [Testable (Stop k)]
theorem stop_mod (i : Stop k) : G.Mod (hval i) := by
  have w : (hval i:ℝˢ) ≤ k := hnatCast_le.mpr (stop_le i)
  trop only [mod_fin G k,w]

def index (G : Scale) (i : Stop k) : G.R := G.res (hval i)

@[legal] theorem legal_index : Legal (index (k:=k) G) :=
  G.legal_res_of_mod (by legal) stop_mod

/-- From k ≤ pm, mean index after m steps is at most square-root scale. -/
theorem cool_end {p} (l : 0 ≤ p) (u : p ≤ 1) (m : ℕˢ)
    (mod : G.Mod m) (fits : (k : ℝˢ) ≤ p*m) {b : G.R} (nn : 0 ≤ b) (sq : G.res m ≤ b^2) :
    rexpect (cool p m (finalStop k)) (index G) ≤ b := by
  let D := cool p m (finalStop k)
  let a := rexpect D (index G)
  apply le_of_sq_le_sq _ nn
  apply le_trans _ sq
  have e : 2*a*a-a^2 ≤ rexpect D fun i => index G i ^ 2 := by
    nth_rw 2 [show a = rexpect D (index G) from rfl]
    focus_sum; intro i; linarith only [sq_nonneg (index G i - a)]
  apply le_trans (show a^2 ≤ _ from (le_of_eq (by ring)).trans e)
  unfold rexpect index
  simp only [←Scale.res_pow (stop_mod _)]
  have val i : G.Mod ((hval (i:Stop k) : ℝˢ)^2) := by trop only [stop_mod (G:=G) i]
  rw [reval_res _ (by legal) val]
  rw [Scale.res_le_iff (heval_mod _ (by legal) (fun i _ => val i)) mod]
  apply AlmostLE.of_le

  unfold D; standardize with l u fits
  apply (Cool.Std.tail p l u m (Fin.last k)).trans
  simp [max_eq_right (sub_nonpos.mpr fits)]

end OAI.NumberTheory.EllipticRank.SAM
