module

public import OAI.ArithmeticGeometry.Langlands.Pack.NF.RatMotor

/-!
# Number pole pads

A pad against a packet layer: entropy layers * log(letter), unary
digits, depths constant multiples of entropy. The construction needs
height and common-denominator bounds up to this entropy.
-/

noncomputable section
namespace OAI.ArithmeticGeometry.Langlands.Pack
open Real

namespace NF

section Digit

variable {p L : ℕ}

def code : ∀ {L : ℕ}, (Fin L → Fin 1 → Fin p) → ℤ
  | 0,_ => 0
  | _+1,w => (w 0 0).val + p * code (fun i ↦ w i.succ)

theorem code_range (hp : 0 < p) (w : Fin L → Fin 1 → Fin p) :
    0 ≤ code w ∧ code w < (p:ℤ)^L := by
  induction L with
  | zero => simp [code]
  | succ L ih =>
    rw [code,pow_succ']
    obtain ⟨c0,c⟩ := ih (fun i ↦ w i.succ)
    constructor
    · positivity
    · calc
        _ < (p:ℤ) + p * code (fun i ↦ w i.succ) := by gcongr; exact_mod_cast (w 0 0).isLt
        _ ≤ _ := ?_
      rw [← mul_one_add]
      exact mul_le_mul_of_nonneg_left (by omega) (by positivity)

variable [NeZero p]

theorem code_diff (w z : Fin L → Fin 1 → Fin p) (k : Fin L)
    (h : ∀ i : Fin L, i.val < k.val → w i = z i) :
    ∃ v : ℤ, code w - code z = p^k.val * v ∧ (v : ZMod p) =
      digit p (w k 0) - digit p (z k 0) := by
  induction L with
  | zero => exact k.elim0
  | succ L ih =>
    cases k using Fin.cases with
    | zero =>
      refine ⟨code w - code z,by simp,?_⟩
      simp [code,digit]
    | succ k =>
      obtain ⟨v,hv,ev⟩ := ih (fun i ↦ w i.succ) (fun i ↦ z i.succ) k
        (fun i hi ↦ h _ (by simpa))
      refine ⟨v,?_,ev⟩
      rw [code,code,h 0 (by simp),add_sub_add_left_eq_sub, ← mul_sub,hv,
        Fin.val_succ,pow_succ',mul_assoc]

theorem unit_perm {r : ZMod p} (hr : IsUnit r) :
    ∃ e : Equiv.Perm (Fin 1 → Fin p), ∀ w, ZMod.toAddCircle (r * digit p (w 0)) =
      cell (e w 0) := by
  obtain ⟨u,rfl⟩ := hr
  let rot := (digit p).trans ((Units.mulLeft u).trans (digit p).symm)
  refine ⟨Equiv.piCongrRight (fun _ ↦ rot), fun w ↦ ?_⟩
  rw [← cell_digit]
  change _ = ZMod.toAddCircle (digit p ((digit p).symm _))
  rw [Equiv.apply_symm_apply]
  rfl

end Digit

variable {E K : Type} [Field E] [NumberField E] [NontriviallyNormedField K]

def loom (p : Nat.Primes) (L : ℕ) (u : K) (C M : ℝ) : Pad K where
  layers := L
  digits := 1
  radix := p.val
  shift w := stroke u (code w)
  depth := C*M
  margin := M

section Loom
variable [Ground K] {p : Nat.Primes} {L : ℕ} {u : K} {C M : ℝ}

omit [Ground K] in
theorem loom_size : (loom p L u C M).size = L * tariff.rate p := by
  change (L : ℝ) * (1:ℕ) * _ = _
  rw [Nat.cast_one,mul_one]; rfl

theorem loom_range (hm : L * tariff.rate p = M) (w : Fin L → Fin 1 → Fin p.val) :
    0 ≤ (code w : ℝ) ∧ (code w : ℝ) ≤ exp M := by
  obtain ⟨lo,hi⟩ := code_range p.prop.pos w
  constructor
  · exact_mod_cast lo
  · have := p.prop.pos
    rw [← hm,exp_nat_mul]
    change _ ≤ exp (log (p.val : ℝ)) ^ L
    rw [exp_log (by positivity)]
    exact_mod_cast hi.le

theorem loom_valid (hm : L * tariff.rate p = M) (hu : ‖u‖ ≤ exp (-2*M))
    (mc : C ≤ M) (hc : 8 ≤ C) : (loom p L u C M).Valid := by
  have mp : 0 < M := by linarith
  constructor
  · change 0 < L
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,Nat.cast_zero,zero_mul] at hm
    exact mp.ne hm
  · exact Nat.zero_lt_one
  · exact p.prop
  · exact mp
  · rw [loom_size, hm]
    change 4 * (M + M) ≤ C * M
    linarith [mul_le_mul_of_nonneg_right hc mp.le]
  · intro w
    apply stroke_bound hu mp.le
    obtain ⟨lo,hi⟩ := loom_range hm w
    rwa [abs_of_nonneg lo]

end Loom

variable {f : E →+* K} {b : PhaseBase K} {d : Bill} {C M : ℝ}

/-- Number pad: reads and stops at exact and lower levels.
At exact-level readings, it automatically stops for longer prefixes as well. -/
public theorem Motor.pad [Ground K] (h : Motor f b C)
    (i : Axis E) (p : Nat.Primes) (L : ℕ) (hm : L * tariff.rate p = M)
    (mc : C ≤ M) (hd : tariff.cost d ≤ M) (e : ℕ) (ep : 0 < e) :
    ∃ a : Pad K, a.Valid ∧ a.layers = L ∧ a.digits = 1 ∧ a.size = M ∧
      a.margin = M ∧ a.depth = C*M ∧
      ∀ k : Fin a.layers, ∃ t, a.permits t ∧
        ∀ x : E, Ready x d M →
          (due (coord x i) p = e → a.reads b (f x) t k) ∧
          (due (coord x i) p < e → a.stops b (f x) t k.val) := by
  obtain ⟨u,lo,hi⟩ := h.tune M mc
  let a := loom p L u C M
  refine ⟨a,loom_valid hm hi mc h.large,rfl,rfl,loom_size.trans hm,rfl,rfl,?_⟩
  let : NeZero p.val := ⟨p.prop.pos.ne'⟩
  intro k
  change Fin L at k
  obtain ⟨Ψ,obs⟩ := layer_sensor i p d e k.val ep
  obtain ⟨t,tp,te⟩ := h.dial M u d mc lo hd Ψ
  refine ⟨fun _ ↦ t,fun _ ↦ tp,fun x hx ↦ ?_⟩
  have tol : exp (-8*M) ≤ a.tol := by
    change _ ≤ exp (-(2*tariff.rate p + M))
    rw [exp_le_exp]
    have pos := k.isLt
    have l : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
    nlinarith [tariff.pos p]
  have te' (w z : Fin L → Fin 1 → Fin p.val) :
      dist (b (t * (f x * (a.shift w - a.shift z))))
        (Ψ (((code w - code z : ℤ) : E) * x)) ≤ a.tol := by
    rw [show a.shift w - a.shift z = _ from stroke_sub u (code w) (code z)]
    apply (te x hx _ _).trans tol
    rw [Int.cast_sub,abs_le]
    obtain ⟨wl,wu⟩ := loom_range hm w
    obtain ⟨zl,zu⟩ := loom_range hm z
    constructor <;> linarith only [wl,wu,zl,zu]
  obtain ⟨onX,offX⟩ := obs x (hx.paid i)
  dsimp only at onX offX
  constructor
  · intro level
    obtain ⟨r,hr,job⟩ := onX level
    obtain ⟨rot,hrot⟩ := unit_perm hr
    refine ⟨rot,?_⟩
    intro w z same j
    change Fin 1 at j
    have hz : j = 0 := Subsingleton.elim _ _
    subst j
    obtain ⟨v,hv,ev⟩ := code_diff (L := L) (p := p.val) w z k same
    specialize te' w z
    rw [hv,job,ev,mul_sub r,map_sub,hrot (w k),hrot (z k)] at te'
    exact te'
  · intro level w z same j
    obtain ⟨v,hv,-⟩ := code_diff (L := L) (p := p.val) w z k same
    specialize te' w z
    rw [hv,offX level] at te'
    exact te'

end NF
end OAI.ArithmeticGeometry.Langlands.Pack
