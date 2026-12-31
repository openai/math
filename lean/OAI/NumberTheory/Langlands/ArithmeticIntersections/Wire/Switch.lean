module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Wire.Plane
import OAI.NumberTheory.Langlands.Tensor.Calc

/-!
# Single switch, its volume and the upper estimate
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open OAI.NumberTheory.Langlands.Tensor
open scoped Classical

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Wire

/-- Destination as a function of control bit. -/
def dest : Bool → ℂ
  | false => 0
  | true => Complex.I

def logN (α : Type) := Real.log (Nat.card α)

variable {X Y : Type}

namespace Tape

/-- A switch: hub at h sees letter, destination sites d see control bit,
and always the destination selected by control sees letter. -/
def switch (α : Type) (h : X) (d : Bool → X) : Tape X (Bool × α) where
  fmt := {
    eqAt x i j := (x = h → i.2 = j.2) ∧
      ∀ b, x = d b → i.1 = j.1 ∧ (i.1 = b → i.2 = j.2)
    equiv _ := {
      refl := fun _ => ⟨fun _ => rfl, fun _ _ => ⟨rfl, fun _ => rfl⟩⟩
      symm := fun e => ⟨fun s => (e.1 s).symm, fun b s =>
        let ⟨e₁,e₂⟩ := e.2 b s
        ⟨e₁.symm, fun q => (e₂ (e₁.trans q)).symm⟩⟩
      trans := fun e f => ⟨fun s => (e.1 s).trans (f.1 s), fun b s =>
        let ⟨e₁,e₂⟩ := e.2 b s
        let ⟨f₁,f₂⟩ := f.2 b s
        ⟨e₁.trans f₁, fun q => (e₂ q).trans (f₂ (e₁.symm.trans q))⟩⟩
    }
    sep g := Prod.ext ((g _).2 false rfl).1 ((g _).1 rfl)
    finite := ((Set.finite_range d).insert h).subset (by
      rintro x ⟨i,j,ne⟩
      by_contra hx
      exact ne ⟨fun e => (hx (.inl e)).elim,
        fun b e => (hx (.inr ⟨b,e.symm⟩)).elim⟩)
  }
  score _ := 0
  valid := .const _

variable {α : Type}

@[simp]
lemma switch_eqAt (h : X) (d : Bool → X) (x i j) :
    (switch α h d).fmt.eqAt x i j ↔
      (x = h → i.2 = j.2) ∧ ∀ b, x = d b → i.1 = j.1 ∧ (i.1 = b → i.2 = j.2) :=
  Iff.rfl

@[simp]
lemma switch_score (h : X) (d : Bool → X) (i) : (switch α h d).score i = 0 := rfl

lemma map_switch (h : X) (d : Bool → X) (f : X → Y) :
    (switch α h d).map f = switch α (f h) (f ∘ d) := by
  refine ext (fun x i j => ?_) (fun _ => rfl)
  exact ⟨fun g => ⟨fun e => (g _ e.symm).1 rfl,
    fun b e => (g _ e.symm).2 b rfl⟩,
    fun g y e => ⟨fun s => g.1 (e ▸ congrArg f s),
      fun b s => g.2 b (e ▸ congrArg f s)⟩⟩

lemma switch_sites (J : ℝ) : (switch α (J:ℂ) dest).fmt.On (sites J) := by
  intro x hx i j
  simp only [mem_sites, not_or] at hx
  simp [hx, dest]

end Tape

open Filter Real
open scoped Topology

namespace Fare

variable {K : Type} [Field K]
variable (p : Fare K) (α : Type) [Finite α] [Nonempty α]

/-- Centered single switch price. -/
def ask (J : ℝ) :=
  p.cost (.switch α (J:ℂ) dest) - J * logN α

/-- Single switch volume. -/
def v := ⨅ J, p.ask α J

lemma ask_anti : Antitone (p.ask α) := by
  intro J L h
  have s := p.send (.switch α (J:ℂ) dest) (.switch α (L:ℂ) dest)
    J L Prod.snd (fun _ _ g => g.1 rfl)
    (fun _ _ _ g e => ⟨e,g.2⟩) (fun _ => le_rfl)
  rw [Complex.isometry_ofReal.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr h)] at s
  unfold ask logN
  linarith

lemma ask_nonneg (J : ℝ) : 0 ≤ p.ask α J := by
  unfold ask
  rw [sub_nonneg]
  calc
    _ ≤ p.cost (.thread (J:ℂ) 0 α) := by
      rw [p.cost_thread, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (le_abs_self _) (log_nonneg (by
        exact_mod_cast Nat.card_pos (α := α)))
    _ ≤ _ := by
      refine p.cost_face _ _ (fun i => (false,i)) (fun j => if j.1 then 1 else 0)
        (.site 0 (fun i j h => by rw [(h.2 false rfl).1]))
        (fun _ => by split <;> norm_num) ?_ ?_ (fun _ => le_rfl)
      · rintro ⟨_|_,i⟩ <;> simp
      · intro x i j g
        exact (Tape.line_eqAt ..).mpr (fun e =>
          e.elim g.1 (fun h => (g.2 false h).2 rfl))

lemma ask_bdd : BddBelow (Set.range (p.ask α)) :=
  ⟨0, Set.forall_mem_range.mpr (p.ask_nonneg α)⟩

lemma v_le (J : ℝ) : p.v α ≤ p.ask α J := ciInf_le (p.ask_bdd α) J

lemma v_nonneg : 0 ≤ p.v α := le_ciInf (p.ask_nonneg α)

lemma tendsto_ask : Tendsto (p.ask α) atTop (𝓝 (p.v α)) :=
  tendsto_atTop_ciInf (p.ask_anti α) (p.ask_bdd α)

lemma v_equiv {β : Type} [Finite β] [Nonempty β] (e : α ≃ β) :
    p.v α = p.v β := by
  refine iInf_congr (fun J => ?_)
  unfold ask logN
  rw [Nat.card_congr e]
  congr 1
  refine p.cost_equiv _ _ _ (Equiv.prodCongr (.refl Bool) e).surjective
    ?_ (fun _ => rfl)
  simp

lemma piece_switch (J : ℝ) (b : Bool) :
    p.piece (.switch α (J:ℂ) dest) {i | i.1=b} =
      ↑(dist (J:ℂ) (dest b) * logN α) := by
  rw [logN, ← p.cost_thread]
  refine p.cost_piece _ _ _ (fun i => (b,i)) ?_ ?_ (fun _ => rfl)
  · rintro ⟨b',i⟩; simp [eq_comm]
  · intro x i j
    cases b <;> simp [Tape.thread, or_imp]

lemma v_upper (h : 1 ≤ logN α) : p.v α ≤ 3 * √(logN α) := by
  let r := √(logN α)
  have hr : 1 ≤ r := one_le_sqrt.mpr h
  have hr' : r^2 = logN α := sq_sqrt (by linarith)
  have d (b : Bool) : dist (r:ℂ) (dest b) ^ 2 ≤ r^2+1 := by
    cases b <;> simp [dest, dist_eq_norm, Complex.sq_norm, Complex.normSq_apply]
    nlinarith
  have e (b : Bool) : dist (r:ℂ) (dest b) * logN α ≤ r * logN α + r := by
    rw [← hr']
    have d' : dist (r:ℂ) (dest b) * r ≤ r^2 + 1 := by nlinarith [d b]
    nlinarith
  refine (p.v_le α r).trans ?_
  have u := (p.part _ Prod.fst (by linarith : 0 ≤ r) (Tape.switch_sites (α := α) r)).trans
    (soft_mono (g := fun _ => ↑(r*logN α+r)) (fun b => by
      rw [piece_switch]; exact WithBot.coe_le_coe.mpr (e b)))
  rw [soft_const (by linarith), Nat.card_eq_fintype_card, Fintype.card_bool,
      ← WithBot.coe_add, WithBot.coe_le_coe] at u
  have s : Real.log (2 : ℝ) ≤ 1 := by
    linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  norm_num at u
  unfold ask
  nlinarith

end Fare
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Wire
