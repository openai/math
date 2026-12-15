module

public import OAI.NumberTheory.Beal.WindowPrice.Reduce
public import OAI.NumberTheory.Beal.WindowProtocol.Page

set_option autoImplicit false

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Beal.WindowPrice
open Cone OAI.NumberTheory.Transcendence.Arith ProbeCalculus

variable {K : Type} [Field K] [NumberField K]
variable {X : Type} {A : Env X} {D : Type} (P : Mux K A Unit D 1)

namespace Mux

section
variable [Fintype D]

def windows (g d : ℝ) : Test K A :=
  ∑ i, Test.win (P.win i) (P.base i)
    (g * (P.top i 0 - d * ((P.win i).tau / (P.base i).hi)))

variable [Finite X] [Nonempty X]

/-- Solo protocol realizing a test (with scaled heights and discounts). -/
structure Match (t : Test K A) : Prop where
  win : ∀ p, t.All p → ∀ i, p (P.win i)
  fee : ∑ i, (Cmd.win (P.win i) (P.base i)).fee = t.fee
  read {v : FinPlace K} {κ} (L : ScaledModel v κ) (g d : ℝ) :
    ((t.discount d).scale g).read L =
      ((P.tap ()).scale g).read L.series A ⊔ (P.windows g d).read L

end
def solo (tap : TapList X)
    (win : D → Win K A) (base : D → Band) (top : D → ℝ) :
    Mux K A Unit D 1 where
  off _ := 2
  off_pos _ := by norm_num
  tap _ := tap
  win := win
  base := base
  start _ := 2
  start_gt _ := by norm_num
  page _ _ := ()
  page_off _ j := by rw [Subsingleton.elim j 0]; simp
  top i _ := top i

variable [Finite X] [Nonempty X]

theorem exists_match (t : Test K A) (ht : t.Literal) :
    ∃ (D : Type) (_ : Fintype D) (P : Mux K A Unit D 1), P.Match t := by
  induction t using Test.induct2 with
  | zero =>
    refine ⟨Empty, inferInstance, solo 0 Empty.elim Empty.elim Empty.elim, ?_⟩
    constructor <;> simp [windows, solo]
  | tap a h =>
    obtain ⟨hm, hj⟩ := ht a h (by simp [Test.tap, Test.run])
    have : NeZero a.m := ⟨hm⟩
    refine ⟨Empty, inferInstance,
      solo (TapList.ask (fun x => modO a.m (a.x x)) h) Empty.elim Empty.elim Empty.elim,
      by simp, by simp, ?_⟩
    intro v κ L g d
    simp [windows, solo, Tap.read, Read.tapMod_ne_zero, hj]
    exact Probe.read_tap (.of_forall fun _ => a.typed.post (modO _)) _
  | win w B h =>
    refine ⟨Unit, inferInstance, solo 0 (fun _ => w) (fun _ => B) (fun _ => h), ?_⟩
    constructor <;> simp [windows, solo]
  | add t t' ih ih' =>
    obtain ⟨D, _, P, hP⟩ := ih (fun a d h => ht a d (by simp [h]))
    obtain ⟨D', _, Q, hQ⟩ := ih' (fun a d h => ht a d (by simp [h]))
    let R := solo (P.tap () + Q.tap ()) (Sum.elim P.win Q.win)
      (Sum.elim P.base Q.base)
      (Sum.elim (fun i => P.top i 0) (fun i => Q.top i 0))
    refine ⟨D ⊕ D', inferInstance, R, ?_, ?_, ?_⟩
    · intro p hp
      obtain ⟨hp, hq⟩ := (Test.all_add ..).mp hp
      rintro (i | i)
      · exact hP.win p hp i
      · exact hQ.win p hq i
    · rw [Fintype.sum_sum_type, map_add, ← hP.fee, ← hQ.fee]
      rfl
    · intro v κ L g d
      have e : R.windows g d = P.windows g d + Q.windows g d := by
        unfold windows
        rw [Fintype.sum_sum_type]
        rfl
      rw [map_add, map_add, Test.read_add, hP.read, hQ.read, e, Test.read_add,
        show R.tap () = _ + _ from rfl, map_add, TapList.read_add]
      exact sup_sup_sup_comm ..

omit [Finite X] [Nonempty X] [NumberField K] in
theorem solo_scale_one : P.scale 1 1 one_pos = P := by
  have tx (t : TapList X) : t.scale 1 = t := by
    induction t using TapList.induct <;> simp_all
  simp [scale, tx]

omit [Finite X] [Nonempty X] [NumberField K] in
theorem solo_scale_comm (g h d : ℝ) (hd : 0 < d) :
    (P.scale h 1 one_pos).scale g d hd = (P.scale g d hd).scale h 1 one_pos := by
  have tx (t : TapList X) : (t.scale h).scale g = (t.scale g).scale h := by
    induction t using TapList.induct <;> simp_all [mul_left_comm]
  simp [scale, tx, mul_left_comm]

omit [Finite X] [Nonempty X] [NumberField K] in
theorem solo_scale_empty (he : D → False) (g d : ℝ) (hd : 0 < d) :
    P.scale g d hd = P.scale g 1 one_pos := by
  unfold scale
  congr 1
  funext i
  exact (he i).elim

variable [Fintype D] {v : FinPlace K} {κ} (L : ScaledModel v κ)

theorem solo_read (δ : D → ℝ) :
    P.read L δ () =
      (P.tap ()).read L.series A ⊔
        Finset.univ.sup (fun i =>
          (P.win i).read L (P.base i) (P.top i 0) (δ i + (P.win i).slope v κ)) := by
  simp [read, slot, band]

theorem solo_cost (δ : D → ℝ) :
    P.cost L δ = Asymptotic.st (P.read L δ ()).cost := by simp [cost]

namespace Match
variable {P} {t : Test K A} (h : P.Match t)
include h

lemma scaled (g : ℝ) :
    (P.scale g 1 one_pos).cost L 0 = L.testPrice.cost (t.scale g) := by
  have e : t.discount 0 = t := by
    clear h
    induction t using Test.induct <;> simp_all
  have hm := h.read L g 0
  rw [e] at hm
  rw [solo_cost, ScaledModel.testPrice]
  simp [hm, solo_read, windows]

lemma cost₀ : P.cost L 0 = L.testPrice.cost t := by
  simpa only [solo_scale_one, Test.scale_one] using h.scaled L 1

lemma discount_le [Profiles] {d : ℝ} (hd : 0 ≤ d) :
    P.cost L (P.discount d) ≤ L.testPrice.cost (t.discount d) := by
  rw [solo_cost]
  suffices le : (P.read L (P.discount d) ()).cost ≤
        Asymptotic.const L.U (L.testPrice.cost (t.discount d)) by
    rw [← Asymptotic.const_le (u := L.U), Asymptotic.const_st_of_nonneg (Read.cost_nonneg _) le]
    exact le
  rw [L.const_testPrice]
  apply Read.cost_mono
  have hm := h.read L 1 d
  rw [Test.scale_one] at hm
  rw [hm]
  conv_lhs =>
    arg 1
    rw [← solo_scale_one P]
  simp only [solo_read, tap_scale, windows, Test.read_sum, Test.read_win, one_mul,
    win_scale, base_scale, Band.scale_one, top_scale]
  refine sup_le_sup le_rfl (Finset.sup_mono_fun fun i _ => Win.read_mono_top L _ fun r hr => ?_)
  rw [add_div, ← add_assoc]
  refine add_le_add ?_ le_rfl
  rw [discount, neg_mul, neg_div, mul_div_assoc, ← sub_eq_add_neg]
  exact sub_le_sub le_rfl (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left (P.win i).nonneg ((P.base i).mem_pos hr) hr.2.le) hd)

end Match
end Mux
end OAI.NumberTheory.Beal.WindowPrice
