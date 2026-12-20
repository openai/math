module
public import OAI.NumberTheory.BSD.RADCOM.C04.Jet.LaunchBasic
public import OAI.NumberTheory.BSD.RADCOM.C04.Jet.Expense
import OAI.NumberTheory.BSD.RADCOM.C04.Jet.Generation
import OAI.NumberTheory.BSD.RADCOM.EC.Local.Height
import OAI.NumberTheory.HeckeWeil.AR.Arithmetic
import OAI.NumberTheory.HeckeWeil.AR.Ind

/-!
# Height bound on an initial page
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Jet

open OAI.NumberTheory.HeckeWeil.AR Find Set Filter

namespace Page.Initial

section
variable {ι : Type*} {ν : ι → ℝ} (A : Arith ν)

private lemma of_eht {x} {c : ℝ} (hc : 0 ≤ c)
    (h : A.eht x ≤ ENNReal.ofReal c) : A.ht x ≤ ↑c := by
  unfold Arith.eht at h
  generalize A.ht x = u at *
  cases u using WithTop.recTopCoe with
  | top => exact (not_le_of_gt ENNReal.ofReal_lt_top h).elim
  | coe u => exact WithTop.coe_le_coe.mpr ((ENNReal.ofReal_le_ofReal_iff hc).mp h)

private lemma launch_spread {J : Type} [Finite J] {x : J → A.L} {c : ℝ}
    (hx : iSupIndep x)
    (h : ∀ j, A.ht (x j) ≤ ↑(len (x j) * c : ℝ)) (s : Set J) :
    A.ht (⨆ j ∈ s, x j) ≤ ↑(len (⨆ j ∈ s, x j) * c : ℝ) := by
  induction s, s.toFinite using Set.Finite.induction_on with
  | empty => simp [Arith.ht, ind_bot, A.arith.zero]
  | @insert i s hi _ ih =>
    let y := ⨆ j ∈ s, x j
    have d : x i ⊓ y = ⊥ := (hx.disjoint_biSup hi).eq_bot
    have z : len (x i ⊔ y) = len (x i) + len y := by
      rw [← len_val, d, len_bot, zero_add]
    rw [iSup_insert, z, add_mul, WithTop.coe_add]
    have m := A.arith.submod (ind (x i)) (ind y)
    rw [← ind_meet, d, ind_bot, A.arith.zero, zero_add, ← ind_join] at m
    exact m.trans (add_le_add (h i) ih)

end

variable {T : First} {E : Curve} {g : ℕ} {p : Page T E (Fin g)}
    {W R : ℝ} {k : ℕ} {s : Sim E g}

open C04.FA

private def reach (s : Sim E g) (R : ℝ) (i : Fin g) := R / max (s.c i) 1

variable (h : p.Initial W R k)
include h

private lemma reach_bound (s : Sim E g) :
    0 ≤ reach s R ∧ ∀ i, reach s R i ≤ R :=
  ⟨fun _ => div_nonneg h.pos.le (by positivity),
   fun _ => div_le_self h.pos.le (le_max_right ..)⟩

private lemma through (hs : s.Valid W k) {t} (ht : t ≤ s.box.h) (I) :
    Within s.box.h p.span (levelTest (slopes R s) t) I (reach s R) := by
  intro u hu y hy e i _
  change u + ∑ j, slopes R s j * y j < t at e
  have hl : slopes R s i * y i ≤ s.box.h :=
    calc
      _ ≤ ∑ j, slopes R s j * y j :=
        Finset.single_le_sum (f := fun j => slopes R s j * y j)
          (fun j _ => mul_nonneg (h.slopes_nonneg hs j) (hy j).1.le) (Finset.mem_univ i)
      _ ≤ _ := (le_add_of_nonneg_left hu.1.le).trans (e.le.trans ht)
  rw [reach, le_div_iff₀ (by positivity),
    mul_max_of_nonneg _ _ (hy i).1.le, mul_one, max_le_iff]
  refine ⟨?_, (hy i).2.le.trans (h.span i).le⟩
  rw [slopes, div_mul_eq_mul_div, div_le_iff₀ h.pos] at hl
  apply le_of_mul_le_mul_left _ hs.pos
  exact (show _ = s.c i * s.box.h * y i by ring).trans_le hl

variable {C D : ℝ}

private lemma budget_bound (c : Ceiling E C D) (s : Sim E g) (σ : T.Color) :
    boxRate D k s.box W + s.box.avgNu *
      (∑ i, Jet.rate E (p.span i) (horiz T s.P σ i) (reach s R i)) ∈
        Icc 0 (s.box.nuHi * s.budget R W D k) := by
  simp only [h.span]
  obtain ⟨rd,ru⟩ := h.reach_bound s
  have hz := add_nonneg (boxRate_nonneg c.pos.le k s.box h.width.le)
    (mul_nonneg s.box.avgNu_pos.le (Finset.sum_nonneg (s := Finset.univ) fun i _ =>
      rate_nonneg (horiz T s.P σ i) (rd i) (ru i)))
  refine ⟨hz, ?_⟩
  rw [boxRate, ← mul_add] at hz ⊢
  refine mul_le_mul s.box.avgNu_lt_nuHi.le ?_
    (nonneg_of_mul_nonneg_right hz s.box.avgNu_pos) s.box.nuHi_pos.le
  simp only [Jet.rate, horiz, Curve.height_gal, Finset.sum_add_distrib, ← Finset.mul_sum]
  have ge : E.jetC ≤ D := by linarith [c.jet, E.jetC_nonneg]
  have hd := mul_le_mul_of_nonneg_right ge
    (Finset.sum_nonneg (s := Finset.univ) fun i _ => jetErr_nonneg (rd i) (ru i))
  refine (add_le_add le_rfl (add_le_add le_rfl hd)).trans_eq ?_
  simp only [Box.allowance, jetErr, reach, Sim.budget]
  ring

omit h in
private lemma oneself {F : NF} [Normal ℚ F] (e : T.K = F) (σ : T.Color) :
    ∃ τ : Gal(F/ℚ), colorsOver T τ = {σ} := by
  subst F
  exact ⟨σ, by ext; simp [colorsOver, restrict_lift_self]⟩

variable [T.Valid] [JetRowThm]

lemma ht_level (c : Ceiling E C D) (price : T.Price C)
    (hs : s.Valid W k) {t} (ht : t ≤ s.box.h) (S : Set T.Color) :
    let x := p.level W s.box S (horiz T s.P) (slopes R s) t
    (p.A W).ht x ≤ ↑(len x * (s.box.nuHi * s.budget R W D k) : ℝ) := by
  have hn := h.named hs.rational
  have hu := desc (lower_levelTest (h.slopes_nonneg hs) t)
  refine launch_spread _ ((p.slot_indep hs.mass).mono (h.valid.rows_inside hs.mass hn hu)) ?_ S
  intro σ
  obtain ⟨τ,e⟩ := oneself h.field σ
  obtain ⟨rd,ru⟩ := h.reach_bound s
  have hh := h.valid.expense c price h.field.symm.le τ hs.mass (hn σ) hu
    (I := Finset.univ) (by rw [Finset.coe_univ]; exact readsOnly_univ _)
    rd (fun i => (ru i).trans (h.span i).ge) (h.through hs ht _)
  rw [e, p.event_singleton] at hh
  obtain ⟨hp,hle⟩ := h.budget_bound c s σ
  exact (of_eht _ (mul_nonneg (len_nonneg _) hp) hh).trans
    (WithTop.coe_le_coe.mpr (mul_le_mul_of_nonneg_left hle (len_nonneg _)))

lemma sim_height [GeometryAPI] (c : Ceiling E C D) (price : T.Price C)
    (hs : s.Valid W k) :
    (p.A W).h ((p.tuner W R).sim s) ≤
      ↑(len ((p.tuner W R).sim s) * s.box.nuHi * s.budget R W D k : ℝ) := by
  rw [mul_assoc]
  refine height_le _ zero_le_one (p.tuner_sim_cap s) _ (fun t ht _ => ?_)
  rw [h.cut_sim hs ht]
  exact h.ht_level c price hs (mul_le_of_le_one_left hs.pos.le (sub_le_self _ ht.le)) _

end Page.Initial

end OAI.NumberTheory.BSD.RADCOM.Jet
