module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Glow
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Agg.CanAssemble.Smoke
public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Repair
public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.SceneAPI

import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Mold
import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Dial.Holds
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.SpecializationBasic
import OAI.NumberTheory.Langlands.Profile.Step.RefineStep
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.IsSlots.SlotLattice
import OAI.NumberTheory.Langlands.Profile.StepApprox

/-!
# Assemble the extra data along a grid of prepared hubs
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch

open Filter _root_.Topology OrderDual
open ArithmeticIntersections Toric.Axis First Mixed Arith
open scoped RankMetric

variable {μ : Type} [Finite μ] {g : ℕ} {T : PlaceTower} {M : Machine (frame g) T}
  {e : μ ≃ Fin g} {a : Vec g} {W : (frame g).Width}
  {I : Type} {u : UFrame I} {ι : I → Type}

/-- Assembly data. -/
structure Forge (B : Base) [Full B.R] (k : I → ℕ)
    (D : ∀ n, Display M e (T.K n) a W) (p : ℕ → Repair μ)
    (A : Agg u (fun _ => B.R) B.R ι) (x : HubGrid (fun _ => B.R) ι)
    (y : ∀ i j, Cartridge μ (x i j).X.Cutᵒᵈ) : Prop where
  cofinal : Tendsto k u.f atTop
  full : M.Full
  pos : Pos a
  good : Palettes.Good B.pal Set.univ
  fast : RepairFast T.K (fun n => (D n).reel) p
  assembly : A.CanAssemble (fun _ => B.pal) (fun i => Set.Iic (T.K (k i))) B.pal Set.univ
  works : x.Works u (fun _ => B.pal) (fun i => Set.Iic (T.K (k i))) 1 W.w
  ember : ∀ᶠ i in u.f, ∀ j, Ember B (k i) (D _) (x i j) (y i j)

lemma climb (T : PlaceTower) : Tendsto T.K atTop atTop :=
  tendsto_atTop.mpr fun F => (eventually_ge_atTop _).mono fun _ h =>
    (T.cofinal F).choose_spec.trans (T.mono h)

namespace Forge

open ArithmeticGeometry.Langlands

variable {B : Base} [Full B.R] {k : I → ℕ}
    {D : ∀ n, Display M e (T.K n) a W} {p : ℕ → Repair μ}
    {A : Agg u (fun _ => B.R) B.R ι} {x : HubGrid (fun _ => B.R) ι}
    {y : ∀ i j, Cartridge μ (x i j).X.Cutᵒᵈ}
    (H : Forge B k D p A x y)
include H

omit H in
private lemma area_breadth (a : Vec g) (e : μ ≃ Fin g) :
    breadth 0 (a ∘ e) = area a := by
  let := Fintype.ofFinite μ
  simp [breadth, finprod_eq_prod_of_fintype, e.prod_comp (fun i => max (a i) 0), area]

private lemma ratio_pos (F : GField) : 0 < ((axes a).r F)⁻¹ :=
  inv_pos.mpr ((axes a).r_pos (area_pos H.pos) _)

omit H in
private lemma ratio (F : GField) :
    ((axes a).r F)⁻¹ * F.d = (area a)⁻¹ := by
  change (_ * (F.d:ℝ))⁻¹ * _ = _
  rw [mul_inv, mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr F.d_pos.ne'), mul_one]
  rfl

private lemma fields : Tendsto (fun i => T.K (k i)) u.f atTop :=
  (climb T).comp H.cofinal

private lemma patches (d : Dial μ) {ε : ℝ} (h : 0 < ε) :
    ∀ᶠ i in u.f, d.Over (T.K (k i)) ∧ (d.fix (p (k i))).Ready (T.K (k i)) ∧
      Debt ((D (k i)).reel.eval d) ((D (k i)).reel.eval (d.fix (p (k i)))) (ε * (T.K (k i)).d) :=
  (H.fields.eventually d.eventually_over).and (H.cofinal.eventually (H.fast d ε h))

omit H in
private lemma literal (n : ℕ) {d : Dial μ} (hd : d.Over (T.K n)) (t : ℝ) :
    ((axes a).r (T.K n))⁻¹ * rk (((D n).reel.eval d).ge t) =
      (area a)⁻¹ * d.pile U.ultra W.w (a ∘ e) t := by
  rw [(D n).tells hd, ← mul_assoc, ratio]

variable [SceneAPI]

private lemma mold : Mold A x.X (fun i j => (y i j).fix (p (k i))) (fun d t =>
    (area a)⁻¹ * d.pile U.ultra W.w (a ∘ e) t) where
  laws := H.assembly.laws
  good := H.works.good
  clear_level d t := by
    filter_upwards [H.ember, H.patches d one_pos] with i hi h j
    rw [Cartridge.eval_fix]
    exact (hi j).clear h.2.1 _
  high d := by
    obtain ⟨t, h⟩ := exists_gt (d.flood W.w (a ∘ e))
    exact ⟨t, by rw [d.pile_high UFrame.omega_le_atTop h, mul_zero]⟩
  low d := by
    refine ⟨d.ebb, ?_⟩
    have r : rk (⊤ : (A.bundle x.X).Cut) = 1 * W.w :=
      (Sb.rk_top _).trans (H.assembly.hub H.works).rank
    rw [d.pile_low UFrame.omega_le_atTop le_rfl, area_breadth, max_eq_left W.nonneg,
      ← mul_assoc, inv_mul_cancel₀ (area_pos H.pos).ne', ← r]
    simpa [Ranked.dualOffset_eq] using! (rk_toDual (⊥ : (A.bundle x.X).Cut)).le
  left d t := (d.pile_left UFrame.omega_le_atTop).mono_left
    (nhdsWithin_mono _ Set.Iio_subset_Iic_self) |>.const_mul _
  upper d t := by
    filter_upwards [H.ember, H.patches d one_pos] with i hi h j
    rw [Cartridge.eval_fix, (hi j).rank h.2.1, ← literal (D := D) _ h.1]
    exact mul_le_mul_of_nonneg_left (rk_mono (h.2.2.le _)) (H.ratio_pos _).le
  lower d {s t ε} lt he := by
    have l := sub_pos.mpr lt
    filter_upwards [H.ember, H.patches d (mul_pos (mul_pos he (area_pos H.pos)) l)]
      with i hi h j
    rw [Cartridge.eval_fix, (hi j).rank h.2.1, ← literal (D := D) _ h.1, sub_le_comm, ← mul_sub]
    apply le_of_mul_le_mul_right _ l
    rw [mul_assoc]
    apply le_trans (mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right
        (sub_le_sub_left (rk_mono inf_le_right) _) l.le).trans (h.2.2.gap lt.le))
      (H.ratio_pos _).le)
    rw [mul_comm _ ((T.K (k i)).d : ℝ), ← mul_assoc, ratio]
    exact le_of_eq (by field_simp [(area_pos H.pos).ne'])

omit H [SceneAPI] in
private lemma barrier {X Y : Type} [Lattice X] [Lattice Y] [Ranked X] [Ranked Y]
    {r l h : ℝ} (pr : 0 < r) {b z k : X} {c j : Y} (sub : b ≤ z)
    (bound : l ≤ r * gap z k ∧ r * gap z k ≤ h)
    (rank : rk c = r * rk b) (fee : gap c j = r * gap b k) :
    rk (c ⊓ j) ≤ r * rk z - l ∧ gap c j ≤ h := by
  rw [fee]
  refine ⟨?_, (mul_le_mul_of_nonneg_left (gap_mono_left sub k) pr.le).trans bound.2⟩
  refine le_trans ?_ (sub_le_sub_left bound.1 _)
  unfold gap at fee ⊢
  rw [mul_sub, sub_sub_cancel]
  rw [rank, mul_sub] at fee
  rw [sub_right_inj] at fee
  rw [fee]
  exact mul_le_mul_of_nonneg_left (rk_mono (inf_le_inf_right _ sub)) pr.le

variable {c : Cartridge μ (A.bundle x.X).Cutᵒᵈ}

private lemma tellsAt_step
    (hc : Smelted A x.X (fun i j => (y i j).fix (p (k i))) c)
    (F : GField) (f : Profile F.G) (hf : f.Step) :
    c.TellsAt U.ultra W.w (a ∘ e) (area a)⁻¹ (toDual ((A.hub x).slot F f)) f.mass := by
  intro d t E hd b hb hw
  constructor
  intro q hq l h τ ht ht'
  obtain ⟨plus, minus⟩ := Dial.gapW_lit_left UFrame.omega_le_atTop E b (a ∘ e) d t
    ((legal_book (F := E) (p := q) (l := l) (h := h) UFrame.omega_le_atTop).times UFrame.omega_le_atTop τ)
  have m : 𝓝[<] t ≤ 𝓝[≤] t := nhdsWithin_mono t Set.Iio_subset_Iic_self
  have plus' := ((plus.mono_left m).const_add (debit f.mass q l h)).const_mul (area a)⁻¹
  have minus' := (tendsto_const_nhds (x := debit f.mass q l h) |>.sub
    (minus.mono_left m)).const_mul (area a)⁻¹
  refine H.mold.barriers hc (K := fun i j => toDual ((x i j).slot F f))
    (H.assembly.cut_slot H.works (Set.mem_univ F) f) minus' plus' ?_
  intro s _
  filter_upwards [H.ember, H.patches d one_pos, H.works, (H.fields.eventually (eventually_ge_atTop F)),
    H.fields.eventually (eventually_ge_atTop E)] with i he patch work fk ek j
  have bounds := (D (k i)).slots _ (hf.by_refine fk) (hd.mono ek) s (hb.mono ek) hw
  have b0 := (bounds.down UFrame.omega_le_atTop ek hb hd).smul (H.ratio_pos (T.K (k i))).le
  rw [refineSlot_mass, ratio] at b0
  rw [Cartridge.eval_fix, ← (work j).refine fk Set.self_mem_Iic fk f, ← literal (D := D) _ patch.1]
  exact barrier (H.ratio_pos _) (patch.2.2.le _) (b0.bounds q hq l h τ ht ht')
    ((he j).rank patch.2.1 s) ((he j).fee patch.2.1 s (hf.by_refine fk))

private lemma tellsAt
    (hc : Smelted A x.X (fun i j => (y i j).fix (p (k i))) c)
    (F : GField) (f : Profile F.G) :
    c.TellsAt U.ultra W.w (a ∘ e) (area a)⁻¹ (toDual ((A.hub x).slot F f)) f.mass := by
  intro d t
  obtain ⟨z, hz, l⟩ := mem_closure_iff_seq_limit.mp (Profile.dense_step f)
  have fee : Continuous (fun g => gap ((c.eval d).ge t) (toDual ((A.hub x).slot F g))) := by
    change Continuous (fun g => gap (toDual (ofDual ((c.eval d).ge t))) _)
    simp only [gap_toDual]
    exact continuous_gap.comp
      ((((H.assembly.hub H.works).active (Set.mem_univ F)).toIsSlots.continuous_slot).prodMk continuous_const)
  have ht : Tendsto (fun _ : ℕ => t) atTop (𝓝[≤] t) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds, Eventually.of_forall (fun _ => Set.self_mem_Iic)⟩
  intro E hd
  exact Dial.bill_limit UFrame.omega_le_atTop ht (Profile.continuous_mass.continuousAt.tendsto.comp l)
    tendsto_const_nhds (fee.continuousAt.tendsto.comp l)
    (.of_forall fun n => H.tellsAt_step hc F _ (hz n) d t) hd

theorem melt [ScreenAPI] [BoxBranchAPI] [Grouping B.R]
    [LimitSpecAPI] [HaveSpecWin] [WindowAPI] :
    ∃ c : Cartridge μ (A.hub x).X.Cutᵒᵈ,
      c.Tells U.ultra W.w (a ∘ e) (breadth 0 (a ∘ e))⁻¹ ∧
      (∀ F f, c.TellsAt U.ultra W.w (a ∘ e) (breadth 0 (a ∘ e))⁻¹
        (toDual ((A.hub x).slot F f)) f.mass) ∧
      (∀ d t, (A.hub x).X.d (ofDual ((c.eval d).ge t)) = 0) ∧
      (∀ (F : GField) (v : FinPlace F) (d t : ℝ),
        0 < t → t < d → v.toPlace.weight*d < W.w →
        ∃ (f : Profile F.G) (b : ℝ), 0 < b ∧
        (∀ y : ℝ, 0 < y → y < b → b ≤ f (Multiplicative.ofAdd y, 1)) ∧
        (B.pal F).sp v 0 t _ ((A.hub x).slot F f) ≤
        (B.pal F).sp v 0 t _ (ofDual ((c.pin (d • Pin.stud F v.toPlace)).ge 1))) := by
  obtain ⟨c, hc⟩ := H.mold.smelt
  rw [area_breadth]
  refine ⟨c, H.mold.rank hc, H.tellsAt hc, H.mold.clear hc, ?_⟩
  intro F v d t ht hd fit
  obtain ⟨f, b, hb, s, lt, lo, light⟩ := glow_uniform e a H.good H.full v ht hd fit
  refine ⟨f, b, hb, lo, ?_⟩
  let q : Dial μ := .pin (d • Pin.stud F v.toPlace)
  obtain ⟨cut, _⟩ := H.mold.cut_clear q s
  have : ((B.pal F).spec v).Good := H.good.spec (Set.mem_univ F) _
  refine le_trans (H.assembly.smoke H.works (Set.mem_univ F) v f ht.le cut (e := 0) ?_ ?_)
    (((B.pal F).spec v).sp_mono _ _ _ ?_)
  · simpa only [EReal.coe_zero] using
      (H.mold.clear_level q s).mono (fun _ g j => (g j).ge)
  · filter_upwards [H.ember, H.patches q one_pos, H.works,
      H.fields.eventually (eventually_ge_atTop F)] with i he patch work fk j
    rw [Cartridge.eval_fix]
    exact light _ fk _ _ _ (he j) (work j) _ patch.2.1 patch.2.2.le
  · change (c.eval q).ge 1 ≤ _
    rw [hc]
    exact iInf₂_le s lt

end Forge

end OAI.NumberTheory.Langlands.BlochKato.TP.Torch
