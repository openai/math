module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Linearize.API
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Linearize.PortraitLocal
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WindowCharge
import OAI.NumberTheory.Langlands.BTIntervalCompleteness

/-!
# Specialization of finite-degree lamps; producing a forecast
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Linearize

open Geometry.Langlands

open Arith LMS

section

variable {E : Arith} {v : E.Place} {A : E.Bundle}

/-- Calibration test by degree. -/
theorem eq_grow_spRat {p : A.Cut} (hp : A.Rational p) {t : ℝ} (ht : 0 ≤ t) (x : v.Lat A)
    (lo : v.scalarLat A 0 ≤ x) (hi : x ≤ v.scalarLat A t) (r : rk x = t * E.rank p.obj)
    (d : x.form.d p = A.d p + ↑(v.weight * rk x)) :
    x = v.grow 0 t A (v.spRat 0 t A p) := by
  let y := v.grow 0 t A (v.spRat 0 t A p)
  have ry : rk y = rk x := by
    rw [v.rank_grow, v.len_spRat _ _ hp, min_eq_left ht, width, sub_zero,
      max_eq_left ht, mul_zero, zero_add, r]
  have dy : x.form.d p = A.d p + ↑(v.weight * rk (y ⊓ x)) := by
    have l : v.scalarLat A (min 0 t) ≤ x := by rwa [min_eq_left ht]
    obtain ⟨u, hu⟩ := (v.growEquiv 0 t A).surjective ⟨x, l, hi⟩
    have e : v.grow 0 t A u = x := congrArg Subtype.val hu
    unfold y
    rw [← e, v.d_grow_spRat, ← v.grow_inf, v.rank_grow, min_eq_left ht,
      mul_zero, mul_zero]
  rw [d, ← EReal.coe_toReal (A.d_ne_top _) (Bundle.d_ne_bot.mpr hp),
    ← EReal.coe_add, ← EReal.coe_add, EReal.coe_eq_coe_iff,
    add_right_inj, mul_right_inj' v.weight_pos.ne'] at dy
  have le : x ≤ y := inf_eq_right.mp (eq_of_le_of_rk_ge inf_le_right dy.le)
  exact eq_of_le_of_rk_ge le ry.le

open scoped Ac in
/-- Criterion for coprimality via joins of negative path values. -/
theorem coprime_of_lub (v w : E.Place)
    (h : ∀ s t : ℝ, s ≤ 0 → t ≤ 0 → IsLUB {v.path s, w.path t} E.unit.form) :
    v.Coprime w := by
  suffices ∀ X, v.IsLocal X → w.IsLocal X → IsZeroA X by
    exact fun a b d e => this _ ((v.isLocal_window a b).tensor_right _)
      ((w.isLocal_window d e).tensor_left _)
  rintro X ⟨s, hs⟩ ⟨t, ht⟩
  have van (u : E.Place) (a : ℝ) (ha : u.Killed a X) :
      (tLeft X).sub (E.unit.shadow (u.path (-a))) = ⊥ := by
    let f := u.step (-a) 0 ≫ₐ u.lineUnit.hom
    have hf : (u.lineBundle (-a)).map E.unit f = aid _ := by
      unfold f
      rw [Bundle.map_seq _ (u.lineBundle 0),
        u.map_step (neg_nonpos.mpr ha.1), u.map_lineUnit_hom, Mor.aid_seq]
      rfl
    have e := (E.unit.shadow_reframe (u.lineBundle (-a)) (.refl _) f hf).2
    rw [Form.reframe_refl, u.form_lineBundle] at e
    have z : (tLeft X).map (u.step (-a) 0) = 0 :=
      (u.killed_iff_trans ha.1 (neg_add_cancel _)).mp ha
    rw [e, (E.rightExact_left X).sub_range]
    unfold f
    rw [AF.map_seq, z, Mor.zero_seq, Mor.range_zero]
  have k := h _ _ (neg_nonpos.mpr hs.1) (neg_nonpos.mpr ht.1)
  have e := E.unit.shadow_lub (k.1 (by simp)) (k.1 (by simp)) k
  rw [Bundle.shadow_self] at e
  have b := congrArg (tLeft X).sub e
  rw [AF.sub_top, (E.rightExact_left X).sub_sup, van v s hs, van w t ht, sup_idem] at b
  let Y := (tLeft X) E.unit.obj
  have hy : IsZeroA Y := by
    rw [IsZeroA, ← Mor.aid_seq (aid Y), ← Mor.range_le_ker_iff, Mor.range_aid, b]
    exact bot_le
  exact hy.of_iso (tRUnit X).symm

end

namespace Portrait

variable {C : Ac.{0}} [Tensor C] [Rows C] {G : LMS C} [∀ A, LampOK (G A)]
  {ι : Type} [Fintype ι] {n : ι → ℝ} {L : ι → LMS C} {R : ∀ i, G.Solar (L i)}
  {H : G.Height n L R} {m : Tuner H} {E : Arith} (P : Portrait m E) {A B : Row C}

theorem rational_cut (a : Lamp (G A)) (ha : H.d a.val ≠ ⊥) :
    (P.bundle A).Rational (P.cut a) :=
  Bundle.d_ne_bot.mp (P.lower_ne_bot a ha)

theorem deg_bundle (A) :
    (P.bundle A).deg = A.dim * H.top A := by
  rw [← EReal.coe_eq_coe_iff, ← Bundle.d_top]
  exact P.top A

namespace Clear

variable {P} (c : P.Clear) (i : ι)

theorem lat_const (A : Row C) (t : ℝ) (h) :
    c.lat i (shift (0 : L i A) t) h = (c.place i).scalarLat _ t := by
  rw [c.lat_shift _ _ (.refl _), c.lat_zero]
  rfl

variable [G.Cone] [JTheory.{0}]

theorem d_lat (a : Lamp (G A)) (ha : H.d a.val ≠ ⊥) (z : L i A) (hz) :
    (c.lat i z hz).form.d (P.cut a) =
      (P.bundle A).d (P.cut a) + ↑(A.dim * (n i * (R i).J a.val z)) := by
  have e : Ready.charge n R (Ref.single i z hz) a.val = n i * (R i).J a.val z := by
    rw [Ready.charge, Finset.sum_eq_single i]
    · rw [Ref.single_self]
    · intro j _ h
      rw [Ref.single_ne h, (R j).laws.J_zero_right, mul_zero]
    · simp
  rw [form_lat, ← e]
  exact P.change _ a ha

variable [CompletionTheory.{0}]

theorem calibration (j : JLamp (R i)) (a : Lamp (G A)) (ha : H.d a.val ≠ ⊥)
    {t : ℝ} (ht : 0 ≤ t) :
    c.loc i (R i (dilate t a.val)) =
      ((c.place i).grow 0 t (P.rowF.row A).bdl ((c.place i).spRat 0 t _ (P.cut a))).pt := by
  let z := R i (dilate t a.val)
  obtain ⟨lo, hi⟩ := recv_bounds (R i) ht a
  have hz : IsScalarBound 0 z := .of_le (by rwa [shift_zero]) hi
  rw [c.loc_lat _ _ hz]
  apply congrArg Place.Lat.pt
  apply eq_grow_spRat (P.rational_cut a ha) ht
  · erw [← c.lat_const i A 0 ((IsScalarBound.refl _).shift _)]
    exact c.lat_mono i _ _ (by rwa [shift_zero])
  · erw [← c.lat_const i A t ((IsScalarBound.refl _).shift _)]
    exact c.lat_mono _ _ _ hi
  · rw [rk_lat, recv_rank (R i) ht]
    change _ = t * rk (P.cut a)
    rw [P.rk_cut]; ring
  · have fee : (R i).J a.val z = rk z := by
      rcases ht.eq_or_lt with rfl | h
      · have h : z = 0 := le_antisymm (by simpa using hi) lo
        rw [h, (R i).laws.J_zero_right, LMS.rk_zero]
      · unfold z; rw [j a _ h lo hi, inf_idem]
    rw [d_lat _ _ _ ha, rk_lat, weight, fee, mul_left_comm]

end Clear
end Portrait

open Filter
open scoped _root_.Topology

theorem lamp_val_continuous {X : Type} [MetricSpace X] [Lattice X] [Ranked X] [Zero X] [BT X]
    [BTMetric X] [LampOK X] :
    letI := Ranked.metricSpace (Lamp X)
    Continuous (Lamp.val : Lamp X → X) := by
  let := Ranked.metricSpace (Lamp X)
  rw [continuous_iff_continuousAt]
  intro a
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine (BTMetric.tendsto_dist_iff_of_mem_Icc (a := 0) (b := shift 0 1)
    (.of_forall fun b => ⟨b.nonneg, b.le_one⟩)
    (.of_forall fun _ => ⟨a.nonneg, a.le_one⟩)).mpr ?_
  simp_rw [Lamp.rdist_val]
  exact tendsto_iff_dist_tendsto_zero.mp (tendsto_id (α := Lamp X))

variable {C : Ac.{0}} [Tensor C] [Rows C] {G : LMS C} [∀ A, LampOK (G A)]
  {ι : Type} [Fintype ι] {n : ι → ℝ} {L : ι → LMS C} {R : ∀ i, G.Solar (L i)}
  {H : G.Height n L R} {m : Tuner H} {E : Arith} (P : Portrait m E) {A B : Row C}
  [∀ A, Recognized (G A)]

structure Prepared (H : G.Height n L R) : Prop extends Ready H where
  lamp (i) : JLamp (R i)
  layer (A : Row C) :
    ∃ D : Degree (Lamp (G A)), (∀ a, D a = H.d a.val) ∧
      ∀ x : G A, D.lovasz (recognition _ x) = H.d x

namespace Portrait.Clear

variable {P} [G.Cone] [G.Pure] [JTheory.{0}] [CompletionTheory.{0}] [Full E]

def forecast (c : P.Clear) (h : Prepared H) :
    Forecast H E where
  F := P.rowF
  v := c.place
  weight := c.weight
  coprime := fun _ _ g => coprime_of_lub _ _ (fun _ _ hs ht => c.lub_path g hs ht)
  generic := P.generic
  loc i := c.loc i
  deg := P.deg_bundle
  lower {A} x := by
    obtain ⟨D, d, l⟩ := h.layer A
    rw [← l x]
    exact P.lower_lovasz D d x
  lamp_dense {A x} hx := by
    let := Ranked.metricSpace (Lamp (G A))
    let s := {u : G A | IsLamp u ∧ H.d u ≠ ⊥}
    change (⟨x, hx⟩ : Lamp _).val ∈ closure s
    have maps : Set.MapsTo Lamp.val {a | H.d a.val ≠ ⊥} s :=
      fun a ha => ⟨a.isLamp, ha⟩
    exact maps.closure lamp_val_continuous (h.dense A ⟨x, hx⟩)
  calibration {A x} hx hd := by
    let a : Lamp _ := ⟨x, hx⟩
    exact ⟨P.cut a, P.toScore_lamp a, P.rational_cut a hd,
      fun i _ ht => c.calibration i (h.lamp i) a hd ht⟩

end Portrait.Clear
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Linearize
