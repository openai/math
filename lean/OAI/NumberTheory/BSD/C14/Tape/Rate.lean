module

public import OAI.NumberTheory.BSD.C14.Tape.Fixed
public import OAI.NumberTheory.BSD.C14.Dual.PlaceDefs
import OAI.NumberTheory.BSD.C03.Place.Spec

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 100000
open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR Filter OrderDual
open scoped OAI.NumberTheory.HeckeWeil.AR.DualLen Topology

namespace OAI.NumberTheory.BSD.C14.Loom

open AC

namespace FeeAux

variable {A : AC}

/-- Degree of primal quotient by a coherent subobject. -/
def codim {M : A.C.Obj} (U : M.Cut) := A.degree M - A.dlen U

variable {M N : A.C.Obj}

theorem codim_sub_comap (f : M ⟶ₒ N) (U : N.Cut) :
    codim U - codim (f.comap U) = codim (f.range ⊔ U) := by
  rw [codim, codim, codim, A.dlen_comap]
  linear_combination A.dlen_range_add_ker f + A.dlen_mod f.range U

theorem codim_map {f : M ⟶ₒ N} (hf : Function.Surjective f) {U : M.Cut} (h : f.ker ≤ U) :
    codim (f.map U) = codim U := by
  rw [← sub_eq_zero]
  have e := codim_sub_comap f (f.map U)
  have z : codim (⊤ : N.Cut) = 0 := by rw [codim, A.dlen_top, sub_self]
  rwa [Hom.comap_map, sup_eq_right.mpr h, Hom.range_eq_top.mpr hf, top_sup_eq,
    z] at e

variable {B D : A.Bundle}

theorem fee_codim (U : D.DCut) : D.fee U = codim (D.sat (ofDual U)) := rfl

theorem fee_sub_map (f : B ⟶ᵦ D) {U : D.DCut} (hu : D.DGood U) :
    D.fee U - B.fee (f.fiber.dmap U) = codim (f.obj.range ⊔ D.sat (ofDual U)) := by
  rw [fee_codim, fee_codim, Hom.ofDual_dmap, f.sat_comap hu.good, codim_sub_comap]

theorem len_wrap (v : A.BarePlace) {t : ℝ} (Z : (v.R t B).Cut) :
    len (toDual (v.wrapR t B Z)) = codim Z / v.n := by
  rw [DCut.len_def]
  change len (⊤ : (v.RL t B).Cut) - len (v.wrapR t B Z) = _
  rw [← (v.wrapR t B).map_top, v.len_wrapR, v.len_wrapR, v.ord_len, v.ord_len,
    A.dlen_top, codim, sub_div]

variable [A.Tensor]

theorem len_dker (v : A.Place) (t : ℝ) (f : B ⟶ᵦ D)
    (hf : v.ideal t D.obj ≤ f.obj.range) {U : D.DCut} (hu : D.DGood U) :
    len (v.dspec t D U ⊓ ((v.redL t).map f.obj).dker)
      = (D.fee U - B.fee (f.fiber.dmap U)) / v.n := by
  rw [inf_comm]
  change len (toDual (v.wrapR t D (((v.red t).map f.obj).range ⊔ v.spec t D (ofDual U)))) = _
  have rr : ((v.red t).map f.obj).range = (v.proj t D.obj).map f.obj.range := by
    rw [← Hom.range_comp, ← v.red_map_comp_proj, Hom.range_comp,
      Hom.range_eq_top.mpr (v.proj_surjective _ _), Hom.map_top]
  rw [len_wrap, rr, v.spec_eq_sp _ hu.good, v.sp_eq, ← Hom.map_sup,
    codim_map (v.proj_surjective _ _) (by rw [v.ker_proj]; exact hf.trans le_sup_left),
    fee_sub_map f hu]

end FeeAux

variable {A : AC} [A.Tensor] {pr : Set Nat.Primes}
  {V : PlaceEnv A pr} {p r : pr} {X : Loom V p r} {B C D : Box}
variable {U W : X.Core B} {a b t : ℝ}

theorem fee_bot (X : Loom V p r) (B : Box) (w : ℝ) : X.fee B w ⊥ = 0 := by
  rw [fee, read_bot, Bundle.fee, ofDual_bot, Bundle.price_top, sub_self]

theorem rate_bot (X : Loom V p r) (B : Box) : X.rate (⊥ : X.Core B) = 0 := by
  rw [rate, fee_bot, fee_bot, sub_self]

/-- The primal version of read. -/
def shadow (X : Loom V p r) {B : Box} (U : X.Core B) (w : ℝ) : (X.slot B w).Cut :=
  ofDual (X.read B w U)

theorem fee_eq (X : Loom V p r) {B : Box} (w : ℝ) (U : X.Core B) :
    X.fee B w U = (X.slot B w).mass - (X.slot B w).price (X.shadow U w) := rfl

namespace OK

variable (ok : X.OK)
include ok

theorem fee_top (B : Box) (w : ℝ) : X.fee B w ⊤ = (X.slot B w).mass := by
  rw [fee, ok.read_top, Bundle.fee, ofDual_top, Bundle.price_bot, sub_zero]

theorem len_shadow (w : ℝ) (U : X.Core B) :
    len (X.shadow U w) = X.rho * B.m - len U := by
  rw [← ok.len_read w U, DCut.len_def, ← ok.slot_rank B w, Bundle.rank, shadow,
    sub_sub_cancel]

theorem good_shadow (hu : (X.slot B 0).DGood U) (w : ℝ) :
    (X.slot B w).Good (X.shadow U w) :=
  (ok.dgood_read_iff U w).mpr hu

theorem shadow_rest (U : X.Core B) (e : C ≤ B) (w : ℝ) :
    X.shadow (X.rest e U) w = (X.res e w).fiber.map (X.shadow U w) := by
  rw [shadow, ok.read_rest]; rfl

private theorem shadow_follows {q : pr}
    (h : ∀ {a b : ℝ} (hab : a ≤ b),
      (X.srad B q hab).fiber.dmap (X.read B b U) = X.read B a U) :
    (X.slotRad B).Follows q (X.shadow U) := by
  intro a b hab
  change (X.srad B q hab).fiber.map (ofDual (X.read B a U)) = _
  rw [← h hab, Hom.ofDual_dmap]
  exact Hom.map_comap_of_surjective (ok.srad_bijective B q hab).2 _

theorem shadow_r (U : X.Core B) : (X.slotRad B).Follows r (X.shadow U) :=
  ok.shadow_follows (ok.srad_read U)

theorem shadow_p (hu : X.Invariant U) : (X.slotRad B).Follows p (X.shadow U) :=
  ok.shadow_follows hu.transport

private theorem shadow_gain (U : X.Core B) (h : a ≤ b) :
    (X.srad B r h).gain (X.shadow U a)
      = ((X.slot B b).mass - (X.slot B a).mass) - (X.fee B b U - X.fee B a U) := by
  have e : (X.srad B r h).fiber.map (X.shadow U a) = _ := ok.shadow_r U h
  rw [Bundle.Hom.gain, e, fee_eq, fee_eq]; abel

variable [SlotAPI]

theorem rate_top (B : Box) : X.rate (⊤ : X.Core B) = X.rho * B.M := by
  rw [rate, ok.fee_top, ok.fee_top, ok.slot_mass, sub_zero, one_mul]

theorem shadow_rate (U : X.Core B) :
    (X.slotRad B).rate (X.shadow U) = X.rho * B.M - X.rate U := by
  rw [← ok.rate_top, rate, rate, ok.fee_top, ok.fee_top, fee_eq, fee_eq]
  change (X.slot B 1).price (X.shadow U 1) - (X.slot B 0).price (X.shadow U 0) = _
  abel

/-- Cost lower bound at widths covering box mass. -/
theorem slot_fee_lower (q : pr) {w : ℝ} (hw : B.m ≤ w)
    {Z : (X.slot B w).DCut} (hz : (X.slot B w).DGood Z) :
    B.depthLo q.val (w - B.m) * len Z ≤ (X.slot B w).fee Z :=
  ok.slot_quot_lower q hw hz.good

theorem slot_fee_nonneg {w : ℝ} (hw : B.m ≤ w)
    {Z : (X.slot B w).DCut} (hz : (X.slot B w).DGood Z) :
    0 ≤ (X.slot B w).fee Z :=
  sub_nonneg.mpr (ok.slot_price_le_mass hw hz.good)

theorem fee_nonneg {w : ℝ} (hw : B.m ≤ w) (hu : (X.slot B 0).DGood U) :
    0 ≤ X.fee B w U :=
  ok.slot_fee_nonneg hw ((ok.dgood_read_iff _ _).mpr hu)

variable [SharpAPI] [A.TorsionComplete]

/-- The two-sided fee-increment bound, also on subquotients. -/
theorem fee_sub_bounds (hu : (X.slot B 0).DGood U) (hw : (X.slot B 0).DGood W)
    (h : U ≤ W) (hab : a ≤ b) :
    (X.fee B b W - X.fee B a W) - (X.fee B b U - X.fee B a U) ∈
      Set.Icc
        (max (B.depthLo r.val (b-a)) 0 * (len W - len U))
        (B.depthHi r.val (b-a) * (len W - len U)) := by
  have e := (ok.depth B r hab).gain_sub_gain_bounds
    (ok.good_shadow hw a) (ok.good_shadow hu a) (X.read_mono _ _ h)
  rwa [ok.shadow_gain, ok.shadow_gain, ok.len_shadow, ok.len_shadow,
    sub_sub_sub_cancel_left, sub_sub_sub_cancel_left, V.wt_one, one_mul, one_mul] at e

theorem fee_bounds (hu : (X.slot B 0).DGood U) (hab : a ≤ b) :
    X.fee B b U - X.fee B a U ∈
      Set.Icc (max (B.depthLo r.val (b-a)) 0 * len U) (B.depthHi r.val (b-a) * len U) := by
  simpa only [fee_bot, len_bot, sub_zero] using
    ok.fee_sub_bounds (X.stable_bot B).dgood hu bot_le hab

theorem fee_sub_mono (hu : (X.slot B 0).DGood U) (hw : (X.slot B 0).DGood W)
    (h : U ≤ W) (hab : a ≤ b) :
    X.fee B b U - X.fee B a U ≤ X.fee B b W - X.fee B a W :=
  sub_nonneg.mp ((mul_nonneg (le_max_right _ _) (sub_nonneg.mpr (len_mono h))).trans
    (ok.fee_sub_bounds hu hw h hab).1)

theorem fee_mono (hu : (X.slot B 0).DGood U) (hab : a ≤ b) :
    X.fee B a U ≤ X.fee B b U :=
  sub_nonneg.mp ((mul_nonneg (le_max_right _ _) (len_nonneg U)).trans
    (ok.fee_bounds hu hab).1)

/-- Dual exact drop on any rational cut. -/
theorem slot_len_dker (q : pr) (h : a ≤ b) (ht : B.depthHi q.val (b-a) ≤ t)
    {Z : (X.slot B b).DCut} (hz : (X.slot B b).DGood Z) :
    len ((V.place q).dspec t _ Z ⊓
      (((V.place q).redL t).map (X.srad B q h).obj).dker)
      = (X.slot B b).fee Z - (X.slot B a).fee ((X.srad B q h).fiber.dmap Z) := by
  have eq := (ok.depth B q h).drop_eq ht
  rw [Bundle.Hom.drop_eq_iff _ _ (ok.srad_bijective B q h)] at eq
  rw [FeeAux.len_dker _ _ _ eq hz, V.wt_one, div_one]

end OK

variable [SlotAPI]

namespace Stable

variable (ok : X.OK)
include ok

theorem fee_sub [SharpAPI] (hu : X.Stable U) (b a : ℝ) :
    X.fee B b U - X.fee B a U = (b-a) * X.rate U := by
  have e : (X.slot B b).price (X.shadow U b) - (X.slot B a).price (X.shadow U a)
      = (b-a) * (X.slotRad B).rate (X.shadow U) :=
    (ok.isSharp B).price_affine ok.ne (ok.good_shadow hu.dgood)
      (ok.shadow_p hu.toInvariant) (ok.shadow_r U) a b
  rw [fee_eq, fee_eq, sub_sub_sub_comm, e, ok.slot_mass, ok.shadow_rate, mul_sub, sub_sub_cancel]

variable [A.TorsionComplete]

theorem rate_sub_bounds (hu : X.Stable U) (hw : X.Stable W) (h : U ≤ W) :
    X.rate W - X.rate U ∈ Set.Icc
      (B.band.lower * (len W - len U)) (B.band.upper * (len W - len U)) := by
  have e := ok.rate_sub_rate_bounds ok.ne (ok.good_shadow hw.dgood) (ok.good_shadow hu.dgood)
    (ok.shadow_p hw.toInvariant) (ok.shadow_r W) (ok.shadow_p hu.toInvariant) (ok.shadow_r U)
    0 (X.read_mono _ _ h)
  rwa [ok.shadow_rate, ok.shadow_rate, sub_sub_sub_cancel_left,
    ok.len_shadow, ok.len_shadow, sub_sub_sub_cancel_left,
    mul_comm _ B.band.lower, mul_comm _ B.band.upper] at e

theorem rate_bounds (hu : X.Stable U) :
    X.rate U ∈ Set.Icc (B.band.lower * len U) (B.band.upper * len U) := by
  simpa only [rate_bot, len_bot, sub_zero] using
    rate_sub_bounds ok (X.stable_bot B) hu bot_le

theorem rate_mono (hu : X.Stable U) (hw : X.Stable W) (h : U ≤ W) :
    X.rate U ≤ X.rate W :=
  sub_nonneg.mp ((mul_nonneg B.band.lower_pos.le (sub_nonneg.mpr (len_mono h))).trans
    (hu.rate_sub_bounds ok hw h).1)

theorem rate_nonneg (hu : X.Stable U) : 0 ≤ X.rate U :=
  (mul_nonneg B.band.lower_pos.le (len_nonneg _)).trans (hu.rate_bounds ok).1

end Stable

omit [SlotAPI] in
theorem Divide.M_add (d : Divide B C D) : C.M + D.M = B.M := by
  unfold Box.M Band.upper Band.lower
  rw [d.h_left, d.h_right, d.lo, d.hi, d.seam, ← mul_add]
  congr 1
  abel

namespace Split

variable (ok : X.OK)
include ok

theorem rate_rest (hu : X.Split U) (d : Divide B C D) :
    X.rate (X.rest d.le_left U) + X.rate (X.rest d.le_right U) = X.rate U := by
  have sz : ∑ i, len (X.rest (d.le_child i) U) = len U :=
    (Fintype.sum_bool _).trans (hu.toFixed.len_rest ok d)
  have he : len (X.shadow U 0) = ∑ i, len ((X.res (d.le_child i) 0).fiber.map (X.shadow U 0)) := by
    simp only [← ok.shadow_rest, ok.len_shadow, Finset.sum_sub_distrib,
      sz, ← Finset.mul_sum, d.sum_m]
  have e : (X.slotRad B).rate (X.shadow U) =
      ∑ i, (X.slotRad (d.child i)).rate (X.shadow (X.rest (d.le_child i) U)) :=
    (ok.rate_eq_sum d.le_child d.pairwise d.sum_m ok.ne
      (ok.good_shadow hu.dgood) (ok.shadow_p hu.toFixed.toInvariant) (ok.shadow_r U) _ he).trans
      (Finset.sum_congr rfl fun i _ => congrArg _ (funext (ok.shadow_rest U (d.le_child i))).symm)
  have sum : ∑ i, (d.child i).M = B.M := (Fintype.sum_bool _).trans d.M_add
  simp only [ok.shadow_rate, Finset.sum_sub_distrib, ← Finset.mul_sum, sum,
    sub_right_inj] at e
  exact ((Fintype.sum_bool _).symm.trans e.symm)

variable [A.TorsionComplete]

theorem rated_rest (hu : X.Split U) :
    Rated B (fun _ e => len (X.rest e.le U)) (X.rate U) := by
  apply Rated.of_bounds (fun _ e => X.rate (X.rest e.le U)) _ _ ok.pos.le _
    (fun _ e => ((hu.rest ok e.le).toStable.rate_bounds ok).1)
    (fun _ e => ((hu.rest ok e.le).toStable.rate_bounds ok).2)
  · rw [ok.rest_self]
  · intro E L R e d
    change X.rate (X.rest (d.le_left.trans e.le) U) + _ = _
    rw [← ok.rest_rest e.le d.le_left, ← ok.rest_rest e.le d.le_right]
    exact (hu.rest ok e.le).rate_rest ok d
  · intro E e
    exact (len_mono le_top).trans (ok.total_core E).le

theorem rated (hu : X.Split U) :
    Rated B (fun _ e => len (U ⊓ X.part e.le)) (X.rate U) :=
  (hu.rated_rest ok).congr fun _ e => ok.len_rest e.le U

end Split

theorem Coherent.rate [A.TorsionComplete] (ok : X.OK) {z : X.Cuts} {σ : ℝ} (g : X.Coherent z σ)
    (B : Box) :
    X.rate (z B) = X.rho * B.M * σ := by
  rw [mul_comm _ σ]
  apply ((g.split ok B).rated_rest ok).eq (((Rated.mass B).mul X.rho).mul σ)
  intro E e
  rw [g.rest ok e, g.len_eq, mul_comm _ σ]

theorem Good.rate [A.TorsionComplete] (ok : X.OK) {z : X.Cuts} {σ : ℝ} (g : X.Good z σ)
    (B : Box) :
    X.rate (z B) = X.rho * B.M * σ := g.coherent.rate ok B

/-! ### Specialized transport -/

variable {s w : ℝ}
section
omit [SlotAPI]

section
variable (X)

/-- Specialized core cut in the local-length stage. -/
def bar (q : pr) (t : ℝ) (B : Box) (w : ℝ) (U : X.Core B) :
    ((V.place q).RL t (X.slot B w)).DCut :=
  (V.place q).dspec t _ (X.read B w U)

/-- Specialized slot radix. -/
def lrad (q : pr) (t : ℝ) (B : Box) (k : pr) (h : a ≤ b) :
    (V.place q).RL t (X.slot B a) ⟶ₒ (V.place q).RL t (X.slot B b) :=
  ((V.place q).redL t).map (X.srad B k h).obj

/-- Local kernel of prefix deletion. -/
def stop (t : ℝ) (B : Box) (w s : ℝ) :
    ((V.place p).RL t (X.slot B w)).DCut :=
  if hs : 0 ≤ s then (X.lrad p t B p (sub_le_self w hs)).dker else ⊥

theorem stop_eq (t : ℝ) (B : Box) (w : ℝ) (hs : 0 ≤ s) :
    X.stop t B w s = (X.lrad p t B p (sub_le_self w hs)).dker :=
  dite_eq_left hs

theorem stop_neg (t : ℝ) (B : Box) (w : ℝ) (hs : s < 0) :
    X.stop t B w s = ⊥ := dite_eq_right hs.not_ge

theorem dker_eq_stop (t : ℝ) (B : Box) (h : a ≤ b) :
    (X.lrad p t B p h).dker = X.stop t B b (b-a) := by
  obtain ⟨s, hs, e⟩ : ∃ s : ℝ, 0 ≤ s ∧ a = b-s :=
    ⟨_, sub_nonneg.mpr h, (sub_sub_cancel b a).symm⟩
  subst a
  rw [sub_sub_cancel, stop_eq _ _ _ _ hs]

theorem bar_mono (q : pr) (t : ℝ) (B : Box) (w : ℝ) : Monotone (X.bar q t B w) :=
  ((V.place q).dspec_mono t _).comp (X.read_mono B w)

theorem bar_bot (q : pr) (t : ℝ) (B : Box) (w : ℝ) :
    X.bar q t B w ⊥ = ⊥ := by rw [bar, read_bot, Place.dspec_bot]

theorem bar_eq (q : pr) (t : ℝ) (B : Box) (w : ℝ) (U : X.Core B) :
    X.bar q t B w U = (V.place q).dwrapR t _ (X.red q t B w U) := rfl

end

theorem recv_iff {f : X.Flags} {H : (X.tape w).DCut} :
    X.Receives f w H ↔ (X.tape w).DClear H ∧
      ∀ B {s t : ℝ}, 0 < s → 0 < t →
        (((V.place p).redL t).map (X.eval B w).obj).dmap
          (X.bar p t B w (X.level f s B) ⊓ X.stop t B w s)
          ≤ (V.place p).dspec t _ H := by
  constructor
  · exact fun h => ⟨h.clear, fun B _ _ hs ht => by rw [stop_eq _ _ _ _ hs.le]; exact h.recv B hs ht⟩
  · intro h
    refine ⟨h.1, fun B _ _ hs ht => ?_⟩
    have g := h.2 B hs ht
    rw [stop_eq _ _ _ _ hs.le] at g
    exact g

namespace OK

variable (ok : X.OK)
include ok

theorem len_bar (q : pr) (t : ℝ) (w : ℝ) (U : X.Core B) :
    len (X.bar q t B w U) = max t 0 * len U := by
  rw [bar, Place.len_dspec, ok.len_read]

theorem bar_top (q : pr) (t : ℝ) (B : Box) (w : ℝ) :
    X.bar q t B w ⊤ = ⊤ := by rw [bar, ok.read_top, Place.dspec_top]

section
variable (q : pr) (t : ℝ) (B : Box)

theorem lrad_id (k : pr) (w : ℝ) :
    X.lrad q t B k (le_refl w) = ((V.place q).RL t (X.slot B w)).id := by
  rw [lrad, ok.srad_id, Bundle.id_obj, AddFun.map_id]

theorem lrad_comp (k : pr) {c : ℝ} (h : a ≤ b) (g : b ≤ c) :
    X.lrad q t B k g ∘ₒ X.lrad q t B k h = X.lrad q t B k (h.trans g) := by
  rw [lrad, lrad, ← AddFun.map_comp, ← Bundle.Hom.comp_obj, ok.srad_comp, lrad]

theorem lrad_comm (k k' : pr) {c d : ℝ} (hab : a ≤ b) (hbd : b ≤ d)
    (hac : a ≤ c) (hcd : c ≤ d) (he : b-a = d-c) :
    X.lrad q t B k' hbd ∘ₒ X.lrad q t B k hab =
      X.lrad q t B k hcd ∘ₒ X.lrad q t B k' hac := by
  simp only [lrad, ← AddFun.map_comp, ← Bundle.Hom.comp_obj,
    ok.srad_comm B k k' hab hbd hac hcd he]

end

theorem stop_zero (t : ℝ) (B : Box) (w : ℝ) : X.stop t B w 0 = ⊥ := by
  rw [← sub_self w, ← X.dker_eq_stop t B (le_refl w), ok.lrad_id]
  exact Hom.id_dcomap _

theorem stop_nonpos (t : ℝ) (B : Box) (w : ℝ) (hs : s ≤ 0) : X.stop t B w s = ⊥ := by
  rcases hs.eq_or_lt with rfl | h
  · exact ok.stop_zero ..
  · exact X.stop_neg _ _ _ h

theorem stop_dcomap (t : ℝ) (B : Box) (h : a ≤ b) (hs : 0 ≤ s) :
    (X.lrad p t B p h).dcomap (X.stop t B a s) = X.stop t B b (b - a + s) := by
  rw [stop_eq _ _ _ _ hs, ← Hom.comp_dker, ok.lrad_comp, X.dker_eq_stop, sub_sub_eq_add_sub]
  congr 1
  abel

theorem stop_mono (t : ℝ) (B : Box) (w : ℝ) : Monotone (X.stop t B w) := by
  intro x y h
  rcases le_total x 0 with hx | hx
  · rw [ok.stop_nonpos _ _ _ hx]; exact bot_le
  rw [show y = w - (w - x) + (y - x) by abel,
    ← ok.stop_dcomap t B (sub_le_self w hx) (sub_nonneg.mpr h), stop_eq _ _ _ _ hx]
  exact Hom.dker_le_dcomap _ _

end OK

theorem Receives.bar (ok : X.OK) {f : X.Flags} {H : (X.tape w).DCut}
    (h : X.Receives f w H) (B : Box) (s t : ℝ) :
    (((V.place p).redL t).map (X.eval B w).obj).dmap
      (X.bar p t B w (X.level f s B) ⊓ X.stop t B w s)
      ≤ (V.place p).dspec t _ H := by
  rcases le_or_gt s 0 with hs|hs
  · rw [ok.stop_nonpos _ _ _ hs, inf_bot_eq, Hom.dmap_bot]
    exact bot_le
  rcases le_or_gt t 0 with ht|ht
  · have e : X.bar p t B w (X.level f s B) = ⊥ := by
      symm
      apply eq_of_len_eq bot_le
      rw [DCut.len_bot, ok.len_bar, max_eq_right ht, zero_mul]
    rw [e, bot_inf_eq, Hom.dmap_bot]
    exact bot_le
  exact (recv_iff.mp h).2 B hs ht

theorem Invariant.lrad_le {q : pr} (hu : X.Invariant U) (t : ℝ) (h : a ≤ b) :
    (X.lrad q t B p h).dmap (X.bar q t B b U) ≤ X.bar q t B a U :=
  (V.place q).dmap_dspec_le t (X.srad B p h) (hu.transport h).le

end

namespace OK

variable (ok : X.OK)
include ok

theorem lrad_bijective (B : Box) {k q : pr} (ne : k ≠ q) (t : ℝ) (h : a ≤ b) :
    Function.Bijective (X.lrad q t B k h) :=
  ok.srad_red_bijective B ne h t

theorem lrad_dbijective (B : Box) {k q : pr} (ne : k ≠ q) (t : ℝ) (h : a ≤ b) :
    Function.Bijective (X.lrad q t B k h).dapply :=
  Hom.bijective_dapply.mpr (ok.lrad_bijective B ne t h)

theorem lrad_bar (U : X.Core B) {q : pr} (ne : r ≠ q) (t : ℝ) (h : a ≤ b) :
    (X.lrad q t B r h).dmap (X.bar q t B b U) = X.bar q t B a U := by
  apply eq_of_len_eq
  · exact (V.place q).dmap_dspec_le t (X.srad B r h) (ok.srad_read U h).le
  · rw [Hom.len_dmap_of_injective (ok.lrad_dbijective B ne t h).1, ok.len_bar, ok.len_bar]

theorem lrad_stop (t : ℝ) (B : Box) (h : a ≤ b) (s : ℝ) :
    (X.lrad p t B r h).dmap (X.stop t B b s) = X.stop t B a s := by
  rcases lt_or_ge s 0 with hs|hs
  · rw [stop_neg _ _ _ _ hs, stop_neg _ _ _ _ hs, Hom.dmap_bot]
  rw [stop_eq _ _ _ _ hs, stop_eq _ _ _ _ hs]
  have e := ok.lrad_comm p t B p r (sub_le_self a hs) h (sub_le_sub_right h s)
    (sub_le_self b hs) (by abel)
  have hh := Hom.dmap_dcomap_eq_horiz e
    (ok.lrad_dbijective B ok.ne.symm t h).2 (ok.lrad_dbijective B ok.ne.symm t _).1 ⊥
  rw [Hom.dmap_bot] at hh
  exact hh

theorem lrad_bar_stop (U : X.Core B) (t : ℝ) (h : a ≤ b) (s : ℝ) :
    (X.lrad p t B r h).dmap (X.bar p t B b U ⊓ X.stop t B b s) =
    X.bar p t B a U ⊓ X.stop t B a s := by
  rw [Hom.dmap_inf_of_injective (ok.lrad_dbijective B ok.ne.symm t h).1,
    ok.lrad_bar U ok.ne.symm, ok.lrad_stop]

variable [SharpAPI] [A.TorsionComplete]

theorem lrad_zero (q : pr) (h : a ≤ b) (ht : t ≤ B.depthLo q.val (b-a)) :
    X.lrad q t B q h = 0 :=
  (congrArg ((V.place q).wrapRHom t (X.slot B a) t (X.slot B b))
    ((ok.depth B q h).red_zero ht)).trans (map_zero _)

theorem stop_top (w : ℝ) (hs : 0 ≤ s) (ht : t ≤ B.depthLo p.val s) :
    X.stop t B w s = ⊤ := by
  rw [stop_eq _ _ _ _ hs, ok.lrad_zero p _ (by rw [sub_sub_cancel]; exact ht)]
  change (0 : ((V.place p).RL t (X.slot B (w-s)) ⟶ₒ _)).range = ⊥
  simp

end OK

variable [SharpAPI] [A.TorsionComplete]

theorem Stable.len_stop (ok : X.OK) (hu : X.Stable U) (w : ℝ) (hs : 0 ≤ s)
    (ht : B.depthHi p.val s ≤ t) :
    len (X.bar p t B w U ⊓ X.stop t B w s) = s * X.rate U := by
  rw [stop_eq _ _ _ _ hs, bar, lrad, ok.slot_len_dker p _
    (by rw [sub_sub_cancel]; exact ht) (hu.read ok w), hu.transport,
    ← fee, ← fee, hu.fee_sub ok, sub_sub_cancel]

end OAI.NumberTheory.BSD.C14.Loom
