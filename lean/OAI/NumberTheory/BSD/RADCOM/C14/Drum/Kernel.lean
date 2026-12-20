module
public import OAI.NumberTheory.BSD.RADCOM.C14.Drum.Primitive
public import OAI.NumberTheory.BSD.RADCOM.Cat.LocLen.ChargeGap

/-!
# Deletion kernels and cost change

On any regular subquotient of a slot, deletion attains full loss through
any duration above upper depth. The cost decrease is bounded below/above by
rank times lower/upper depth.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C14.Drum
open Sheet Ob Arr Cut Coh OAI.NumberTheory.HeckeWeil.AR

variable {W : Coh} (D : Drum W)

/-- Cost decrease along deletion from width w to width u. -/
def drop (p : Nat.Primes) (B : Box) (w u : ℝ) (X : W.G.Back.Cut) : ℝ :=
  W.cost (D.S B w) X - W.cost (D.S B u) ((D.del p B w u).map X)

variable [W.Here]

/-- Kernel for deleting width s by p, on a duration d. -/
def ker (p : Nat.Primes) (d : ℝ) (B : Box) (w s : ℝ) : W.C.Back.Cut :=
  ((W.place p).bredArr d (D.bdel p B w (w-s))).ker

namespace Good

variable [BackAPI] {D} (h : D.Good)
variable {p : Nat.Primes} {d u w s : ℝ} {B : Box} {X Y : W.G.Back.Cut}
include h

@[wt] theorem ker_le (p d B w s) :
    D.ker p d B w s ≤ ((W.place p).bred d (D.S B w)).full := by
  unfold ker; wt

theorem ker_zero (hp : p ∈ D.primes) (d B w) : D.ker p d B w 0 = ⊥ := by
  rw [ker, sub_zero, h.bdel_self hp, Place.bredArr_id]
  simp

omit [BackAPI] in
theorem ker_low [DrumAPI] (hp : p ∈ D.primes) (hs : 0 ≤ s) (hd : 0 ≤ d)
    (low : d ≤ B.lowDepth p s) (w) :
    D.ker p d B w s = ((W.place p).bred d (D.S B w)).full := by
  rw [ker, h.del_low hp (sub_le_self _ hs) hd (by simpa using low)]
  simp

theorem comap_ker (p : Nat.Primes) (d B) (hu : u ≤ w) (hs : 0 ≤ s) :
    ((W.place p).bredArr d (D.bdel p B w u)).comap (D.ker p d B u s) =
      D.ker p d B w (w-u+s) := by
  rwₒ [ker, ← ker_comp, ← Place.bredArr_comp,
    h.bdel_comp _ _ (sub_le_self _ hs) hu, ker, show w - (w-u+s) = u-s by ring]

theorem ker_mono (p d B w) (hs : 0 ≤ s) {t} (ht : s ≤ t) :
    D.ker p d B w s ≤ D.ker p d B w t := by
  rw [show t = w-(w-s)+(t-s) by ring, ← h.comap_ker _ _ _ (sub_le_self _ hs) (by linarith)]
  exact ker_le_comap ..

theorem comap_q_ker (hd : 0 ≤ d) (B) (hu : u ≤ w) (s) :
    (D.v.bredArr d (D.bdel D.q B w u)).comap (D.ker D.p d B u s) = D.ker D.p d B w s := by
  change ((W.place D.p).bredArr d _).comap _ = _
  rwₒ [ker, ← ker_comp, ← Place.bredArr_comp,
    h.bdel_comm _ _ _ (v' := w-s) (by ring), Place.bredArr_comp, ker_comp,
    (h.iso_q hd B (sub_le_sub_right hu s)).mono.ker, comap_bot]
  rfl

theorem map_q_ker (hd : 0 ≤ d) (B) (hu : u ≤ w) (s) :
    (D.v.bredArr d (D.bdel D.q B w u)).map (D.ker D.p d B w s) = D.ker D.p d B u s := by
  rw [← h.comap_q_ker hd B hu]
  exact (h.iso_q hd _ hu).epi.map_comap (by wt)

variable [BackLocal]

omit [BackAPI] in
theorem bmass_bar (p) (hd : 0 ≤ d) (x : X ≤ (W.H (D.S B w)).full) :
    W.bmass (D.bar p d B w X) = d * len X :=
  (normal p).bmass_bar hd ⟨h.bundle_S ..,x⟩

theorem map_q_bar (hd : 0 ≤ d) (hu : u ≤ w) (x : W.BHost (D.S B w) X) :
    (D.v.bredArr d (D.bdel D.q B w u)).map (D.bar D.p d B w X) =
      D.bar D.p d B u ((D.del D.q B w u).map X) := by
  have y : W.BHost (D.S B u) ((D.del D.q B w u).map X) := by wt
  refine (D.v.strict_bred hd (D.S B u)).eq_of_eq (by wt) ?_ ?_
  · exact (W.extended D.p).map_bar hd x y (h.bdel_on ..) le_rfl
  rw [W.bmass.map_mono_arr (h.iso_q hd B hu).mono (by wt), h.bmass_bar _ hd x.le,
    h.bmass_bar _ hd y.le, (h.iso_del h.q_mem B hu).mono.len_map (by wt)]

section Drop

omit [BackLocal] in
theorem bar_mono (p) (hd : 0 ≤ d) (y : Y ≤ (W.H (D.S B w)).full) (l : X ≤ Y) :
    D.bar p d B w X ≤ D.bar p d B w Y :=
  (W.extended p).bar_mono hd ⟨h.bundle_S .., y⟩ l

omit [BackLocal] in
theorem bar_bot (p) (hd : 0 ≤ d) (B w) : D.bar p d B w ⊥ = ⊥ :=
  Place.bar_bot _ hd (h.bundle_S ..)

omit [BackLocal] in
theorem bar_full (p) (hd : 0 ≤ d) (B w) :
    D.bar p d B w (W.H (D.S B w)).full = ((W.place p).bred d (D.S B w)).full :=
  Place.bar_full _ hd (h.bundle_S ..)

omit [BackLocal] in
theorem drop_full (hp : p ∈ D.primes) (hu : u ≤ w) (B) :
    D.drop p B w u (W.H (D.S B w)).full = W.d (D.S B w) - W.d (D.S B u) := by
  have t : (D.del p B w u).map (W.H (D.S B w)).full = (W.H (D.S B u)).full := by
    rw [← h.src_del p B w u, ← h.tgt_del p B w u]
    exact (h.iso_del hp B hu).epi.im
  rw [drop, t, (h.bundle_S ..).cost_full, (h.bundle_S ..).cost_full]

omit h [W.Here] [BackLocal] in
@[simp] theorem drop_bot (p B w u) : D.drop p B w u ⊥ = 0 := by
  simp [drop]

/-- The kernel between specialized cuts never costs more than exact loss. -/
theorem kernel_le_drop (hp : p ∈ D.primes) (hu : u ≤ w) (hd : 0 ≤ d)
    (x : W.Regular (D.S B w) X) (y : W.Regular (D.S B w) Y) (l : X ≤ Y) :
    W.bmass (D.bar p d B w Y ⊓ D.ker p d B w (w-u)) -
      W.bmass (D.bar p d B w X ⊓ D.ker p d B w (w-u)) ≤
        D.drop p B w u Y - D.drop p B w u X := by
  have c := y.charge (h.regular_map_del x p u) (h.bdel_on p ..)
    (W.place p) hd
    (show D.bar p d B w Y ⊓ D.ker p d B w (w-u) ≤ _ from inf_le_left)
  have j := h.bar_mono p hd y.le l
  unfold bar ker at *
  rw [sub_sub_cancel] at c ⊢
  rw [← del, (h.iso_del hp B hu).mono.comap_map (by wt),
    inf_eq_right.mpr l, sup_eq_right.mpr ((D.del ..).map_mono l),
    ← comap_bot, map_inf_comap, inf_bot_eq, W.bmass.gap_of_le bot_le, sub_zero, Charge.gap,
    inf_right_comm _ _ ((W.place p).bar d _ X), inf_eq_right.mpr j] at c
  refine c.trans_eq ?_
  unfold drop
  ring

variable [DrumAPI]

/-- Through sufficient duration, the kernel gives the exact cost drop on X. -/
theorem kernel_high (hp : p ∈ D.primes) (hu : u ≤ w)
    (hd : B.highDepth p (w-u) ≤ d) (x : W.Regular (D.S B w) X) :
    W.bmass (D.bar p d B w X ⊓ D.ker p d B w (w-u)) = D.drop p B w u X := by
  have d0 := (B.highDepth_nonneg p (sub_nonneg.mpr hu)).trans hd
  have a := h.kernel_le_drop hp hu d0 ((h.bundle_S ..).regular_bot) x bot_le
  rw [h.bar_bot _ d0, bot_inf_eq, W.bmass.zero, sub_zero, drop_bot, sub_zero] at a
  refine le_antisymm a ?_
  have b := h.kernel_le_drop hp hu d0 x ((h.bundle_S ..).regular_full) x.le
  have eq : W.bmass (D.ker p d B w (w-u)) = W.d (D.S B w) - W.d (D.S B u) := by
    rw [ker, sub_sub_cancel, h.del_high hp hu hd]
  rwa [h.bar_full _ d0, inf_eq_right.mpr (h.ker_le ..), h.drop_full hp hu,
    eq, sub_le_sub_iff_left] at b

theorem low_le_drop_sub (hp : p ∈ D.primes) (hu : u ≤ w)
    (x : W.Regular (D.S B w) X) (y : W.Regular (D.S B w) Y) (l : X ≤ Y) :
    B.lowDepth p (w-u) * (len Y - len X) ≤ D.drop p B w u Y - D.drop p B w u X := by
  have nn := B.lowDepth_nonneg p (w-u)
  rw [mul_sub]
  have a := h.kernel_le_drop hp hu nn x y l
  rwₒ [h.ker_low hp (sub_nonneg.mpr hu) nn le_rfl,
    inf_eq_left.mpr _, inf_eq_left.mpr _,
    h.bmass_bar _ nn y.le, h.bmass_bar _ nn x.le] at a
  exact a

theorem drop_sub_le_high (hp : p ∈ D.primes) (hu : u ≤ w)
    (x : W.Regular (D.S B w) X) (y : W.Regular (D.S B w) Y) (l : X ≤ Y) :
    D.drop p B w u Y - D.drop p B w u X ≤ B.highDepth p (w-u) * (len Y - len X) := by
  have nn := B.highDepth_nonneg p (sub_nonneg.mpr hu)
  have l' := h.bar_mono p nn y.le l
  rw [← h.kernel_high hp hu le_rfl x, ← h.kernel_high hp hu le_rfl y, mul_sub,
    ← h.bmass_bar p nn y.le, ← h.bmass_bar p nn x.le,
    ← W.bmass.gap_of_ge (inf_le_inf l' le_rfl), ← W.bmass.gap_of_ge l']
  exact ((W.place p).strict_bred nn (D.S B w)).gap_inf_right_le (by wt) _ _

theorem drop_mono (hp : p ∈ D.primes) (hu : u ≤ w)
    (x : W.Regular (D.S B w) X) (y : W.Regular (D.S B w) Y) (l : X ≤ Y) :
    D.drop p B w u X ≤ D.drop p B w u Y :=
  sub_nonneg.mp ((mul_nonneg (B.lowDepth_nonneg ..)
    (sub_nonneg.mpr (len_mono l))).trans (h.low_le_drop_sub hp hu x y l))

theorem low_le_drop (hp : p ∈ D.primes) (hu : u ≤ w)
    (x : W.Regular (D.S B w) X) :
    B.lowDepth p (w-u) * len X ≤ D.drop p B w u X := by
  simpa using h.low_le_drop_sub hp hu ((h.bundle_S ..).regular_bot) x bot_le

theorem drop_le_high (hp : p ∈ D.primes) (hu : u ≤ w)
    (x : W.Regular (D.S B w) X) :
    D.drop p B w u X ≤ B.highDepth p (w-u) * len X := by
  simpa using h.drop_sub_le_high hp hu ((h.bundle_S ..).regular_bot) x bot_le

theorem drop_nonneg (hp : p ∈ D.primes) (hu : u ≤ w)
    (x : W.Regular (D.S B w) X) :
    0 ≤ D.drop p B w u X := by
  simpa using h.drop_mono hp hu ((h.bundle_S ..).regular_bot) x bot_le

/-- Crude lower bound at nonnegative widths. -/
theorem le_cost (hp : p ∈ D.primes) (hw : 0 ≤ w) (x : W.Regular (D.S B w) X) :
    -(B.highDepth p B.mass * len X) ≤ W.cost (D.S B w) X := by
  have ww : w ≤ w+B.mass := le_add_of_nonneg_right B.mass_nonneg
  have y := h.regular_comap_del x p (w+B.mass)
  have l := h.drop_le_high hp ww y
  have eq := (h.iso_del hp B ww).epi.map_comap (U := X) (by wt)
  rw [← (h.iso_del hp B ww).mono.len_map (U := (D.del p B (w+B.mass) w).comap X)
       (by wt), drop, eq, add_sub_cancel_left] at l
  have a := h.cost_nonneg (le_add_of_nonneg_left hw) y
  linarith only [a, l]

end Drop
end Good
end OAI.NumberTheory.BSD.RADCOM.C14.Drum
