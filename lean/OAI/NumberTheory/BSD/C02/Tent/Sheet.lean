module
public import OAI.NumberTheory.BSD.C02.Tent.Rays
public import OAI.NumberTheory.BSD.C02.Model.LatFacts
public import OAI.NumberTheory.BSD.C02.Model.BoxFacts
public import OAI.NumberTheory.BSD.C02.Model.Cell
public import OAI.NumberTheory.BSD.C02.Charge.RowFacts
import OAI.NumberTheory.BSD.C02.Model.DLen
import OAI.NumberTheory.RankCircuits.Cash

/-!
# Representatives for digit lattices and energy calculation

Represent by finite sets of row tests. Depth profiles on the momentum
shell approximate the cell-wise lattice depths in the model. The
uniformity needed is quite mild thanks to the shift identity controlling
colength variations even with many rows.

This file sets up the general format of such representations and proves
the energy limit for any pair of them, given price captions.
Later we construct such representatives and prove the shear properties.
-/

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02.Tent
open RankCircuits Momentum Plane
open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology

variable {s : Scale} {K : NF} {v : K.Pl} {p : Nat.Primes}

/-! ## Sheets and captions -/

/-- One level of a representation: row tests with profiles f
and corresponding discrete depths on cells. Profiles may be signed
(nonpositive depths ignored). -/
structure Sheet (T : Tower v) (X : Coord s) (k : ℕ) (n : ℕ+) where
  ι : Type
  [fin : Fintype ι]
  row : ι → (T.P n).Row (X n → T.R n)
  prec (i) : (row i).k = n.val * k
  f : ℝ → ι → ℝ
  cont : Continuous f
  off {r} : r < 0 → ∀ i, f r i ≤ 0
  dep : Cell n → ι → ℕ

attribute [instance] Sheet.fin

/-- Canonical label and integer lift. -/
abbrev ticker (p : Nat.Primes) (X : Coord s) (k : ℕ) := letter (X.lab (.digit p k))

variable {T : Tower v} {X : Coord s} {k : ℕ} {n : ℕ+}

def lift (a : ticker p X k n) : X n → ℤ := fun i => ZMod.val (a i)

theorem cast_lift (a : ticker p X k n) (i) :
    (lift a i : ZMod (Modulus.digit p k |>.val n)) = a i := by
  unfold lift
  rw [Int.cast_natCast, ZMod.natCast_zmod_val]

theorem lift_injective : Function.Injective (lift (p:=p) (X:=X) (k:=k) (n:=n)) := by
  intro a b e
  funext i
  rw [←cast_lift a i, ←cast_lift b i, e]

def width (X : Coord s) (k : ℕ) (n : ℕ+) : ℝ :=
  Nat.card (X n) * ((n.val * k : ℕ) : ℝ)

theorem width_log (p : Nat.Primes) (X : Coord s) (k : ℕ) (n : ℕ+) :
    width X k n * Real.log p.val = Real.log (Nat.card (ticker p X k n)) := by
  unfold width
  change _ = Real.log (Nat.card (X n → ZMod ((Modulus.digit p k).val n)))
  rw [Nat.card_fun, Nat.card_eq_fintype_card (α:=ZMod _), ZMod.card, Modulus.digit_val,
      Nat.cast_pow, Nat.cast_pow, Real.log_pow, Real.log_pow, mul_assoc]

/-- Frequency cells. -/
abbrev box (p : Nat.Primes) (c : Cell n) := Ico (c.left p) (c.right p)

namespace Sheet

variable (A : Sheet T X k n)

theorem rows : (T.P n).RowsBound A.row (n.val * k) := fun i => (A.prec i).le

/-- Profile for centering. -/
def b (r : ℝ) := (T.P n).col A.row (A.f r)

/-- Cart of row probes. -/
def cart (d : ℕ+) (x : Plane) : Cart v.1 (ticker v.1 X k n) :=
  (T.P n).cartRows (shellAt v.1 1 d) x lift A.row (fun q => A.f (freq d q))

/-- Price (and shear) semantics of a representative. -/
def Shows [Timbre] (d : ℕ+) (z : Pouch v.1 (ticker v.1 X k n)) : Prop :=
  ∀ x, Caption z x (A.cart d x) (stipend v.1 1 d A.b)

abbrev val (c : Cell n) (i : A.ι) : ℝ := A.dep c i * (T.P n).μ

def kernel (c : Cell n) := (T.P n).rowKer A.row (A.dep c)

/-- Size bound on profiles and cell depths on positive frequencies. -/
def Fits (C : ℝ) : Prop :=
  (∀ r ∈ band v.1 1, ∀ i, |A.f r i| ≤ n * C) ∧ (∀ c i, A.val c i ≤ n * C)

end Sheet

abbrev Draft (T : Tower v) (X : Coord s) (k : ℕ) := ∀ n, Sheet T X k n

/-- A set of good frequencies at each level such that a.e. each frequency
is eventually good (ordinary sequential sense, for DCT). -/
def Rich (W : ℕ+ → ℝ → Prop) : Prop :=
  ∀ᵐ r ∂rayLaw, ∀ᶠ n in atTop, W n r

theorem Rich.and {W V} (h : Rich W) (g : Rich V) : Rich (fun n r => W n r ∧ V n r) :=
  ((show ∀ᵐ r ∂rayLaw, ∀ᶠ n in atTop, W n r from h).and g).mono fun _ a => a.1.and a.2

/-- The approximation property. Uniform o(n) error on good cell frequencies. -/
structure Draft.Models (A : Draft T X k) (U : T.Lat X k) : Prop where
  fits : ∃ C, 0 ≤ C ∧ ∀ᶠ n in divF, (A n).Fits C
  kernel : ∀ᶠ n in divF, ∀ c, (A n).kernel c = U.app n c
  close : ∃ W, Rich W ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ n in divF,
    ∀ c r, r ∈ box v.1 c → W n r → ∀ i, |(A n).f r i - (A n).val c i| ≤ n * ε

/-- Physical manifestation. -/
structure Draft.Render [Timbre] (A : Draft T X k) (z : Note v.1 (ticker v.1 X k)) : Prop where
  fits : z.Fits
  shows : ∀ᶠ n in divF, ∀ d, (A n).Shows d (z n d)

/-- Representative Note for a lattice. -/
def Rep [Timbre] (U : T.Lat X k) (z : Note v.1 (ticker v.1 X k)) :=
  ∃ A : Draft T X k, A.Models U ∧ A.Render z

/-! ## Mirror calculation -/
namespace Sheet

variable (A B : Sheet T X k n)

/-- One orientation of the mirror kernel. -/
def G (r u : ℝ) :=
  (T.P n).colG (n.val * k) A.row (A.f r) B.row (B.f r) (n * |r| * u)

/-- Full mirror kernel. -/
def pair (r u : ℝ) := A.G B r u + B.G A r u

open RingPrism
variable [RowFacts]

theorem b_cont : Continuous A.b :=
  ((T.P n).col_continuous _).comp A.cont

theorem G_cont (u : ℝ) : Continuous (A.G B · u) := by
  unfold G colG col2
  refine ((Continuous.sub ?_ B.b_cont).sub (by fun_prop))
  apply ((T.P n).col_continuous _).comp
  apply continuous_pi
  rintro (i|i|i)
  · exact (continuous_apply i).comp A.cont
  · exact ((continuous_apply i).comp B.cont).add (by fun_prop)
  · exact (show Continuous (fun r : ℝ => n * |r| * u) by fun_prop)

theorem good {C : ℝ} (ha : A.Fits C) : Good v.1 1 C (A.G B) where
  cont _ := A.G_cont B _
  off hr hu :=
    (T.P n).colG_zero _ _ _ _ _ A.rows B.rows (by positivity) (fun i => (A.off hr i).trans (by positivity))
  nonneg _ _ := (T.P n).colG_nonneg _ _ _ _ _ A.rows B.rows (by positivity)
  anti _ _ _ := (T.P n).colG_antitone _ _ _ _ _ A.rows B.rows (by positivity) (by gcongr)
  tail := by
    intro r u hr hu h
    exact (T.P n).colG_zero _ _ _ _ _ A.rows B.rows (by positivity) (fun i => by cash [ha.1 r hr i, hr.1])

theorem pair_good {C D : ℝ} (ha : A.Fits C) (hb : B.Fits D) :
    Good v.1 1 (max C D) (A.pair B) := by
  have l := A.good B ha
  have s := B.good A hb
  exact {
    cont h := (l.cont h).add (s.cont h)
    off r u := by rw [pair, l.off r u, s.off r u, add_zero]
    nonneg r u := add_nonneg (l.nonneg r u) (s.nonneg r u)
    anti r u h := add_le_add (l.anti r u h) (s.anti r u h)
    tail r u h := by
      rw [pair, l.tail r u (max_lt_iff.mp h).1, s.tail r u (max_lt_iff.mp h).2, add_zero]
  }

omit [RowFacts] in
theorem depth_int (d : ℕ+) (i) :
    IntegrableOn (fun q => A.f (freq d q) i) (shellAt v.1 1 d) (Λ Plane) :=
  integrable_freq zero_lt_one ((continuous_apply i).comp A.cont)

theorem charge [Timbre] [Chime.API] [RunFacts] [CourierAPI]
    {d : ℕ+} {H : ℝ} (hH : 0 < H)
    {z y : Pouch v.1 (ticker v.1 X k n)}
    (hz : A.Shows d z) (hy : B.Shows d y) :
    Charged 1 n d H (A.pair B) z y := by
  have sh := shellAt_shell (p := v.1) (d := d) zero_lt_one
  refine charge_center zero_lt_one hH (width_log ..) A.b_cont B.b_cont (hz _) (hy _)
    (CourierAPI.integrableOn_col2 sh _ (n.val * k) A.row B.row (A.depth_int d) (B.depth_int d)
      (sh.integrableOn_inner (0 - wall H))) ?_ ?_
  · let := (ticker v.1 X k n).fin
    have := (ticker v.1 X k n).ne
    refine fun M => CourierAPI.cost_cartRows₂ sh _ _ _ M _ ?_ A.rows B.rows (A.depth_int d) (B.depth_int d)
    have e := funext fun a : ticker v.1 X k n => funext (cast_lift a)
    exact e.symm ▸ Function.bijective_id
  · intro r u z _ _ h
    have sn t : (Scene.xy ((d:ℝ)*r) t).snd = (t:ℝ) := rfl
    rw [freq_xy, freq_xy, zero_sub, inner_neg_left, inner_neg_left, inner_wall, inner_wall,
      sn, sn, neg_neg, neg_neg, mul_neg, h, col2_symm _ _ _ _ _ _ A.rows B.rows (-(n * |r| * u)), neg_neg]
    unfold b width pair G colG
    ring

end Sheet

/-! ## Uniform comparison -/
section lip
open RingPrism
variable [RowFacts] (P : RingPrism p)
  {I α β : Type} [Finite I] [Finite α] [Finite β]
  {k : ℕ} {r : α → P.Row (I → P.R)} {s : β → P.Row (I → P.R)}

private theorem col_lip (h : P.RowsBound r k)
    {d g : α → ℝ} {w : ℝ} (hw : 0 ≤ w) (e : ∀ i, |d i - g i| ≤ w) :
    |P.col r d - P.col r g| ≤ (Nat.card I * (k : ℝ)) * w := by
  have one (d g : α → ℝ) (e : ∀ i, d i ≤ g i + w) :
      P.col r d ≤ P.col r g + (Nat.card I * (k : ℝ)) * w := by
    rw [←col_shift P _ _ _ h hw]
    exact (P.col_mono _ _ _ fun i => max_le_max (e i) le_rfl).trans (P.col_le_elim ..)
  cash only [one d g (fun i => by cash [e i]), one g d (fun i => by cash [e i])]

private theorem G_lip (hr : P.RowsBound r k) (hs : P.RowsBound s k)
    {a a' : α → ℝ} {b b' : β → ℝ} {u v w : ℝ} (hw : 0 ≤ w)
    (ea : ∀ i, |a i - a' i| ≤ w) (eb : ∀ i, |b i - b' i| ≤ w) (e : |u-v| ≤ w) :
    |P.colG k r a s b u - P.colG k r a' s b' v| ≤
      (Nat.card I * (k : ℝ)) * (3*w) := by
  apply (abs_sub_le _ (P.colG k r a s b v) _).trans
  apply (add_le_add_left ((P.colG_lip _ _ _ _ _ hr hs _ _).trans
    (mul_le_mul_of_nonneg_left e (by positivity))) _).trans
  have h : |P.col2 k r a s b v - P.col2 k r a' s b' v| ≤ (Nat.card I * (k : ℝ)) * w := by
    apply col_lip P _ hw
    · rintro (i|j|j)
      · exact ea i
      · simpa using eb j
      · simpa using hw
    · rintro (i|j|j)
      · exact hr i
      · exact hs j
      · exact le_rfl
  unfold colG
  cash only [h, col_lip P hs hw eb]

end lip

/-- Duration depth is correct up to o(n) throughout each cell. -/
theorem duration (T : Tower v) {u : ℝ} (hu : 0 ≤ u) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in divF, ∀ c : Cell n, ∀ r ∈ box v.1 c,
      |n * r * u - T.d u n c * (T.P n).μ| ≤ n * ε := by
  have e : Tendsto (fun n => Cell.width v.1 n * u) divF (𝓝 0) := by
    simpa using (Cell.tendsto_width v.1).mul_const u
  filter_upwards [T.d_approx u hu (ε/2) (by positivity),
    e.eventually (ge_mem_nhds (half_pos hε))] with n g h c r hr
  change Cell.width v.1 n * u ≤ ε/2 at h
  rw [←c.right_sub_left] at h
  have w := mul_le_mul_of_nonneg_right
    (sub_le_sub_right hr.2.le (c.left v.1)) hu
  have gap : |n * r * u - n * c.left v.1 * u| ≤ n * (ε/2) := by
    rw [← sub_mul, ← mul_sub, mul_assoc,
      abs_of_nonneg (mul_nonneg (by positivity) (mul_nonneg (sub_nonneg.mpr hr.1) hu))]
    exact mul_le_mul_of_nonneg_left (w.trans h) (by positivity)
  apply (abs_sub_le _ _ _).trans
  exact (add_le_add gap (le_trans (abs_sub_comm ..).le (g c))).trans
    (by rw [← mul_add, add_halves])

/-! ## Integration of cell approximations -/

/-- DCT variant for errors controlled by rich sets. Use a countably
generated coarsening. -/
private theorem dct {S : Set ℝ} (hs : MeasurableSet S) (hm : rayLaw S < ⊤)
    {f : ℕ+ → ℝ → ℝ} (hf : ∀ n, AEStronglyMeasurable (f n) (rayLaw.restrict S))
    {C : ℝ} (h : ∀ᶠ n in divF, ∀ r ∈ S, |f n r| ≤ C)
    {W} (g : Rich W)
    (e : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in divF, ∀ r ∈ S, W n r → |f n r| ≤ ε) :
    Tendsto (fun n => ∫ r in S, f n r ∂rayLaw) divF (𝓝 0) := by
  obtain ⟨u, _, hu, ht⟩ := exists_seq_strictAnti_tendsto' (zero_lt_one' ℝ)
  let l := atTop ⊓ principal {n | ∀ r ∈ S, |f n r| ≤ C} ⊓
    ⨅ i, principal {n | ∀ r ∈ S, W n r → |f n r| ≤ u i}
  have le : divF ≤ l :=
    le_inf (le_inf divF_le_atTop (le_principal_iff.mpr h))
      (le_iInf fun i => le_principal_iff.mpr (e _ (hu i).1))
  rw [← show (∫ _ in S, (0:ℝ) ∂rayLaw) = 0 by simp]
  apply Tendsto.mono_left _ le
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => C) (.of_forall hf)
  · have j : ∀ᶠ n in l, ∀ r ∈ S, |f n r| ≤ C := le_principal_iff.mp (inf_le_left.trans inf_le_right)
    exact j.mono fun _ hn => (ae_restrict_mem hs).mono fun _ hr => (Real.norm_eq_abs _).trans_le (hn _ hr)
  · exact integrableOn_const hm.ne
  · filter_upwards [ae_restrict_mem hs, ae_restrict_of_ae g] with r hr gr
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨i, hi⟩ := (ht.eventually (gt_mem_nhds hε)).exists
    have j : ∀ᶠ n in l, ∀ r ∈ S, W n r → |f n r| ≤ u i :=
      le_principal_iff.mp (inf_le_right.trans (iInf_le _ i))
    filter_upwards [j, gr.filter_mono (inf_le_left.trans inf_le_left)] with n hn wn
    simpa [Real.dist_eq] using (hn r hr wn).trans_lt hi

private def stairs (p : Nat.Primes) (a : Cell n → ℝ) (r : ℝ) :=
  ∑ c, (box p c).indicator (fun _ => a c) r

private theorem stairs_here (a : Cell n → ℝ) {r c} (hr : r ∈ box p c) :
    stairs p a r = a c := by
  rw [stairs, Finset.sum_eq_single_of_mem c (Finset.mem_univ _), indicator_of_mem hr]
  exact fun _ _ ne => indicator_of_notMem (disjoint_left.mp (Cell.pairwise_Ico p n ne.symm) hr) _

private theorem stairs_integrable (p : Nat.Primes) (a : Cell n → ℝ) :
    IntegrableOn (stairs p a) (band p 1) rayLaw := by
  unfold stairs
  refine integrable_finsetSum _ fun _ _ => Integrable.indicator
    (integrableOn_const (rayLaw_Ioo_lt_top zero_lt_one).ne) measurableSet_Ico

private theorem stairs_integral (p : Nat.Primes) (a : Cell n → ℝ) :
    ∫ r in band p 1, stairs p a r ∂rayLaw = ∑ c, c.wt p * a c := by
  unfold stairs
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl (fun c _ => ?_)
    rw [band, mul_one, ←integral_Ico_eq_integral_Ioo, setIntegral_indicator measurableSet_Ico,
      inter_eq_self_of_subset_right (Cell.Ico_subset ..), integral_Ico_eq_integral_Ioo, setIntegral_const,
      rayLaw_real_Ioo (c.left_pos p) (c.left_lt_right p).le, smul_eq_mul, Cell.wt, one_div, one_div]
  · exact fun _ _ => Integrable.indicator (integrableOn_const (rayLaw_Ioo_lt_top zero_lt_one).ne)
      measurableSet_Ico

theorem in_box (n : ℕ+) {r} (hr : r ∈ band p 1) : ∃ c : Cell n, r ∈ box p c := by
  rw [band, mul_one] at hr
  rw [←mem_iUnion, Cell.iUnion_Ico]
  exact ⟨hr.1.le, hr.2⟩

private theorem error_factor (X : Coord s) (k : ℕ) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ n in divF,
      ∀ t : ℝ, 0 ≤ t →
      width X k n * (3 * (n * t)) / ((n:ℝ)^2 * s.M n) ≤ L * t := by
  refine ⟨X.mult * k * 3 + 1, by have := X.mult_nonneg; positivity, ?_⟩
  filter_upwards [((X.tendsto_mult.mul_const (k:ℝ)).mul_const 3).eventually
    (ge_mem_nhds (lt_add_one _))] with n hn t ht
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hn ht)
  apply le_of_eq
  rw [width, Nat.card_eq_fintype_card, Nat.cast_mul]
  field_simp

/-! ## Identification of limit -/

namespace Sheet

open RingPrism
variable [RowFacts] (A B : Sheet T X k n)

private def target (u : ℝ) (c : Cell n) :=
  (T.P n).colG (n.val*k) A.row (A.val c) B.row (B.val c) (T.d u n c * (T.P n).μ)

private theorem target_eq (u : ℝ) (c : Cell n) (h : (T.P n).pSub (n.val * k) ≤ A.kernel c) :
    A.target B u c =
      (T.P n).dlen ((T.P n).liftSub (n.val*k) (T.d u n c) (B.kernel c)) (A.kernel c) := by
  rw [←dlen_sup_left, liftSub, sup_assoc, sup_eq_right.mpr h, dlen_sup_left]
  exact ((T.P n).colG_discrete _ _ (A.dep c) _ (B.dep c) A.rows B.rows _).2.symm

private def err (u r : ℝ) :=
  (A.G B r u - stairs v.1 (A.target B u) r) / ((n:ℝ)^2 * s.M n)

private theorem err_bound {t : ℝ} (ht : 0 ≤ t) {u r c} (hr : r ∈ box v.1 c)
    (hw : |n * r * u - T.d u n c * (T.P n).μ| ≤ n * t)
    (ha : ∀ i, |A.f r i - A.val c i| ≤ n * t)
    (hb : ∀ i, |B.f r i - B.val c i| ≤ n * t) :
    |A.err B u r| ≤ width X k n * (3 * (n * t)) / ((n:ℝ)^2 * s.M n) := by
  rw [err, stairs_here _ hr, abs_div, abs_of_pos (by positivity : (0:ℝ)< n^2 * s.M n),
      G, abs_of_pos ((c.left_pos v.1).trans_le hr.1)]
  exact div_le_div_of_nonneg_right
    (G_lip (T.P n) A.rows B.rows (by positivity) ha hb hw) (by positivity)

omit [RowFacts] in
theorem Fits.diff {C t : ℝ} (h : A.Fits C) (ht : 2*C ≤ t) {r} (hr : r ∈ band v.1 1)
    (c : Cell n) (i) : |A.f r i - A.val c i| ≤ n * t := by
  have : 0 ≤ A.val c i := by unfold val; have := (T.P n).μ_pos; positivity
  cash [h.1 r hr i, h.2 c i]

end Sheet

variable [RingPrism.RowFacts]
variable {A B : Draft T X k} {U V : T.Lat X k}

private theorem err_small (ha : A.Models U) (hb : B.Models V) {u : ℝ} (hu : 0 ≤ u) :
    Tendsto (fun n => ∫ r in band v.1 1, (A n).err (B n) u r ∂rayLaw) divF (𝓝 0) := by
  obtain ⟨L, hL, rate⟩ := error_factor X k
  obtain ⟨C, hC, ac⟩ := ha.fits
  obtain ⟨D, hD, bc⟩ := hb.fits
  let R := 2 * max C D + 1
  have hR : 0 < R := by unfold R; positivity
  obtain ⟨_, wa, ea⟩ := ha.close
  obtain ⟨_, wb, eb⟩ := hb.close
  refine dct measurableSet_Ioo (rayLaw_Ioo_lt_top zero_lt_one) ?_ (C := L*R) ?_ (wa.and wb) ?_
  · intro n
    exact (((integrable_ray zero_lt_one ((A n).G_cont (B n) u) _).sub (stairs_integrable ..)).div_const
      _).aestronglyMeasurable
  · filter_upwards [ac, bc, rate, duration T hu hR] with n a b l w r hr
    obtain ⟨c,h⟩ := in_box n hr
    exact ((A n).err_bound (B n) hR.le h (w c r h)
      (a.diff _ (by cash) hr c) (b.diff _ (by cash) hr c)).trans (l R hR.le)
  · intro ε he
    have e : 0 < ε/L := by positivity
    filter_upwards [ea _ e, eb _ e, rate, duration T hu e] with n a b l w r hr g
    obtain ⟨c,h⟩ := in_box n hr
    exact ((A n).err_bound (B n) e.le h (w c r h)
      (a c r h g.1) (b c r h g.2)).trans ((l _ e.le).trans (by cash only [hL]))

variable [LatFacts]

theorem tendsto_J (ha : A.Models U) (hb : B.Models V) {u : ℝ} (hu : 0 ≤ u) :
    Tendsto (fun n => J v.1 1 ((A n).G (B n)) u / ((n:ℝ)^2 * s.M n)) divF
      (𝓝 ((V.shift u).dlen U)) := by
  have t := (err_small ha hb hu).add ((V.shift u).tendsto_dlen U)
  rw [zero_add] at t
  apply t.congr'
  filter_upwards [ha.kernel, hb.kernel, V.eventually_shift u, U.eventually_pSub] with n a b sh p
  unfold Sheet.err J Tower.Lat.dlenSeq
  rw [integral_div, integral_sub (integrable_ray zero_lt_one ((A n).G_cont (B n) u) _)
      (stairs_integrable ..), stairs_integral, ← add_div]
  have eq c : (A n).target (B n) u c =
      (T.P n).dlen ((V.shift u).app n c) (U.app n c) := by
    rw [sh c, (A n).target_eq, a, b]
    rw [a]
    exact p c
  simp_rw [eq, sub_add_cancel]

theorem Rep.energy [Timbre] [Chime.API] [Rot.InvariantPF] [RunFacts] [CourierAPI]
    {x y : Note v.1 (ticker v.1 X k)} (hx : Rep U x) (hy : Rep V y) :
    Note.Energy s x y (U.dsq V) := by
  obtain ⟨A,ha,ax⟩ := hx
  obtain ⟨B,hb,by'⟩ := hy
  obtain ⟨C, _, ac⟩ := ha.fits
  obtain ⟨D, _, bc⟩ := hb.fits
  rw [U.dsq_comm]
  refine Tent.energy v zero_lt_one
    ((ac.and bc).mono fun n h => (A n).pair_good (B n) h.1 h.2)
    ((ax.shows.and by'.shows).mono fun n h d _ he => (A n).charge (B n) he (h.1 d) (h.2 d))
    ((V.continuous_dlen_shift U).add (U.continuous_dlen_shift V)) (fun u hu => ?_)
  refine ((tendsto_J ha hb hu).add (tendsto_J hb ha hu)).congr fun n => ?_
  unfold J Sheet.pair
  rw [integral_add (integrable_ray zero_lt_one ((A n).G_cont (B n) u) _)
    (integrable_ray zero_lt_one ((B n).G_cont (A n) u) _), add_div]

end OAI.NumberTheory.BSD.C02.Tent

/-! ## Existence of representatives from tents -/
namespace OAI.NumberTheory.BSD.C02.Tent
open RankCircuits Momentum Plane
open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology

variable {s : Scale} {K : NF} {v : K.Pl}
variable {T : Tower v} {X : Coord s} {k : ℕ} {n : ℕ+}

/-- Sheets of tent profiles can be rendered by actual tensors. -/
structure Sheet.Tents (A : Sheet T X k n) : Prop where
  tent (i) : IsTent ((n:ℝ)^10) (A.f · i)
  supp (i r) : r ∉ band v.1 1 → A.f r i = 0

theorem Sheet.Tents.show_all [Timbre] [RunFacts] [Synthesis] {A : Sheet T X k n}
    (h : A.Tents) (d : ℕ+) :
    ∃ z, Pouch.Fits z ((n:ℝ)^40) ∧ A.Shows d z := by
  obtain ⟨z,f,c⟩ := caption_digits (A := ticker v.1 X k n) lift_injective
    (fun i a => (T.P n).map ((A.row i).y (fun j => (lift a j : T.R n))))
    (fun i => (A.row i).k) (B := (n:ℝ)^10 / d) (by positivity)
    (fun i => (h.tent i).comp_div (by positivity)) (stipend v.1 1 d A.b)
  refine ⟨z, f.mono ?_, fun x => ?_⟩
  · exact (div_le_self (by positivity) (by exact_mod_cast d.pos)).trans
      (pow_le_pow_right₀ (by exact_mod_cast n.pos) (by decide))
  · have e i : (shellAt v.1 1 d).indicator (fun q => A.f (freq d q) i) =
          fun q => A.f (freq d q) i := by
      apply indicator_eq_self.2
      intro q hq
      have j : freq d q ∈ band v.1 1 := by
        by_contra hn; exact hq (h.supp i _ hn)
      show |freq d q| ∈ band v.1 1
      rwa [abs_of_pos (zero_lt_one.trans j.1)]
    simp_rw [Sheet.cart, RingPrism.cartRows, e]
    exact c x

theorem Draft.render [Timbre] [RunFacts] [Synthesis]
    (A : Draft T X k) (h : ∀ n, (A n).Tents) :
    ∃ z, A.Render z := by
  choose z f c using (fun n => (h n).show_all)
  exact ⟨z, {
    fits := {
      free n d := (f n d).free
      holds n d := (f n d).holds
      small := ⟨1, .of_forall fun n d t s hs => by rw [one_mul]; exact (f n d).radius t hs⟩
    }
    shows := .of_forall c
  }⟩

/-! ## Anchors -/

variable (T X k) {h : ℝ} (hh : 0 ≤ h)

theorem rect_eq [BoxFacts] (h : ℝ) (n) (c) :
    T.rect X k h n c = (T.P n).rowKer ((T.P n).unitRows (n.val*k)) (fun _ => T.d h n c) := by
  ext
  rw [RingPrism.mem_rowKer, Tower.rect, RingPrism.mem_liftSub_top]
  rfl

def depth (h : ℝ) (c : Cell n) : ℝ := T.d h n c * (T.P n).μ

theorem depth_nonneg (h : ℝ) (c : Cell n) : 0 ≤ depth T h c :=
  mul_nonneg (by positivity) (T.P n).μ_pos.le

def topDepth (p : Nat.Primes) (h : ℝ) : ℝ := p.val * h

include hh

theorem topDepth_nonneg (p : Nat.Primes) : 0 ≤ topDepth p h := by unfold topDepth; positivity

theorem depth_bound :
    ∀ᶠ n in divF, ∀ c : Cell n, depth T h c ≤ n * topDepth v.1 h := by
  obtain rfl|hh := hh.eq_or_lt
  · simp [depth, topDepth]
  filter_upwards [T.d_short h hh 0] with n hn c
  unfold depth topDepth
  cash [hn c, (c.left_mem v.1).2]

def anchorDraft (hh : 0 ≤ h) : Draft T X k := fun n => {
  ι := X n
  row := (T.P n).unitRows (n.val*k)
  prec _ := rfl
  f := fun r _ => n * r * h
  cont := by fun_prop
  off hr _ := by cash
  dep := fun c _ => T.d h n c
}

theorem anchor_models [BoxFacts] :
    (anchorDraft T X k hh).Models (T.anchor X k h) where
  fits := by
    refine ⟨_, topDepth_nonneg hh v.1, ?_⟩
    filter_upwards [depth_bound T hh] with n hn
    refine ⟨fun r hr _ => ?_, fun c _ => hn c⟩
    change |n * r * h| ≤ n * (v.1.val * h)
    cash [hr.1, hr.2]
  kernel := by
    filter_upwards [T.eventually_anchor X k h] with n hn c
    rw [hn, rect_eq]
    rfl
  close := ⟨fun _ _ => True, .of_forall (fun _ => .of_forall fun _ => trivial),
    fun _ e => (duration T hh e).mono fun _ a c r hr _ _ => a c r hr⟩

theorem anchor_b [RingPrism.RowFacts] :
    (anchorDraft T X k hh n).b = Staff.b v.1 n (ticker v.1 X k n) h := by
  ext r
  have w : Staff.load v.1 (ticker v.1 X k n) = width X k n := by
    apply (mul_left_inj' (log_pos v.1).ne').mp
    rw [Staff.width, width_log]
  rw [Staff.b, w, Sheet.b]
  apply (RingPrism.col_unitRows _ _ (n*r*h)).trans
  change width X k n * _ = _
  congr 1
  simp only [posPart_def]
  cash

variable [Timbre] [RunFacts] [CourierAPI]

theorem anchor_cart (d : ℕ+) (x) :
    ((anchorDraft T X k hh n).cart d x).Equiv
      (hold v.1 x id + hold v.1 (vert (n*h/d) + x) id) := by
  have e :
      (fun q => (anchorDraft T X k hh n).f (freq d q)) =
        fun q _ => ⟪vert (n*h/d) + x - x, q⟫ := by
    funext q i
    change n * (q.fst / d) * h = _
    rw [add_sub_cancel_right, inner_vert]
    ring
  let := (ticker v.1 X k n).fin
  have := (ticker v.1 X k n).ne
  rw [Sheet.cart, e]
  refine (CourierAPI.copyRows (shellAt_shell zero_lt_one) _ _ (T.P n) lift (n.val*k)).trans
    ((Cart.hold_id lift_injective).add (Cart.hold_id ?_))
  intro a b g
  funext i
  rw [←cast_lift a i, ←cast_lift b i]
  exact congrFun g i

variable [RingPrism.RowFacts] [BoxFacts]

theorem rep_staff : Rep (T.anchor X k h) (Note.staff _ _ h) := by
  refine ⟨_, anchor_models T X k hh, Note.fits_staff .., .of_forall fun n d x => ?_⟩
  rw [anchor_b, Staff.stipend_b _ _ _ _ hh]
  exact (caption_staff ..).congr (anchor_cart T X k hh d x).symm

omit hh

theorem rep_origin : Rep (T.anchor X k 0) (Note.origin _ _) := by
  refine ⟨_, anchor_models T X k le_rfl, Note.fits_origin .., .of_forall fun n d x => ?_⟩
  have e := anchor_cart (n:=n) T X k le_rfl d x
  rw [anchor_b, Staff.stipend_b _ _ _ _ le_rfl]
  simp only [mul_zero, zero_div, map_zero, zero_add, neg_zero, Cart.add_self] at e ⊢
  exact (caption_origin ..).congr e.symm

variable [Chime.API] [Rot.InvariantPF] [LatFacts] {T X k}

/-- Self and origin energies for any representative. -/
theorem Rep.funded {U : T.Lat X k} {z} (hz : Rep U z) :
    z.Funded s (U.dsq (T.anchor X k 0)) where
  fits := let ⟨_,_,r⟩ := hz; r.fits
  self := U.dsq_self ▸ hz.energy hz
  left := hz.energy (rep_origin ..)
  right := by rw [U.dsq_comm]; exact (rep_origin ..).energy hz

end OAI.NumberTheory.BSD.C02.Tent
