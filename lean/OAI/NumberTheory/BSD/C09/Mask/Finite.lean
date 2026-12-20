module

public import OAI.NumberTheory.BSD.C09.Mask.Hardening
public import OAI.NumberTheory.BSD.C09.Mask.Probe
import OAI.NumberTheory.BSD.Cat.Grid.CutFlat

/-!
# Finite-mesh estimate

With a stamp profile per cell, read a test against the provisional masks.
This estimates a soft pressure.

* For tests with finite-degree cuts (even arbitrary coefficient objects),
  it estimates pressure on the opposite arm section for late translations,
  with degrees scaled by the reciprocal frequency.
* For clear tests it estimates pressure on the untranslated opposite section.

The error bounds are the same in both cases. They depend only on rank and
the center width (though "late enough" can depend on everything).
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C09.Mask

open HeckeWeil.AR ShaFiniteness Stage Obj Filter Topology

variable {G : PhaseGroup}

structure Stamp (D : Cost G) (s : Cell → Profile G) : Prop where
  reg (c) : D.Regular (s c)
  comass (c) : (s c).comass = c.h
  mass (c) : (s c).mass ≤ (c.h:ℝ)^2
  h (c) : D.h (s c) 1 ≤ c.h + (c.h:ℝ)^2

lemma Cell.h_pos (c : Cell) : 0 < (c.h:ℝ) := c.pos

private lemma exists_freq {x : ℝ} (h : 0 < x) : ∃ z : Z G, z.freq = x :=
  ⟨Z.e (Real.log x), by rw [Z.freq_e, Real.exp_log h]⟩

private lemma small_freq (a b ε : ℝ) (h : 0 < ε) :
    ∃ z : Z G, z.freq * a ≤ ε ∧ z.freq * b ≤ ε := by
  let d := max (max a b) 1
  have hd : 0 < d := lt_of_lt_of_le zero_lt_one (le_max_right ..)
  obtain ⟨z,hz⟩ := exists_freq (G:=G) (div_pos h hd)
  have step (x) (hx : x ≤ d) : z.freq * x ≤ ε :=
    (mul_le_mul_of_nonneg_left hx z.freq_nonneg).trans (by rw [hz, div_mul_cancel₀ _ hd.ne'])
  exact ⟨z,step a (le_max_of_le_left (le_max_left ..)),
    step b (le_max_of_le_left (le_max_right ..))⟩

private lemma exists_mass {D : Cost G} (g : D.Good) {h : ℝ} (hh : 0 < h) :
    ∃ P, D.Regular P ∧ P.mass = h := by
  obtain ⟨P,hP,_,hp⟩ := g.thin 1 zero_lt_one
  obtain ⟨z,hz⟩ := exists_freq (G:=G) (div_pos hh hp)
  exact ⟨_, g.regular_star (g.regular_tr (g.regular_star hP) z), by
    rw [Profile.mass_star, Profile.comass_tr, Profile.comass_star, hz,
      div_mul_cancel₀ _ hp.ne']⟩

private lemma exists_mark {D : Cost G} (g : D.Good) {h : ℝ} (hh : 0 < h) :
    ∃ P, D.Regular P ∧ P.comass = h ∧ P.mass ≤ h^2 ∧ D.h P 1 ≤ h+h^2 := by
  obtain ⟨Q,hQ,hq⟩ := exists_mass g hh
  obtain ⟨z,hz,hp⟩ := small_freq (G:=G) Q.comass (D.price Q) (min 1 (h^2)) (by positivity)
  let P := star (Q.tr z)
  have hP : D.Regular P := g.regular_star (g.regular_tr hQ z)
  have hc : P.comass = h := by simp [P,hq]
  have hm : P.mass ≤ min 1 (h^2) := by simpa [P] using hz
  refine ⟨P,hP,hc,(le_min_iff.mp hm).2,?_⟩
  have hf : D.price P ≤ h^2 := by
    rw [show P = star (Q.tr z) from rfl, g.price_star (g.regular_tr hQ z).lsc, g.price_tr hQ]
    exact (le_min_iff.mp hp).2
  have hl := g.h_sub_le_price hP (le_min_iff.mp hm).1
  rw [hc,one_mul] at hl
  exact (sub_le_iff_le_add'.mp (hl.trans hf))

lemma exists_stamp {D : Cost G} (g : D.Good) : ∃ s, Stamp D s := by
  choose s hr hc hm hh using fun c : Cell => exists_mark g c.h_pos
  exact ⟨s,hr,hc,hm,hh⟩

/-! ## Two modes for estimates -/

def scan (G : PhaseGroup) (now : Prop) : Filter (Z G) :=
  open Classical in if now then pure 1 else Filter.comap Z.freq atTop

lemma scan_now : scan G True = pure 1 := ite_eq_left trivial

lemma scan_late : scan G False = Filter.comap Z.freq atTop := ite_eq_right not_false

private theorem scan_small {now : Prop} {b : ℝ} (hb : 0 < b)
    (x : ℝ) (hx : now → x = 0) :
    ∀ᶠ z in scan G now, z.freq⁻¹ * x ≤ b := by
  unfold scan
  split
  · rename_i h; simp [hx h,hb.le]
  · filter_upwards [(tendsto_comap (f:=Z.freq (G:=G))).eventually (eventually_ge_atTop (x/b))] with z hz
    exact (inv_mul_le_iff₀ z.freq_pos).mpr ((div_le_iff₀ hb).mp hz)

instance scan_neBot (now) : (scan G now).NeBot := by
  unfold scan
  split
  · infer_instance
  · refine Filter.comap_neBot_iff.mpr ?_
    intro s hs
    obtain ⟨x,hx⟩ := mem_atTop_sets.mp hs
    obtain ⟨z,hz⟩ := exists_freq (G:=G) (show 0 < max x 1 by positivity)
    exact ⟨z,hx _ (by rw [hz]; exact le_max_left ..)⟩

variable {A : AC} {B : A.Bundle}

def lateD (B : A.Bundle) (z : Z G) : Degree B.Cut := B.D.scale z.freq⁻¹

private lemma lateD_d (z : Z G) (X : B.Cut) :
    (lateD B z).d X = z.freq⁻¹ * B.price X :=
  B.D.d_scale (inv_nonneg.mpr z.freq_nonneg) _

lemma lateD_now (B : A.Bundle) : lateD B (1 : Z G) = B.D :=
  Degree.ext _ _ (fun _ => Iff.rfl) (fun x _ => by rw [lateD_d, Z.freq_one,
    inv_one, one_mul, B.d_D])

private lemma lateD_callOn (z : Z G) (X : B.Cut) (w : ℝ) :
    (lateD B z).callOn X (-w) = B.D.callOn X (-(w*z.freq)) / z.freq := by
  have h := B.D.pressureBetween_scale B.D.reg_bot (bot_le (a:=X))
    (inv_nonneg.mpr z.freq_nonneg) (w*z.freq) 0
  rw [show z.freq⁻¹ * (w*z.freq) = w by rw [mul_comm w, inv_mul_cancel_left₀ z.freq_ne],
    Penalty.zero_scale, Degree.pressureBetween_zero, Degree.pressureBetween_zero] at h
  rwa [div_eq_inv_mul]

structure Nice (now : Prop) (B : A.Bundle) (X : B.Cut) : Prop where
  good : B.Good X
  clear : now → B.Clear X

variable {now : Prop}

lemma nice_top (h : now → B.Neutral) : Nice now B ⊤ where
  good := B.good_top
  clear n := ⟨h n, by rw [B.deg_eq B.good_top, B.price_top, (h n).1, zero_mul]; rfl⟩

private lemma Nice.scan_bounds {X : B.Cut} (h : Nice now B X) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ z in scan G now, (lateD B z).call 0 ≤ b ∧ -(lateD B z).d X ≤ b := by
  have h0 : now → B.D.call 0 = 0 := fun n => (h.clear n).1.slopesLE
  have h1 : now → -B.price X = 0 := by
    intro n
    have hx := (h.clear n).2
    rw [B.deg_eq h.good] at hx
    exact neg_eq_zero.mpr (WithBot.coe_eq_coe.mp hx)
  filter_upwards [scan_small (G:=G) hb _ h0, scan_small (G:=G) hb _ h1] with z hz hz'
  rw [Degree.call, ← neg_zero (G:=ℝ), lateD_callOn,
    zero_mul, neg_zero, div_eq_inv_mul, lateD_d, ← mul_neg]
  exact ⟨hz,hz'⟩

variable [A.Tensor] {T : Kernel A G} {ι : Type}

namespace Test

variable (t : Test T B ι)

def opp (z : Z G) : B.Cut :=
  t.s.opp z t.p t.M

lemma opp_extend (c : Cell) (σ : Profile G) (z : Z G) :
    (t.extend c σ).opp z =
      (t.opp z ⊗ₛ ⊤) ⊓ (target c t.P).cross (T.K 1 (σ.tr z)) := by
  simp only [opp, extend, Spokes.opp, iInf_sum, Sum.elim_inl, Sum.elim_inr,
    Spokes.append_arm_inl, Spokes.append_arm_inr, Spokes.whisker_arm, Spokes.last_arm,
    iInf_const, Cut.inf_tens, tens_left_iInf, inf_assoc]

structure Valid (now : Prop) (t : Test T B ι) : Prop where
  reg : ∀ i, T.cost.Regular (t.p i)
  good : t.s.Good
  clear : now → t.s.Clear
  coeff : Nice now B t.M
  tags : ∀ x ∈ t.P, Nice now B x.2
  apart : t.P.Apart

lemma Valid.target_nice {t : Test T B ι} (v : t.Valid now) (c : Cell) :
    Nice now B (target c t.P) :=
  target_all c v.tags (nice_top fun n => (v.coeff.clear n).1)

omit [A.Tensor]

def press (p : Penalty B.Cut) (z : Z G) (w : ℝ) : ℝ :=
  (lateD B z).pressureBetween ⊥ (t.opp z) w p

def value (z : Z G) (w : ℝ) : ℝ := t.press t.P.penalty z w

lemma value_now (w : ℝ) :
    t.value 1 w = B.D.pressureBetween ⊥ (t.opp 1) w t.P.penalty := by
  rw [value, press, lateD_now]

lemma press_zero (z : Z G) (w : ℝ) :
    t.press 0 z w = B.D.callOn (t.opp z) (-(w*z.freq)) / z.freq := by
  rw [press, Degree.pressureBetween_zero, ← lateD_callOn]
  rfl

lemma smooth_press (p : Penalty B.Cut) (z : Z G) (w : ℝ) (n : ℕ) :
    Hardening.smooth n w (t.press p z) = (lateD B z).smoothPressure (t.opp z) n w p := rfl

lemma smooth_le (p : Penalty B.Cut) (z : Z G) (w : ℝ)
    {n : ℕ} (hn : 0 < n) {b : ℝ} (hb : B.rank ≤ b) :
    |t.press p z w - Hardening.smooth n w (t.press p z)| ≤ b / n :=
  ((lateD B z).smoothPressure_bound (t.opp z) hn w p).trans
    (div_le_div_of_nonneg_right hb (by positivity))

end Test

/-! ## Inputs from diagonal cost and star comparison

Packaged locally to decouple from implementations of the inputs.
-/

structure StarData (T : Kernel A G) : Prop where
  neutral : (T.tape 1).Neutral
  rank : (T.tape 1).rank = 1
  cost : T.cost.Good
  kernel (p) (h : T.cost.Regular p) :
    (T.tape 1).Good (T.K 1 p) ∧
    len (T.K 1 p) = max (1 - p.mass) 0 ∧
    -(T.tape 1).price (T.K 1 p) = T.cost.h p 1 ∧
    (T.tape 1).D.callOn (T.K 1 p) (-p.comass) = 0
  extend {B : A.Bundle} {ι : Type} [Finite ι] {now : Prop}
      {t : Test T B ι} (v : t.Valid now) (c : Cell) {p : Profile G}
      (h : T.cost.Regular p) : (t.extend c p).Valid now
  star {B : A.Bundle} {ι : Type} [Finite ι] {now : Prop}
      {t : Test T B ι} (v : t.Valid now) :
    (∀ z, B.Good (t.opp z)) ∧
    ∀ w, Tendsto (fun z => t.press 0 z w) (scan G now) (𝓝 (len (t.s.sec w t.p t.M)))

namespace StarData
variable (g : StarData T) {s : Cell → Profile G}
include g

private lemma thin (hs : Stamp T.cost s) (c : Cell) (z : Z G) :
    (lateD (T.tape 1) z).Thin (T.K 1 ((s c).tr z)) c.h := by
  obtain ⟨hr,hl,hd,hz⟩ := g.kernel _ (g.cost.regular_tr (hs.reg c) z)
  refine ⟨hr, ?_, ?_, ?_⟩
  · rw [hl, Profile.mass_tr]
    exact le_max_of_le_left (sub_le_sub_left (hs.mass c) _)
  · rw [lateD_d, ← mul_neg, hd, g.cost.h_tr (hs.reg c), inv_mul_cancel_left₀ z.freq_ne]
    exact hs.h c
  · rw [Profile.comass_tr, hs.comass, mul_comm] at hz
    rw [lateD_callOn, hz, zero_div]

variable [A.Ambient] [Hardening.API] [Finite ι] {t : Test T B ι} {b w : ℝ}

open Hardening

private lemma step (hs : Stamp T.cost s) (v : t.Valid now)
    {n : ℕ} (hn : 0 < n) {c : Cell} (hc : (c.h:ℝ) ≤ 1 / (n:ℝ)^2)
    (l : List Cell) (hb : 0 < b) (hr : B.rank ≤ b) (hw : w+1 ≤ b) :
    let u := t.extend c (s c)
    ∀ᶠ z in scan G now,
      |smooth n w (t.press (penalties (c::l) t.P) z) -
          smooth n w (u.press (penalties l u.P) z)| ≤ c.h * (K b / n) := by
  dsimp only
  have hx := v.target_nice c
  filter_upwards [hx.scan_bounds (G:=G) hb] with z hz
  rw [Test.smooth_press, Test.smooth_press, penalties_cons, Test.opp_extend]
  have hp : penalties l (t.extend c (s c)).P =
      (penalties l t.P).push (fun x => x ⊗ₛ ⊤) :=
    penalties_on l t.P (fun x => x ⊗ₛ (⊤ : (T.tape 1).Cut)) Cut.top_tens_top
  rw [hp]
  exact API.step _ (inv_pos.mpr z.freq_pos) g.neutral g.rank
    ((g.star v).1 z) hx.good (g.thin hs c z) hn c.h_pos.le hc hr hz.1 hz.2 hw

private lemma estimate (hs : Stamp T.cost s) (v : t.Valid now)
    {n : ℕ} (hn : 0 < n) (l : List Cell) (hl : ∀ c ∈ l, (c.h:ℝ) ≤ 1 / (n:ℝ)^2)
    (hb : 0 < b) (hr : B.rank ≤ b) (hw : w+1 ≤ b) :
    Estimate (scan G now) b n l w ((mesh T s l).read w t)
      (t.press (penalties l t.P)) := by
  induction l generalizing B ι with
  | nil =>
    rw [show mesh T s [] = .blank T from rfl, Dye.blank_read, penalties_nil]
    exact Estimate.nil hb hn (fun z => t.smooth_le 0 z w hn hr) ((g.star v).2 w)
  | cons c l ih =>
    rw [show mesh T s (c::l) = (mesh T s l).patch c (s c) from rfl,
      Dye.patch_read _ _ _ _ _ v.apart]
    obtain ⟨hc,hl'⟩ := List.forall_mem_cons.mp hl
    have hr' : (B ⊗ᵦ T.tape 1).rank ≤ b := by simpa [g.rank]
    exact Estimate.cons c (ih (g.extend v c (hs.reg c)) hl' hr')
      (g.step hs v hn hc l hb hr hw)

/-- Uniform finite-mesh estimate. -/
lemma approx (hs : Stamp T.cost s) (v : t.Valid now)
    {d : Plan} (hd : Exact d t.P)
    (hb : 0 < b) (hr : B.rank ≤ b) (hw : w+1 ≤ b) :
    ∀ᶠ z in scan G now,
      |(mesh T s d.cells).read w t - t.value z w| ≤ rate b * d.err := by
  apply Estimate.final _ hb.le (fun z => t.smooth_le _ z w d.pos hr)
  have h := g.estimate hs v d.pos d.cells d.small hb hr hw
  filter_upwards [h] with z hz
  rwa [Test.smooth_press, ← hd.smooth v.apart]

end StarData

abbrev net : Filter Index := ultra

def varying (T : Kernel A G) (s : Cell → Profile G) (i : Index) : Dye T :=
  mesh T s (plan i).cells

variable {C : AC} [C.Tensor] {S : Kernel C G} [A.Ambient] [C.Ambient]

/-- Two-mesh comparison. Geometric transfer supplies the inputs:
for the fixed post test on S, pre tests on T such that (1) varying-mesh
ranks tend to y, and (2) for each fixed mesh, ranks tend to its post
rank. Infer the desired post pressure. -/
lemma two_mesh [Hardening.API] [Finite ι]
    (gT : StarData T) (gS : StarData S) {s : Cell → Profile G}
    (sT : Stamp T.cost s) (sS : Stamp S.cost s)
    {X : Index → A.Bundle} {Y : C.Bundle}
    {u : Test S Y ι} (hu : u.Valid True)
    (t : (i : Index) → Test T (X i) ι)
    (hv : ∀ i, (t i).Valid False)
    (he : ∀ d, Exact d u.P → ∀ i, Exact d (t i).P)
    (hr : Tendsto (fun i => (X i).rank) net (𝓝 Y.rank))
    {w y : ℝ}
    (vary : Tendsto (fun i => (varying T s i).read w (t i)) net (𝓝 y))
    (fix : ∀ j, Tendsto (fun i => (varying T s j).read w (t i)) net
      (𝓝 ((varying S s j).read w u))) :
    y = u.value 1 w := by
  obtain ⟨b,hb⟩ := exists_gt (max (max 0 Y.rank) (w+1))
  obtain ⟨⟨hb,hY⟩,hw⟩ := (by simpa only [max_lt_iff] using hb : (_ ∧ _) ∧ _)
  have hX : ∀ᶠ i in net, (X i).rank ≤ b := hr.eventually (ge_mem_nhds hY)
  refine compare (scan G False) (rate b) _ (fun i z => (t i).value z w) vary ?_ ?_
  · filter_upwards [eventually_exact_tags u.P, hX] with i hi hx
    exact gT.approx sT (hv i) (he _ hi i) hb hx hw.le
  · filter_upwards [eventually_exact_tags u.P] with j hj
    refine ⟨_, _, ?_, fix j, ?_⟩
    · have h := gS.approx sS hu hj hb hY.le hw.le
      rw [scan_now, eventually_pure] at h
      exact h
    · filter_upwards [hX] with i hx
      exact gT.approx sT (hv i) (he _ hj i) hb hx hw.le

end OAI.NumberTheory.BSD.C09.Mask
