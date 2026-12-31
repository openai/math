module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Meridian.Long.Lattice

/-!
# Charts and jet bounds for the pillow

Away from the centers at ordinary scale, just use the stated regularity.
Near centers use polar structure; with steps scaled at the distance to
the center, jets are uniformly bounded in ordinary size. In particular
one has full polylogarithmic control away from inverse-polylogarithmic disks.
-/

open OAI.Analysis.AsymptoticField.StandardScale
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.Meridian.Long

open Analysis.AsymptoticField Set Filter
open scoped FastCol Topology

variable [Scale] {x y c : Plane}

/-! ### Consequences for the pillow -/

variable {p : Pillow}

namespace Pillow

def Depth (p : Pillow) (K : 𝓡) : Prop :=
  ∀ x, cmag x ≤ 1 / 2 → x ≠ 0 →
    1 - rsq (p.proj x) ≤ K * rsq x ∧ rsq x ≤ K * (1 - rsq (p.proj x))

lemma Global.depth_large (hp : p.Global) : ∃ C, Limited C ∧ ∀ K, C ≤ K → p.Depth K := by
  obtain ⟨C, l, h⟩ := hp.depth_bound
  refine ⟨C, l, fun _ k x r n => ?_⟩
  obtain ⟨a, b⟩ := h x r n
  have d : ¬ Deck x := fun t => n (t.eq_zero (r.trans_lt (by norm_num)))
  exact ⟨a.trans (mul_le_mul_of_nonneg_right k (rsq_nonneg _)),
    b.trans (mul_le_mul_of_nonneg_right k (sub_nonneg.mpr (hp.inside d).le))⟩

end Pillow

lemma Pillow.Good.depth (hp : p.Good) (hx : cmag x ≤ 1 / 2) (hne : x ≠ 0) :
    (1 - rsq (p.proj x)) ≼ₐ rsq x ∧ rsq x ≼ₐ (1 - rsq (p.proj x)) := by
  have d : ¬ Deck x := fun k => hne (k.eq_zero (hx.trans_lt (by norm_num)))
  obtain ⟨C, l, b⟩ := hp.depth_bound
  constructor <;> ptrop [l, b x hx hne, sub_pos.mpr (hp.inside d)]

lemma Pillow.Good.mark_depth (hp : p.Good) (i) :
    1 ≼ₐ (1 - rsq (p.mark i)) := by
  have hne : pin i ≠ 0 := fun e => not_deck_pin i (e.symm ▸ deck_zero)
  have h := hp.depth (cmag_pin i).le hne
  unfold Pillow.mark
  ptrop [h.2, cmag_pin i]

lemma Pillow.Global.mark_injective (hp : p.Global) : Function.Injective p.mark := by
  intro i j e
  have o : Orb (pin i) (pin j) := (hp.fiber (not_deck_pin i) (not_deck_pin j)).mp e
  exact Option.some.inj ((post_site (some i)).unique (o.site (post_site (some j))))

lemma Pillow.Good.depth_deck (hp : p.Good) (hx : ¬ Deck x) :
    ∃ k, Deck k ∧ rsq (x - k) ≼ₐ (1 - rsq (p.proj x)) := by
  obtain ⟨k, hk, h⟩ := deck_reduce x
  have hne : x - k ≠ 0 := sub_ne_zero.mpr fun e => hx (e.symm ▸ hk)
  have hd := (hp.depth h hne).2
  rw [← hp.deck (x - k) hk, sub_add_cancel] at hd
  exact ⟨_, hk, hd⟩

lemma Pillow.Good.depth_clear (hp : p.Good) (hx : Clear x) :
    1 ≼ₐ (1 - rsq (p.proj x)) := by
  obtain ⟨k, hk, h⟩ := hp.depth_deck (fun h => hx.not_center h.center)
  ctrop [h, sq_rad (x - k), hx k hk.center]

lemma Pillow.Good.proj_regularAt (hp : p.Good) (hx : ¬ Center x) :
    RegularAt p.proj x := hp.reg.regAt (eventually_noncenter hx)

/-! ### Parameters at centers -/

lemma double_neg (t z) : double t (-z) = double t z := by simp [double]
lemma double_zero (t) : double t 0 = 0 := by simp [double]

lemma double_smul (t z) {a : 𝓡} (h : a ≠ 0) : double t (a • z) = double t z := by
  rw [double, rsq_smul, cmul_smul_left, cmul_smul_right, smul_smul a, ← sq, smul_smul,
    mul_comm _ (rsq z), ← div_div, div_mul_cancel₀ _ (pow_ne_zero _ h)]
  rfl

lemma rsq_double {t z} (ht : 0 ≤ t) (hz : z ≠ 0) : rsq (double t z) = t := by
  rw [double, rsq_smul, div_pow, sq_csqrt ht, rsq_cmul, ← sq, div_mul_cancel₀]
  exact pow_ne_zero _ (rsq_pos.mpr hz).ne'

section
variable {v : Plane} {f : Plane → 𝓡} {g : Plane → Plane}

private lemma double_columns {df dg} (p : 0 < f x) (n : g x ≠ 0)
    (h : HasRegularDerivAlongAt x v f df) (i : HasRegularDerivAlongAt x v g dg) :
    let F := fun y => double (f y) (g y)
    let d := fderiv 𝓡 F x v
    2 * dot (F x) d = df ∧
    wedge (F x) d = 2 * f x * wedge (g x) dg / rsq (g x) := by
  intro F d
  have n' := (rsq_pos.mpr n).ne'
  let a := fun y => csqrt (f y) / rsq (g y)
  have s : HasRegularDerivAlongAt x v a (dirDerivWithin univ v a x) :=
    ⟨(h.reg.csqrt p).div (Asymptotic.RegAt.rsq i.reg) n', rfl⟩
  have q := s.smul (Asymptotic.CDAt.cmul i i)
  change HasRegularDerivAlongAt x v F _ at q
  constructor
  -- Dot (radial change) by differentiating squared radius.
  -- Wedge (angular change) cancels the derivative of the scale factor.
  · have e : (fun y => rsq (F y)) =ᶠ[𝓝 x] f := by
      filter_upwards [h.reg.diff.continuousAt.eventually (lt_mem_nhds p),
        i.reg.diff.continuousAt.eventually (eventually_ne_nhds n)] with y py ny
      exact rsq_double py.le ny
    have v' : HasRegularDerivAlongAt x v F d := ⟨q.reg, dirDerivWithin_univ ..⟩
    rw [← (Asymptotic.CDAt.rsq v').eqn, dirDerivWithin_univ,
      e.fderiv_eq, ← dirDerivWithin_univ, h.eqn]
  · change wedge (a x • cmul _ _) (fderiv _ _ _ _) = _
    rw [← dirDerivWithin_univ, q.eqn, wedge_smul_left, wedge_add_right, wedge_smul_right, wedge_self,
      mul_zero, zero_add,
      wedge_smul_right, wedge_add_right, cmul_comm dg, wedge_cmul]
    unfold a
    field_simp
    rw [sq_csqrt p.le]
    ring

/-- Polar Jacobian from squared-radius and direction functions, with angle doubling. -/
lemma jac_double {fx fy gx gy} (p : 0 < f x) (n : g x ≠ 0)
    (h : HasRegularDerivAlongAt x (1, 0) f fx) (k : HasRegularDerivAlongAt x (0, 1) f fy)
    (i : HasRegularDerivAlongAt x (1, 0) g gx) (j : HasRegularDerivAlongAt x (0, 1) g gy) :
    jac (fun y => double (f y) (g y)) x =
      (fx * wedge (g x) gy - fy * wedge (g x) gx) / rsq (g x) := by
  have key (z u v : Plane) :
      rsq z * wedge u v = dot z u * wedge z v - dot z v * wedge z u := by
    rw [← wedge_smul_left, ← dot_wedge_split, wedge_add_left,
      wedge_smul_left, wedge_smul_left, wedge_comm (perp z), wedge_perp, dot_comm v]
    ring
  obtain ⟨a, b⟩ := double_columns p n h i
  obtain ⟨c, d⟩ := double_columns p n k j
  apply mul_left_cancel₀ p.ne'
  rw [jac]
  nth_rw 1 [← rsq_double p.le n]
  rw [key, b, d, ← a, ← c]
  ring

end

section
variable {k : 𝓡}

lemma double_fiber {t} (ht : 0 < t) (he : rsq x = rsq y)
    (h : double t x = double t y) : x = y ∨ x = -y := by
  have H : cmul x x = cmul y y := by
    by_cases hz : rsq x = 0
    · rw [rsq_eq_zero.mp hz, rsq_eq_zero.mp (he.symm.trans hz)]
    rw [double, double, ← he] at h
    exact smul_right_injective _ (div_ne_zero (csqrt_pos.mpr ht).ne' hz) h
  have e : cmul (x - y) (x + y) = 0 := by simp [H, cmul_comm y x, add_comm]
  have n := congrArg rsq e
  rw [rsq_cmul] at n
  simpa [sub_eq_zero, add_eq_zero_iff_eq_neg] using n

lemma double_circ (t a) : double t (circ a) = csqrt t • circ (2 * a) := by
  rw [double, rsq_circ, div_one, two_mul, circ_add]

lemma mirror_ne (hx : x ≠ 0) : mirror x ≠ 0 :=
  fun e => hx (by rw [← mirror_mirror x, e, mirror_zero])

lemma rsq_brim (hx : x ≠ 0) (hr : k * rsq x ≤ 1) :
    rsq (brim k x) = 1 - k * rsq x :=
  rsq_double (sub_nonneg.mpr hr) (mirror_ne hx)

lemma brim_onto (hk : 0 < k) (hy : rsq y < 1) :
    ∃ x, k * rsq x = 1 - rsq y ∧ brim k x = y := by
  obtain ⟨t, -, ht⟩ := polar y
  have h := div_pos (sub_pos.mpr hy) hk
  let x := csqrt ((1 - rsq y) / k) • mirror (circ (t / 2))
  have e : k * rsq x = 1 - rsq y := by
    rw [rsq_smul, rsq_mirror, rsq_circ, mul_one, sq_csqrt h.le, mul_div_cancel₀ _ hk.ne']
  refine ⟨x, e, ?_⟩
  rw [brim, e, sub_sub_cancel, mirror_smul, mirror_mirror,
    double_smul _ _ (csqrt_pos.mpr h).ne', double_circ, mul_div_cancel₀ _ two_ne_zero]
  exact ht

lemma brim_reg (k) : RegularOn (brim k) {x | x ≠ 0 ∧ k * rsq x < 1} := by
  unfold brim double
  fun_prop (disch := first | exact fun _ h => sub_pos.mpr h.2 |
    exact fun _ h => (rsq_pos.mpr (mirror_ne h.1)).ne')

lemma jac_brim (hx : x ≠ 0) (hr : k * rsq x < 1) : jac (brim k) x = 2 * k := by
  unfold brim
  rw [jac_double (f := fun x => 1 - k * rsq x) (sub_pos.mpr hr) (mirror_ne hx)]
  all_goals try jets
  rw [rsq_mirror, div_eq_iff (rsq_pos.mpr hx).ne']
  simp [wedge, mirror, dot, rsq]
  ring

end

lemma bud_zero : bud 0 = 0 := double_zero _
lemma bud_neg (x) : bud (-x) = bud x := by simp [bud, double_neg]

lemma rsq_bud (x) : rsq (bud x) = rsq x :=
  if n : x = 0 then by simp [n, bud_zero] else rsq_double (rsq_nonneg x) n

lemma rad_bud (x) : rad (bud x) = rad x := congrArg csqrt (rsq_bud x)

lemma bud_onto : Function.Surjective bud := by
  intro y
  obtain ⟨t, -, e⟩ := polar y
  by_cases n : y = 0
  · exact ⟨0, bud_zero.trans n.symm⟩
  refine ⟨rad y • circ (t / 2), ?_⟩
  rw [bud, rsq_smul, rsq_circ, sq_rad, mul_one, double_smul _ _ (rad_pos.mpr n).ne',
    double_circ, mul_div_cancel₀ _ two_ne_zero]
  exact e

lemma bud_fiber (h : bud x = bud y) : x = y ∨ x = -y := by
  have e : rsq x = rsq y := by rw [← rsq_bud x, ← rsq_bud y, h]
  by_cases n : x = 0
  · simp [n] at e ⊢
    exact .inr (rsq_eq_zero.mp e.symm)
  exact double_fiber (rsq_pos.mpr n) e (by unfold bud at h; rwa [← e] at h)

lemma bud_smul {r : 𝓡} (h : 0 < r) (x) : bud (r • x) = r • bud x := by
  rw [bud, bud, double_smul _ _ h.ne', double, double, ← rad, rad_smul, abs_of_pos h,
    mul_div_assoc, smul_smul]
  rfl

lemma bud_reg : RegularOn bud {x | x ≠ 0} := by
  unfold bud double
  fun_prop (disch := first | exact fun _ h => rsq_pos.mpr h | exact fun _ h => (rsq_pos.mpr h).ne')

lemma jac_bud (hx : x ≠ 0) : jac bud x = 2 := by
  unfold bud
  rw [jac_double (g := fun x => x) (rsq_pos.mpr hx) hx]
  all_goals try jets
  rw [div_eq_iff (rsq_pos.mpr hx).ne']
  simp [wedge, dot, rsq]; ring

namespace Pillow.Local
variable (h : p.Local)
include h

lemma ratio_above : Above p.ratio := Above.div_two ⟨h.J_pos, h.J_fat⟩
lemma ratio_bdd : Limited p.ratio := by unfold ratio; ptrop [h.J_bdd]
lemma size_above : Above p.size := ⟨h.size_bounds.1, h.size_fat⟩

lemma brim_small (r : rad x < p.size) : p.ratio * rsq x < 1 := by
  rw [← sq_rad]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (rad_nonneg _) r.le _) h.ratio_above.pos.le)
    (h.brim_range.trans_lt (by norm_num))

lemma brim_rsq (r : rad x < p.size) (n : x ≠ 0) : rsq (p.proj x) = 1 - p.ratio * rsq x := by
  rw [h.brim_chart r n, rsq_brim n (h.brim_small r).le]

lemma small_center (r : rad x < p.size) : Center x ↔ x = 0 :=
  ⟨fun c => by_contra fun n =>
    lt_irrefl _ ((r.trans_le h.size_bounds.2).trans_le ((by norm_num : (1 / 10 : 𝓡) ≤ 1 / 2).trans
      (c.rad n))), fun e => e.symm ▸ center_zero⟩

lemma small_deck (r : rad x < p.size) : Deck x ↔ x = 0 :=
  ⟨fun k => (h.small_center r).mp k.center, fun e => e.symm ▸ deck_zero⟩

lemma small_pin (r : rad x < p.size) (i) : ¬ Deck (pin i + x) := by
  intro d
  have c := d.center.sub (center_pin i)
  rw [add_sub_cancel_left] at c
  rw [(h.small_center r).mp c, add_zero] at d
  exact not_deck_pin i d

lemma collar {t} (ht : t ∈ Ioc 0 p.size) (hy : rsq y < 1)
    (d : 1 - rsq y < p.ratio * t ^ 2) :
    ∃ x, rad x < t ∧ x ≠ 0 ∧ p.proj x = y := by
  obtain ⟨x, r, e⟩ := brim_onto h.ratio_above.pos hy
  have n : x ≠ 0 := by intro ex; simp [ex] at r; exact (sub_pos.mpr hy).ne r
  have s : rad x < t := by
    rw [← r, mul_lt_mul_iff_right₀ h.ratio_above.pos, ← sq_rad] at d
    exact lt_of_pow_lt_pow_left₀ _ ht.1.le d
  exact ⟨x, s, n, (h.brim_chart (s.trans_le ht.2) n).trans e⟩

lemma size_pos : 0 < p.size := h.size_bounds.1

lemma chart_bud {i} (hc : Deck (c - pin i))
    (hx : rad (x - c) < p.size) :
    p.proj x = p.budChart i (bud (x - c)) := by
  rw [← h.bud_chart i hx, ← h.deck (pin i + (x - c)) hc]
  congr 1
  abel

lemma chart_brim (hc : Deck c)
    (hx : rad (x - c) < p.size) (hne : x ≠ c) :
    p.proj x = brim p.ratio (x - c) := by
  rw [← h.brim_chart hx (sub_ne_zero.mpr hne), ← h.deck (x - c) hc, sub_add_cancel]

lemma mark_bud (i) : p.budChart i 0 = p.mark i := by
  simpa [bud_zero, Pillow.mark] using (h.bud_chart i (x := 0)
    (by simpa using h.size_pos)).symm

end Pillow.Local

/-! ### Scaled jets -/

lemma bud_jet (hne : x ≠ 0) :
    VJet .arch (VScale.arch.ball (rad x)) bud x (rad x) := by
  have hi := VJet.id (v := .arch) (A := rad x) (x := x) (by ptrop) Subset.rfl
  have r := (Asymptotic.VJet.rsq hi).csqrt (rsq_pos.mpr hne) (by ptrop)
  exact ((r.div (Asymptotic.VJet.rsq hi) (rsq_pos.mpr hne).ne'
    (by ptrop)).smul (Asymptotic.VJet.cmul hi hi)).mono (by ptrop)

lemma brim_jet {k} (l : Limited k) (hne : x ≠ 0) (n : x ≈ₛ 0) :
    VJet .arch (VScale.arch.ball (rad x)) (brim k) x 1 := by
  have hi := VJet.id (v := .arch) (A := rad x) (x := x) (by ptrop) Subset.rfl
  have h := VJet.one.sub (((VJet.const l).mul (Asymptotic.VJet.rsq hi)).mono (by ptrop [l, n]))
  have p : 0 < 1 - k * rsq x := sub_pos.mpr (by ptrop [l, n])
  have r := (h.csqrt p (by ptrop [l, n])).mono (B := 1) (by ptrop [l, n, p])
  exact ((r.div (Asymptotic.VJet.rsq (Asymptotic.VJet.mirror hi))
    (rsq_pos.mpr (mirror_ne hne)).ne' (by ptrop)).smul
    (Asymptotic.VJet.cmul (Asymptotic.VJet.mirror hi) (Asymptotic.VJet.mirror hi))).mono (by ctrop)

section
variable {Y Y₀ : Type} [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
  [Model Y (fun _ => Y₀)] [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀]
  [ModelNorm Y (fun _ => Y₀)]

/-- Ordinary jet on the ball of a specified radius. -/
abbrev AJ (r) (f : Plane → Y) := VJet .arch (VScale.arch.ball r) f
abbrev AO (r) (f : Plane → Y) := VJetOffset .arch (VScale.arch.ball r) f

/-- For an ordinary regular germ, offset jets at input scale d have cost d;
an image d away is within d if limited. All comparisons in this statement
are Archimedean. -/
lemma slot_av [FiniteDimensional ℝ Y₀] {f : Plane → Y} (hf : AvRegAt f x)
    (l : Limited (f y)) {d} (r : Limited d) (e : cmag (x - y) ≼ₐ d) :
    AO d f x d ∧ cmag (f x - f y) ≼ₐ d := by
  refine ⟨by simpa using hf.vjet.offset.shrink_ball (B := d) (by ptrop [r]), ?_⟩
  by_cases n : y ≈ₛ x
  · obtain ⟨U, u, C, -, h⟩ := hf.map.lipschitz
    ptrop [h x (mem_of_aNhd u) y (n.mem u), e]
  · ptrop [n, e, l, hf.limited, cmag_sub_le (f x) (f y), cmag_sub_rev x y]

end

lemma shift_jet (x c) : AJ (rad (x - c)) (fun y => y - c) x (rad (x - c)) :=
  ((VJetOffset.id Subset.rfl).sub (.const c)).vjet (by ptrop)

namespace Pillow.Good

variable (hp : p.Good)
include hp

lemma mark_inside (i) : rsq (p.mark i) < 1 := hp.inside (not_deck_pin i)
lemma mark_limited (i) : Limited (p.mark i) := by ptrop [hp.mark_inside i]

lemma proj_limited {i} (s : Site i c) (r : rad (x - c) < 3 / 8) (n : x ≠ c) :
    Limited (p.proj x) := by
  have h : ¬ Deck x := fun k => n (s.center_eq r k.center)
  ptrop [hp.inside h]

private lemma germ (h : x ≈ₛ c) : ∀ᶠ y in 𝓝 x, rad (y - c) < p.size := by
  apply nhds_le_aNhd
  rw [h.aNhd_eq]
  exact (rad_basis c).mem_of_mem hp.size_above

/-- Offset cost at an inner slot. The image is within that scale of the mark. -/
lemma inner {i} (s : Site (some i) c) (r : rad (x - c) < 3 / 8) (n : x ≠ c) :
    AO (rad (x - c)) p.proj x (rad (x - c)) ∧ cmag (p.proj x - p.mark i) ≼ₐ rad (x - c) := by
  by_cases a : Clear x
  · have f : p.mark i = p.proj c := by
      rw [mark, ← hp.deck _ s.deck]
      simp [post]
    rw [f]
    exact slot_av (hp.avr a) (f ▸ hp.mark_limited i) (by ptrop [r]) (by ptrop)
  have e := hp.germ (s.near r a)
  have j := hp.bud_avr i ((rad_bud _).trans_lt e.self_of_nhds)
  have v := (bud_jet (sub_ne_zero.mpr n)).comp (f := fun y => y - c) (shift_jet x c).map
  obtain ⟨h, b⟩ := slot_av (y := 0) j (by rw [hp.mark_bud]; exact hp.mark_limited i)
    (d := rad (x - c)) (by ptrop [r]) (by ptrop [rad_bud (x - c)])
  constructor
  · exact (h.comp (f := fun y => bud (y - c)) v.map).congr (e.mono fun _ f => hp.chart_bud s f)
  · rwa [hp.chart_bud s e.self_of_nhds, ← hp.mark_bud]

/-- Cost at an outer slot. The depth (complement of squared radius) has
quadratic rather than unit cost. -/
lemma outer (s : Site none c) (r : rad (x - c) < 3 / 8) (n : x ≠ c) :
    AJ (rad (x - c)) p.proj x 1 ∧
    AJ (rad (x - c)) (fun y => rsq (p.proj y) - 1) x (rad (x - c) ^ 2) := by
  by_cases a : Clear x
  · have j : AJ (rad (x - c)) p.proj x 1 := (hp.avr a).vjet.mono_set fun z b =>
      VScale.le.trans (v := .arch) (a := cmag z) (b := rad (x - c)) (c := 1) b (by ptrop [r])
    exact ⟨j, (((Asymptotic.VJet.rsq j).mono (by ptrop)).sub .one).mono (by ptrop [a c s.center])⟩
  have e := s.near r a
  have b := brim_jet hp.ratio_bdd (sub_ne_zero.mpr n) (by ptrop [e])
  have g := (hp.germ e).and (eventually_ne_nhds n)
  have d := site_none.mp s
  have j := shift_jet x c
  constructor
  · exact (b.comp (f := fun y => y - c) j.map).congr
      (g.mono fun _ k => hp.chart_brim d k.1 k.2)
  · refine (((VJet.const hp.ratio_bdd).mul (Asymptotic.VJet.rsq j)).neg.mono (by ptrop)).congr ?_
    filter_upwards [g] with y k
    rw [hp.chart_brim d k.1 k.2, rsq_brim (sub_ne_zero.mpr k.2) (hp.brim_small k.1).le,
      sub_sub_cancel_left]

lemma osculating (hc : Center c) (r : rad (x - c) < 3 / 8) (n : x ≠ c) :
    AJ (rad (x - c)) p.proj x 1 := by
  obtain ⟨_ | i, s⟩ := center_site hc
  · exact (hp.outer s r n).1
  · exact ((hp.inner s r n).1.mono (by ptrop [r])).vjet (hp.proj_limited s r n)

lemma jet (hx : PClear x) :
    VJet .poly (VScale.poly.ball 1) p.proj x 1 := by
  obtain ⟨i, c, s, r⟩ := slot x
  have n : x ≠ c := fun e => hx.not_center (e.symm ▸ s.center)
  exact ((hp.osculating s.center r n).ball_promote _).mono_set fun z b =>
    VScale.le.trans (v := .poly) (a := cmag z) (b := 1) (c := rad (x - c)) b (hx c s.center)

end Pillow.Good
end HarmonicTransfer.Meridian.Long

end

end OAI.MathematicalPhysics.NavierStokes
