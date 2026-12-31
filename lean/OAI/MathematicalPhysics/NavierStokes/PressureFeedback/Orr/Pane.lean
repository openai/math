module

public import OAI.Analysis.AsymptoticField.MovingDomain.HolomorphicCalculus
import OAI.Analysis.AsymptoticField.Arctan


open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.Orr

open Analysis.AsymptoticField MovingDomain Set
open scoped FastCol
variable [Scale]

/-! ## Rectangle calculus -/

structure Rect where
  a : 𝓡
  b : 𝓡
  c : 𝓡
  d : 𝓡

namespace Rect

variable (r : Rect)

def row (F : 𝓒 → 𝓒) (y : 𝓡) := intervalIntegral r.a r.b fun x => F (zz x y)
def col (F : 𝓒 → 𝓒) (x : 𝓡) := intervalIntegral r.c r.d fun y => F (zz x y)

def loop (F : 𝓒 → 𝓒) :=
  r.row F r.c - r.row F r.d + cI * (r.col F r.b - r.col F r.a)

def Lies (D : Set 𝓒) : Prop :=
  ∀ x ∈ uIcc r.a r.b, ∀ y ∈ uIcc r.c r.d, zz x y ∈ D

def Inside (z : 𝓒) : Prop :=
  cre z ∈ Ioo r.a r.b ∧ cim z ∈ Ioo r.c r.d

def Edges (D : Set 𝓒) : Prop :=
  (∀ x ∈ uIcc r.a r.b, zz x r.c ∈ D ∧ zz x r.d ∈ D) ∧
    (∀ y ∈ uIcc r.c r.d, zz r.a y ∈ D ∧ zz r.b y ∈ D)

variable {r}
variable {D : Set 𝓒} {F G : 𝓒 → 𝓒} {z : 𝓒}

lemma Lies.edges (h : r.Lies D) : r.Edges D :=
  ⟨fun _ hx => ⟨h _ hx _ left_mem_uIcc, h _ hx _ right_mem_uIcc⟩,
    fun _ hy => ⟨h _ left_mem_uIcc _ hy, h _ right_mem_uIcc _ hy⟩⟩

lemma Lies.mem (h : r.Lies D) (hz : r.Inside z) : z ∈ D := by
  simpa using h _ (Icc_subset_uIcc (Ioo_subset_Icc_self hz.1))
    _ (Icc_subset_uIcc (Ioo_subset_Icc_self hz.2))

lemma Edges.puncture (h : r.Edges D) (hz : r.Inside z) : r.Edges (D \ {z}) := by
  refine ⟨fun x hx => ⟨⟨(h.1 x hx).1, ?_⟩, ⟨(h.1 x hx).2, ?_⟩⟩,
          fun y hy => ⟨⟨(h.2 y hy).1, ?_⟩, ⟨(h.2 y hy).2, ?_⟩⟩⟩
  · exact fun e => hz.2.1.ne (by simpa using congrArg cim (mem_singleton_iff.mp e))
  · exact fun e => hz.2.2.ne' (by simpa using congrArg cim (mem_singleton_iff.mp e))
  · exact fun e => hz.1.1.ne (by simpa using congrArg cre (mem_singleton_iff.mp e))
  · exact fun e => hz.1.2.ne' (by simpa using congrArg cre (mem_singleton_iff.mp e))

lemma zero (h : r.Lies D) (ho : IsOpen D) (hf : Hol F D) :
    r.loop F = 0 := by
  unfold loop row col
  rw [← hf.rectangle ho h]
  ring

lemma zero_primitive (h : r.Edges D) (ho : IsOpen D) (hf : Hol F D) :
    r.loop (cz F) = 0 := by
  unfold loop row col
  rw [hf.run ho (fun _ hx => (h.1 _ hx).1), hf.run ho (fun _ hx => (h.1 _ hx).2),
    mul_sub, hf.climb ho (fun _ hy => (h.2 _ hy).2), hf.climb ho (fun _ hy => (h.2 _ hy).1)]
  ring

lemma congr (h : r.Edges D) (e : EqOn F G D) : r.loop F = r.loop G := by
  unfold loop row col
  rw [intervalIntegral_congr (fun _ hx => e (h.1 _ hx).1),
    intervalIntegral_congr (fun _ hx => e (h.1 _ hx).2),
      intervalIntegral_congr (fun _ hy => e (h.2 _ hy).2),
        intervalIntegral_congr (fun _ hy => e (h.2 _ hy).1)]

lemma mix (h : r.Edges D) (hf : NearlyInternalOn F D) (hg : NearlyInternalOn G D) {c : 𝓒}
    {H} (e : EqOn H (fun w => F w + c * G w) D) :
    r.loop H = r.loop F + c * r.loop G := by
  rw [congr h e]
  have edge {a b} (p) (hm : MapsTo p (uIcc a b) D) (hn : NearlyInternalOn p (uIcc a b)) :
      intervalIntegral a b (fun t => F (p t) + c * G (p t)) =
        intervalIntegral a b (fun t => F (p t)) + c * intervalIntegral a b (fun t => G (p t)) := by
    rw [intervalIntegral_add (hf.comp hn hm)
      ((NearlyInternalOn.const _).mul (hg.comp hn hm)), intervalIntegral_const_mul (hg.comp hn hm)]
  unfold loop row col
  rw [edge _ (fun _ hx => (h.1 _ hx).1), edge _ (fun _ hx => (h.1 _ hx).2),
      edge _ (fun _ hy => (h.2 _ hy).1), edge _ (fun _ hy => (h.2 _ hy).2)]
  · ring
  all_goals unfold zz; fun_prop

lemma loop_eq (off : ∀ y ∈ uIcc r.c r.d, F (zz r.a y) = 0 ∧ F (zz r.b y) = 0) :
    r.loop F = r.row F r.c - r.row F r.d := by
  rw [loop, col, col, intervalIntegral_eq_zero_of_uIcc (fun y hy => (off y hy).2),
    intervalIntegral_eq_zero_of_uIcc (fun y hy => (off y hy).1), sub_self, mul_zero, add_zero]

/-! ## Index -/

def turn (r : Rect) (z : 𝓒) := r.loop (fun w => (w - z)⁻¹)

private lemma turn_zero (h : r.Lies {z}ᶜ) : r.turn z = 0 :=
  zero h isOpen_compl_singleton
    (((Hol.id _).sub (.const ..) isOpen_compl_singleton).inv isOpen_compl_singleton
      (fun _ hw => sub_ne_zero.mpr hw))

variable {a b c d : 𝓡}

private lemma turn_x (h : cre z ∉ uIcc a b) (c d) :
    turn ⟨a, b, c, d⟩ z = 0 :=
  turn_zero fun x hx _ _ e => h ((show cre z = x by rw [← mem_singleton_iff.mp e, cre_zz]) ▸ hx)

private lemma turn_y (h : cim z ∉ uIcc c d) (a b) :
    turn ⟨a, b, c, d⟩ z = 0 :=
  turn_zero fun _ _ y hy e => h ((show cim z = y by rw [← mem_singleton_iff.mp e, cim_zz]) ▸ hy)

private lemma turn_row (y) (h : cim z ≠ y) (a b) :
    NearlyInternalOn (fun x => (zz x y - z)⁻¹) (uIcc a b) :=
  NearlyInternalOn.inv (by unfold zz; fun_prop)
    (fun _ _ => sub_ne_zero.mpr fun e => h (by rw [← e, cim_zz]))

private lemma turn_col (x) (h : cre z ≠ x) (c d) :
    NearlyInternalOn (fun y => (zz x y - z)⁻¹) (uIcc c d) :=
  NearlyInternalOn.inv (by unfold zz; fun_prop)
    (fun _ _ => sub_ne_zero.mpr fun e => h (by rw [← e, cre_zz]))

private lemma cut_x (h : cim z ∈ Ioo c d) (a b x) :
    turn ⟨a, b, c, d⟩ z = turn ⟨a, x, c, d⟩ z + turn ⟨x, b, c, d⟩ z := by
  dsimp only [turn, loop, row, col]
  rw [← intervalIntegral_add_adjacent (turn_row _ h.1.ne' a x) (turn_row _ h.1.ne' x b),
    ← intervalIntegral_add_adjacent (turn_row _ h.2.ne a x) (turn_row _ h.2.ne x b)]
  ring

private lemma cut_y (h : cre z ∈ Ioo a b) (c d y) :
    turn ⟨a, b, c, d⟩ z = turn ⟨a, b, c, y⟩ z + turn ⟨a, b, y, d⟩ z := by
  dsimp only [turn, loop, row, col]
  rw [← intervalIntegral_add_adjacent (turn_col _ h.1.ne' c y) (turn_col _ h.1.ne' y d),
    ← intervalIntegral_add_adjacent (turn_col _ h.2.ne c y) (turn_col _ h.2.ne y d)]
  ring

private lemma slide {a' b' c' d'} (hx : cre z ∈ Ioo a b) (hy : cim z ∈ Ioo c d)
    (hx' : cre z ∈ Ioo a' b') (hy' : cim z ∈ Ioo c' d') :
    turn ⟨a, b, c, d⟩ z = turn ⟨a', b', c', d'⟩ z := by
  rw [cut_x hy a b a',
    turn_x (fun h => (max_lt hx.1 hx'.1).not_ge h.2), zero_add,
    cut_x hy a' b b',
    turn_x (fun h => (lt_min hx'.2 hx.2).not_ge h.1), add_zero,
    cut_y hx' c d c',
    turn_y (fun h => (max_lt hy.1 hy'.1).not_ge h.2), zero_add,
    cut_y hx' c' d d',
    turn_y (fun h => (lt_min hy'.2 hy.2).not_ge h.1), add_zero]

private def dot (t : 𝓡) := (1 + t ^ 2)⁻¹
private def arc := intervalIntegral (-1) 1 dot

private lemma dot_ni (S : Set 𝓡) : NearlyInternalOn dot S :=
  NearlyInternalOn.inv (by fun_prop) (fun _ _ => by positivity)

private lemma angle : arc + arc = cpi := by
  simpa only [mul_zero, zero_mul, add_zero, one_mul, inv_one] using!
    Perimeter.total one_pos one_pos (c := 0) (by norm_num) 1

/-- Pair opposite edges of the square. -/
private lemma pair {F G : 𝓡 → 𝓒} (x : 𝓡) (q : 𝓒)
    (hf : NearlyInternalOn F (uIcc (x + -1) (x + 1)))
      (hg : NearlyInternalOn G (uIcc (x + -1) (x + 1)))
    (e : ∀ t, F (x + t) - G (x + t) = q * dot t) :
    intervalIntegral (x + -1) (x + 1) F - intervalIntegral (x + -1) (x + 1) G = q * arc := by
  rw [← intervalIntegral_sub hf hg, ← intervalIntegral_comp_add_left (hf.sub hg)]
  simp only [e]
  rw [intervalIntegral_const_mul (dot_ni _).ofReal, intervalIntegral_ofReal (dot_ni _)]
  rfl

private lemma flip (x y : 𝓡) : (zz x y)⁻¹ = star (zz x y) * ((x ^ 2 + y ^ 2 : 𝓡) : 𝓒)⁻¹ := by
  have h := mul_star_eq_cabs_sq (zz x y)
  rw [← map_pow, cabs_sq, cre_zz, cim_zz] at h
  rw [← h, mul_inv_rev, ← mul_assoc]
  by_cases e : zz x y = 0
  · rw [e, inv_zero, mul_zero]
  · rw [mul_inv_cancel₀ (star_ne_zero.mpr e), one_mul]

private lemma sides (x : 𝓡) :
    (zz x (-1))⁻¹ - (zz x 1)⁻¹ = (2 * cI) * dot x ∧
    (zz 1 x)⁻¹ - (zz (-1) x)⁻¹ = 2 * (dot x : 𝓒) := by
  simp only [flip, neg_sq, one_pow, add_comm (x ^ 2) 1, ← sub_mul, ← star_sub,
    zz_sub, sub_self, dot, map_inv₀]
  constructor <;> refine congrArg (· * _) ?_
  · simp only [zz, map_zero, map_sub, map_neg, map_one, zero_add, star_mul', star_sub, star_neg,
      star_one, star_cI]
    ring
  · simp [zz, one_add_one_eq_two, map_ofNat]

def tau := 2 * cpi * cI

lemma index (hz : r.Inside z) : r.turn z = tau := by
  cases r
  have symm (t : 𝓡) : t ∈ Ioo (t + -1) (t + 1) := by simp
  have hx := symm (cre z)
  have hy := symm (cim z)
  have eq (x y) : zz (cre z + x) (cim z + y) - z = zz x y := by
    nth_rw 3 [← zz_cre_cim z]
    rw [zz_sub, add_sub_cancel_left, add_sub_cancel_left]
  rw [slide hz.1 hz.2 hx hy]
  dsimp only [turn, loop, row, col]
  rw [pair _ (2 * cI) (turn_row _ hy.1.ne' _ _) (turn_row _ hy.2.ne _ _),
      pair _ 2 (turn_col _ hx.2.ne _ _) (turn_col _ hx.1.ne' _ _)]
  · rw [tau, ← angle, map_add]
    ring
  · intro t
    rw [eq, eq, (sides t).2]
  · intro t
    rw [eq, eq, (sides t).1]

/-! ## Cauchy formulas -/
variable (ho : IsOpen D) (hc : Convex 𝓡 D)
variable (h : r.Lies D) (hz : r.Inside z)

include ho hc h hz

lemma simple (hf : Hol F D) :
    r.loop (fun w => F w / (w - z)) = tau * F z := by
  have hd := hf.dd ho hc (h.mem hz)
  have hi : NearlyInternalOn (fun w => (w - z)⁻¹) (D \ {z}) :=
    NearlyInternalOn.inv (by fun_prop) (fun _ hw => sub_ne_zero.mpr hw.2)
  rw [mix (h.edges.puncture hz) (hd.reg.ni.mono sdiff_subset) hi (c := F z),
    zero h ho hd, zero_add, ← turn, index hz, mul_comm]
  intro w hw
  dsimp only
  have hn := sub_ne_zero.mpr hw.2
  field_simp
  linear_combination - hf.dd_formula ho hc (h.mem hz) hw.1

lemma double (hf : Hol F D) :
    r.loop (fun w => F w / (w - z) ^ 2) = tau * cz F z := by
  have hd := hf.dd ho hc (h.mem hz)
  have hn (w) (hw : w ∈ D \ {z}) := sub_ne_zero.mpr hw.2
  have hd' := (hd.reg.ni.mono sdiff_subset).div (by fun_prop) hn
  have ho' := ho.sdiff (isClosed_singleton (X := 𝓒) (x := z))
  have hi : Hol (fun w => (w - z)⁻¹) (D \ {z}) :=
    ((Hol.id _).sub (.const ..) ho').inv ho' hn
  rw [mix (h.edges.puncture hz) hd' (hi.differentiate ho').reg.ni (c := -F z),
      simple ho hc h hz hd, ddz_self,
      zero_primitive (h.edges.puncture hz) ho' hi, mul_zero, add_zero]
  intro w hw
  have ne := hn w hw
  dsimp only [cz]
  rw [((HasRegularDerivAlongAt.id.sub (HasRegularDerivAlongAt.const _)).inv ne).eqn]
  field_simp
  linear_combination - hf.dd_formula ho hc (h.mem hz) hw.1

omit hz in
/-- A removable case, for the pole possibly right on an edge. -/
lemma simple_zero (hz : z ∈ D) (hf : Hol F D) (e : F z = 0) (d : cz F z = 0) :
    r.loop (fun w => F w / (w - z)) = tau * F z := by
  rw [congr h.edges (G := ddz F z), zero h ho (hf.dd ho hc hz), e, mul_zero]
  intro w hw
  dsimp only
  rcases eq_or_ne w z with rfl | ne
  · rw [ddz_self, d, e, zero_div]
  · rw [div_eq_iff (sub_ne_zero.mpr ne), mul_comm, hf.dd_formula ho hc hz hw, e, sub_zero]

end Rect

/-! ## Pane and signals -/

/-- Base for the fast prescription.
The wave and geometry will be continued throughout the pane
`time × high`. The Cauchy formula uses the indicated rectangle
lying in this open set. -/
structure Pane where
  time : Set 𝓡
  high : Set 𝓡
  a : 𝓡
  b : 𝓡
  bot : 𝓡
  top : 𝓡
  /-- Real launch-signal window. -/
  e : 𝓡
  g : 𝓡
  /-- Activity ends above height h. -/
  h : 𝓡

namespace Pane

def dom (p : Pane) := (cre ⁻¹' p.time) ∩ (cim ⁻¹' p.high)
def inactive (p : Pane) := {w : 𝓒 | cre w ∉ Icc p.e p.g ∨ p.h < cim w}

structure OK (p : Pane) : Prop where
  time : IsOpen p.time
  high : IsOpen p.high
  horizontal : p.time.OrdConnected
  vertical : p.high.OrdConnected
  base : Icc p.a p.b ⊆ p.time
  wall : Icc p.bot p.top ⊆ p.high
  left : p.a < p.e
  window : p.e ≤ p.g
  right : p.g < p.b
  bot : p.bot < 0
  height : 0 < p.h
  top : p.h < p.top

def rect (p : Pane) : Rect := ⟨p.a, p.b, p.bot, p.top⟩

/-- Signal vanishing on the inactive open set. -/
structure Flash (p : Pane) (F : 𝓒 → 𝓒) : Prop where
  ok : p.OK
  hol : Hol F p.dom
  off : ∀ z ∈ p.dom, z ∈ p.inactive → F z = 0

/-- Horizontal integral on bottom. -/
def swept (p : Pane) (F : 𝓒 → 𝓒) (x : 𝓡) :=
  intervalIntegral p.a x fun u => F (zz u p.bot)

/-- Primitive, based at top left. -/
def sum (p : Pane) (F : 𝓒 → 𝓒) :=
  primz F (zz p.a p.top)

section
variable {p : Pane} {x y : 𝓡} {F G : 𝓒 → 𝓒}

lemma mem_dom (hx : x ∈ p.time) (hy : y ∈ p.high) : zz x y ∈ p.dom := by
  simp [dom, hx, hy]

lemma open_inactive : IsOpen p.inactive :=
  (isClosed_Icc.isOpen_compl.preimage cre.continuous).union
    (isOpen_Ioi.preimage cim.continuous)

lemma cz_zero {s : Set 𝓒} (ho : IsOpen s) {z} (hz : z ∈ s)
    (h : EqOn F (fun _ => 0) s) : cz F z = 0 :=
  (dirDerivWithin_congr_open ho hz h 1).trans (dirDerivWithin_const ..)

namespace OK

variable (h : p.OK)
include h

lemma opens : IsOpen p.dom :=
  (h.time.preimage cre.continuous).inter (h.high.preimage cim.continuous)

lemma convex : Convex 𝓡 p.dom :=
  (h.horizontal.convex.linear_preimage cre.toLinearMap).inter
    (h.vertical.convex.linear_preimage cim.toLinearMap)

lemma ab : p.a < p.b := h.left.trans (h.window.trans_lt h.right)
lemma top_pos : 0 < p.top := h.height.trans h.top
lemma span : p.bot < p.top := h.bot.trans h.top_pos

lemma bottom : p.bot ∈ p.high := h.wall ⟨le_rfl, h.span.le⟩
lemma zero : 0 ∈ p.high := h.wall ⟨h.bot.le, h.top_pos.le⟩
lemma upper : p.top ∈ p.high := h.wall ⟨h.span.le, le_rfl⟩

lemma start : p.a ∈ p.time := h.base ⟨le_rfl, h.ab.le⟩
lemma real (hx : x ∈ p.time) : (x : 𝓒) ∈ p.dom := by simpa using mem_dom hx h.zero
lemma origin : zz p.a p.top ∈ p.dom := mem_dom h.start h.upper
lemma high_off (x) : zz x p.top ∈ p.inactive := .inr (by simpa using h.top)
lemma inactive (y) : zz p.a y ∈ p.inactive :=
  .inl (fun hy => h.left.not_ge (by simpa using hy.1))

lemma times : uIcc p.a p.b ⊆ p.time := (uIcc_of_le h.ab.le).symm ▸ h.base

lemma lies : p.rect.Lies p.dom :=
  fun _ hx _ hy => mem_dom (h.times hx) (h.wall (uIcc_of_le h.span.le ▸ hy))

end OK

namespace Flash

variable (f : p.Flash F)
include f

lemma mul (g : Hol G p.dom) : p.Flash (fun z => F z * G z) :=
  ⟨f.ok, f.hol.mul g f.ok.opens, fun _ hz e => by rw [f.off _ hz e, zero_mul]⟩

lemma sum_hol : Hol (p.sum F) p.dom :=
  f.hol.primitive f.ok.opens f.ok.convex f.ok.origin

lemma slope : EqOn (cz (p.sum F)) F p.dom :=
  fun _ hz => f.hol.cz_primz f.ok.opens f.ok.convex f.ok.origin hz

lemma path (hx : x ∈ p.time) (hy : y ∈ p.high) :
    p.sum F (zz x y) - p.sum F (zz p.a y) = intervalIntegral p.a x (fun t => F (zz t y)) := by
  have mem t (ht : t ∈ uIcc p.a x) :=
    mem_dom (f.ok.horizontal.uIcc_subset f.ok.start hx ht) hy
  rw [← f.sum_hol.run f.ok.opens mem]
  exact intervalIntegral_congr fun _ ht => f.slope (mem _ ht)

/-- For inactivity take the path across the top, then vertically. -/
lemma primitive : p.Flash (p.sum F) where
  ok := f.ok
  hol := f.sum_hol
  off z hz e := by
    have top := f.path hz.1 f.ok.upper
    have anchor : p.sum F (zz p.a p.top) = 0 := primz_self ..
    rw [anchor, sub_zero, intervalIntegral_eq_zero_of_uIcc
      (fun t ht => f.off _ (mem_dom (f.ok.horizontal.uIcc_subset f.ok.start hz.1 ht)
        f.ok.upper) (f.ok.high_off t))] at top
    have mem u (hu : u ∈ uIcc p.top (cim z)) :=
      mem_dom hz.1 (f.ok.vertical.uIcc_subset f.ok.upper hz.2 hu)
    rw [← zz_cre_cim z, ← top, ← sub_eq_zero, ← f.sum_hol.climb f.ok.opens mem]
    rw [intervalIntegral_eq_zero_of_uIcc, mul_zero]
    intro u hu
    rw [f.slope (mem _ hu)]
    exact f.off _ (mem _ hu) (e.imp (by simp)
      (fun a => by simpa using (lt_min f.ok.top a).trans_le hu.1))

lemma horizontal (hx : x ∈ p.time) (hy : y ∈ p.high) :
    p.sum F (zz x y) = intervalIntegral p.a x (fun t => F (zz t y)) := by
  rw [← f.path hx hy, f.primitive.off _ (mem_dom f.ok.start hy) (f.ok.inactive _), sub_zero]

lemma bottom (hx : x ∈ p.time) : p.sum F (zz x p.bot) = p.swept F x :=
  f.horizontal hx f.ok.bottom

lemma real (hx : x ∈ p.time) : p.sum F x = intervalIntegral p.a x (fun t => F t) := by
  simpa using f.horizontal hx f.ok.zero

lemma dark (hx : x ∈ p.time) (off : x ∉ Icc p.e p.g) : F x = 0 :=
  f.off _ (f.ok.real hx) (.inl (by simpa using off))

end Flash
end

/-! ## Cauchy programming -/

def sky (m : 𝓡) := {z : 𝓒 | -m < cim z}

lemma open_sky (m) : IsOpen (sky m) := isOpen_lt continuous_const cim.continuous
lemma convex_sky (m) : Convex 𝓡 (sky m) := convex_halfSpace_gt cim.isLinear _

/-- A holomorphic route: univalence by rightward motion, bottom below
all addresses of interest. -/
structure Route (p : Pane) (m : 𝓡) (Z : 𝓒 → 𝓒) : Prop where
  ok : p.OK
  hol : Hol Z p.dom
  east : ∀ z ∈ p.dom, 0 < cre (cz Z z)
  low : ∀ x ∈ Icc p.a p.b, Z (zz x p.bot) ∉ sky m

def lens (F Z : 𝓒 → 𝓒) (ζ z : 𝓒) :=
  F z * cz Z z / (Z z - ζ)

/-- Cauchy integral for F in route coordinates. Vanishes outside the
image of the active region.
-/
def chart (p : Pane) (Z F : 𝓒 → 𝓒) (ζ : 𝓒) :=
  Rect.tau⁻¹ * p.swept (lens F Z ζ) p.b

lemma tau_norm : ‖Rect.tau‖ = 1 := by
  simp only [Rect.tau, norm_mul, norm_cI, norm_algebraMap', norm_cpi, norm_ofNat_col, mul_one]
lemma tau_ne : Rect.tau ≠ 0 := norm_pos_iff.mp (by simp [tau_norm])

namespace Route

variable {p : Pane} {m : 𝓡} {Z F : 𝓒 → 𝓒}
variable {z ζ : 𝓒} {x : 𝓡} (h : p.Route m Z)
include h

lemma ne (hz : z ∈ p.dom) : cz Z z ≠ 0 :=
  fun e => (h.east z hz).ne' (by simp [e])

lemma divided (hz : z ∈ p.dom) {w} (hw : w ∈ p.dom) :
    ddz Z z w ≠ 0 := by
  have pos : 0 < cre (ddz Z z w) := by
    have ni := (h.hol.differentiate h.ok.opens).reg.ni.comp
      (f := fun t : 𝓡 => z + t * (w - z)) (S := uIcc 0 1) (by fun_prop)
      (fun _ ht => Hol.line_mem h.ok.convex hz hw ht)
    rw [ddz, ← intervalIntegral_clm ni]
    exact intervalIntegral_pos zero_lt_one (ni.mono Icc_subset_uIcc).cre
      (fun _ ht => (h.east _ (Hol.line_mem h.ok.convex hz hw (Icc_subset_uIcc ht))).le)
      ⟨0, by simp, by simpa using h.east z hz⟩
  exact fun a => pos.ne' (by simp [a])

lemma diff (hx : x ∈ Icc p.a p.b) (hζ : ζ ∈ sky m) :
    Z (zz x p.bot) - ζ ≠ 0 :=
  sub_ne_zero.mpr fun e => h.low x hx (e.symm ▸ hζ)

variable (f : p.Flash F)
include f

lemma reg : RegularOn (fun q => lens F Z q.1 (zz q.2 p.bot)) (sky m ×ˢ Icc p.a p.b) := by
  have mr : MapsTo (fun q => zz q.2 p.bot) (sky m ×ˢ Icc p.a p.b) p.dom :=
    fun _ hq => mem_dom (h.ok.base hq.2) h.ok.bottom
  exact ((f.hol.mul (h.hol.differentiate h.ok.opens) h.ok.opens).reg.comp
    (by unfold zz; fun_prop) mr).div
      ((h.hol.reg.comp (by unfold zz; fun_prop) mr).sub RegularOn.id.fst)
      (fun _ hq => h.diff hq.2 hq.1)

lemma hol_chart : Hol (p.chart Z F) (sky m) := by
  have r := h.reg f
  rw [← uIcc_of_le h.ok.ab.le] at r
  refine (Hol.const ..).mul (Hol.integrate r (fun t ht => ?_) (open_sky _)) (open_sky _)
  rw [uIcc_of_le h.ok.ab.le] at ht
  exact (Hol.const ..).divide ((Hol.const ..).sub (Hol.id _) (open_sky _)) (open_sky _)
    (fun _ hζ => h.diff ht hζ)

omit h in
lemma loop :
    p.chart Z F ζ = Rect.tau⁻¹ * p.rect.loop (lens F Z ζ) := by
  have edges := f.ok.lies.edges
  have vanish z (hz : z ∈ p.dom) (e : z ∈ p.inactive) : lens F Z ζ z = 0 := by
    simp [lens, f.off z hz e]
  have top : p.rect.row (lens F Z ζ) p.rect.d = 0 :=
    intervalIntegral_eq_zero_of_uIcc fun x hx => vanish _ (edges.1 x hx).2 (f.ok.high_off x)
  rw [Rect.loop_eq, top, sub_zero]
  · rfl
  · intro y hy
    have right : zz p.b y ∈ p.inactive :=
      .inl (fun a => f.ok.right.not_ge (by simpa using a.2))
    exact ⟨vanish _ (edges.2 y hy).1 (f.ok.inactive y), vanish _ (edges.2 y hy).2 right⟩

/-- Cauchy formula in the coordinate Z. The Jacobian and
denominator change the effective signal by a holomorphic factor,
1 at the sample. -/
lemma recover (hz : z ∈ p.dom) (he : p.rect.Inside z ∨ z ∈ p.inactive) :
    p.chart Z F (Z z) = F z := by
  let op := f.ok.opens
  let cv := f.ok.convex
  let G w := F w * (cz Z w / ddz Z z w)
  have g : p.Flash G :=
    f.mul ((h.hol.differentiate op).divide (h.hol.dd op cv hz) op (fun _ => h.divided hz))
  have e : EqOn (lens F Z (Z z)) (fun w => G w / (w - z)) p.dom := by
    intro w hw
    dsimp only [lens, G]
    rw [← h.hol.dd_formula op cv hz hw, mul_comm (w - z), ← div_div, mul_div_assoc]
  have val : G z = F z := by
    dsimp only [G]
    rw [ddz_self, div_self (h.ne hz), mul_one]
  have lies := f.ok.lies
  have formula : p.rect.loop (fun w => G w / (w - z)) = Rect.tau * G z := he.elim
    (fun a => Rect.simple op cv lies a g.hol)
    (fun b => Rect.simple_zero op cv lies hz g.hol (g.off z hz b)
      (cz_zero (op.inter open_inactive) ⟨hz, b⟩ (fun w hw => g.off w hw.1 hw.2)))
  rw [loop f, Rect.congr lies.edges e, formula, val, inv_mul_cancel_left₀ tau_ne]

lemma value (hz : p.rect.Inside z) : p.chart Z F (Z z) = F z :=
  h.recover f (h.ok.lies.mem hz) (.inl hz)

lemma derivative (hz : p.rect.Inside z) (hs : Z z ∈ sky m) :
    cz (p.chart Z F) (Z z) * cz Z z = cz F z := by
  have mem := h.ok.lies.mem hz
  have src : HasRegularDerivAlongAt z 1 Z (cz Z z) := (h.hol.cdat h.ok.opens mem 1).of_eq (mul_one _)
  have op : IsOpen {z | p.rect.Inside z} :=
    (isOpen_Ioo.preimage cre.continuous).inter (isOpen_Ioo.preimage cim.continuous)
  rw [← (((h.hol_chart f).cdat (open_sky _) hs _).comp src).eqn]
  exact dirDerivWithin_congr_open op hz (fun _ hw => h.value f hw) 1

/-- Localization. -/
lemma shadow {K : Set 𝓒} (closed : IsClosed K)
    (covers : ∀ z ∈ p.dom, cre z ∈ Icc p.e p.g → Z z ∈ K) (he : ζ ∉ K) :
    p.chart Z F ζ = 0 ∧ cz (p.chart Z F) ζ = 0 := by
  have off : EqOn (p.chart Z F) (fun _ => 0) Kᶜ := by
    intro w hw
    by_cases e : w ∈ Z '' p.dom
    · obtain ⟨a, ha, rfl⟩ := e
      have inactive : a ∈ p.inactive := .inl (fun b => hw (covers a ha b))
      exact (h.recover f ha (.inr inactive)).trans (f.off a ha inactive)
    · -- No pole at all.
      let op := h.ok.opens
      have hol : Hol (lens F Z w) p.dom :=
        (f.hol.mul (h.hol.differentiate op) op).divide (h.hol.sub (.const ..) op) op
          (fun a ha => sub_ne_zero.mpr fun E => e ⟨a, ha, E⟩)
      rw [loop f, Rect.zero h.ok.lies op hol, mul_zero]
  exact ⟨off he, cz_zero closed.isOpen_compl he off⟩

end Route

end Pane
end PressureFeedback.Orr

end

end OAI.MathematicalPhysics.NavierStokes
