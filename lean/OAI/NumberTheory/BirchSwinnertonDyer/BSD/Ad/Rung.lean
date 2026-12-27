module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Macro.FrameDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Macro.Glass
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Walk.Support
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Macro.Grid
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Macro.Edge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Pad.NodeFacts
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Pad.Heat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.ApiCompare
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Macro.Roll.Step
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Pad.ShearCost

/-!
# Path argument

Ad G.3–6 propagates a shifted defect along the path. Here tangency to anchors
gives the rigidity of squared distances needed to propagate sharp squares. See
`Walk/Support.lean` for the abstract ladder and other analytic lemmas and
`Macro/Glass.lean` for the lattice calculations.

This file:
1. Edge rigidity, square propagation and clipping. Culminates in
   `GermDiamond.frame_of_rung`, reducing to some analytic input.
2. Stop smoothing, the clamp and `Primer.stops`.
3. Heat-and-clamp, and conclusion (`Primer.frame`).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Ad

open _root_.Filter Filter Topology

namespace Macro

variable {I : Type} {e : Macro I}

open Obj

/-! # Edge rigidity, square propagation and clipping to a grid -/

namespace Roll

variable {J : Span} {x y x' y' : e.Roll J (Fin 2)}

lemma Edge.twice (h : x.Edge x') (k : y.Edge y') :
    (x.low y).Edge (x'.low y') ∧ (x.high y).Edge (x'.high y') :=
  ⟨h.low_pair k,h.high_pair k⟩

private lemma eq_iff_of_small {a b c : Dim e.full.u}
    (h : a.Small ∨ b.Small → a = b) (s : c.Small) :
    a = c ↔ b = c := by
  constructor
  · rintro rfl
    exact (h (.inl s)).symm
  · rintro rfl
    exact h (.inr s)

lemma Edge.rake_eq (h : x.Edge y)
    (s : (e.pullCost x.full).Small ∨ (e.pullCost y.full).Small) :
    e.pullCost x.full = e.pullCost y.full := by
  simp only [pullCost, rake, full, digits_peek _ e.rake_split.low.fits] at *
  exact h.tangency _ (fun _ _ _ => rfl) _ s

lemma Edge.trunk_eq (h : x.Edge y)
    (s : (e.pushCost x.full).Small ∨ (e.pushCost y.full).Small) :
    e.pushCost x.full = e.pushCost y.full := by
  simp only [pushCost, trunk, full, digits_peek _ e.rake_split.high.fits] at *
  exact h.tangency _ (fun _ _ _ => rfl) _ s

lemma Edge.tilt (h : x.Edge y) (s : e.InSight x.full) :
    e.tiltCost x.full = e.tiltCost y.full :=
  congrArg₂ _ (h.rake_eq (.inl s.pull)) (h.trunk_eq (.inl s.push))

lemma Edge.prism_eq (h : x.Edge y) (a : ℝ) :
    e.prismCost a x.full = e.prismCost a y.full := by
  simp only [prismCost, prism, full, digits_peek _ (e.fits_film _)]
  exact h.tangency _ (fun _ _ _ => rfl) _ (.inl (d2_small _ _ (by
    rw [span_prism]; simpa using Dim.small_ofReal 2)))

end Roll
namespace Roll

variable {x y x' y' : e.Roll .unit (Fin 2)}

lemma Edge.transport (h : x.Edge x') (k : y.Edge y') (s : e.InSight y.full)
    (d : x.full.Touch y.full) :
    x'.full.Touch y'.full ∧ (x.full.Kiss y.full → x'.full.Kiss y'.full) := by
  refine tilt_transfer x'.caps_unit y'.caps_unit h.tilt k.tilt ?_ s d
  rw [← full_low, ← full_low]
  exact (h.twice k).1.tilt

lemma Edge.cut (h : x.Edge y) : x.cut.Edge y.cut :=
  h.clip _

def Tiara (x y : e.Roll .unit (Fin 2)) : Prop :=
  e.Crown x.full y.full x.cut.full y.cut.full

private lemma tiara_iff : x.Tiara y ↔
    e.pushCost (x.low y).full = 0 ∧
    e.pullCost (x.high y).full = 2 ∧
    e.prismCost 1 (x.high y).full = 0 ∧
    e.prismCost (1/4) (x.cut.low y.cut).full = 0 ∧
    e.prismCost (3/4) (x.cut.high y.cut).full = 0 ∧
    e.prismCost (1/4) x.cut.full = Dim.ofReal _ (1/4) ∧
    e.prismCost (1/4) y.cut.full = Dim.ofReal _ (1/4) := by
  simp only [full_low, full_high]
  constructor <;> rintro ⟨a,b,c,d,g,r,s⟩ <;> exact ⟨a,b,c,d,g,r,s⟩

lemma Edge.tiara (h : x.Edge x') (k : y.Edge y') : x.Tiara y ↔ x'.Tiara y' := by
  obtain ⟨a,b⟩ := h.twice k
  obtain ⟨c,d⟩ := h.cut.twice k.cut
  have s : (2 : Dim e.full.u).Small := by simpa using Dim.small_ofReal 2
  rw [tiara_iff, tiara_iff, eq_iff_of_small a.trunk_eq Dim.small_zero,
    eq_iff_of_small b.rake_eq s, b.prism_eq, c.prism_eq, d.prism_eq,
    h.cut.prism_eq, k.cut.prism_eq]

end Roll

lemma Badge.facet {x y : e.Glass} (b : e.Badge x y) :
    Facet Span.core.width (·.digits (e.test 2).outer) (x ⊓ y) x y (x ⊔ y) := by
  rw [Span.core_width]
  refine ⟨⟨rfl,rfl⟩, ⟨inf_le_left, b.llen, ?_⟩, ⟨inf_le_right, b.rlen, ?_⟩, ?_⟩
  · rw [b.lsq]; norm_num
  · rw [b.rsq]; norm_num
  · refine sharp_digits_of_smaller (e.fits_film _) ?_ b.sharp
    refine Eventually.of_forall fun i j => ?_
    simp [Strip.outer, active, test, testBand, Band.le_iff]
    omega

lemma Roll.Tiara.badge {x y : e.Roll .unit (Fin 2)} (t : x.Tiara y) :
    e.Badge x.cut.full y.cut.full := by
  rw [Roll.Tiara, Roll.full_cut, Roll.full_cut] at t
  rw [Roll.full_cut, Roll.full_cut]
  exact t.badge x.caps_unit y.caps_unit

open Roll

variable {M A B J : e.Roll .unit (Fin 2)} {N : ℤ} {C : ℝ}

lemma Roll.Tiny.cut {x y : e.Roll .unit (Fin 2)} (h : x.Tiny y C) : x.cut.Tiny y.cut C := by
  rw [Tiny, ← dilate_cut, full_cut, full_cut]
  exact clip_mono h _ _

lemma Roll.Tame.cut {x y : e.Roll .unit (Fin 2)} (h : x.Tame y C) : x.cut.Tame y.cut C :=
  h.clip _

namespace GermDiamond

variable (g : e.GermDiamond M A B J)

include g

lemma tiara {x y : e.Roll .unit (Fin 2)} (x0 : x.full.Kiss B.full) (y1 : y.full.Kiss A.full) :
    x.Tiara y := by
  rw [Tiara, g.swap.cut_eq x0, g.cut_eq y1]
  exact g.swap.crown.change x0 y1

theorem frame
    (hN : 1 ≤ N) (hC : 0 < C)
    (p : ℤ → e.Roll .unit (Fin 2))
    (edge : Walk.Chain Roll.Edge N N p)
    (tame : ∀ i j, (p i).Tame (p j) C)
    (tiny : ∀ i j, (p i).Tiny (p j) C)
    (h0 : (p 0).full.Kiss B.full) (h1 : (p 1).full.Kiss A.full) :
    ∃ W, e.Frame N (C + 100*N + 100) W := by
  -- Now clip; the clipped path has a chain of sharp squares.
  have pair i (lo : -N ≤ i) (hi : i ≤ N) : (p i).Tiara (p (i+1)) :=
    Walk.spread (P := fun j => (p j).Tiara (p (j+1)))
      (by omega) (by omega) (g.tiara h0 (by simpa using h1))
      (fun j a _ => (edge j a (by omega)).tiara (edge (j+1) (by omega) (by omega))) i lo hi
  have shape : PathShape N C (fun i => (p i).cut) := {
    range := hN
    bound := hC
    width := by norm_num
    nodes i hi := by
      by_cases h : i ≤ N
      · exact (edge _ hi.1 h).cut.left
      · obtain rfl : i = N+1 := by have := hi.2; omega
        exact (edge N (by omega) le_rfl).cut.right
    edge _ hi := (edge _ hi.1 hi.2).cut
    tame _ _ _ _ := (tame _ _).cut
    tiny _ _ _ _ := (tiny _ _).cut
    square _ hi := (pair _ hi.1 hi.2).badge.facet
  }
  obtain ⟨W, grid, hz, ho⟩ := shape.grid
  -- Read center tile.
  have d := grid.center
  rw [hz, ho, g.swap.cut_eq h0, g.cut_eq h1] at d
  have m := g.swap.cut_meet.trans d.inf
  have j := g.swap.cut_join.trans d.sup
  exact ⟨W, grid, ⟨_, g.step.cut, m⟩,
    (g.amp.cut g.pure_top g.pure_bot g.ends g.width).congr j m⟩

end GermDiamond

/-- Finish from rung data.

`X i` are the pointwise witness types to build clamped representatives.
Every pointwise family is allowed; this makes diagonal selection of
paths (for `chain_min`) immediate.
`o` emits the clamped vertex; σ for conjugating witnesses.
`R` the rung: heat-and-clamp operation. -/
theorem GermDiamond.frame_of_rung
    (g : e.GermDiamond M A A.bar J)
    (hN : 1 ≤ N) (hC : 0 < C)
    {X : I → Type*}
    (o : (∀ i, X i) → e.Roll .unit (Fin 2))
    (p : ∀ i, X i → (e.s i).Pad .unit (Fin 2))
    (hp : ∀ x i, (o x).p i = p i (x i))
    (node : ∀ x, (o x).Node)
    (tame : ∀ x y, (o x).Tame (o y) C)
    (tiny : ∀ x y, (o x).Tiny (o y) C)
    (σ : (∀ i, X i) → (∀ i, X i))
    (bar : ∀ x, o (σ x) = (o x).bar)
    (R : (∀ i, X i) → (∀ i, X i) → (∀ i, X i) × (∀ i, X i))
    (seed : ∃ s t,
      (o s).full = A.bar.full ∧ (o t).full = A.full ∧
      (o (R s t).1).full.Kiss A.bar.full ∧ (o (R s t).2).full.Kiss A.full)
    (horiz : ∀ x y, (o x).full.Touch A.bar.full → (o y).full.Touch A.full →
      (o (R x y).1).Edge (o (R x y).2))
    (column : ∀ x y x' y', (o x).Edge (o x') → (o y).Edge (o y') →
      (o (R x y).1).Edge (o (R x' y').1) ∧ (o (R x y).2).Edge (o (R x' y').2))
    (contracts : ∀ x y x' y',
      (o (R x y).1).full.d2 (o (R x' y').1).full + (o (R x y).2).full.d2 (o (R x' y').2).full ≤
        (o x).full.d2 (o x').full + (o y).full.d2 (o y').full) :
    ∃ W, e.Frame N (C + 100*N + 100) W := by
  let f x := (o x).full
  let E x y := (o x).Edge (o y)
  let P x := (f x).Kiss A.bar.full
  let D x := (f x).Touch A.full
  let cost x := (f x).d2 A.full
  have near := g.touch.trans g.swap.touch.symm
  obtain ⟨s,t,s0,t0,s1,t1⟩ := seed
  let s' := (R s t).1
  let t' := (R s t).2
  change (f s').Kiss _ at s1
  change (f t').Kiss _ at t1
  have edge : E s' t' := horiz s t (by rw [s0]; exact Touch.refl _) (by rw [t0]; exact Touch.refl _)
  have sight := g.sight.touch (s1.touch.trans g.swap.touch)
  have bounded x y (e' : E x y) (d : D x) : D y :=
    (Edge.transport e' edge sight ((Touch.trans d near).trans s1.symm.touch)).1.trans t1.touch
  have pivot x y (e' : E x y) (d : P x) : (f y).Kiss A.full := by
    have i := Kiss.trans d s1.symm
    exact ((Edge.transport e' edge sight i.touch).2 i).trans t1
  suffices ∃ x, Walk.Chain E N N x ∧ P (x 0) by
    obtain ⟨x,h,d⟩ := this
    have i := h 0 (by omega) (by omega)
    rw [zero_add] at i
    exact g.frame hN hC (fun j => o (x j)) h (fun _ _ => tame ..)
      (fun _ _ => tiny ..) d (pivot _ _ i d)
  refine Walk.ladder E P D cost σ R ⟨_,_,edge,s1⟩
    (fun x d => (Kiss.touch d).trans near.symm) bounded ?_ ?_
    (fun x y dx dy => horiz x y (Touch.trans dx near) dy)
    column ?_ ?_ (by omega) (by omega)
  · intro x y ey d
    rw [show P (σ y) = ((o (σ y)).full.d2 A.bar.full = 0) from rfl,
      bar, Roll.bar, Roll.bar, d2_act]
    exact pivot _ _ ey d
  · intro x y ey
    unfold E
    rw [bar, bar]
    exact Edge.reverse ey
  · -- no-drop ⇒ preserve pivot
    intro x y px dy low
    have k := contracts x y s t
    change (o x).full.d2 _ = 0 at px
    rw [s0, t0, px, zero_add] at k
    let a := (R x y).1
    let b := (R x y).2
    change (f a).d2 (f s') + (f b).d2 (f t') ≤ cost y at k
    have lim : (f b).Touch (f t') := (Touch.small dy).of_nonneg_le
      (d2_nonneg ..) ((le_add_of_nonneg_left (d2_nonneg ..)).trans k)
    have back := t1.symm.d2_right lim
    have k' := k.trans (low.trans_eq back)
    have z := (add_le_iff_nonpos_left).mp k'
    exact Kiss.trans (z.antisymm (d2_nonneg ..)) s1
  · intro n m x path hx
    refine Walk.chain_min (c := cost)
      (fun i a b => World.Pad.H (p i a, p i b) * (e.s i).k / (e.s i).r) ?_
      (fun i a => dist (p i a) (A.p i) ^ 2) ?_ (fun _ => d2_nonneg ..)
      path hx
    · intro a b
      simp only [← hp]
      exact ⟨fun h => h.low, fun h => ⟨node _,node _,⟨C,hC,tame ..⟩,h⟩⟩
    · intro a
      simp only [cost, f, d2_full, hp]

end Macro
end BSD.Ad

namespace BSD.Ad

/-!
# The clamp

Smooth the marker to reduce dilation speed; this gives a stop
with cheap diagonal heat across which to carry out comparisons.
Use it and its dilate as the two stops.

`Primer.stops` constructs the two stops for an activation seed.
-/

open CAT _root_.Filter Filter Topology

namespace World.Pad

/-- The two stops: `l` as below, and `u` obtained by dilating. -/
structure Clamp (S : World) (P : ℝ) where
  pos : 0 < P
  l : S.Pad .unit (Fin 2)
  l_loc : l.Local
  l_node : l.Node
  l_fixed : l.bar = l
  l_speed : l.Speed (2 / √(S.k : ℝ))

namespace Clamp

variable {S : World} {P : ℝ}
variable {x y : S.Pad .unit (Fin 2)}
variable (c : Clamp S P)

def u : S.Pad .unit (Fin 2) :=
  c.l.dilate (-(P+2) * S.k)

lemma u_loc : c.u.Local := c.l_loc.dilate _

lemma u_node : c.u.Node :=
  c.l_node.dilate _

lemma u_fixed : c.u.bar = c.u := by
  rw [bar, u, dilate_act, ← bar, c.l_fixed]

lemma u_speed : c.u.Speed (2 / √(S.k : ℝ)) :=
  c.l_speed.dilate _

/-- Clamp by comparators: high output with l, then low output with u. -/
def grab (x : S.Pad .unit (Fin 2)) : S.Pad .unit (Fin 2) :=
  (x.high c.l).low c.u

lemma loc (x : S.Pad .unit (Fin 2)) : (c.grab x).Local := by
  obtain ⟨K,-,wl,cu,wu⟩ := c.l_loc.common c.u_loc
  obtain ⟨K', h⟩ := compare_rate (Fin 2) K
  exact local_of_rates (cu.low_right _) (h.2 (wl.high_right x) wu)

lemma node (hx : x.Node) : (c.grab x).Node :=
  (hx.high c.l_node).low c.u_node

lemma conj (x : S.Pad .unit (Fin 2)) : c.grab x.bar = (c.grab x).bar := by
  change _ = (c.grab x).act _
  rw [grab, grab, act_low, act_high]
  change _ = (x.bar.high c.l.bar).low c.u.bar
  rw [c.l_fixed, c.u_fixed]

lemma nonexp (x y : S.Pad .unit (Fin 2)) :
    dist (c.grab x) (c.grab y) ^ 2 ≤ dist x y ^ 2 := by
  have h := dist_compare x c.l y c.l
  have k := dist_compare (x.high c.l) c.u (y.high c.l) c.u
  simp only [dist_self, zero_pow (by decide : (2:ℕ) ≠ 0), add_zero] at h k
  exact ((le_add_of_nonneg_right (sq_nonneg _)).trans k).trans
    ((le_add_of_nonneg_left (sq_nonneg _)).trans h)

private lemma constants {p k : ℝ} (hp : 0 < p) (hk : 1 ≤ k) :
    2 * Real.exp ((p+2)*k) + 2 ≤ Real.exp ((p+6)*k) := by
  have h : 1 ≤ Real.exp ((p+2)*k) := Real.one_le_exp_iff.mpr
    (mul_nonneg (by positivity) (by linarith))
  have h' := Real.add_one_le_exp (4*k)
  rw [show (p+6)*k = (p+2)*k + 4*k by ring, Real.exp_add]
  nlinarith

lemma spd (x y : S.Pad .unit (Fin 2)) :
    (c.grab x).SPD (c.grab y) (Real.exp ((P+6)*S.k)) := by
  have lu : c.l.SPD c.u (2 * Real.exp ((P+2)*S.k)) := by
    have hh := (c.l_node.spd c.l_loc).dilate_dilate 0 (-(P+2)*S.k)
    rwa [dilate_zero, show (0:ℝ)-(-(P+2)*S.k)=(P+2)*S.k by ring] at hh
  have uu : c.u.SPD c.u 2 := c.u_node.spd c.u_loc
  refine SPD.mono ?_ (constants c.pos (by exact_mod_cast S.hk))
  exact ((lu.from_high_right _).from_low uu).to_low_right _

lemma pair (x y : S.Pad .unit (Fin 2)) :
    (c.grab x).PairSPD (c.grab y) (Real.exp ((P+6)*S.k)) :=
  ⟨c.spd _ _, c.spd _ _⟩

lemma easy (hx : x.Node) (hy : y.Node) :
    Easy (c.grab x, c.grab y) :=
  (c.node hx).easy (c.node hy) (c.loc x) (c.loc y) (c.pair ..)

lemma heat (h : Easy (x,y)) :
    H (c.grab x, c.grab y) ≤ H (x,y) + 16 / S.k := by
  obtain ⟨el,bl⟩ := c.l_node.diagonal c.l_speed
  obtain ⟨eu,bu⟩ := c.u_node.diagonal c.u_speed
  obtain ⟨ez,bz⟩ := h.high el
  refine ((ez.low eu).2.trans (add_le_add (bz.trans (add_le_add le_rfl bl)) bu)).trans ?_
  rw [add_assoc, div_pow, Real.sq_sqrt S.k_pos.le]
  exact le_of_eq (by ring)

lemma heat₂ {q : Couple S .unit} (h : Easy q) :
    H (c.grab (c.grab q.1), c.grab (c.grab q.2)) ≤ H q + 32 / S.k :=
  ((c.heat (c.easy h.fst h.snd)).trans (add_le_add (c.heat h) le_rfl)).trans
    (le_of_eq (by ring))

lemma nonexp₂ (x y : S.Pad .unit (Fin 2)) :
    dist (c.grab (c.grab x)) (c.grab (c.grab y)) ^ 2 ≤ dist x y ^ 2 :=
  (c.nonexp ..).trans (c.nonexp ..)

end Clamp

/-! ### Smoothing the marker -/

variable {S : World} {x y : S.Pad .unit (Fin 2)}

def Orb (x y : S.Pad .unit (Fin 2)) : Prop :=
  y ∈ mixHull (x.dilate '' Set.Icc 0 (S.k:ℝ))

private lemma orbit_continuous (z : S.Pad .unit (Fin 2)) :
    Continuous z.dilate := by
  exact continuous_iff_continuousAt.mpr fun t => tendsto_act
    ((Real.continuous_exp.tendsto t).smul tendsto_const_nhds)
    (exp_det _) tendsto_const_nhds

private lemma orb_speed (hr : x.Round) (hl : x.Local) :
    ∃ y, x.Orb y ∧ y.Speed (2 / √(S.k:ℝ)) := by
  have hk := S.k_pos
  refine Walk.smooth (k := (S.k:ℝ)) (c := 2 / √(S.k:ℝ)) (fun t z => z.dilate t) dilate_zero
    (fun s t z => by rw [dilate_dilate, add_comm])
    (fun _ => isometry_act _) orbit_continuous x hk ?_
  apply le_of_sq_le_sq _ (by positivity)
  refine (hr.growth hl _).trans ?_
  rw [mul_pow, div_pow, Real.sq_sqrt hk.le, abs_of_pos hk,
    sq (S.k:ℝ), ← mul_assoc, div_mul_cancel₀ _ hk.ne']
  norm_num
  linarith

private lemma Orb.keeps (h : x.Orb y) {p : Set (S.Pad .unit (Fin 2))}
    (hc : IsClosed p) (hm : MixClosed p)
    (hp : ∀ t ∈ Set.Icc 0 (S.k:ℝ), x.dilate t ∈ p) : y ∈ p :=
  mixHull_min hc hm (Set.image_subset_iff.mpr hp) h

private lemma Orb.fixed (h : x.Orb y) (hx : x.bar = x) : y.bar = y := by
  have hi : Isometry (fun z : S.Pad .unit (Fin 2) => z.bar) := isometry_act _
  refine h.keeps (p := {z | z.bar = z}) (isClosed_eq hi.continuous continuous_id')
    (.fixed (fun _ _ => (hi.dist_eq ..).le)) ?_
  intro t _
  change (x.dilate t).bar = _
  rw [bar, dilate_act, ← bar, hx]

private lemma Orb.node (h : x.Orb y) (hx : x.Node) : y.Node :=
  h.keeps isClosed_node ⟨fun {_} _ {_ _} a b => Node.mix a b _⟩ (fun t _ => hx.dilate t)

private lemma orb_rates (K : ℝ) : ∃ K', ∀ {S : World} {x y : S.Pad .unit (Fin 2)},
    x.Orb y →
    (x.Cool K 0 → y.Cool K' 0) ∧
    (x.Warm K 0 → y.Warm K' (S.k / Real.log 2)) := by
  have pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨K', tr⟩ := act_scalar_rate (Fin 2) K
  refine ⟨K', fun {T} {z w} h => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · refine h.keeps (p := {q | q.Cool K' 0})
      (cool_stable ..).closed (cool_stable ..).mix (fun t ht => ?_)
    exact ((tr t).1 hx).mono le_rfl (by simpa using div_nonneg ht.1 pos.le)
  · refine h.keeps (p := {q | q.Warm K' (T.k / Real.log 2)})
      (warm_stable ..).closed (warm_stable ..).mix (fun t ht => ?_)
    exact ((tr t).2 hx).mono le_rfl
      (by simpa using div_le_div_of_nonneg_right ht.2 pos.le)

private lemma Orb.loc (h : x.Orb y) (hx : x.Local) : y.Local :=
  let ⟨K,hc,hw⟩ := hx
  let ⟨_,k⟩ := orb_rates K
  local_of_rates ((k h).1 hc) ((k h).2 hw)

private lemma orb_clamp {P : ℝ} (hp : 0 < P)
    (hn : x.Node) (hl : x.Local) (hf : x.bar = x) :
    ∃ c : Clamp S P, x.Orb c.l := by
  obtain ⟨y,h,s⟩ := orb_speed hn.round hl
  exact ⟨⟨hp, y, h.loc hl, h.node hn, h.fixed hf, s⟩, h⟩

end World.Pad

namespace Macro

/-! ### Applying at macro scale -/

open World.Pad

variable {I : Type} {e : Macro I}
variable {M A J : e.Roll .unit (Fin 2)} {P : ℝ}

/-- Family of clamps. -/
structure Rails (e : Macro I) (P : ℝ) where
  c (i : I) : Clamp (e.s i) P

namespace Rails

variable (r : e.Rails P)

def L : e.Roll .unit (Fin 2) :=
  ⟨fun i => (r.c i).l, fun i => (r.c i).l_node.round, fun i => (r.c i).l_loc⟩

def U : e.Roll .unit (Fin 2) :=
  r.L.dilate (fun i => -(P+2)*(e.s i).k)

def clamp (x : e.Roll .unit (Fin 2)) : e.Roll .unit (Fin 2) :=
  (x.high r.L).low r.U

lemma p_clamp (x : e.Roll .unit (Fin 2)) (i : I) :
    (r.clamp x).p i = (r.c i).grab (x.p i) := rfl

def Holds (x : e.Roll .unit (Fin 2)) : Prop :=
  r.L.full ≤ x.full ∧ x.full ≤ r.U.full

include r in
lemma pos : 0 < P :=
  let ⟨i,_⟩ := (eventually_true e.filter).exists
  (r.c i).pos

lemma holds (x : e.Roll .unit (Fin 2)) : r.Holds (r.clamp x) := by
  rw [Holds, clamp, Roll.full_low, Roll.full_high]
  refine ⟨le_inf le_sup_right (Roll.le_dilate _ (Eventually.of_forall fun i => ?_)), inf_le_right⟩
  exact mul_nonpos_of_nonpos_of_nonneg (by linarith [r.pos]) (by positivity)

lemma held {x : e.Roll .unit (Fin 2)} (h : r.Holds x) :
    (r.clamp x).full = x.full := by
  rw [clamp, Roll.full_low, Roll.full_high, sup_eq_left.mpr h.1, inf_eq_left.mpr h.2]

lemma tiny (x y : e.Roll .unit (Fin 2)) : (r.clamp x).Tiny (r.clamp y) (P+6) := by
  refine le_trans ((Roll.dilate_full_le ..).mpr (r.holds x).2)
    (le_trans ?_ (r.holds y).1)
  rw [U, Roll.dilate_dilate]
  refine Roll.dilate_le _ (Eventually.of_forall fun i => ?_)
  simp only [Pi.add_apply, ← add_mul]
  exact mul_nonneg (by linarith) (by positivity)

lemma tame (x y : e.Roll .unit (Fin 2)) : (r.clamp x).Tame (r.clamp y) (P+6) :=
  Eventually.of_forall fun i => (r.c i).pair _ _

private lemma bracket (p : e.Primer P M A J)
    (h : ∀ i, (M.p i).Orb (r.L.p i)) :
    r.L.full ≤ M.full ∧ J.full ≤ r.U.full := by
  have mc := p.diamond.step.cool
  have mw := p.diamond.step.warm
  have lc : r.L.Cool 0 :=
    let ⟨K,k⟩ := mc
    let ⟨_,q⟩ := orb_rates K
    ⟨_, k.mono fun i => (q (h i)).1⟩
  have lw : r.L.Warm (fun i => (e.s i).k / Real.log 2) :=
    let ⟨K,k⟩ := mw
    let ⟨_,q⟩ := orb_rates K
    ⟨_, k.mono fun i => (q (h i)).2⟩
  have uw : r.U.Warm (fun i => -P*(e.s i).k) := by
    refine (lw.dilate _).mono (Eventually.of_forall fun i => ?_)
    rw [← add_div, div_le_iff₀ (Real.log_pos (by norm_num))]
    have h1 : Real.log 2 ≤ 1 := by
      simpa only [show (2:ℝ)-1=1 by norm_num] using Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    have h2 := (e.s i).k_pos
    have h3 := mul_nonneg r.pos.le h2.le
    linarith [mul_le_mul_of_nonneg_left h1 h3]
  exact ⟨lc.le mc mw, Roll.cool_le_warm p.cool uw mc mw⟩

end Rails

/-- Obtain stops properly bracketing the seed (hence the clamp fixes
its arms in full order). -/
lemma Primer.stops (p : e.Primer P M A J) (hp : 0 < P) :
    ∃ r : e.Rails P, r.Holds A.bar ∧ r.Holds A := by
  have mfix i : (M.p i).bar = M.p i := by rw [← Roll.p_bar, p.fixed]
  choose c h using fun i => orb_clamp hp (p.marker i) (M.loc i) (mfix i)
  let r : e.Rails P := ⟨c⟩
  obtain ⟨lo,hi⟩ := r.bracket p h
  rw [p.diamond.meet, le_inf_iff] at lo
  rw [p.diamond.join, sup_le_iff] at hi
  exact ⟨r, ⟨lo.2,hi.2⟩, ⟨lo.1,hi.1⟩⟩

end Macro
end BSD.Ad

namespace BSD.Ad

open _root_.Filter Filter Topology

namespace Macro

variable {I : Type} {e : Macro I}

/-!
# Heat-and-clamp rung

Here we build `Rails.rung` on literal representatives and use it to conclude the
path argument in `Primer.frame`.
-/

open World.Pad Obj

variable {M A J : e.Roll .unit (Fin 2)} {P : ℝ}

namespace Rails

variable (r : e.Rails P)

/-- Pointwise input data for a vertex. Clamp these to obtain vertices,
actual representatives. -/
structure Input (e : Macro I) (i : I) where
  val : (e.s i).Pad .unit (Fin 2)
  loc : val.Local
  node : val.Node

abbrev Vertex (e : Macro I) := ∀ i, Input e i

def Vertex.raw (x : Vertex e) : e.Roll .unit (Fin 2) :=
  ⟨fun i => (x i).val, fun i => (x i).node.round, fun i => (x i).loc⟩

def Vertex.ofNode {x : e.Roll .unit (Fin 2)} (hx : x.Node) : Vertex e :=
  fun i => ⟨_, x.loc i, hx i⟩

def Vertex.sigma (x : Vertex e) : Vertex e :=
  Vertex.ofNode (x := x.raw.bar) (fun i => (x i).node.bar)

/-- Vertex as used in the chains: emit a clamped representative. -/
def o (x : Vertex e) := r.clamp x.raw

lemma o_node (x : Vertex e) : (r.o x).Node :=
  fun i => (r.c i).node (x i).node

lemma o_sigma (x : Vertex e) : r.o x.sigma = (r.o x).bar :=
  Roll.ext fun i => (r.c i).conj _

/-- Emitted pair, pointwise. -/
def pair (x y : Vertex e) (i : I) : Couple (e.s i) .unit :=
  ((r.o x).p i, (r.o y).p i)

/-- Heat step. -/
def hot (x y : Vertex e) (i : I) : Couple (e.s i) .unit :=
  roast (Walk.steps (e.s i).k (e.s i).r) (r.pair x y i)

lemma easy (x y : Vertex e) (i : I) : Easy (r.pair x y i) :=
  (r.c i).easy (x i).node (y i).node

lemma hot_easy (x y : Vertex e) (i : I) : Easy (r.hot x y i) :=
  roast_easy (r.easy ..) _

/-- The rung. Emitting this will clamp twice after heat. -/
def rung (x y : Vertex e) : Vertex e × Vertex e :=
  (fun i => ⟨_, (r.c i).loc _, (r.c i).node (r.hot_easy x y i).fst⟩,
   fun i => ⟨_, (r.c i).loc _, (r.c i).node (r.hot_easy x y i).snd⟩)

lemma rung_fst (x y : Vertex e) (i : I) :
    (r.o (r.rung x y).1).p i = (r.c i).grab ((r.c i).grab (r.hot x y i).1) := rfl

lemma rung_snd (x y : Vertex e) (i : I) :
    (r.o (r.rung x y).2).p i = (r.c i).grab ((r.c i).grab (r.hot x y i).2) := rfl

/-! ### Nonexpansion -/

lemma contracts (x y x' y' : Vertex e) :
    (r.o (r.rung x y).1).full.d2 (r.o (r.rung x' y').1).full +
      (r.o (r.rung x y).2).full.d2 (r.o (r.rung x' y').2).full ≤
    (r.o x).full.d2 (r.o x').full + (r.o y).full.d2 (r.o y').full := by
  simp only [Roll.d2_full, ← dense_add, rung_fst, rung_snd]
  refine e.dense_mono (Eventually.of_forall fun i =>
    (add_le_add ((r.c i).nonexp₂ ..) ((r.c i).nonexp₂ ..)).trans ?_)
  exact roast_apart_le (r.easy x y i) (r.easy x' y' i) _

lemma motion (x y : Vertex e) :
    (r.o (r.rung x y).1).full.d2 (r.o x).full +
      (r.o (r.rung x y).2).full.d2 (r.o y).full ≤
    e.dense (fun i => apart (r.hot x y i) (r.pair x y i)) := by
  -- Can clamp inputs twice more without change on full.
  have idem z : (r.clamp (r.clamp (r.o z))).full = (r.o z).full :=
    (r.held (r.holds _)).trans (r.held (r.holds _))
  rw [← idem x, ← idem y]
  simp only [Roll.d2_full, ← dense_add, rung_fst, rung_snd, p_clamp]
  exact e.dense_mono (Eventually.of_forall fun i =>
    add_le_add ((r.c i).nonexp₂ ..) ((r.c i).nonexp₂ ..))

/-! ### Column edges -/

private lemma edge {x y : Vertex e} (a : I → ℝ)
    (ha : Tendsto (fun i => a i * (e.s i).k / (e.s i).r) e.filter (𝓝 0))
    (bnd : ∀ i, H (r.pair x y i) ≤ a i + 32 / (e.s i).k) :
    (r.o x).Edge (r.o y) := by
  refine ⟨r.o_node _, r.o_node _, ⟨P+6, by linarith [r.pos], r.tame _ _⟩, ?_⟩
  exact Walk.low_of_le (fun i => (e.s i).k_pos) e.tendsto_r ha
    (Eventually.of_forall fun i => ⟨H_nonneg _, bnd i⟩)

private lemma column_bound (x y x' y' : Vertex e) (i : I) :
    H (r.pair (r.rung x y).1 (r.rung x' y').1 i) ≤
      H (r.pair x x' i) + H (r.pair y y' i) + 32 / (e.s i).k ∧
    H (r.pair (r.rung x y).2 (r.rung x' y').2 i) ≤
      H (r.pair x x' i) + H (r.pair y y' i) + 32 / (e.s i).k := by
  obtain ⟨l,m,h⟩ := roast_column (r.easy x y i) (r.easy x' y' i)
    (r.easy x x' i) (r.easy y y' i) (Walk.steps (e.s i).k (e.s i).r)
  exact ⟨((r.c i).heat₂ l).trans
      (add_le_add ((le_add_of_nonneg_right (H_nonneg _)).trans h) le_rfl),
    ((r.c i).heat₂ m).trans
      (add_le_add ((le_add_of_nonneg_left (H_nonneg _)).trans h) le_rfl)⟩

lemma column (x y x' y' : Vertex e)
    (hx : (r.o x).Edge (r.o x')) (hy : (r.o y).Edge (r.o y')) :
    (r.o (r.rung x y).1).Edge (r.o (r.rung x' y').1) ∧
    (r.o (r.rung x y).2).Edge (r.o (r.rung x' y').2) := by
  let a i := H (r.pair x x' i) + H (r.pair y y' i)
  have ha : Tendsto (fun i => a i * (e.s i).k / (e.s i).r) e.filter (𝓝 0) := by
    simpa only [a, pair, add_mul, add_div, add_zero] using hx.low.add hy.low
  exact ⟨r.edge a ha fun i => (r.column_bound x y x' y' i).1,
    r.edge a ha fun i => (r.column_bound x y x' y' i).2⟩

/-! ### Heat gain

From the primer seed control: on both inputs within finite d²
of the arms, emits an edge. For d² zero also has motion of d² zero.
-/

private lemma gain (p : e.Primer P M A J) (x y : Vertex e) {d : ℝ}
    (hd : (r.o x).full.d2 A.bar.full + (r.o y).full.d2 A.full = ↑d) :
    (r.o (r.rung x y).1).Edge (r.o (r.rung x y).2) ∧
      (d = 0 → (r.o (r.rung x y).1).full.Kiss (r.o x).full ∧
        (r.o (r.rung x y).2).full.Kiss (r.o y).full) := by
  obtain ⟨C,_,seed⟩ := p.seed
  let h i := H (r.hot x y i)
  let a i := apart (r.pair x y i) ((A.p i).bar, A.p i)
  let b i := apart (r.hot x y i) (r.pair x y i)
  have ha : e.dense a = ↑d := by
    rw [← hd, Roll.d2_full, Roll.d2_full, ← dense_add]
    rfl
  obtain ⟨low, small⟩ := Walk.gain (h := h) (b := b) (C := C)
    (fun i => (e.s i).k_pos) e.tendsto_r
    (fun _ => apart_nonneg ..) (fun _ => H_nonneg ..)
    (e.dense_eq_ofReal.mp ha)
    (fun _ eps => (seed _ eps).mono fun i est => est _ (r.easy x y i) _)
  constructor
  · exact r.edge h low fun i => (r.c i).heat₂ (r.hot_easy x y i)
  · intro z
    have hb : e.dense b = 0 := e.dense_eq_zero.mpr (small z)
    have mov := (r.motion x y).trans_eq hb
    exact (add_eq_zero_iff_of_nonneg (d2_nonneg ..) (d2_nonneg ..)).mp
      (mov.antisymm (add_nonneg (d2_nonneg ..) (d2_nonneg ..)))

lemma horiz (p : e.Primer P M A J) (x y : Vertex e)
    (hx : (r.o x).full.Touch A.bar.full) (hy : (r.o y).full.Touch A.full) :
    (r.o (r.rung x y).1).Edge (r.o (r.rung x y).2) :=
  (r.gain p x y (hx.small.add hy.small).ofReal_real.symm).1

lemma seed (p : e.Primer P M A J) (hb : r.Holds A.bar) (ha : r.Holds A) :
    ∃ s t,
      (r.o s).full = A.bar.full ∧ (r.o t).full = A.full ∧
      (r.o (r.rung s t).1).full.Kiss A.bar.full ∧
      (r.o (r.rung s t).2).full.Kiss A.full := by
  let t := Vertex.ofNode p.activation
  let s := t.sigma
  have hs : (r.o s).full = A.bar.full := r.held hb
  have ht : (r.o t).full = A.full := r.held ha
  refine ⟨s,t,hs,ht,?_⟩
  rw [← hs, ← ht]
  exact (r.gain p s t (d := 0) (by simp [hs, ht])).2 rfl

end Rails

/-- Path propagation, from seed to grid. -/
theorem Primer.frame (p : e.Primer P M A J) (hp : 0 < P)
    (N : ℤ) (hN : 1 ≤ N) :
    ∃ W, e.Frame N (P + 6 + 100*N + 100) W := by
  obtain ⟨r,hb,ha⟩ := p.stops hp
  exact p.diamond.frame_of_rung hN (show 0 < P+6 by positivity)
    (X := Rails.Input e)
    r.o (fun i z => (r.c i).grab z.val) (fun _ _ => rfl)
    r.o_node (fun _ _ => r.tame _ _) (fun _ _ => r.tiny _ _)
    _ r.o_sigma r.rung
    (r.seed p hb ha) (r.horiz p) r.column r.contracts

end Macro
end BSD.Ad

end OAI.NumberTheory.BirchSwinnertonDyer
