module

public import OAI.NumberTheory.Langlands.BlochKato.Pump.Deck.Casting
import Mathlib.Tactic.LinearCombination

/-!
# Assembling contacts

The portico poster gives a patch of contact geometries with calibration
of gaps. Lean degrees of slack are recorded explicitly so they need not
propagate beyond the contact mechanism. First: upper bounds on gaps and
consequent lower bound on overlaps.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Pump

open Section Section.Fam

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] {B : Surface G}
  {F : Fam B.D}

namespace Deck

variable (D : Deck F)
  {s : Scale} {b a o : Band B} (w : Belt b a)

open _root_.Filter hiding map_sup map_inf map_top
open scoped ENNReal

section

variable {D w} {x y : F.Generic}

lemma Tight.total (t : D.Tight w s) :
    (fun k => ((D.poster w).color k).total) =ᶠ[w.weather] D.span w :=
  t.finite.mono fun _ f => D.total w _ f

variable {f g : Sky G → F.Generic}

lemma holes_eq (t : D.Tight w s) : holes w (D.poster w) f g =
    w.air fun k => (D.tunnel w k).d (D.tile w (f k)) (D.tile w (g k)) :=
  w.air_congr (t.finite.mono fun _ f => f.lack ..)

lemma Tight.fair_gap (t : D.Tight w s) (f g : Sky G → F.Generic) :
    w.Fair fun k => (D.tunnel w k).d (D.tile w (f k)) (D.tile w (g k)) :=
  t.fair.below (t.finite.mono fun _ q => ⟨Tunnel.nn .., q.bound ..⟩)

lemma Coals.rk {ι : Type} {f : ι → F.Generic} (hf : D.Coals s x f) (i) :
    rk (f i) = rk x := by
  rcases hf.like i with rfl|⟨σ, _, e⟩
  · rfl
  · rw [←e, σ.rk_generic]

variable [F.Sound] [VentAPI] [SecondCountableTopology G]

namespace Valid

variable (h : D.Valid) (V : w.Valid s)
include h V

lemma smoky (hf : D.Coals s x f) (d : B.D)
    {u v : Sky G → ℝ} (a : w.Fair u) (b' : w.Fair v)
    (e : ∀ᶠ k in w.weather,
      u k ≤ v k + (D.smoke w d (f k) k + 3*D.alpha w k)) :
    w.air u ≤ w.air v + s (-9000) := by
  have p := h.price_soot V (sillProfile w d) hf.root
  have t := h.tight V
  have l : w.air (D.smoke w d x) ≤ s (-9500) :=
    s.peel V.large (p.cost.trans (s.two.mul (s.cap 2).sq).le) _
  have l2 : w.air (D.alpha w) ≤ s (-9500) :=
    t.budget.trans ((s.two.mul (s.cap _)).atMost _)
  have c := w.air_mono a (b'.add ((show w.Fair (D.smoke w d x) from p.fair).add
    (t.fairAlpha.mul 3))) (by
      filter_upwards [e, V.ok.live] with k l hk
      simpa only [smoke, h.soot_relit (k := k) (V.ok.good _ hk.1) _ (hf.like k)] using l)
  rw [Belt.air_add, Belt.air_add, Belt.air_mul] at c
  linear_combination c + l + 3*l2 + ((s.const 4).mul (s.cap (-9500))).atMost (-9000)

lemma holes_generic (hf : D.Coals s x f) (hg : D.Coals s y g) :
    holes w (D.poster w) f g ≤
      (w.air fun k => D.span w k * gap (f k) (g k)) + s (-9000) := by
  have t := h.tight V
  rw [holes_eq t]
  refine h.smoky V hg b.D (t.fair_gap _ _) (t.fair.below ?_) ?_
  · exact Eventually.of_forall fun k =>
      ⟨mul_nonneg (D.span_nn ..) (gap_nonneg ..), mul_le_of_le_one_right (D.span_nn ..)
        ((sub_le_self _ (rk_nonneg _)).trans ((rk_mono le_top).trans_eq F.basic.rk_top))⟩
  · let := hf.finite.fintype
    let := hg.finite.fintype
    have a (x : Set.range f) : D.Safe x.1 (s 2) := by rcases x with ⟨_, k, rfl⟩; exact hf.each k
    have b (y : Set.range g) : D.Safe y.1 (s 2) := by rcases y with ⟨_, k, rfl⟩; exact hg.each k
    filter_upwards [eventually_all.mpr fun x => eventually_all.mpr fun y =>
      h.generic_gap V (a x) (b y)] with k q
    exact q ⟨_, k, rfl⟩ ⟨_, k, rfl⟩

lemma holes_aperture {c e C δ}
    (go : o.Good) (hit : w.Hits o c) (ce : (B.age e).Compact)
    (cast : D.Cast w o.D e) (tst : w.Tests o e 1 (C+δ))
    (δ₀ : 0 ≤ δ) (δs : δ ≤ s (-10000))
    {f g} (hf : D.Coals s x f) (hg : D.Coals s y g) :
    holes w (D.poster w) (f ∘ c) (g ∘ c) ≤ C * D.dend o f g + s (-8000) := by
  have t := h.tight V
  obtain ⟨fair, r⟩ := h.drag_test V go hit ce tst
    (fun j => (hf.each j).regular) (fun j => (hg.each j).regular)
  rw [holes_eq t]
  refine (h.smoky V (hg.along c) o.D (t.fair_gap _ _) fair ?_).trans ?_
  · filter_upwards [V.ok.live, eventually_all.mpr fun j => cast.gap h V (go.nn j)
      (go.compact j) (go.le j) (hf.each j) (hg.each j)] with k hk q
    exact q _ (hit.foot go hk)
  · linear_combination r + δ * D.dend_le o f g + δs +
      ((s.cap (-10000)).add (s.cap (-9000))).atMost (-8000)

lemma holes_left {f g} (hf : D.Coals s x f) (hg : D.Coals s y g) :
    holes w (D.poster w) (f ∘ w.l) (g ∘ w.l) ≤ 1 * D.dend b f g + s (-8000) :=
  h.holes_aperture V V.left V.l V.right.compactD (h.cast_l V) V.tests_l (s.nn _) le_rfl hf hg

lemma span_lower : 1 - s (-10000) ≤ w.air (D.span w) := by
  obtain ⟨f, l⟩ := h.rho_budget V
  exact l.trans (w.air_mono f (h.tight V).fair ((h.sunny V).mono fun _ q =>
    sub_nonneg.mp q.alpha_nn))

lemma gleams_eq (f g) :
    gleams w (D.poster w) f g =
      w.air (D.span w) - holes w (D.poster w) (fun _ => ⊤) f - holes w (D.poster w) f g := by
  rw [holes_eq (h.tight V), holes_eq (h.tight V), ← Belt.air_sub, ← Belt.air_sub]
  refine w.air_congr ?_
  filter_upwards [(h.tight V).finite] with k n
  change (D.tunnel w k).over (D.tile w (f k)) (D.tile w (g k)) =
    (D.tunnel w k).len - (D.tunnel w k).d (D.tile w ⊤) _ - (D.tunnel w k).d _ _
  rw [← n.lack (D.tile w (f k)) _, tile_top]
  change _ = _ - (D.tunnel w k).d (D.tunnel w k).hi _ - _
  rw [← n.over_diag]
  ring

lemma dots_le {f g} (hf : D.Coals s x f) (hg : D.Coals s y g) :
    D.dots b f g ≤ gleams w (D.poster w) (f ∘ w.l) (g ∘ w.l) + s (-2000) := by
  have fit : D.Fit (.ind x) (s 2) := hf.root
  have top : D.Safe ⊤ (s 2) := by simpa using fit.cut 0

  have t : D.Coals s ⊤ (fun _ : b.Cell => ⊤) :=
    ⟨top, fun _ => top, fun _ => .inl rfl, Set.finite_range _⟩
  have id : D.dots b f g = 1 - D.dend b (fun _ => ⊤) f - D.dend b f g := by
    simp only [dots, dend, gap, tint_rank, F.basic.rk_top]
    simp only [tint_rank, tint_top, top_inf_eq,
      FinLaw.expect_sub, FinLaw.expect_const]
    ring
  rw [id, h.gleams_eq V]
  have q := h.holes_left V t hf
  rw [show (fun _ : b.Cell => (⊤ : F.Generic)) ∘ w.l = (fun _ => ⊤) from rfl] at q
  linear_combination h.span_lower V + q + h.holes_left V hf hg +
    ((s.cap (-10000)).add ((s.cap (-8000)).add (s.cap (-8000)))).atMost (-2000)

end Valid
end

/-!
## Closing the contact mechanism

Reverse comparison: medium-width left aperture in low mode can also be
paid for by the poster, using a dross budget for two activations.

Mixed bill: the jet overlap in the poster is covered by dross of the two
activations, up to tiny errors. Here the whole point is *not* to discard
that dross, but to use its price as an area rebate.
-/

variable [F.Sound] [VentAPI] [SecondCountableTopology G] {D w} {x y : F.Generic}

namespace Valid

variable (h : D.Valid) (V : w.Valid s)
include h V

/-! ## Reverse comparison -/

lemma reverse (r : w.Reverse s) {f g}
    (hf : D.Coals s x f) (hg : D.Coals s y g) :
    D.dend b f g ≤ holes w (D.poster w) (f ∘ w.l) (g ∘ w.l) + s (-2000) := by
  have t := h.tight V
  obtain ⟨fair, c⟩ := h.drag_test V V.left V.l V.right.compactD V.tests_back
    (fun j => (hf.each j).regular) (fun j => (hg.each j).regular)
  have l := h.fused V.left hf
  have n := h.fused V.left hg
  have p := h.price_dross V l.tame n.tame
  have z : (w.air fun k => (D.dross (D.fuse b f) (D.fuse b g) k).toReal) ≤ s (-9000) := by
    refine s.peel (m := 300) V.large (p.cost.trans ?_) _
    have deg : B.D.deg b.D false * B.D.deg b.D true ≤ s 200 := by
      have e : b.T * b.leak ≤ s 200 :=
        (mul_le_mul r.mass r.leak V.left.leak_nn (s.nn _)).trans
          (((s.cap 100).mul (s.cap 100)).atMost 200)
      unfold Band.T Band.leak at e
      cases i : b.i <;> rw [i] at e
      · exact e
      · exact (mul_comm ..).trans_le e
    have up := (l.filled.sup n.filled).pay_le (h.sup l.tame n.tame).adm.finite
    have low := (l.filled.inf n.filled).pay_le (h.inf l.tame n.tame).adm.finite
    linear_combination up + low + 2*deg + l.pay + n.pay +
      h.dues_reverse V.left r hf + h.dues_reverse V.left r hg +
      ((((s.cap 200).add (s.cap 200)).add (s.cap 110)).add (s.cap 110)).atMost 300
  have q := h.smoky V (hf.along w.l) b.D fair
    ((t.fair_gap (f ∘ w.l) (g ∘ w.l)).add p.fair) (h.back_gap V r.low hf hg)
  rw [Belt.air_add, ← holes_eq t] at q
  have err := mul_le_mul_of_nonneg_left (D.dend_le b f g) (s.nn (-10000))
  linear_combination c + q + z + err +
    (((s.cap (-10000)).add (s.cap (-9000))).add (s.cap (-9000))).atMost (-2000)

/-! ## Mixed bill -/

variable {M N : F.Model}

lemma vault {c e} (go : o.Good) (hit : w.Hits o c) (cast : D.Cast w o.D e)
    {f} (hf : D.Coals s x f) (m : D.Stores o f M) :
    ∀ᶠ k in w.weather,
      (D.tunnel w k).d (D.tile w (f (c k))) (D.display w o.D M) ≤ D.alpha w k := by
  filter_upwards [h.sunny V, eventually_all.mpr fun j => cast.up h V (go.nn j)
    (go.compact j) (go.le j) (hf.each j).regular] with k q up
  exact (q.mono le_rfl (D.display_mono _ _ (m.le (c k)))).trans
    (up _ (hit.foot go q.live))

omit h [SecondCountableTopology G] in
lemma crossed (hi : w.low = false)
    (m : D.Filled b.D M) (n : D.Filled a.D N) {k}
    (q : (D.tunnel w k).Finite) :
    ENNReal.ofReal ((D.tunnel w k).over (D.display w b.D M) (D.display w a.D N)) ≤
      D.dross M N k := by
  rw [q.over_meet (m.display_le w) (n.display_le w)
    (m.le_display w) (n.le_display w) rfl]
  have l : sillProfile w b.D = a.D := by simp [sillProfile, roofProfile, hi]
  have r : sillProfile w a.D = b.D := by simp [sillProfile, roofProfile, hi]
  change D.jet k _ (D.base w) ≤ _
  rw [display, display, ← Model.val_inf, showAt, showAt, l, r, ← m.join n V.apart]
  refine (D.jet k).anti_right (sup_le ?_ ?_)

  · rw [base, sill, sill, r]; exact (show M.val ≤ _ from m.hi).trans le_sup_right
  · rw [base, sill, l]; exact (show N.val ≤ _ from n.hi).trans le_sup_left

lemma mixed (hi : w.low = false) {f g}
    (hf : D.Coals s x f) (hg : D.Coals s y g)
    (m : D.Stores b f M) (n : D.Stores a g N) :
    b.T * a.T *
      (gleams w (D.poster w) (f ∘ w.l) (g ∘ w.r) - s (-2000)) ≤
        D.pay (M ⊔ N) - D.pay M - D.pay N := by
  have t := h.tight V
  have p := h.price_dross V m.tame n.tame
  rw [m.filled.meet n.filled V.apart, pay_free, add_zero] at p
  refine (mul_le_mul_of_nonneg_left ?_ V.prod_pos.le).trans p.cost
  rw [sub_le_iff_le_add, gleams]
  refine (w.air_mono ?_ ((p.fair.add t.fairAlpha).add t.fairAlpha) ?_).trans ?_
  · exact t.fair.below (t.finite.mono fun _ q => ⟨Tunnel.over_nn .., q.over_bound ..⟩)
  · filter_upwards [t.finite, p.fin, h.vault V V.left V.l (h.cast_l V) hf m,
      h.vault V V.right V.r (h.cast_r V) hg n] with k q fin l r
    exact (q.over_move ..).trans (add_le_add (add_le_add
      ((ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp
      ((crossed V hi m.filled n.filled q).trans_eq (ENNReal.ofReal_toReal fin).symm)) l) r)
  · rw [Belt.air_add, Belt.air_add]
    linear_combination 2 * t.budget + ((s.const 4).mul (s.cap (-10000))).atMost (-2000)

/-! ## The poster solves the nozzle requirements -/

lemma nozzle : D.Nozzle s w (D.poster w) := by
  have t := h.tight V
  refine {
    geom := t.finite.mono fun _ => D.poster_geometry
    fair := t.fair.congr t.total.symm
    invariant := ?_
    nonneg := ?_
    total := ?_
    generic := ?_
    left := ?_
    right := ?_
    third := ?_
    reverse := fun r _ _ _ _ => h.reverse V r
    dots := fun hf hg => h.dots_le V hf hg
    mixed := fun r _ _ _ _ _ _ => h.mixed V r
  }
  · filter_upwards [V.ok.live] with k hk σ hs x y
    exact h.poster_invariant w (V.ok.good _ hk.1) hs x y
  · exact Eventually.of_forall fun _ => Tunnel.over_nn ..
  · rw [w.air_congr t.total]
    exact t.cost.trans (add_le_add le_rfl (s.mono))
  · intro _ _ f g hf hg
    refine (h.holes_generic V hf hg).trans (add_le_add ?_ s.mono)
    exact (w.air_congr (t.total.symm.mono fun _ q => congrArg (· * _) q)).le
  · intro _ _ f g hf hg
    exact (h.holes_left V hf hg).trans (add_le_add le_rfl s.mono)
  · intro _ _ f g hf hg
    exact (h.holes_aperture V V.right V.r V.left.compactD
      (h.cast_r V) V.tests_r (s.nn _) le_rfl hf hg).trans (add_le_add le_rfl s.mono)

  · intro o c C r _ _ f g hf hg
    have z : (B.age (b.D+a.D)).Compact := by
      rw [map_add]; exact V.left.compactD.add V.right.compactD
    exact (h.holes_aperture V r.good r.hits z (h.cast_third V r)
      (by rw [add_zero]; exact V.tests_third r) le_rfl (s.nn _) hf hg).trans
        (add_le_add le_rfl s.mono)

omit V in
theorem contacts : D.Contacts :=
  fun _ _ _ _ V => ⟨_, h.nozzle V⟩

end Valid
end Deck
end OAI.NumberTheory.Langlands.BlochKato.Pump
