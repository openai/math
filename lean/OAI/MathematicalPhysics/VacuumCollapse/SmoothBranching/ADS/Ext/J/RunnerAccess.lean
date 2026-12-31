module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Chamber.RunnerThreshold
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.FareTreaty
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.FieldPave
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.RateTools
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BRawRules
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice

/-!
# Tools for operating in a junction chamber

This file supplies common lemmas for the recovery and rescue stages.

* Adding test certificates.
* Checking eligibility of corrective calls.
* Passing to different spectators.
* Width and symmetry of the through-residuals.
* Useful geometry.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J

set_option autoImplicit false

public section
noncomputable section

open ZoomCalc
open scoped Matrix ComplexConjugate

private theorem or_of_add_ne_zero {A : Type} [AddZeroClass A] {x y : A}
    (h : x + y ≠ 0) : x ≠ 0 ∨ y ≠ 0 :=
  or_iff_not_imp_left.mpr fun hx hy => h (by rw [not_not.mp hx, hy, zero_add])

variable [Zoom]

/-! ## Slot testing -/

namespace Recoil

theorem Null.zero {w} : Null w (fun _ => 0) := by
  simp [Null]

theorem Null.add {w} {f g} (hf : Null w f) (hg : Null w g) :
    Null w (fun a => f a + g a) := by
  simp only [Null] at *
  simp only [smul_add, integralZ_add, hf, hg, add_zero]

variable [Request] [Design] [Forecast] {s : Stage} {Ω : Set K4} {T H U J : MF}

theorem Split.zero : Split s Ω 0 0 where
  stable _ _ _ := rfl
  adapted := .const _
  belt _ _ h := (h rfl).elim
  null _ _ := .zero

theorem Split.add (h : Split s Ω T H) (k : Split s Ω U J) :
    Split s Ω (T + U) (H + J) where
  stable x hx a := by
    rw [add_sub_add_comm, Pi.add_apply, Pi.add_apply, h.stable x hx a, k.stable x hx a]
  adapted := h.adapted.add k.adapted
  belt x hx e :=
    (or_of_add_ne_zero (show H x + J x ≠ 0 from e)).elim (h.belt x hx) (k.belt x hx)
  null x hx := (h.null x hx).add (k.null x hx)

theorem Split.congr (h : Split s Ω T H) (span : Span s Ω) (e : Set.EqOn T U Ω) :
    Split s Ω U H :=
  { h with
    stable := fun x hx a => by
      simpa only [Pi.sub_apply, e hx, e (span.axial _ hx a)] using h.stable x hx a }

theorem Split.restrict (h : Split s Ω T H) {Ω' : Set K4} (e : Ω' ⊆ Ω) :
    Split s Ω' T H where
  stable x hx := h.stable x (e hx)
  adapted := h.adapted.restrict e
  belt x hx := h.belt x (e hx)
  null x hx := h.null x (e hx)

end Recoil

namespace Chamber

variable [Request] [Design] [Forecast] {s : Stage} {c : Chamber} {p : ℝ} {T U : MF}

theorem Tapped.zero : c.Tapped s p 0 :=
  ⟨0, .zero, by rw [sub_self, keepOff_zero]; exact .zero, by rw [keepOff_zero]; exact .zero⟩

theorem Tapped.add (h : c.Tapped s p T) (k : c.Tapped s p U) :
    c.Tapped s p (T + U) := by
  obtain ⟨H, h, hs, hh⟩ := h
  obtain ⟨J, k, ks, kh⟩ := k
  refine ⟨H + J, h.add k, ?_, ?_⟩
  · rw [add_sub_add_comm, keepOff_add]
    exact hs.add ks
  · rw [keepOff_add]
    exact hh.add kh

theorem Tapped.mono (h : c.Tapped s p T) {q : ℝ} (e : q ≤ p) : c.Tapped s q T :=
  let ⟨H, t, hs, hh⟩ := h
  ⟨H, t, hs.mono e, hh.mono e⟩

theorem Tapped.congr (h : c.Tapped s p T)
    (span : Recoil.Span s (c.Cradle s (0.9 * s.front)))
    (e : Set.EqOn T U (c.Cradle s (0.9 * s.front))) : c.Tapped s p U := by
  obtain ⟨H, t, hs, hh⟩ := h
  refine ⟨H, t.congr span e, hs.congr (fun x hx => ?_), hh⟩
  simp only [keepOff, Pi.sub_apply, e hx]

theorem carry_zero : c.carry s 0 = 0 := funext fun _ => map_zero _

theorem carry_add : c.carry s (T + U) = c.carry s T + c.carry s U :=
  funext fun _ => map_add _ _ _

theorem carry_sub : c.carry s (T - U) = c.carry s T - c.carry s U :=
  funext fun _ => map_sub _ _ _

end Chamber

open D Rotate

/-! ## Rotating -/

section
variable (a : Iso) {b : KM}

theorem iso_mc_price : Price 0 a.mc := by
  intro i j
  rw [Iso.mc_apply]
  refine (Price.one.of_abs_le ?_).ofK
  rw [abs_one, ← sq_le_one_iff_abs_le_one, sq]
  have h : ∑ k, a.m k j * a.m k j = 1 := by
    change (a.mᵀ * a.m) j j = 1
    rw [a.orth, Matrix.one_apply_eq]
  exact h ▸ (Finset.single_le_sum (f := fun k => a.m k j * a.m k j)
    (fun _ _ => mul_self_nonneg _) (Finset.mem_univ i))

theorem unmat_price {p : ℝ} (h : Price p b) : Price p (a.unmat b) := by
  have pt : Price 0 a.mcᵀ := iso_mc_price a.symm
  simpa only [zero_add, add_zero, Iso.unmat] using (pt.mul h).mul (iso_mc_price a)

theorem unmat_sym (h : b.IsSymm) : (a.unmat b).IsSymm := by
  rw [Matrix.IsSymm, ← a.mat_symm, ← a.symm.mat_transpose, h]

theorem map_conj_unmat :
    (a.unmat b).map conj = a.unmat (b.map conj) := by
  have e : a.mc.map conj = a.mc := Matrix.ext fun _ _ => KC.conj_ofK _
  rw [Iso.unmat, Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map, e]
  rfl

theorem unmat_real (h : ∀ i j, conj (b i j) = b i j) :
    ∀ i j, conj (a.unmat b i j) = a.unmat b i j :=
  Matrix.ext_iff.mpr ((map_conj_unmat a).trans (congrArg _ (Matrix.ext h)))

theorem iso_pull_price {p : ℝ} {g : MF} (h : Price p g) : Price p (a.pull g) :=
  fun _ => unmat_price _ (h _)

theorem iso_pull_add (g h : MF) : a.pull (g + h) = a.pull g + a.pull h :=
  funext fun _ => a.symm.mat_add ..

theorem iso_pull_sub (g h : MF) : a.pull (g - h) = a.pull g - a.pull h := by
  have t := iso_pull_add a (g - h) h
  rw [sub_add_cancel] at t
  exact (eq_sub_iff_add_eq.mpr t.symm)

end

/-! ## Symmetry and width of through-residuals -/

section
open D.Studio
variable {σ : Type} [Finite σ] {s : Studio} (ws : s.Works)
  {t : s.Take σ} (ht : t.Fine)
include ws ht

theorem sym_F (hs : s.Symm t.g) : SymF t.F :=
  (ws.symm ht hs).eff.eval

theorem sym_F1 (hs : s.Symm t.g) : SymF t.F1 :=
  let h := ws.symm ht hs
  (h.bare.add h.bill).eval

theorem real_F (hp : t.Pair t) : ∀ x i j, conj (t.F x i j) = t.F x i j :=
  (ws.pair ht ht hp).eff.eval ws.toSpecs

theorem real_F1 (hp : t.Pair t) : ∀ x i j, conj (t.F1 x i j) = t.F1 x i j :=
  let h := ws.pair ht ht hp
  (h.bare.add (h.bill ws.toSpecs)).eval ws.toSpecs

variable [RawTheory] [Logic.Theory]

theorem wide_F : UniformZ s.w t.F :=
  .sum fun _ hd => (ws.upright ht).eff (MI.mem_cap.mp hd)

theorem wide_F1 : UniformZ s.w t.F1 := by
  apply UniformZ.sum
  intro d hd0
  have hd := MI.mem_cap.mp hd0
  have up := ws.upright ht
  rw [Series.add_apply]
  by_cases k : s.Keep d
  · rw [t.bill_keep k, ← ws.eff_eq ht hd]
    exact up.eff hd
  · rw [t.bill_kill k, add_zero, eq_sub_of_add_eq (ws.eff_eq ht hd).symm]
    exact (up.eff hd).sub (up.corr hd)

end

/-! ## Eligibility -/

namespace Chamber

variable [Request] [Design] [Forecast]
  {s : Stage} {c : Chamber} {A : c.Allow}
  {G : Rest} {b : ℝ} {j : Metric}

theorem Wears.uniform {g} (h : c.Wears s g) : UniformZ c.gauge g := by
  have := Studio.uniform_freeze h.wide 0
  change UniformZ c.gauge ((0 : Sky).turn.pull g) at this
  rwa [Sky.turn_zero, Iso.pull_ident] at this

theorem Wears.turn_price {g} (h : c.Wears s g) (t : c.Ticket s G b j) (a : Sky) :
    Price (c.z.x * c.z.menu.v 225) (a.turn.pull g - c.full.venue (still a)) := by
  refine Price.sub_trans ?_ (t.lead_price (still a))
  rw [Wind.metric, still_two, Sky.turn_still, ← iso_pull_sub]
  exact iso_pull_price _ (h.price.sub_trans t.wears.price.sub_symm)

theorem Plays.add [RawTheory] {f f'} (h : c.Plays s A f) (h' : c.Plays s A f') :
    c.Plays s A (f + f') where
  paired i x := (map_add _ _ _).trans (congrArg₂ _ (h.paired i x) (h'.paired i x))
  wide i := (h.wide i).add (h'.wide i)
  price i := (h.price i).add (h'.price i)
  periodic a ha i x := congrArg₂ (· + ·) (h.periodic a ha i x) (h'.periodic a ha i x)
  support i x hx :=
    (or_of_add_ne_zero (show f i x + f' i x ≠ 0 from hx)).elim (h.support i x) (h'.support i x)

theorem gauge_le (c : Chamber) : c.gauge ≤ c.z.x * SmoothBranching.ADS.c 80 := by
  eprice [c.z.pos]

theorem hot_le (c : Chamber) : Studio.hot c.z ≤ c.z.x * c.z.menu.v 225 := by
  eprice [c.z.pos]

theorem rate_le_p (c : Chamber) : c.z.x * c.z.menu.v 225 ≤ c.p := by
  eprice [c.z.pos]

variable [RawTheory] {w : Wind c.full}

theorem Live.prudent (h : c.Live s A w) (t : c.Ticket s G b j) :
    Prudent c.z still 16 w where
  lo := by norm_num
  hi := by norm_num
  g_symm _ _ := unmat_sym _ (h.wears.sym _)
  g_real _ _ := unmat_real _ (h.wears.real _)
  paired _ i _ := h.plays.paired i _
  g_price a := (h.wears.turn_price t a).mono c.hot_le
  f_price _ i _ := h.plays.price i _
  g_joint := h.wears.wide.mono (t.full.room.symm ▸ c.gauge_le)
  f_joint i := (h.plays.wide i).mono (t.full.room.symm ▸ c.gauge_le)

theorem Live.bid (h : c.Live s A w) (t : c.Ticket s G b j) :
    c.full.Bid c.z 0 ∅ 0 (w.metric 0) (w.program 0) := by
  simpa only [still_zero] using (h.prudent t).bid 0

theorem Live.fine (h : c.Live s A w) (t : c.Ticket s G b j) : (w.take 0).Fine := by
  simpa only [still_zero] using (h.prudent t).fine t.full 0

theorem Live.sym (h : c.Live s A w) (t : c.Ticket s G b j) :
    c.full.Symm (w.take 0).g := by
  simpa only [still_zero] using (h.prudent t).symm t.full 0

theorem Live.scene (h : c.Live s A w) (t : c.Ticket s G b j) :
    (w.scene still).Fine :=
  (h.prudent t).scene t.full mild_still

theorem Wears.add {g k} (h : c.Wears s g)
    (sym : SymF k)
    (real : ∀ X i j, conj (k X i j) = k X i j)
    (wide : UniformZ c.gauge (fun q : Sky × K4 => q.1.turn.pull k q.2))
    (price : Price (c.z.x * c.z.menu.v 225) k)
    (period : ∀ a, Period s a → a.turn.pull k = k) :
    c.Wears s (g + k) where
  sym := h.sym.add sym
  real X i j := (map_add _ _ _).trans (congrArg₂ _ (h.real X i j) (real X i j))
  wide := by
    simp only [iso_pull_add]
    exact h.wide.add wide
  price := by
    rw [add_sub_right_comm]
    exact h.price.add price
  periodic a ha := by rw [iso_pull_add, h.periodic a ha, period a ha]

theorem Live.step (h : c.Live s A w) {w' : Wind c.full} {k : MF} {b : c.full.Program}
    (g : w'.g 0 = w.g 0 + k) (f : w'.f 0 = w.f 0 + b)
    (sym : SymF k)
    (real : ∀ X i j, conj (k X i j) = k X i j)
    (wide : UniformZ c.gauge (fun q : Sky × K4 => q.1.turn.pull k q.2))
    (price : Price c.p k)
    (period : ∀ a, Period s a → a.turn.pull k = k)
    (plays : c.Plays s A b) :
    c.Live s A w' :=
  ⟨g.symm ▸ h.wears.add sym real wide (price.mono c.rate_le_p) period,
    f.symm ▸ h.plays.add plays⟩

theorem Wears.dry {g} (h : c.Wears s g) (t : c.Ticket s G b j) :
    c.Dry (c.silent.single 0 g 0) :=
  have bid : c.silent.Bid c.z 0 ∅ 0 g 0 :=
    ⟨t.venue_eq.symm ▸ h.price.mono c.hot_le, fun _ => Price.zero⟩
  have wide := h.uniform.mono (t.blank.room.symm ▸ c.gauge_le)
  ⟨rfl, t.blank.fine_bid bid wide (fun _ => UniformZ.zero),
    t.blank.symm_single h.sym, bid.warm⟩

end Chamber

/-! ## Junction placement

Conversions between depth, pitch and unscaled normal coordinate.
The pitch to depth factor is positive and costs at most the seam cost.
-/

namespace Room.Proper

variable [Request] [Design] [Forecast] {r : Room} {s : Stage}
  {G : Rest} (h : r.Proper s G)
include h

theorem positive_xJ : 0 < r.xJ := (half_pos (mon_pos _)).trans_le h.x_lo

theorem exact_xJ : ExactPrice (s.fy s.w) r.xJ := by
  have e := ExactPrice.mon (s.fy s.w)
  constructor
  · have k := (Price.ofNat 2).mul e.price
    rw [zero_add] at k
    exact k.of_le h.positive_xJ.le h.x_hi
  · have k := e.low.div (Price.ofNat 2) two_ne_zero
    rw [sub_zero] at k
    apply k.of_abs_le
    rw [abs_of_pos (half_pos (mon_pos _)), abs_of_pos h.positive_xJ]
    exact h.x_lo

theorem price_factor : Price 0 r.ann.a :=
  Price.one.of_le h.regular.a.pos.le h.regular.a_le

omit [Request] [Design] [Forecast] h in
theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Room.depth_delta (r : Room) (X : K4) :
    r.xJ - r.ann.level X = r.ann.a * (r.pJ - r.ann.pitch X) := by
  rw [xJ, T.Glide.Ann.level, T.Glide.Ann.x, T.Glide.Ann.x,
    ← mul_sub, sub_sub_sub_cancel_right]

theorem pitch_delta (X : K4) :
    r.pJ - r.ann.pitch X = r.ann.a⁻¹ * (r.xJ - r.ann.level X) := by
  rw [r.depth_delta, inv_mul_cancel_left₀ h.regular.a.pos.ne']

variable {p : ℝ}

theorem pay_pitch {X} (hx : Price p (r.xJ - r.ann.level X)) :
    Price (p - s.seam) (r.pJ - r.ann.pitch X) := by
  rw [h.pitch_delta, sub_eq_add_neg, add_comm]
  exact h.regular.a.inv.mul hx

theorem pay_depth {X} (hx : Price p (r.pJ - r.ann.pitch X)) :
    Price p (r.xJ - r.ann.level X) := by
  rw [r.depth_delta]
  simpa only [zero_add] using h.price_factor.mul hx

theorem in_sleeve {X} (hx : Price (s.fy (0.3 * s.w)) (r.ann.level X)) : X ∈ r.X s := by
  have near := h.pay_pitch ((h.exact_xJ.price.mono ?_).sub hx)
  · change High s.shirt _
    exact near.sub_symm.high (by eprice [s.weight_pos])
  · eprice [s.weight_pos]

variable [RoomTheory] {u : K4}

theorem pitch_pen_eq (hu : u ∈ s.U) :
    r.ann.pitch (r.pen s u) = r.deploy (dil s.α u) 2 :=
  h.kit.pitch_φ (show dil s.α u ∈ s.Y from hu)

theorem tilt (hu : u ∈ s.U) :
    |s.α * u 2 - (r.pJ - r.ann.pitch (r.pen s u))| ≤
      |s.α * u 2| / 10 + mon (s.fy (s.cost / 2)) := by
  have e (a b c : K) : a - (b - c) = c - (b - a) := by abel
  rw [h.pitch_pen_eq hu, e]
  exact h.deploy_n (show dil s.α u ∈ s.Y from hu)

section
omit [Request] [Design] [Forecast] h [RoomTheory]

private theorem rise {x y k b : K}
    (ht : |x - y| ≤ |x|/10 + k) (hk : Price p k) (hb : Price p b)
    (hy : y ≤ b) (hx : 0 ≤ x) : Price p x := by
  rw [abs_of_nonneg hx] at ht
  have t := (hk.add hb)
  refine (t.add t).of_le hx ?_
  linarith only [(abs_le.mp ht).2, hy, hx]

private theorem rise_both {x y k : K}
    (ht : |x - y| ≤ |x|/10 + k) (hk : Price p k) : Price p x ↔ Price p y := by
  constructor
  · intro hx
    suffices h : Price p (x - y) from (sub_sub_cancel x y) ▸ hx.sub h
    exact (hx.abs.add hk).of_abs_le (ht.trans (le_trans
      (by gcongr; linarith only [abs_nonneg x]) (le_abs_self (|x| + k))))
  · intro hy
    rcases le_total 0 x with h | h
    · exact rise ht hk hy le_rfl h
    · have ht' : |-x - -y| ≤ |-x|/10 + k := by
        rwa [neg_sub_neg, abs_neg, abs_sub_comm]
      simpa only [neg_neg] using (rise ht' hk hy.neg le_rfl (neg_nonneg.mpr h)).neg

end

theorem price_normal_iff (hu : u ∈ s.U) (hp : p ≤ s.fy (s.cost / 2)) :
    Price p (s.α * u 2) ↔ Price p (r.pJ - r.ann.pitch (r.pen s u)) :=
  rise_both (h.tilt hu) ((Price.mon _).mono hp)

theorem price_delta_depth (hu : u ∈ s.U) (hp : p ≤ s.fy (s.cost / 2))
    (hn : Price p (s.α * u 2)) :
    Price p (r.xJ - r.ann.level (r.pen s u)) :=
  h.pay_depth ((h.price_normal_iff hu hp).mp hn)

theorem price_normal (hu : u ∈ s.U) (hp : p - s.seam ≤ s.fy (s.cost / 2))
    (hd : Price p (r.xJ - r.ann.level (r.pen s u))) :
    Price (p - s.seam) (s.α * u 2) :=
  (h.price_normal_iff hu hp).mpr (h.pay_pitch hd)

/-- At nonnegative depth, the positive part of the normal
coordinate has small unscaled size. -/
theorem quarter (hu : u ∈ s.U) (hx : 0 ≤ r.ann.level (r.pen s u)) (hn : 0 ≤ u 2) :
    Price (s.fy (0.99 * s.w)) (s.α * u 2) := by
  refine rise (h.tilt hu) ((Price.mon _).mono ?_) ((h.regular.a.inv.mul h.exact_xJ.price).mono ?_)
    ?_ (mul_nonneg (mon_pos _).le hn)
  · eprice [s.weight_pos]
  · eprice [s.weight_pos]
  · rw [h.pitch_delta]
    exact mul_le_mul_of_nonneg_left (sub_le_self _ hx) (inv_nonneg.mpr h.regular.a.pos.le)

end Room.Proper

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J
