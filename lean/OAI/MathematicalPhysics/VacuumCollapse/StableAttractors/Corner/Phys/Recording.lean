module

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner.Stage
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner.Phys.PhysRates
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Quartic.RadAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price

/-!
# Reading off radiation profiles

Toolkit used in Pairing (leading radiation rule), and in PhysLow.
Outline:

* Recording: ordinary information from a matched solution (fixed cap
  size, only all-orders ordinary PH bounds). Physical equation.
* Pair: outer wave given by a pair of tip profiles; far readback for
  inner amplitude.
* Glint: far readback for actual physical coefficients (conormal decay
  after demodulation). Plane and pairing rules under homogeneous Helmholtz
  via `Quartic.radiation`.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner.Phys

noncomputable section
open scoped Price

set_option autoImplicit false

open scoped Accelerate
set_option synthInstance.maxSize 512

section
open ER Veil Focus Focus.Rows Filter Topology Quartic

/-! ## Recording -/

/-- Ordinary information required about a solution for the low-order
identifications. -/
structure Recording (h : Hub) (z : Tick) (c : Coil) : Prop extends View h z (1/8) c where
  outer : Bare h .outer z c
  lock : ∃ a, 0 < a ∧ Lock h a z z c
  solved (i : Tone) : i.tick ≤ z → Solved h c i

variable {h : Hub} {z : Tick} {c : Coil} {i : Tone}

def Free (h : Hub) (c : Coil) (i : Tone) :=
  ∀ l, Set.EqOn (hel4 i.k (coef i (c.physical h l))) 0 h.cyl

namespace Recording
variable (s : Recording h z c)
include s

theorem exact_field (hi : i.tick ≤ z) (l : IdS) :
    Vanishes h.cyl (c.physicalWave h l) i :=
  fun _ hx => (s.fault_zero hx i l).mp
    ((s.exact (lo := fun j hj => s.solved j hj.le) hi l hx).mpr
      (s.solved i hi l _ hx))

theorem free (hi : i.tick ≤ z) (ne : i ≠ 0)
    (quiet : ∀ l, Set.EqOn (force h c i l) 0 h.cyl) : Free h c i := by
  intro l x hx
  have a := s.source hi ne l hx
  rwa [quiet l hx, Pi.zero_apply, zero_mul, neg_zero,
    (s.fault_zero hx i l).mpr (s.exact_field hi l x hx), add_zero] at a

end Recording

/-! ## Reading the far amplitude by matching -/

abbrev Spot (h : Hub) := Point ordinary h
abbrev Point.bound (p : Spot h) (d : ℝ) (u : W) := p.At d u
abbrev Point.faint (p : Spot h) (u : W) := p.bound (-1+1/8) u
abbrev Point.half (p : Spot h) (B : Branch) := Ev (Half h B p.x)

variable {u v : W} {n : ℕ} {x : Pt} {p : Spot h} {B : Branch}

theorem inset_low (u : Sheet) (hi : i.n ≤ 3) :
    coef i (Face.inner.ofSmooth u) x = coef i u (X.cons (x 0) 0) := by
  simp [Face.ofSmooth, inset, show i.n/4 = 0 by omega, spatial]

/-- No growing terms in the far expansion. -/
structure CalmFar (h : Hub) (n : ℕ) (u : W) : Prop where
  series : Plain h .inner n u
  early (j : ℕ) : j < n → term h .inner n u j = 0

theorem parity {f : Face} (s : Plain h f n u) (j : ℕ) (e : n % 4 ≠ j % 4) :
    term h f n u j = 0 :=
  Ev.const_iff.mp ((Expansion.allowed s j).parity e)

theorem calm_low (s : Plain h .inner n u) (hn : n ≤ 3) :
    CalmFar h n u :=
  ⟨s, fun j hj => parity s j (by omega)⟩

theorem CalmFar.bound (s : CalmFar h n u) (hh : h.Good) (p : Spot h) :
    p.bound (1/8) u := by
  apply p.of_rate
  have a : below n (term h .inner n u) = 0 :=
    Finset.sum_eq_zero fun _ hj => s.early _ (Finset.mem_range.mp hj)
  simpa only [a, sub_zero] using
    Expansion.tail s.series hh n (e := -4*(1/8)) (by price)

theorem CalmFar.fainter (s : CalmFar h n u) (hh : h.Good) (p : Spot h) :
    p.faint (u - term h .inner n u n) := by
  have a : below (n+4) (term h .inner n u) = term h .inner n u n :=
    Finset.sum_eq_single_of_mem n (Finset.mem_range.mpr (by omega)) fun j hj ne =>
      if h : j < n then s.early _ h
      else parity s.series _ (by have := Finset.mem_range.mp hj; omega)
  rw [← a]
  exact p.of_rate (Expansion.tail s.series hh _ (by push_cast; price))

variable {a : ℝ} {m w : Sheet}

theorem peer (link : Link h a z z m w) (ha : 0 < a) (hi : i.tick ≤ z) (x : Pt) :
    term h .inner i.n (coef i w) i.n x =
    term h .outer i.n (coef i m) i.n (dilate (a^4) x) := by
  rw [← cell_self i w, ← cell_self i m]
  exact smul_right_injective _ (pow_pos ha i.n).ne' (link.eq hi hi i.k x).symm

theorem faint_pair (link : Link h a z z m w) (hh : h.Good) (ha : 0 < a)
    (hi : i.tick ≤ z) (hn : i.n ≤ 3) (v : Vanishes h.punct m i) (p : Spot h) :
    p.faint (coef i w) := by
  have e : term h .inner i.n (coef i w) i.n = 0 := by
    funext x
    rw [peer link ha hi, ← (link.left i hi).term_congr
      (v := 0) (fun _ => v _), term_zero]
    rfl
  simpa only [e, sub_zero] using (calm_low (link.right i hi) hn).fainter hh p

/-- Tip supported on one cap, ordinary smooth bounds. -/
structure TipCap (h : Hub) (T : Trace) : Prop where
  reg : Regular ordinary h.unit T
  off {x : Pt} : x ∈ h.unit → 1/4 < len (X.tail x - h.d) → T x = 0

variable {T U : Trace}

namespace TipCap

theorem zero : TipCap h 0 := ⟨.zero, fun _ _ => rfl⟩

theorem add (t : TipCap h T) (u : TipCap h U) : TipCap h (T+U) :=
  ⟨t.reg.add u.reg, fun x hx => by simp [t.off x hx, u.off x hx]⟩

theorem neg (t : TipCap h T) : TipCap h (-T) :=
  ⟨t.reg.neg, fun x hx => by simp [t.off x hx]⟩

theorem across (t : TipCap h T) (hh : h.Good) (hx : x ∈ h.cone)
    (near : Half h B x) {C : Branch} (ne : C ≠ B) :
    T (edge C x) = 0 :=
  t.off (edge_unit _ hx) (near.separate hh ne)

theorem across_ev (t : TipCap h T) (hh : h.Good) (hx : x ∈ h.cone)
    (near : Half h B x) {C : Branch} (ne : C ≠ B) :
    ∀ᶠ y in 𝓝 x, T (edge C y) = 0 := by
  filter_upwards [h.open_cone.mem_nhds hx,
    (Hub.ap_cont C hx.2).eventually (lt_mem_nhds (near.separate hh ne))]
    with y hy off
  exact t.off (edge_unit _ hy) off

end TipCap

theorem delayed {f : Face} (s : Plain h f n u) (hh : h.Good) (k : ℕ) :
    Plain h f (n+k) u ∧ term h f (n+k) u = delay k (term h f n u) :=
  ⟨Ev.const_iff.mp (s.series.delay hh k).ph.full,
    Ev.const_iff.mp (s.series.delay hh k).terms⟩

theorem lift_head (hh : h.Good) (t : TipCap h T) (B : Branch) (l : IdS) (n : ℕ) :
    Plain h .outer n (liftArray h B T l) ∧
    Set.EqOn (term h .outer n (liftArray h B T l) n)
      (fun x => T (edge B x) l) h.cone := by
  obtain ⟨s, e⟩ := delayed (Ev.const_iff.mp (hh.lift_series B t.reg l).ph.full) hh n
  rw [← zero_add n, e, delay_add]
  exact ⟨s, Ev.const_iff.mp (hh.lift_term B t.reg l)⟩

def oneSide (B : Branch) (T U : Trace) : Trace :=
  match B with
  | .incoming => T
  | .outgoing => U

/-- Leading amplitude data (outgoing tip with plus sign). -/
structure Pair (h : Hub) (c : Coil) (i : Tone) (T U : Trace) : Prop where
  incoming : TipCap h T
  outgoing : TipCap h U
  waves (l : IdS) :
    Set.EqOn (coef i (c.amp .outer l))
     (liftArray h .incoming T l + liftArray h .outgoing U l) h.punct

def labelField (B : Branch) (T : Trace) (l : IdS) : W :=
  fun x => T (edge B x) l

abbrev profile (B : Branch) (T U : Trace) := labelField B (oneSide B T U)

namespace Pair
variable (q : Pair h c i T U) (s : Recording h z c) (hi : i.tick ≤ z)
include q s hi

theorem matched (l : IdS) (hx : x ∈ h.cone) :
    term h .inner i.n (coef i (c.amp .inner l)) i.n x =
      T (edge .incoming x) l + U (edge .outgoing x) l := by
  obtain ⟨a, ha, r⟩ := s.lock
  rw [peer (m := c.amp .outer l) (w := c.amp .inner l) (r.link s.outer s.toBare (.amp l)) ha hi]
  obtain ⟨t, t'⟩ := lift_head s.good q.incoming .incoming l i.n
  obtain ⟨u, u'⟩ := lift_head s.good q.outgoing .outgoing l i.n
  have d := pow_pos ha 4
  have hy := (Hub.dilate_cone d).mpr hx
  rw [(t.add u).term_congr (q.waves l).symm, t.term_add u, Pi.add_apply, Pi.add_apply,
    t' hy, u' hy]
  simp only [edge_dilate _ d]

theorem germ (l : IdS) (hx : x ∈ h.cone) (near : Half h B x) :
    profile B T U l =ᶠ[𝓝 x] term h .inner i.n (coef i (c.amp .inner l)) i.n := by
  have y := h.open_cone.mem_nhds hx
  cases B with
  | incoming =>
    filter_upwards [y, q.outgoing.across_ev s.good hx near (C := .outgoing) (by decide)] with y hy e
    rw [q.matched s hi l hy, e, Pi.zero_apply, add_zero]
    rfl
  | outgoing =>
    filter_upwards [y, q.incoming.across_ev s.good hx near (C := .incoming) (by decide)] with y hy e
    rw [q.matched s hi l hy, e, Pi.zero_apply, zero_add]
    rfl

theorem read (near : p.half B) (l : IdS)
    (hc : CalmFar h i.n (coef i (c.amp .inner l))) :
    p.faint (coef i (c.amp .inner l) - profile B T U l) := by
  apply (hc.fainter s.good p).congr
  unfold Point.half at near
  evt [near, p.mem] with n hx
  exact .sub .rfl (q.germ s hi l (Face.cone hx) n)

theorem low (hn : i.n ≤ 3) (near : p.half B) (l : IdS) :
    p.faint (coef i (c.amp .inner l) - profile B T U l) :=
  q.read s hi near l (calm_low (s.front _ _ hi) hn)

end Pair

/-! ## Reading off the radiation rule -/

/-- Two cap profiles for a physical coefficient. -/
structure Glint (h : Hub) (c : Coil) (i : Tone) (T U : Trace) : Prop where
  incoming : TipCap h T
  outgoing : TipCap h U
  fades (B : Branch) (l : IdS) (p : Spot h) : p.half B →
    p.faint (receive h c B i l - profile B T U l)

open Gauge

theorem uniform_faint (a : ∀ p : Spot h, p.half B → p.faint u)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ r in atTop, ∀ x ∈ rim h, rad x = r → Half h B x → ‖u x‖ ≤ ε := by
  obtain ⟨c, _, hc⟩ := Dom.uniform (G := ordinary) (x := u)
    (p := fun x => x ∈ rim h ∧ Half h B x) (a := fun x => rad x ^ (-1+1/8 : ℝ))
    fun x hx => Sym.val (a ⟨x, (Ev.and_iff.mp hx).1⟩ (Ev.and_iff.mp hx).2)
  apply Ev.const_iff.mp
  evt [hc]
  have tend : Tendsto (fun r : ℝ => c * |r ^ (-1+1/8 : ℝ)|) atTop (𝓝 0) := by
    rw [show (-1 + 1/8 : ℝ) = -(1-1/8) by ring]
    simpa using ((tendsto_rpow_neg_atTop (by norm_num : 0 < (1-1/8 : ℝ))).abs.const_mul c)
  filter_upwards [tend.eventually (gt_mem_nhds he)] with r hr
  rintro x hx rfl near
  exact (hc.2 x ⟨hx, near⟩).trans hr.le

def shot (T : Trace) (l : IdS) (t : ℝ) : X 3 → ℂ :=
  fun d => T (X.cons t d) l

theorem norm_cis (p : ℝ) : ‖cis p‖ = 1 := by simp [cis, Complex.norm_exp]

theorem norm_mod (u v : ℂ) (p : ℝ) :
    ‖u - cis p * v‖ = ‖cis (-p) * u - v‖ := by
  rw [← one_mul ‖u-_‖, ← norm_cis (-p), ← norm_mul, mul_sub, ← mul_assoc]
  simp [cis, ← Complex.exp_add]

namespace Glint
variable (g : Glint h c i T U)
include g

theorem error (hh : h.Good) (hx : x ∈ h.cone) (near : Half h B x) (l : IdS) :
    ‖rad x • coef i (c.physical h l) x -
      (cis (i.k*rad x) * T (edge .incoming x) l +
        cis (-i.k*rad x) * U (edge .outgoing x) l)‖ =
    ‖(receive h c B i l - profile B T U l) x‖ := by
  cases B
  · rw [g.outgoing.across hh hx near (by decide), Pi.zero_apply, mul_zero, add_zero, norm_mod]
    simp [receive, echo, Branch.sgn, profile, labelField, oneSide, Complex.real_smul, mul_left_comm]
  · rw [g.incoming.across hh hx near (by decide), Pi.zero_apply, mul_zero, zero_add, norm_mod]
    simp [receive, echo, Branch.sgn, profile, labelField, oneSide, Complex.real_smul, mul_left_comm]

variable {t : ℝ}

theorem radiates (hh : h.Good) (ht : t ∈ h.times) (l : IdS) :
    Radiates i.k (coef i (c.physical h l) ∘ X.cons t)
      (shot T l t) (shot U l t) := by
  intro ε he
  apply eventually_atTop.mp
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    uniform_faint (g.fades .incoming l) he,
    uniform_faint (g.fades .outgoing l) he] with r hr inc out
  intro d hd
  let x := X.cons t (r • d)
  have p : 0 < r := zero_lt_one.trans_le hr
  have rd : rad x = r := by simp [rad, x, len_smul, abs_of_pos p, show len d = 1 from hd]
  have hx : x ∈ rim h := ⟨ht, hr.trans rd.ge⟩
  have edge_eq B : edge B x = X.cons t (B.sgn • d) := by
    simp [edge, hat, dilate, dir, ang, x, show len (r • d) = r by simpa [rad, x] using rd,
      inv_smul_smul₀ p.ne']
  have b :
      ‖rad x • coef i (c.physical h l) x -
        (cis (i.k*rad x) * T (edge .incoming x) l +
          cis (-i.k*rad x) * U (edge .outgoing x) l)‖ ≤ ε := by
    rcases half_cover hh (Face.cone hx) with n | n
    · exact (g.error hh (Face.cone hx) n l).trans_le (inc x hx rd n)
    · exact (g.error hh (Face.cone hx) n l).trans_le (out x hx rd n)
  simpa [rd, edge_eq, Branch.sgn, shot] using b

end Glint

variable {t : ℝ}

theorem cat_slice (t : ℝ) (d : X 3) : CAt ⊤ (X.cons t) d :=
  ((X.consEquiv _).toContinuousLinearEquiv.contDiff.comp
    (contDiff_const.prodMk contDiff_id)).contDiffAt

theorem cons_unit (ht : t ∈ h.times) {d : X 3} (hd : d ∈ shell 3) :
    X.cons t d ∈ h.unit :=
  ⟨ht, by simp [rad, show len d = 1 from hd]⟩

theorem TipCap.shot (q : TipCap h T) (ht : t ∈ h.times) (l : IdS) :
    COn ⊤ (shot T l t) (shell 3) :=
  fun d hd => (Ev.const_iff.mp (q.reg.apply l).cOn _ (cons_unit ht hd)).chain (cat_slice t d)

open scoped Real

def output (i : Tone) (T : Trace) (l : IdS) (t : ℝ) :=
  plane i.k (fun d => Complex.I * (↑(i.k : ℝ) / (2 * π)) * shot T l t d)

namespace Glint
variable (g : Glint h c i T U) (s : Recording h z c) (hi : i.tick ≤ z)
  (hk : i.k ≠ 0) (fr : Free h c i)
include g s hi hk fr

theorem rules (ht : t ∈ h.times) (l : IdS) :
    coef i (c.physical h l) ∘ X.cons t = output i T l t ∧
    ∀ d ∈ shell 3, shot U l t d = -shot T l t d :=
  radiation (by exact_mod_cast hk)
    (fun d _ => (s.smooth l i hi (X.cons t d) ht).chain (cat_slice t d))
    (fun d => by simpa [hel4, Function.comp_def] using fr l (x := X.cons t d) ht)
    (g.incoming.shot ht l) (g.outgoing.shot ht l) (g.radiates s.good ht l)

theorem profile_rule : Set.EqOn U (-T) h.unit := by
  intro x hx
  funext l
  simpa [shot] using (g.rules s hi hk fr hx.1 l).2 (X.tail x) hx.2

theorem plane_rule (l : IdS) (hx : x ∈ h.cyl) :
    coef i (c.physical h l) x = output i T l (x 0) (X.tail x) := by
  simpa using congrFun (g.rules s hi hk fr hx l).1 (X.tail x)

end Glint

theorem pair_sub (t : TipCap h T) (u : TipCap h U)
    (wave : ∀ l, ∀ x ∈ h.punct, coef i (c.amp .outer l) x =
      liftTip h .incoming T x l - liftTip h .outgoing U x l) :
    Pair h c i T (-U) :=
  ⟨t, u.neg, fun l x hx => by
    rw [wave _ _ hx]
    simp [liftArray, liftTip_eq, sub_eq_add_neg, Matrix.mulVec_neg]⟩

theorem pair_out (u : TipCap h U)
    (wave : ∀ l, ∀ x ∈ h.punct, coef i (c.amp .outer l) x =
      liftTip h .outgoing U x l) :
    Pair h c i 0 U :=
  ⟨.zero, u, fun l x hx => by rw [wave _ _ hx]; simp [liftArray, liftTip_eq]⟩

end

open ER Focus Focus.Rows

variable {h : Hub} {K : Scale} {c : ℋ Coil} {z : Tick}

theorem tip_cap (hh : h.Good) {T : ℋ Trace} (q : Trace.OK h K T) :
    Ev (TipCap h T) := by
  evt [q.regular.smooth, q.support (1/4) (by price only [hh.b_small, hh.small])] with a b
  refine ⟨a.regular, fun {x} hx len => ?_⟩
  by_contra n
  exact len.not_ge (b x hx n).2.2

open Coil

theorem record (hh : h.Good) (p : Works h K c z) : Ev (Recording h z c) := by
  have s := p.scene
  have q : Cast h K .inner z c := s.cast le_rfl
  have o : Cast h K .outer z c := s.cast le_rfl
  have b : h.b < 1/8 := by price only [hh.b_small, hh.small]
  have origin := Phys.origin hh q.fabric fun B =>
    (s.honest .inner 0 bot_le (.chi B)).and ((p.inner 0 (Tick.zero_le z)).phase B rfl)
  have sol : Ev (∀ i : Tone, i.tick ≤ z → Solved h c i) :=
    gather fun _ hi => (s.fullWave _ hi).solved
  evt [q.sharp, o.fabric.bare, q.dim b, origin.std, s.lock le_rfl le_rfl, sol]
    with a w d r lock sol
  exact ⟨⟨⟨a, hh⟩, r, d, by norm_num⟩, w, ⟨_, step_pos K, lock⟩, sol⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner.Phys
