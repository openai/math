module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ward.Orchestra.Instrument
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ward.TreeAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.KV.Disk
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Diamond.API

/-!
# The quartic, flux normalization and selection rule

## The pairing and the quartic vertex on open legs

Minor algebra and estimates, corner descent, and composition with
rapid oscillator data in either sign.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ward.Orchestra

set_option autoImplicit false

@[expose] public section
noncomputable section

section

open MeasureTheory Filter
open RSec Echo Ext
open Collar (z put tail)
open scoped Matrix Real ContDiff ComplexConjugate Topology Matrix.Norms.Elementwise

@[ext] structure Leg where
  field : TDisk
  leg : OpenLeg field

def F (a b : Leg) := flux a.field b.field

def Q [RealOps] (a b c d : Leg) := vertex a.field b.field c.field d.field

def Leg.size (a : Leg) (n) := TNorm n a.field

def Leg.edge (a : Leg) := corner a.field

def Leg.pitch (a : Leg) (p : cyl) := atf p.2.1 (a.edge p)

section
variable (a b c d : Leg)

lemma Leg.nn (n) : 0 ≤ a.size n := TNorm_nonneg ..

lemma Leg.mono {k n} (le : k ≤ n) : a.size k ≤ a.size n :=
  TNorm_le (a.nn n) fun x hx =>
    (jnorm_mono le).trans (a.leg.jnorm_le_TNorm _ x hx)

section
variable [RealOps] [VertexTheory]

instance : Add Leg := ⟨fun a b => ⟨_, VertexTheory.open_add a.leg b.leg⟩⟩
instance : SMul ℂ Leg := ⟨fun c a => ⟨_, VertexTheory.open_smul c a.leg⟩⟩

def Leg.bar : Leg := ⟨_, VertexTheory.open_dag a.leg⟩
def Leg.time (s : ℝ) : Leg := ⟨_, VertexTheory.open_shift s a.leg⟩

def bend {X r} (h : Motion X r) (a : Leg) : Leg :=
  ⟨_, VertexTheory.open_vary h a.leg⟩

lemma Leg.bar_bar : a.bar.bar = a := by
  ext x i j : 3
  exact star_star _

lemma Leg.edge_bar (p) : a.bar.edge p = (a.edge p).map star :=
  VertexTheory.corner_dag a.leg.toNormal _

lemma Leg.edge_smul (c : ℂ) : (c • a).edge = c • a.edge :=
  VertexTheory.corner_smul c a.leg.toNormal

lemma Leg.pitch_smul (c : ℂ) : (c • a).pitch = c • a.pitch := by
  funext p
  rw [pitch, a.edge_smul, Pi.smul_apply, atf_smul]; rfl

end

variable [RealOps] [RealTheory] [TT.Theory] [OscAPI] [SchAPI]
  [Hyp.RealAPI] [Hyp.API] [WCart.FluxTheory] [VertexTheory]

lemma Fswap : F a b = -F b a :=
  laws.flux_swap a.leg.homogeneous b.leg.homogeneous

lemma Fadd : F (a+b) c = F a c + F b c :=
  laws.flux_add a.leg.homogeneous b.leg.homogeneous c.leg.homogeneous

lemma Fadd₂ : F a (b+c) = F a b + F a c := by
  rw [Fswap, Fadd, Fswap b, Fswap c]
  ring

lemma Fmul (w : ℂ) : F (w • a) b = w * F a b :=
  laws.flux_smul _ a.leg.homogeneous b.leg.homogeneous

lemma Fmul₂ (w : ℂ) : F a (w • b) = w * F a b := by
  rw [Fswap, Fmul, Fswap b, mul_neg, neg_neg]

lemma Fbar : F a.bar b.bar = conj (F a b) :=
  laws.flux_dag a.leg.homogeneous b.leg.homogeneous

lemma Ftime (s) : F (a.time s) (b.time s) = F a b :=
  laws.flux_shift s a.leg.homogeneous b.leg.homogeneous

lemma Fbend {X r} (h : Motion X r) :
    F (bend h a) b + F a (bend h b) = 0 :=
  laws.flux_vary h a.leg.homogeneous b.leg.homogeneous

lemma Qswap : Q a b c d = Q b a c d := laws.vertex_swap a.leg b.leg c.leg d.leg

lemma cycle : Q a b c d = Q b c d a := laws.vertex_cycle a.leg b.leg c.leg d.leg

lemma Qmiddle : Q a b c d = Q a c b d := by rw [cycle, Qswap, ← cycle]

lemma Qright : Q a b c d = Q a b d c := by rw [cycle, Qmiddle, ← cycle]

lemma Qbar : Q a.bar b.bar c.bar d.bar = conj (Q a b c d) :=
  laws.vertex_dag a.leg b.leg c.leg d.leg

lemma Qtime (s) :
    Q (a.time s) (b.time s) (c.time s) (d.time s) = Q a b c d :=
  laws.vertex_shift s a.leg b.leg c.leg d.leg

lemma Qbend {X r} (h : Motion X r) :
    Q (bend h a) b c d + Q a (bend h b) c d +
      Q a b (bend h c) d + Q a b c (bend h d) = 0 :=
  laws.vertex_vary h a.leg b.leg c.leg d.leg

lemma Qmul (w : ℂ) : Q (w • a) b c d = w * Q a b c d :=
  laws.vertex_smul w a.leg b.leg c.leg d.leg

lemma Qadd (e) : Q (a+b) c d e = Q a c d e + Q b c d e :=
  laws.vertex_add a.leg b.leg c.leg d.leg e.leg

lemma Qmul₂ (w : ℂ) : Q a (w • b) c d = w * Q a b c d := by
  rw [cycle, Qmul, ← cycle]

lemma Qadd₂ (e) : Q a (b+e) c d = Q a b c d + Q a e c d := by
  rw [cycle, Qadd]
  exact congrArg₂ (· + ·) (cycle ..).symm (cycle ..).symm

lemma Qmul₃ (w : ℂ) : Q a b (w • c) d = w * Q a b c d := by
  rw [cycle, Qmul₂, ← cycle]

lemma Qadd₃ (e) : Q a b (c+e) d = Q a b c d + Q a b e d := by
  rw [cycle, Qadd₂]
  exact congrArg₂ (· + ·) (cycle ..).symm (cycle ..).symm

lemma Qmul₄ (w : ℂ) : Q a b c (w • d) = w * Q a b c d := by
  rw [cycle, Qmul₃, ← cycle]

lemma Qadd₄ (e) : Q a b c (d+e) = Q a b c d + Q a b c e := by
  rw [cycle, Qadd₃]
  exact congrArg₂ (· + ·) (cycle ..).symm (cycle ..).symm

def slopeLeg {h} (s : Slope h) : Leg := ⟨h, slopeOpen s⟩

def tone {x : GravPair} (i : x.State) : Leg := slopeLeg (slopeH i)

def bridge : Leg := slopeLeg (laws.slope_third a.leg b.leg c.leg)

lemma Qflux : F d (bridge a b c) = -Q a b c d := laws.flux_third a.leg b.leg c.leg d.leg

lemma Qvalue : Q a b c d = F (bridge a b c) d := by rw [Fswap, Qflux, neg_neg]

lemma Fbound :
    ∃ C : ℝ, 0 < C ∧ ∀ a b, ‖F a b‖ ≤ C * a.size 8 * b.size 8 :=
  let ⟨_, c, h⟩ := laws.flux_bound
  ⟨_, c, fun a b => h a.leg.homogeneous b.leg.homogeneous⟩

lemma bridge_bound (n) :
    ∃ C : ℝ, 0 < C ∧ ∀ a b c, (bridge a b c).size n ≤
      let k := 16*(n+100)+10000
      C * a.size k * b.size k * c.size k := by
  obtain ⟨A, hA, u⟩ := RealTheory.free_bound n
  obtain ⟨B, hB, t⟩ := laws.third_bound (n+100)
  refine ⟨A*B, mul_pos hA hB, fun a b c => ?_⟩
  obtain ⟨w, f, e, h⟩ := t a.leg b.leg c.leg
  dsimp only
  rw [mul_assoc A, mul_assoc A, mul_assoc A]
  refine TNorm_le (mul_nonneg hA.le
    (mul_nonneg (mul_nonneg (mul_nonneg hB.le (a.nn _)) (b.nn _)) (c.nn _))) (fun x _ => ?_)
  change jnorm _ (third _ _ _).2 _ ≤ _
  rw [← e]
  exact (u _ f x).trans (mul_le_mul_of_nonneg_left
    ((le_add_of_nonneg_left (jnorm_nonneg ..)).trans (h x)) hA.le)

lemma Qbound :
    ∃ k, ∃ C : ℝ, 0 < C ∧ ∀ a b c d, ‖Q a b c d‖ ≤
      C * a.size k * b.size k * c.size k * d.size k := by
  obtain ⟨A, hA, h⟩ := Fbound
  obtain ⟨B, hB, t⟩ := bridge_bound 8
  refine ⟨16*(8+100)+10000, A*B, mul_pos hA hB, fun a b c d => ?_⟩
  rw [Qvalue, mul_assoc A, mul_assoc A, mul_assoc A]
  exact (h _ _).trans (mul_le_mul_of_nonneg (mul_le_mul_of_nonneg_left (t ..) hA.le)
    (d.mono (by omega)) (mul_nonneg hA.le (Leg.nn ..)) (d.nn _))

section Descent
variable [Collar.Theory]

lemma pitch_tone {x : GravPair} (i : x.State) : (tone i).pitch = x.wall :=
  funext (wallH i)

lemma representative :
    ∃ x, ∃ i : GravPair.State x, a.pitch = x.wall ∧ a.edge = (tone i).edge ∧
      ∀ b, F b a = F b (tone i) := by
  obtain ⟨k, s, e, h⟩ := laws.flux_projects a.leg.homogeneous
  obtain ⟨x, i, rfl⟩ := slope_case s
  refine ⟨_, i, ?_, e, fun b => h b.leg.homogeneous⟩
  funext p; rw [Leg.pitch, Leg.edge, e, wallH i]

lemma descent {a b : Leg} (e : a.pitch = b.pitch) :
    a.edge = b.edge ∧ ∀ c, F c a = F c b := by
  obtain ⟨x, i, px, ex, h⟩ := representative a
  obtain ⟨y, j, py, ey, k⟩ := representative b
  have eq := TT.Theory.wall_inj i j (px.symm.trans (e.trans py))
  subst y
  exact ⟨ex.trans ey.symm, fun c => (h c).trans (k c).symm⟩

variable {a b c d}

lemma Fright (a) (e : b.edge = c.edge) : F a b = F a c :=
  (descent (by unfold Leg.pitch; rw [e])).2 a

lemma Fleft (e : a.edge = b.edge) (c) : F a c = F b c := by
  rw [Fswap, Fright _ e, Fswap, neg_neg]

lemma Qeq {d'} (e : d.edge = d'.edge) : Q a b c d = Q a b c d' := by
  rw [Qvalue, Qvalue, Fright _ e]

lemma Qlike {a' b' c' d'}
    (e : a.edge = a'.edge) (f : b.edge = b'.edge)
    (g : c.edge = c'.edge) (h : d.edge = d'.edge) :
    Q a b c d = Q a' b' c' d' := by
  rw [cycle, Qeq e, cycle, Qeq f, cycle, Qeq g, cycle, Qeq h]

end Descent

lemma tone_add {x y : GravPair} (i : x.State) (j : y.State) :
    tone (i.add j) = tone i + tone j :=
  Leg.ext (addH i j)

lemma tone_smul {x : GravPair} (i : x.State) (w) :
    tone (i.smul w) = w • tone i := Leg.ext (smulH i w)

lemma tone_bar {x : GravPair} (i : x.State) :
    (tone i).bar = tone i.flip := Leg.ext (flipH i).symm

lemma tone_eq {x y : GravPair} {i : x.State} {j : y.State} (e : x = y) :
    tone i = tone j := by subst y; rfl

end

/-! ### The two signs -/

inductive Sign | pos | neg

def chord (s : Sign) (x : GravOsc) : GravPair :=
  match s with
  | .pos => (Grav.proj x, 0)
  | .neg => (0, star (Grav.proj x))

def Sign.cast : Sign → ℂ →+* ℂ
  | .pos => .id ℂ
  | .neg => conj

variable (s : Sign) {x y : GravOsc}

lemma cast_real (r : ℝ) : s.cast r = (r : ℂ) := by cases s <;> simp [Sign.cast]

lemma chord_smul (w) (x) : chord s (w • x) = s.cast w • chord s x := by
  cases s <;> simp [chord, Grav.proj_csmul, Sign.cast]

variable [SchAPI]

lemma chord_state (r : Rapid x) : (chord s x).State := by
  have i := Grav.state_proj r
  cases s
  · exact ⟨i, by simpa [chord] using Grav.State.zero⟩
  · exact ⟨.zero, by simpa [chord] using i⟩

lemma chord_add (r : Rapid x) (q : Rapid y) :
    chord s (x+y) = chord s x + chord s y := by
  cases s <;> simp [chord, Grav.tame_proj.add r q]

lemma chord_power (r : Rapid x) (n) :
    power n (chord s x) ≤ Tree.orthoCost (V 4) n * spn n x := by
  apply le_trans _ (Grav.spn_proj r n)
  cases s
  · simp [power, chord, spn_zero]
  · simpa only [power, chord, spn_zero, zero_add] using! (Grav.rapid_proj r).spn_conj n |>.le

lemma chord_sft (r : Rapid x) : chord s (SFT x) = parity (chord s x) := by
  cases s <;> simp [chord, Grav.proj_SFT r, parity, rapOp_SFT.zero]

variable [TT.Theory] [OscAPI]

lemma chord_fock (t : ℝ) (k : GMode) :
    Kick t (chord s k.fock) (chord s (phase t k • k.fock)) := by
  have eq (j : GMode) :
      phase t j * ip2 j.fock k.fock =
        ip2 j.fock (phase t k • k.fock) := by
    rw [ip2_smul_right, GMode.ip2_fock]; split
    · subst j; rfl
    · simp
  refine (TT.Theory.weyl_shift_iff (chord_state s k.rapid_fock)
    (chord_state s (k.rapid_fock.smul _)) t).mpr (fun j => ?_)
  cases s <;> simpa only [phase, chord, Grav.proj_csmul, k.state_fock.proj_eq, star_star,
    star_zero, show ip2 j.fock 0 = 0 from by simp [ip2], mul_zero, true_and, and_true] using eq j

variable [RealOps] [RealTheory] [Hyp.RealAPI] [Hyp.API] [WCart.FluxTheory] [VertexTheory]

open Classical in
def play (s : Sign) (x : GravOsc) : Leg :=
  if r : Rapid x then tone (chord_state s r) else tone .zero

lemma play_eq (r : Rapid x) : play s x = tone (chord_state s r) := by rw [play, dite_eq_left r]

lemma play_add (r : Rapid x) (q : Rapid y) :
    play s (x+y) = play s x + play s y := by
  rw [play_eq _ (r.add q), play_eq _ r, play_eq _ q, ← tone_add]
  exact tone_eq (chord_add s r q)

lemma play_smul (r : Rapid x) (w : ℂ) :
    play s (w • x) = s.cast w • play s x := by
  rw [play_eq _ (r.smul w), play_eq _ r, ← tone_smul]
  exact tone_eq (chord_smul ..)

lemma play_real (r : Rapid x) (u : ℝ) :
    play s (u • x) = (u:ℂ) • play s x := by
  simpa only [cast_real, Complex.coe_smul] using play_smul s r (u:ℂ)

lemma play_proj (r : Rapid x) : play s (Grav.proj x) = play s x := by
  rw [play_eq _ (Grav.rapid_proj r), play_eq _ r]
  apply tone_eq
  cases s <;> simp [chord, Grav.proj_proj]

lemma play_sft (r : Rapid x) :
    (play s x).time π = (-1:ℂ) • play s (SFT x) := by
  rw [play_eq _ r, play_eq _ r.sft]
  apply Leg.ext
  change shiftT π (H _) = (-1:ℂ) • H _
  rw [shiftPiH (chord_state s r), chord_sft s r, neg_one_smul]

lemma play_fock (k : GMode) (t) :
    (play s k.fock).time t = s.cast (phase t k) • play s k.fock := by
  rw [← play_smul s k.rapid_fock, play_eq _ k.rapid_fock, play_eq _ (k.rapid_fock.smul _)]
  exact Leg.ext ((chord_fock s t k).shift (chord_state s k.rapid_fock))

lemma play_bound (n) :
    ∃ m, ∃ C : ℝ, 0 < C ∧ ∀ (s : Sign) {x}, Rapid x →
      (play s x).size n ≤ C * spn m x := by
  obtain ⟨A, c, h⟩ := T_boundH n
  refine ⟨10*(n+200), _, mul_pos c (Tree.orthoCost_pos (V 4) (10*(n+200))), fun s x r => ?_⟩
  rw [play_eq _ r, mul_assoc]
  exact (h (chord_state s r)).trans (mul_le_mul_of_nonneg_left (chord_power _ r _) c.le)

abbrev hi := play .pos
abbrev lo := play .neg

lemma bar_hi (r : Rapid x) : (hi x).bar = lo x := by
  rw [hi, lo, play_eq _ r, play_eq _ r, tone_bar]
  exact tone_eq (by simp [chord, GravPair.flip])

lemma bar_lo (r : Rapid x) : (lo x).bar = hi x := by rw [← bar_hi r, Leg.bar_bar]

lemma tone_split {x : GravPair} (i : x.State) :
    tone i = hi x.1 + lo (star x.2) := by
  rw [hi, lo, play_eq _ i.pos.rapid, play_eq _ i.neg.rapid, ← tone_add]
  exact tone_eq (by simp [chord, i.pos.proj_eq, i.neg.proj_eq])

end

/-!
## Infinitesimal diamond translations on open legs

The chirp action by exponential quadratic phases corresponds
infinitesimally to a Killing motion modulo equality at the corner.
In particular this induces the Ward identities on flux and vertex.
-/

section

open MeasureTheory Filter
open RSec Echo Ext
open Collar (z put tail)
open scoped Matrix Real ContDiff ComplexConjugate Topology Matrix.Norms.Elementwise

lemma motion [KV.DiskAPI] (b : ChargeVec) : Motion (KV.field b) (KV.rate b) := by
  have neg (x) : KV.pos (Dia.wind x) = -KV.pos x := by
    simp [Dia.wind, KV.pos, sph.factor]
  have coeff (x) : b.coeff (Dia.wind x 0) = -b.coeff (x 0) := by
    simp [Dia.wind, ChargeVec.coeff]; abel
  have coeff' (x) : b.coeff' (Dia.wind x 0) = -b.coeff' (x 0) := by
    simp [Dia.wind, ChargeVec.coeff']; abel
  refine ⟨KV.DiskAPI.contDiff_field _, KV.DiskAPI.contDiff_rate _, fun x => ?_,
    fun x => by simp [KV.rate, coeff, neg],
    KV.DiskAPI.dz_field _, KV.DiskAPI.lie_field _⟩
  simp only [KV.field, coeff', coeff, neg]
  have txw (t) (w) : Dia.windJac *ᵥ tx t w = tx t (-w) := by
    change Collar.block 1 0 0 (-1) *ᵥ put t w = put t (-w)
    simp [Collar.block_mulVec, Matrix.neg_mulVec]
  rw [show sp (Dia.wind x) = -sp x from sp_tx .., map_neg, txw]
  simp only [dotProduct_neg, neg_dotProduct, neg_neg, smul_neg]
  congr 1
  abel

variable {x y : GravOsc}

lemma field_chord [TT.Theory] (r : Rapid x) :
    (chord .pos x).field = graviton x := by
  funext p
  simp [chord, GravPair.field, Grav.polar, TT.Theory.graviton_proj r,
    TT.Theory.graviton_zero, TT.flip, TT.mirrorPoint]

lemma shows_unique {p A B C} (h : Shows p A B) (k : Shows p A C) : B = C := by
  ext i j : 1
  simpa [Collar.block, put] using Matrix.ext_iff.mpr (h.symm.trans k) i.succ j.succ

lemma lie_shape [KV.DiskAPI] [Dia.API] [Diamond.API]
    (r : Rapid x) (v : V 3) {z} (hz : Dia.dscale z ≠ 0) :
    varyEdge (KV.field (KV.trans v)) (KV.rate (KV.trans v)) (Diamond.shape x) z =
      Diamond.shape (Diamond.generate v x) z := by
  apply Diamond.lie_shape r hz
  · exact (motion _).smooth_X.differentiable (by simp) _
  · exact KV.DiskAPI.dscale v z
  · filter_upwards [Dia.contDiff_dscale.continuous.continuousAt.eventually_ne hz] with y hy
    change jacmat (imQL ∘ Dia.dcoord) y *ᵥ _ = _
    have dv : fderiv ℝ Dia.dcoord y (KV.field (KV.trans v) y) = ![v 0, v 1, v 2, 0] :=
      KV.DiskAPI.dcoord v hy
    rw [jacmat_mulVec, fderiv_comp _ imQL.differentiableAt
      ((Dia.contDiffAt_dcoord hy).differentiableAt (by simp)),
      imQL.fderiv, ContinuousLinearMap.comp_apply, dv]
    ext i; fin_cases i <;> rfl

section
variable [GreenTheory]

lemma Leg.gentle (a : Leg) : Gentle a.field := GreenTheory.normal_gentle a.leg.toNormal

lemma Leg.cont (a : Leg) : Continuous a.edge := GreenTheory.corner_cont a.gentle

lemma Leg.odd (a : Leg) (p) : a.edge (Dia.wallWind p) = -a.edge p :=
  GreenTheory.corner_odd a.gentle a.leg.odd p

lemma edge_eq [Dia.API] {a b : Leg}
    (h : ∀ p, 0 < Dia.wallScale p → a.edge p = b.edge p) : a.edge = b.edge :=
  Continuous.ext_on Dia.wallDense a.cont b.cont fun p hp =>
    (lt_or_gt_of_ne hp).elim (fun lt => by
      have e := h (Dia.wallWind p) (by rw [Dia.wallScale_wind]; exact neg_pos.mpr lt)
      rwa [a.odd, b.odd, neg_inj] at e) (h p)

end

variable [RealOps] [RealTheory] [TT.Theory] [OscAPI] [SchAPI]
  [Hyp.RealAPI] [Hyp.API] [Collar.Theory] [WCart.FluxTheory] [VertexTheory]

lemma hi_edge (r : Rapid x) : (hi x).edge = Diamond.corner x := by
  funext p
  have i := chord_state .pos r
  rw [hi, play_eq _ r]
  change FG.coef 3 (H _) _ _ = _
  rw [((fillsH i).law (openH i).toNormal i _ p.2).coef_corner Complex.I_sq, left_chiral,
    field_chord r]
  rfl

variable [Diamond.API]

lemma shows_tri (r : Rapid x) {p} (hp : Dia.wallScale p ≠ 0) :
    Shows p (Diamond.shape x (cylMap p)) ((hi x).edge p) := by
  rw [hi_edge r]
  exact Diamond.shape_wall r hp

variable [GreenTheory] [Dia.API] [KV.DiskAPI]

lemma bend_hi (r : Rapid x) (v) :
    (bend (motion (KV.trans v)) (hi x)).edge = (hi (Diamond.generate v x)).edge := by
  refine edge_eq fun p hp => ?_
  apply shows_unique _ (shows_tri (Diamond.rapid_generate r v) hp.ne')
  rw [← lie_shape r v hp.ne']
  apply VertexTheory.corner_vary (motion _) (hi x).leg.toNormal
  · exact (Diamond.contDiffAt_shape r hp.ne').differentiableAt (by simp)
  · exact (Dia.cm_wallScale.continuous.continuousAt.eventually_ne hp.ne').mono
      fun _ => shows_tri r

lemma bend_play (s) (r : Rapid x) (v) :
    (bend (motion (KV.trans v)) (play s x)).edge =
      (play s (Diamond.generate v x)).edge := by
  cases s
  · exact bend_hi r v
  · change (bend _ (lo x)).edge = (lo _).edge
    rw [← bar_hi r, ← bar_hi (Diamond.rapid_generate r v)]
    funext p
    rw [Leg.edge_bar, ← bend_hi r]
    exact VertexTheory.corner_vary_dag (motion _) (hi x).leg.toNormal p

open Diamond (generate)

lemma Fgen (s t) (i : Rapid x) (j : Rapid y) (v) :
    F (play s (generate v x)) (play t y) + F (play s x) (play t (generate v y)) = 0 := by
  rw [← Fleft (bend_play s i v), ← Fright _ (bend_play t j v)]
  exact Fbend ..

lemma Qgen {a b c d : GravOsc} (s t u w)
    (i : Rapid a) (j : Rapid b) (k : Rapid c) (l : Rapid d) (v) :
    Q (play s (generate v a)) (play t b) (play u c) (play w d) +
      Q (play s a) (play t (generate v b)) (play u c) (play w d) +
      Q (play s a) (play t b) (play u (generate v c)) (play w d) +
      Q (play s a) (play t b) (play u c) (play w (generate v d)) = 0 := by
  rw [← Qlike (bend_play s i v) rfl rfl rfl]
  rw [← Qlike rfl (bend_play t j v) rfl rfl]
  rw [← Qlike rfl rfl (bend_play u k v) rfl]
  rw [← Qlike rfl rfl rfl (bend_play w l v)]
  exact Qbend ..

end

/-!
## Selection rule

Energy and chirps imply conservation of the number of particles
in the quartic vertex: with signs attached to the four modes there
must be two of each sign. They also imply a single normalization
constant in the flux pairing.
-/

section

open MeasureTheory
open RSec Echo Ext
open Collar (z put tail)
open scoped Matrix Real ContDiff ComplexConjugate Topology Matrix.Norms.Elementwise

open Diamond (generate rapid_generate)

def beat (t w : ℝ) := Complex.exp (-Complex.I * w * t)

lemma beat_add (t u v) : beat t (u+v) = beat t u * beat t v := by
  simp [beat, mul_add, add_mul, Complex.exp_add]

def freq : Sign → GMode → ℝ
  | .pos, k => k.freq
  | .neg, k => -(k.freq : ℝ)

lemma beat_freq (t s k) : beat t (freq s k) = s.cast (phase t k) := by
  cases s <;> simp [beat, freq, Sign.cast, phase, ← Complex.exp_conj]

lemma still {c : ℂ} {u} (ne : u ≠ 0) (h : ∀ t, beat t u * c = c) : c = 0 := by
  have n : (u:ℂ) ≠ 0 := by exact_mod_cast ne
  have := h (π/u)
  rw [show beat (π/u) u = -1 by
    unfold beat; rw [← Complex.exp_neg_pi_mul_I]; congr 1; push_cast; field_simp] at this
  linear_combination -this/2

lemma quad_gen (i j : Fin 2) :
    ∃ v, ∀ x, Grav.quadMul i j x = (-Complex.I) • generate v x := by
  suffices ∃ v, ∀ z, (conj (Spin.asSpin z i) * Spin.asSpin z j).re = Tree.tang z ⬝ᵥ v by
    obtain ⟨v, h⟩ := this
    refine ⟨v, fun x => funext fun z => ?_⟩
    rw [Grav.quadMul, h, Pi.smul_apply, smul_eq_mul, generate]
    rw [← mul_assoc, ← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
  fin_cases i <;> fin_cases j
  case' «0».«0» => refine ⟨![-1, 1, 0], ?_⟩
  case' «1».«1» => refine ⟨![-1, -1, 0], ?_⟩
  case' «0».«1» | «1».«0» => refine ⟨![0, 0, 1], ?_⟩
  all_goals
    intro z
    simp [Tree.tang, dotProduct, Fin.sum_univ_succ, Tree.reCol, Tree.imCol, Tree.polar, Spin.asSpin]
    ring

variable [RealOps] [RealTheory] [TT.Theory] [OscAPI] [SchAPI]
  [Hyp.RealAPI] [Hyp.API] [WCart.FluxTheory] [VertexTheory]

lemma missF {s t k l} (n : freq s k + freq t l ≠ 0) : F (play s k.fock) (play t l.fock) = 0 :=
  still n fun _ => by
    rw [beat_add, beat_freq, beat_freq, mul_assoc, ← Fmul₂, ← Fmul, ← play_fock,
      ← play_fock, Ftime]

lemma missQ {s t u v i j k l} (n : freq s i + freq t j + freq u k + freq v l ≠ 0) :
    Q (play s i.fock) (play t j.fock) (play u k.fock) (play v l.fock) = 0 :=
  still n fun _ => by
    simp only [beat_add, beat_freq, mul_assoc]
    rw [← Qmul₄, ← Qmul₃, ← Qmul₂, ← Qmul]
    simp only [← play_fock, Qtime]

lemma obsR (a s) : RapObs (fun x => F a (play s x)) where
  add _ _ i j := by rw [play_add _ i j, Fadd₂]
  smul r _ i := by rw [play_real _ i, Fmul₂]; rfl
  bound := by
    obtain ⟨A, c, h⟩ := Fbound
    obtain ⟨m, B, d, k⟩ := play_bound 8
    have p := mul_nonneg c.le (a.nn 8)
    refine ⟨m, A * a.size 8 * B + 1,
      add_pos_of_nonneg_of_pos (mul_nonneg p d.le) zero_lt_one, fun x i => ?_⟩
    rw [add_mul, one_mul, mul_assoc (_ * _)]
    exact (h ..).trans ((mul_le_mul_of_nonneg_left (k _ i) p).trans
      (le_add_of_nonneg_right (spn_nonneg ..)))

lemma obsL (a s) : RapObs (fun x => F (play s x) a) where
  add _ _ i j := by rw [play_add _ i j, Fadd]
  smul r _ i := by rw [play_real _ i, Fmul]; rfl
  bound := let ⟨m, C, p, h⟩ := (obsR a s).bound
           ⟨m, C, p, fun x i => by rw [Fswap, norm_neg]; exact h i⟩

variable {x y a b c d : GravOsc}

lemma reduceF (i : Rapid x) {a s} (h : ∀ k : GMode, F a (play s k.fock) = 0) :
    F a (play s x) = 0 := by
  rw [← play_proj s i]
  refine (GMode.hasSum_fock (Grav.state_proj i) (obsR a s)).unique ?_
  simpa only [play_smul _ (GMode.rapid_fock _), Fmul₂, h, mul_zero] using
    (hasSum_zero (α := ℂ) (β := GMode))

lemma reduceQ (i : Rapid x) {a b c s} (h : ∀ k : GMode, Q a b c (play s k.fock) = 0) :
    Q a b c (play s x) = 0 := by
  simp only [Qvalue] at h ⊢
  exact reduceF i h

lemma Fsame (s) (i : Rapid x) (j : Rapid y) : F (play s x) (play s y) = 0 := by
  refine reduceF j fun k => ?_
  rw [Fswap, neg_eq_zero]
  refine reduceF i fun l => missF ?_
  cases s <;> simp only [freq, GMode.freq]
  · positivity
  · rw [← neg_add, neg_ne_zero]; positivity

def Dark (d : Leg) : Prop :=
  ∀ ⦃a b c⦄, Rapid a → Rapid b → Rapid c → Q (hi a) (hi b) (hi c) d = 0

lemma dark_ground (s) (l : GMode) (h : l.1 = 0) : Dark (play s l.fock) := by
  intro a b c ra rb rc
  rw [cycle]
  refine reduceQ ra fun i => ?_
  rw [cycle]
  refine reduceQ rb fun j => ?_
  rw [cycle]
  refine reduceQ rc fun k => missQ ?_
  cases s <;> simp only [freq, GMode.freq, h, zero_add]
  · positivity
  · push_cast
    rw [add_comm (i.1:ℝ), neg_add_cancel_left]
    positivity

def root : GMode := ⟨0, 0, 0⟩

/-- Real normalization constant, eventually proved nonzero. -/
def mass := (F (lo root.fock) (hi root.fock)).im

variable [Collar.Theory]
  [Diamond.API] [GreenTheory] [Dia.API] [KV.DiskAPI]

lemma dark_gen (s) (i : Rapid x) (h : Dark (play s x)) (v) :
    Dark (play s (generate v x)) := by
  intro a b c ra rb rc
  have e := Qgen .pos .pos .pos s ra rb rc i v
  rw [h (rapid_generate ra v) rb rc, h ra (rapid_generate rb v) rc,
    h ra rb (rapid_generate rc v)] at e
  simpa using e

lemma dark_play (s) (i : Rapid x) : Dark (play s x) := by
  intro a b c ra rb rc
  refine reduceQ i fun k =>
    Grav.cyclic (fun d => Dark (play s d)) (dark_ground s) ?_ ?_ ?_ k ra rb rc
  · intro y z j l h g a b c ra rb rc
    rw [play_add _ j.rapid l.rapid, Qadd₄, h ra rb rc, g ra rb rc, add_zero]
  · intro w y j h a b c ra rb rc
    rw [play_smul _ j.rapid, Qmul₄, h ra rb rc, mul_zero]
  · intro u w y j h a b c ra rb rc
    obtain ⟨v, e⟩ := quad_gen u w
    rw [e, play_smul _ (rapid_generate j.rapid v), Qmul₄, dark_gen s j.rapid h v ra rb rc,
      mul_zero]

lemma Qhi (i : Rapid a) (j : Rapid b) (k : Rapid c) (d) :
    Q (hi a) (hi b) (hi c) d = 0 := by
  obtain ⟨x, s, _, e, _⟩ := representative d
  rw [Qeq e, tone_split, Qadd₄, dark_play .pos s.pos.rapid i j k,
    dark_play .neg s.neg.rapid i j k, add_zero]

lemma Qlo (i : Rapid a) (j : Rapid b) (k : Rapid c) (d) :
    Q (lo a) (lo b) (lo c) d = 0 := by
  rw [← bar_hi i, ← bar_hi j, ← bar_hi k, ← d.bar_bar, Qbar, Qhi i j k, map_zero]

lemma exists_coef :
    ∃ w : ℂ, ∀ ⦃x y⦄, Grav.State x → Grav.State y → F (lo x) (hi y) = w * ip2 x y := by
  unfold lo hi
  refine Grav.sesqui_unique _ (fun _ => obsL ..) (fun _ => obsR ..) ?_ ?_ ?_ ?_
  · intro c a b i _
    rw [play_smul _ i.rapid, Fmul]; rfl
  · intro c a b _ j
    rw [play_smul _ j.rapid, Fmul₂]; rfl
  · intro k l h
    apply missF
    simpa [freq, sub_eq_add_neg, add_comm] using (sub_ne_zero.mpr (by exact_mod_cast Ne.symm h) :
      (l.freq:ℝ) - k.freq ≠ 0)
  · intro p q a b i j
    obtain ⟨v, e⟩ := quad_gen p q
    rw [e, e, play_smul _ (rapid_generate i.rapid _), play_smul _ (rapid_generate j.rapid _),
      Fmul, Fmul₂, eq_neg_of_add_eq_zero_left (Fgen .neg .pos i.rapid j.rapid v)]
    simp [Sign.cast]

lemma Fip (i : Grav.State x) (j : Grav.State y) :
    F (lo x) (hi y) = Complex.I * mass * ip2 x y := by
  obtain ⟨w, h⟩ := exists_coef
  have r := root.state_fock
  have e := h r r
  rw [GMode.ip2_fock, ite_eq_left rfl, mul_one] at e
  have q : conj w = -w := by
    rw [← e, ← Fbar, bar_lo r.rapid, bar_hi r.rapid, Fswap]
  have re := congrArg Complex.re q
  simp only [Complex.conj_re, Complex.neg_re] at re
  have z : w.re = 0 := by linear_combination re/2
  rw [h i j, mass, e]
  congr 1
  exact Complex.ext (by simp [z]) (by simp)

lemma Ftone (i : Grav.State x) {y : GravPair} (j : y.State) :
    F (lo x) (tone j) = Complex.I * mass * ip2 x y.1 := by
  rw [tone_split, Fadd₂, Fip i j.pos, Fsame .neg i.rapid j.neg.rapid, add_zero]

end

/-!
## Flux normalization

Nondegeneracy follows by testing with a suitable driven secular
response; drive-to-slope pairing formula. Here and in the quartic we
use a single mass, defining the action convention.
-/

section

open MeasureTheory Filter
open RSec Echo Ext
open Collar (z put tail)
open scoped Matrix Real ContDiff ComplexConjugate Topology Matrix.Norms.Elementwise

open Set

def pair (a b : TWall) (p : cyl) : ℂ := ((a p)ᴴ * b p).trace

lemma wallVol :
    Dia.wallVol = ((volume : Measure ℝ).prod area2).restrict (Ioc 0 (2*π) ×ˢ univ) := by
  rw [← Measure.prod_restrict, Measure.restrict_univ]; rfl

variable {a b : TWall}

lemma integrable (i : Drive a) (j : Drive b) : Integrable (pair a b) Dia.wallVol := by
  have cont := (i.smooth.continuous.matrix_conjTranspose.mul j.smooth.continuous).matrix_trace
  rw [wallVol]
  exact (cont.continuousOn.integrableOn_compact
    (isCompact_Icc.prod isCompact_univ)).mono_set (prod_mono Ioc_subset_Icc_self Subset.rfl)

open scoped ComplexOrder in
lemma audible (i : Drive a) (h : ∫ p, pair a a p ∂Dia.wallVol = 0) : a = 0 := by
  have pos (p) : 0 ≤ pair a a p :=
    (Matrix.posSemidef_conjTranspose_mul_self _).trace_nonneg
  have r := integral_re (integrable i i)
  rw [h, map_zero] at r
  have ae : a =ᵐ[Dia.wallVol] 0 := by
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae
      (.of_forall fun p => (Complex.nonneg_iff.mp (pos p)).1) (integrable i i).re).mp r]
      with p hp
    exact Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
      (Complex.ext hp (Complex.nonneg_iff.mp (pos p)).2.symm)
  rw [wallVol] at ae
  have e := Measure.eqOn_of_ae_eq ae i.smooth.continuous.continuousOn continuousOn_const (by
    rw [interior_prod_eq, interior_univ, closure_prod_eq, closure_univ]
    exact prod_mono (Ioc_subset_closure_interior ..) Subset.rfl)
  funext ⟨t, w⟩
  obtain ⟨m, hm, -⟩ := existsUnique_add_zsmul_mem_Ioc Real.two_pi_pos t 0
  rw [zero_add] at hm
  have per : Function.Periodic (fun s => a (s, w)) (2*π) := fun s => congrFun i.per (s, w)
  exact (per.zsmul m t).symm.trans (e ⟨hm, trivial⟩)

def Angular (a : TWall) := ∀ p : cyl, IsATF p.2.1 (a p)

lemma pitch_atf (k : Leg) : Angular k.pitch := fun p => isATF_atf p.2.2 _

lemma edge_eq' (p : cyl) :
    edge p = ATF.tang (algebraMap ℝ ℂ ∘ p.2.1) - (1 - ATF.tang (algebraMap ℝ ℂ ∘ p.2.1)) := by
  ext i j : 1
  simp [edge, Collar.proj, Collar.nn, ATF.tang, Matrix.vecMulVec_apply, Matrix.one_apply]
  split <;> simp

lemma charge_project (k : Leg) (g : Angular a) (p : cyl) :
    charge k.edge a p = (k.pitch p * a p).trace := by
  have e := ATF.mul_tang (g p).2
  have f := ATF.tang_mul (by rw [(g p).1.transpose]; exact (g p).2)
  unfold charge
  rw [mul_assoc (k.edge _), edge_eq', sub_mul, sub_mul, f, one_mul, sub_self, sub_zero,
    mul_assoc, mul_sub, mul_sub (a p), e, mul_one, sub_self, sub_zero,
    Matrix.trace_mul_comm, ← (g p).trace_mul_atf, Matrix.trace_mul_comm]; rfl

lemma pitch_bar [RealOps] [VertexTheory] (k : Leg) (p) :
    k.bar.pitch p = (k.pitch p)ᴴ := by
  calc k.bar.pitch p
    _ = (k.pitch p).map conj := by
      rw [Leg.pitch, k.edge_bar]
      exact atf_map (φ := conj) (fun r => Complex.conj_ofReal r) ..
    _ = _ := by
      conv_lhs => rw [← (pitch_atf k p).1.transpose]
      rfl

section

variable [RealOps] [RealTheory] [TT.Theory] [OscAPI] [SchAPI]
  [Hyp.RealAPI] [Hyp.API] [WCart.FluxTheory] [VertexTheory] [Collar.Theory]
  {x : GravOsc}

lemma pitch_hi (r : Rapid x) : (hi x).pitch = Grav.wall x := by
  rw [hi, play_eq _ r, pitch_tone, GravPair.wall, field_chord r]; rfl

lemma charge_lo (r : Rapid x) (g : Angular a) :
    charge (lo x).edge a = pair (Grav.wall x) a := by
  funext p
  rw [charge_project _ g, ← bar_hi r, pitch_bar, pitch_hi r]; rfl

lemma angular (r : Rapid x) : Angular (Grav.wall x) :=
  pitch_hi r ▸ pitch_atf _

lemma driver (r : Rapid x) : Drive (Grav.wall x) where
  smooth := TT.Theory.cm_trace (TT.Theory.free_graviton r)
  symm p := (angular r p).1.transpose
  per := by
    rw [← pitch_hi r, hi, play_eq _ r, pitch_tone]
    have i := chord_state .pos r
    exact step_time i i (exactH i).per

lemma wall_silence (i : Grav.State x) (e : Grav.wall x = 0) : x = 0 := by
  rw [← pitch_hi i.rapid, hi, play_eq _ i.rapid] at e
  have j := chord_state .pos i.rapid
  have eq := TT.Theory.wall_inj j (j.smul 0) (by
    rw [← pitch_tone j, ← pitch_tone (j.smul 0), tone_smul j,
       Leg.pitch_smul, e, zero_smul])
  simpa [chord, i.proj_eq] using congrArg Prod.fst eq

end

variable [RealOps] [RealTheory] [TT.Theory] [OscAPI] [SchAPI]
  [Hyp.RealAPI] [Hyp.API] [Collar.Theory] [WCart.FluxTheory] [VertexTheory]
  [Diamond.API] [GreenTheory] [Dia.API] [KV.DiskAPI]

lemma work (i : Drive a) (g : Angular a)
    {x} (j : Grav.State x) {y : GravPair} (k : y.State) (h : H y = (realDrive a).2) :
    Complex.I * mass * ip2 x y.1 = 3 * ∫ p, pair (Grav.wall x) a p ∂Dia.wallVol := by
  rw [← Ftone j k]
  change flux _ (H _) = _
  rw [h, laws.flux_drive (lo x).leg.homogeneous i, ← charge_lo j.rapid g]; rfl

lemma mass_ne : mass ≠ 0 := by
  intro z
  have j := root.state_fock
  have i := driver j.rapid
  obtain ⟨y, k, h⟩ := slope_case (RealTheory.drive_slope i)
  have e := (work i (angular j.rapid) j k h).symm
  rw [z, Complex.ofReal_zero, mul_zero, zero_mul] at e
  have eq := wall_silence j (audible i (eq_zero_of_ne_zero_of_mul_left_eq_zero
    (by norm_num : (3:ℂ) ≠ 0) e))
  have ip := root.ip2_fock root
  simp [eq, ip2] at ip

lemma mass_ne' : (mass:ℂ) ≠ 0 := by exact_mod_cast mass_ne

@[instance_reducible] def makeSecNorm : SecNorm where
  qDrive := -3 / (2*mass)
  ne := div_ne_zero (by norm_num) (mul_ne_zero (by norm_num) mass_ne)
  actualB a b c d := Q (hi a) (hi b) (lo c) (lo d) / (4*mass)

attribute [local instance] makeSecNorm

lemma B_def (x y z w) :
    actualB x y z w = Q (hi x) (hi y) (lo z) (lo w) / (4*mass) := rfl

lemma Q_B (x y z w) :
    Q (hi x) (hi y) (lo z) (lo w) = (4*mass) * actualB x y z w := by
  exact (mul_div_cancel₀ _ (mul_ne_zero (by norm_num) mass_ne')).symm

lemma drive_def : qDrive = -3 / (2*mass) := rfl

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ward.Orchestra.makeSecNorm

/-!
## Quartic Ward identities

In particular finite chirp symmetry, integrating the infinitesimal
Ward identity along smooth curves of rapid data. Bulk corner rule.
-/

section

open MeasureTheory Filter
open RSec Echo Ext
open Collar (z put tail)
open scoped Matrix Real ContDiff ComplexConjugate Topology Matrix.Norms.Elementwise

section
variable [RealOps] [RealTheory] [TT.Theory] [OscAPI] [SchAPI]
  [Hyp.RealAPI] [Hyp.API] [WCart.FluxTheory] [VertexTheory]

def q (r s t u) (a b c d : GravOsc) :=
  Q (play r a) (play s b) (play t c) (play u d)

lemma q_bound :
    ∃ n, ∃ A : ℝ, 0 < A ∧ ∀ r s t u, ∀ ⦃a b c d⦄,
      Rapid a → Rapid b → Rapid c → Rapid d →
      ‖q r s t u a b c d‖ ≤ A * spn n a * spn n b * spn n c * spn n d := by
  obtain ⟨k, A, p, h⟩ := Qbound
  obtain ⟨n, B, f, g⟩ := play_bound k
  refine ⟨n, A*B^4, by positivity, fun r s t u a b c d i j l m => ?_⟩
  have mul (v) {a} (i : Rapid a) {x y} (p : 0 ≤ x ∧ x ≤ y) :
      0 ≤ x * (play v a).size k ∧ x * (play v a).size k ≤ y * (B * spn n a) :=
    ⟨mul_nonneg p.1 (Leg.nn ..), mul_le_mul p.2 (g _ i) (Leg.nn ..) (p.1.trans p.2)⟩
  exact (h ..).trans ((mul u m (mul t l (mul s j (mul r i ⟨p.le, le_rfl⟩)))).2.trans
    (le_of_eq (by ring)))

variable (r s t u : Sign) {a b c d : GravOsc}

lemma qcycle : q r s t u a b c d = q s t u r b c d a := cycle ..

lemma qdelta (w : ℝ) {x} (i : Rapid a) (j : Rapid x) :
    q r s t u (w • (a-x)) b c d = w • (q r s t u a b c d - q r s t u x b c d) := by
  unfold q
  rw [play_real _ (i.sub j), Qmul]
  have e := play_add r (i.sub j) j
  rw [sub_add_cancel] at e
  rw [e, Qadd, add_sub_cancel_right]; rfl

lemma telescope (w : ℝ) {x y z f} (i : Rapid a) (j : Rapid b) (k : Rapid c) (l : Rapid d)
    (m : Rapid x) (n : Rapid y) (o : Rapid z) (p : Rapid f) :
    w • (q r s t u a b c d - q r s t u x y z f) =
      q r s t u (w • (a-x)) b c d + q s t u r (w • (b-y)) c d x +
        q t u r s (w • (c-z)) d x y + q u r s t (w • (d-f)) x y z := by
  rw [qdelta _ _ _ _ w i m, qdelta _ _ _ _ w j n, qdelta _ _ _ _ w k o, qdelta _ _ _ _ w l p,
    qcycle (a := x) (b := b), qcycle (a := y) (b := c), qcycle (a := z) (b := d),
    qcycle (a := f), ← smul_add, ← smul_add, ← smul_add,
    sub_add_sub_cancel, sub_add_sub_cancel, sub_add_sub_cancel]

variable {L : Filter ℝ} {f g h p : ℝ → GravOsc}

lemma close_one (i : RapLim f L a) (j : RapLim g L b) (k : RapLim h L c) (l : RapLim p L d) :
    Tendsto (fun z => q r s t u (f z - a) (g z) (h z) (p z)) L (𝓝 0) := by
  obtain ⟨n, A, _, m⟩ := q_bound
  have e := ((((i.tends n).const_mul A).mul (j.tendsto_spn n)).mul (k.tendsto_spn n)).mul
    (l.tendsto_spn n)
  simp only [mul_zero, zero_mul] at e
  refine squeeze_zero_norm' ?_ e
  filter_upwards [i.eventually, j.eventually, k.eventually, l.eventually] with z w x y t
  exact m _ _ _ _ (w.sub i.rapid) x y t

lemma close (i : RapLim f L a) (j : RapLim g L b) (k : RapLim h L c) (l : RapLim p L d) :
    Tendsto (fun z => q r s t u (f z) (g z) (h z) (p z)) L (𝓝 (q r s t u a b c d)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply tendsto_zero_iff_norm_tendsto_zero.mp
  have e := (((close_one r s t u i j k l).add (close_one s t u r j k l (.const i.rapid))).add
    (close_one t u r s k l (.const i.rapid) (.const j.rapid))).add
    (close_one u r s t l (.const i.rapid) (.const j.rapid) (.const k.rapid))
  simp only [add_zero] at e
  refine e.congr' ?_
  filter_upwards [i.eventually, j.eventually, k.eventually, l.eventually] with z w x y m
  simpa using (telescope r s t u 1 w x y m i.rapid j.rapid k.rapid l.rapid).symm

end

structure Run (f : ℝ → GravOsc) (x : ℝ) (a : GravOsc) : Prop where
  cont : RapLim (fun z => f (x+z)) (𝓝[≠] 0) (f x)
  delta : RapLim (fun z => z⁻¹ • (f (x+z)-f x)) (𝓝[≠] 0) a

lemma run_chirp [SchAPI] {a} (i : Rapid a) (v : V 3) (x : ℝ) :
    Run (fun t => Tree.chirp (t • v) a) x (Diamond.generate v (Tree.chirp (x • v) a)) := by
  let f := fun t : ℝ => Tree.chirp (t • v) a
  have r : RapAt f x :=
    RapAt.param_comp (h := fun t : ℝ => t • v)
      (Tree.rapAt_chirp _ i) (.of_forall fun _ => by fun_prop)
  have t : Tendsto (fun z => x + z) (𝓝[≠] 0) (𝓝 x) :=
    Tendsto.mono_left (by simpa using
      (continuousAt_id (x := (0:ℝ))).tendsto.const_add x) nhdsWithin_le_nhds
  refine ⟨r.continuous.comp t, ?_⟩
  have d : Diamond.generate v (f x) = fun z => fderiv ℝ (fun t => f t z) x 1 := by
    funext z
    change _ = deriv (fun t => f t z) x
    symm
    apply HasDerivAt.deriv
    simp only [f, Diamond.generate, Tree.chirp, Tree.cis, dotProduct_smul, smul_eq_mul,
      Complex.ofReal_mul]
    convert! (((((hasDerivAt_id' x).ofReal_comp).mul_const _).const_mul _).cexp.mul_const _)
      using 1
    push_cast
    ring
  simpa only [← d, smul_eq_mul, mul_one] using r.slope 1

variable [RealOps] [RealTheory] [TT.Theory] [OscAPI] [SchAPI]
  [Hyp.RealAPI] [Hyp.API] [WCart.FluxTheory] [VertexTheory]

lemma deriv_q (r s t u) {x} {f g h p : ℝ → GravOsc} {a b c d}
    (i : Run f x a) (j : Run g x b) (k : Run h x c) (l : Run p x d) :
    HasDerivAt (fun z => q r s t u (f z) (g z) (h z) (p z))
      (q r s t u a (g x) (h x) (p x) + q s t u r b (h x) (p x) (f x) +
        q t u r s c (p x) (f x) (g x) + q u r s t d (f x) (g x) (h x)) x := by
  have ra := i.cont.rapid
  have rb := j.cont.rapid
  have rc := k.cont.rapid
  refine hasDerivAt_iff_tendsto_slope_zero.mpr ((((close r s t u i.delta j.cont k.cont
    l.cont).add (close s t u r j.delta k.cont l.cont (.const ra))).add
    (close t u r s k.delta l.cont (.const ra) (.const rb))).add
    (close u r s t l.delta (.const ra) (.const rb) (.const rc)) |>.congr' ?_)
  filter_upwards [i.cont.eventually, j.cont.eventually, k.cont.eventually, l.cont.eventually]
    with z w y v m
  exact (telescope _ _ _ _ _ w y v m ra rb rc l.cont.rapid).symm

variable [Collar.Theory]
  [Diamond.API] [GreenTheory] [Dia.API] [KV.DiskAPI]
open ADS.Tree (chirp)

lemma qderiv_zero (r s t u) (v : V 3) {a b c d}
    (i : Rapid a) (j : Rapid b) (k : Rapid c) (l : Rapid d) (x : ℝ) :
    HasDerivAt (fun z => q r s t u (chirp (z • v) a) (chirp (z • v) b)
      (chirp (z • v) c) (chirp (z • v) d)) 0 x := by
  have e := deriv_q r s t u (run_chirp i v x) (run_chirp j v x)
    (run_chirp k v x) (run_chirp l v x)
  have eq := Qgen r s t u (Tree.rapid_chirp (x • v) i) (Tree.rapid_chirp (x • v) j)
    (Tree.rapid_chirp (x • v) k) (Tree.rapid_chirp (x • v) l) v
  convert! e using 1
  symm
  rw [← qcycle r s t u, ← qcycle s t u r, ← qcycle r s t u, qcycle u r s t]
  exact eq

lemma qchirp (r s t u) (v : V 3) {a b c d}
    (i : Rapid a) (j : Rapid b) (k : Rapid c) (l : Rapid d) :
    q r s t u (chirp v a) (chirp v b) (chirp v c) (chirp v d) = q r s t u a b c d := by
  have e := qderiv_zero r s t u v i j k l
  simpa [Tree.chirp_zero] using is_const_of_deriv_eq_zero
    (fun z => (e z).differentiableAt) (fun z => (e z).deriv) 1 0

attribute [local instance] makeSecNorm

lemma quartic : Tree.IsQuartic actualB where
  add _ _ _ _ _ i j _ _ _ := by
    simp only [B_def, hi]
    rw [play_add _ i j, Qadd, add_div]
  smul _ _ _ _ _ i _ _ _ := by
    simp only [B_def, hi]
    rw [play_smul _ i, Qmul, mul_div_assoc]; rfl
  bound := by
    obtain ⟨n, A, p, h⟩ := q_bound
    have d : 0 < ‖(4:ℂ) * mass‖ := norm_pos_iff.mpr (mul_ne_zero (by norm_num) mass_ne')
    refine ⟨n, _, div_pos p d, fun a b c d' i j k l => ?_⟩
    simp only [B_def, norm_div, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (h .pos .pos .neg .neg i j k l) d.le
  proj _ _ _ _ i _ _ _ := by simp only [B_def, hi, play_proj _ i]
  swap _ _ _ _ _ _ _ _ := by rw [B_def, B_def, Qswap]
  herm _ _ _ _ i j k l := by
    rw [B_def, B_def, map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, ← Qbar,
      bar_lo i, bar_lo j, bar_hi k, bar_hi l, cycle, cycle]
  chirp _ _ _ _ _ i j k l := by
    rw [B_def, B_def]
    congr 1
    exact qchirp _ _ _ _ _ i j k l
  sft x y z w i j k l := by
    rw [B_def, B_def, ← Qtime (hi x) _ _ _ π]
    simp only [hi, lo]
    rw [play_sft _ i, play_sft _ j, play_sft _ k, play_sft _ l, Qmul, Qmul₂, Qmul₃, Qmul₄]
    simp

section
omit [KV.DiskAPI]
variable {x : GravOsc} {h : TDisk}

omit [Dia.API] [GreenTheory] in
lemma patch (i : Rapid x) (p) (hp : 0 < Dia.wallScale p) :
    inCorner x p = (Complex.I / 4) • (hi x).edge p := by
  rw [hi_edge i, Diamond.corner_plane i hp.ne', inCorner]
  dsimp only
  rw [smul_smul]
  congr 1
  ring

lemma edge_in (i : Rapid x) (s : Matches x h) :
    (Leg.mk h s.toOpenLeg).edge = ((Complex.I / 4) • hi x).edge := by
  refine edge_eq fun p hp => ?_
  rw [Leg.edge_smul, Pi.smul_apply, ← patch i p hp]
  exact s.match_corner p hp

lemma edge_out (i : Rapid x) (s : OutMatch x h) :
    (Leg.mk h s.toOpenLeg).edge = ((Complex.I / 4) • lo x).edge := by
  refine edge_eq fun p hp => (s.match_corner p hp).trans ?_
  rw [patch i p hp, Leg.edge_smul, Pi.smul_apply, ← bar_hi i, Leg.edge_bar]
  ext : 1
  simp [map_ofNat, neg_div]

end

theorem makeBulkTheory : BulkTheory where
  quartic := quartic
  bulk := by
    refine ⟨64 / mass, fun a b c d h k f g i j r s u v w z => ?_⟩
    have m := laws.pair_second u.toOpenLeg v.toOpenLeg
    have n := laws.pair_second u.toOpenLeg w.toOpenLeg
    have p := laws.pair_second v.toOpenLeg w.toOpenLeg
    refine ⟨_, _, _, m, n, p, (laws.vertex_tally u.toOpenLeg v.toOpenLeg
      w.toOpenLeg z.toOpenLeg m n p).1, ?_⟩
    change _ = _ * Q (Leg.mk _ u.toOpenLeg) ⟨_, v.toOpenLeg⟩ ⟨_, w.toOpenLeg⟩ ⟨_, z.toOpenLeg⟩
    rw [Qlike (edge_in i u) (edge_in j v) (edge_out r w) (edge_out s z),
      Qmul, Qmul₂, Qmul₃, Qmul₄, B_def]
    ring_nf
    rw [show Complex.I ^ 4 = 1 by rw [show 4 = 2 * 2 from rfl, pow_mul, Complex.I_sq]; norm_num]
    ring

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ward.Orchestra.makeBulkTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ward.Orchestra
