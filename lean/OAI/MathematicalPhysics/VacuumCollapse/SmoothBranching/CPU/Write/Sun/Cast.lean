module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.WriteSunStage
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Write.Sun.Timeline
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Bridge.JoinExecAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.RibbonActual
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPUWordJet
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPULowWComp
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.ReaderAPI

/-!
# Casting words

Cs5. Extract the Weyl words encoding the two kicks.
Here we do the formal prescription (including the zoom substitution
for comoving coordinates). Also the requisite bounds: coefficients,
lead and execution.

* Input.scroll. Replay by vertical Fourier integration of a sum
  of band derivatives times Laurent polynomials (coefficients, not
  values on the band, are the data here). We prescribe the polynomial
  for each band derivative. The Taylor variables are the drift in
  band variables and the turn (phase discrepancy). The kick amplitude
  is sampled using angular synthesis: formally use the weights of the
  stencil read from that amplitude (Input.take).
* Input.word: apply the dictionary.
* Stage.word: coefficients are graded (evoking cost, polynomiality or
  execution as needed). Rich.word: leading calibration passes through
  to the words, including in the more sensitive measurement mode.
* Set up the launch pulse from these words (score).
* castExec, castOk: Bridge contracts by the Timeline analysis of
  charges, AD and calibration.

Comparison with actual soft fields later.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Write.Sun

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

section
open scoped VacuumCollapse.Extensions.Matrix FilterAll Ultra.Grow Ultra.UPar

open Ultra Param Tagged Cal Code Feas Low Bridge Stab
open EAlg (SymIx)
open Ultra.Budget (level)
open scoped Matrix Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise

sb_fix_matrix

open Weyl
open scoped Weyl.Fast

/-!
## Prescription

Degrees, in order of largeness:

1. Taylor depth for replay (band and cis).
2. Angular degree bound.
3. Size of angular stencil.
4. Laurent polynomial cutoff; also time degree bound.

All are standard at the level used for reader polynomials.
-/

@[upar_def] def turns : Hy ℕ := giant 1203
@[upar_def] def load : Hy ℕ := giant 1244
@[upar_def] def pins : Hy ℕ := giant 1245
@[upar_def] def length : Hy ℕ := giant 1247

def spin [UIdx] (r : ℝ) : ℂ :=
  ∑ j ∈ Finset.range (turns + 1), (r * Complex.I)^j / j.factorial

def white : Tags := fun _ => Stamp.delta 0

abbrev PageVars := Dict.Var → ℝ

def loc (u : PageVars) : V 3 := fun j => u (.space j)

/-- With observation point p=(T,V,Y), the emission point at t. -/
def emitAt (t : ℝ) (p : V 4) := tx t (sp p)

/-- Angular stencil nodes. -/
def rack : Hy (Finset Stamp.Node) := Taylor.through (Fin 3) pins

section
variable [Device] [WriterMap] [Ribbons] [Bench] [Stock] [Annual] [Colors]
  [Playback] [RedRead] [Arena] [Angular] [Projector] [Brushes] [Quad.Driver]

namespace Input

variable [UIdx] (i : Input)

/-- t = stretch * ξ. -/
def stretch : ℝ := (h i.k * i.dil 0) * i.a⁻¹

/-- Unmodulated action. -/
def sound (e : V 4) : ℝ := i.a * e 0 * e 1 * (h i.k)⁻¹

/-- Angular position (including the slope detuning). -/
def aim (e : V 4) : V 2 := i.angular e + i.sound e • slope i.k

def jog (j : Stamp.Node) : V 3 := i.w .tag • Taylor.node j

/-- Synthesis position, accounting for palette offset and stencil. -/
def look (e : V 4) (sh : V 3) : V 2 :=
  i.aim e + sp sh - i.offsetAt (e 0 + sh 0)

/-- Where to sample the band, relative to (ξ, angular z). -/
def drift (z : V 3) (e : V 4) (sh : V 3) : V 3 :=
  tx (i.stretch⁻¹ * sh 0) (sp i.dil * i.look e sh - sp z)

/-- Phase residual is this times ξ. -/
def beat (z : V 3) (p : V 4) : ℝ := i.dil 0 * p 1 - z 0

/-- Angular slot of any amplitude, holding physical coordinates fixed.
Here r is the scaled reciprocal coordinate. -/
def strip (F : Col SymIx) (c : SymIx) (T : ℝ) (e : V 4) (r : ℝ) : P (Fin 2) :=
  fun k t => F (i.coil T e r k) t c

def press (F : Col SymIx) (c : SymIx) (T : ℝ) (e : V 4) (r : ℝ) (t : Tags)
    (j : Stamp.Node) :=
  Stamp.press load pins j (Stamp.slice (i.strip F c T e r) t)

/-- Observation coordinates as functions of location and ramp time. -/
def venue (s : ℝ) (z : V 3) := i.focus (tx (i.w .ramp * s) z)

/- Replay variables: -/

def here (u : PageVars) := i.venue (u .time) (loc u)

def there (u : PageVars) := emitAt (i.stretch * u .ξ) (i.here u)

def reciprocal (u : PageVars) := i.w .pole * i.stretch⁻¹ * u .recip

def turn (u : PageVars) := i.beat (loc u) (i.here u) * u .ξ

def glide (j : Stamp.Node) (u : PageVars) := i.drift (loc u) (i.there u) (i.jog j)

def take (F : Col SymIx) (j : Stamp.Node) (c : SymIx) (u : PageVars) :=
  i.press F c (i.here u 0) (i.there u) (i.reciprocal u) white j

/-- The column for vertical integration, indexed by band derivatives. -/
def scroll (F : Col SymIx) : Dict.Input SymIx :=
  fun m c u =>
    spin (i.turn u) *
    ∑ j ∈ rack, i.take F j c u * Taylor.mon m (i.glide j u)

def word (F : Col SymIx) : ℕ → Shot :=
  Dict.script length turns (i.scroll F)

end Input
end

/-! ## Box geometry, also for the later comparison -/

lemma pack_sub {n : ℕ} (t t' : ℝ) (z z' : V n) :
    tx t z - tx t' z' = tx (t - t') (z - z') := by
  funext j; cases j using Fin.cases <;> simp

lemma box_unit [Scale] [Fact Scale.Ok] {z : Hy (V 3)} (hz : Cost 0 z) : Box z :=
  ⟨(hz.sunAp 0).mono (by upar), hz.sunSp.mono (by upar)⟩

section

variable [Scale] {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
  {n : ℕ} {h : Scale.Ok} {hn : n ≤ YY}
  {f : Hy ((ι → ℝ) → κ → ℝ)} {x y : Hy (ι → ℝ)} {r : Hy ℝ}

lemma VGood.cost (g : VGood (costTest h hn) r f) (hx : Cost 0 x) :
    Cost r (f x) := by
  refine Cost.sunPi fun i => ?_
  have t : Cost r (E := ℂ) (f x i) := (g i).eval (x := x) (fun j => (hx.sunAp j).ofReal)
  exact t.re

lemma VGood.lip (g : VGood (costTest h hn) 0 f)
    (hx : Cost 0 x) (hy : Cost 0 y) (e : Cost r (x-y)) :
    Cost r (f x - f y) := by
  refine Cost.sunPi fun i => ?_
  have t := (g i).good.quality.stable_empty h hn hx.bound_one hy.bound_one e
  simp only [← Complex.ofReal_sub, Complex.norm_real, zero_add] at t
  exact t

end

section

-- Here and below use a common context across groups of internal lemmas:
-- the data constructors above and final assembly statements at cutsets
-- aren't elaborated in this scope.

set_option linter.unusedSectionVars false

section Box

variable [Device] [WriterMap] [Ribbons] [Bench] [Stock] [Annual] [Colors]
  [Playback] [RedRead] [Arena] [Angular] [Projector]
variable [DeviceOK] [RpowAPI] [MarkReady] [ArenaOK] [StencilOK] [AngularOK] [AngularExec]

lemma Input.dil_pos [UIdx] (i : Input) (j) : 0 < i.dil j :=
  (rates _).dil_pos _ _

variable [Scale]

namespace Valid

variable {i : Hy Input} (v : Valid i)
include v

lemma stretch_pos : Ev (0 < i.stretch) :=
  filter_all _ => mul_pos (mul_pos (h_pos _) (i.dil_pos _)) (inv_pos.mpr (¡v.mark.a_pos))

lemma stretch : Cost (0.193 * α) i.stretch := by
  have : Fact Scale.Ok := ⟨v.ok⟩
  have c : Cost (E := ℂ) 0 (Complex.ofReal i.a⁻¹) := v.stage.a.2
  exact ((v.hCost.cost.mul v.arena.pitch.long).mul_right c.re).mono (by upar)

lemma inv_stretch : Cost (-0.207 * α) i.stretch⁻¹ := by
  have : Fact Scale.Ok := ⟨v.ok⟩
  have c : Cost (E := ℂ) 0 i.a := v.stage.a.1
  simp only [Input.stretch, mul_inv_rev, inv_inv]
  exact (c.re.mul_left (v.arena.pitch.unlong.mul v.hCost.inv.cost)).mono (by upar)

lemma jog {j : Hy Stamp.Node} (hj : Std YY j) :
    Cost (price .tag) (i.jog j) :=
  (v.width .tag).cost.smul_right (.std (hj.map _))

lemma offset_lip {t t' r : Hy ℝ} (ht : Cost 0 t) (ht' : Cost 0 t') (e : Cost r (t-t')) :
    Cost r (i.offsetAt t - i.offsetAt t') := by
  have d : Cost r (tx t (0 : V 3) - tx t' 0) := by
    simp only [pack_sub, sub_self]
    exact e.sunTx .zero
  have g := v.stage.angular.lip (ht.sunTx .zero) (ht'.sunTx .zero) d
  refine g.of_eq ?_
  unfold Input.offsetAt
  exact v.arena.offset_eq.mono fun e => congrArg₂ _ (e _) (e _)

/-- Also useful when not in the box. -/
lemma look_screen {e : Hy (V 4)} {sh : Hy (V 3)}
    (ht : Cost 0 (e 0)) (h : Cost (price .tag) sh) :
    Cost (price .tag) (i.look e sh - screen i.k i.l e) := by
  have : Fact Scale.Ok := ⟨v.ok⟩
  have p := h.sunAp 0
  have d : Cost (price .tag) (e 0 + sh 0 - e 0) := by simpa using p
  have o := v.offset_lip (ht.add (p.mono (by upar))) ht d
  refine (h.sunSp.sub o).of_eq (.of_forall ?_)
  intro _
  unfold Input.look Input.aim screen rayOffset
  rw [div_eq_mul_inv]
  change _ - ((i.angular e - i.offsetAt (e 0)) + i.sound e • _) = _
  abel

end Valid

/-- Eye on a box, in actual or zoom coordinates. -/
structure Window (i : Hy Input) (z : Hy (V 3)) (p : Hy (V 4)) : Prop
    extends Valid i, Sees i.k i.l z p where
  box : Box z

namespace Window

variable {i : Hy Input} {z : Hy (V 3)} {p : Hy (V 4)} (w : Window i z p)
include w

lemma beat : Cost (0.04 * α) (i.beat z p) := w.coord.sunAp 0

lemma vertical : Cost (1 - 1.11*α) (p 1) := by
  have : Fact Scale.Ok := ⟨w.ok⟩
  have g : Cost (-0.90*α) (i.dil 0 * p 1) :=
    w.box.longitudinal.of_diff (w.beat.mono (by upar))
  exact ((w.arena.pitch.unlong.mul g).mono (by upar)).congr
    (.of_forall (inv_mul_cancel_left₀ (i.dil_pos 0).ne' _))

lemma lateral : Cost (0.99*α) (sp (sp p)) := by
  have : Fact Scale.Ok := ⟨w.ok⟩
  have g : Cost (-0.01*α^2) (sp i.dil * sp (sp p)) :=
    w.box.angular.of_diff (w.coord.sunSp.mono (by upar))
  exact ((w.arena.pitch.unangle.mul g).mono (by upar)).congr
    (.of_forall (funext fun j => inv_mul_cancel_left₀ (i.dil_pos j.succ).ne' _))

lemma emission {t : Hy ℝ} (ht : Cost (0.18*α) t) (j : Fin 4) :
    Cost (price (scaleAt j)) (emitAt t p j) := by
  have : Fact Scale.Ok := ⟨w.ok⟩
  cases j using Fin.cases
  · exact ht.mono (show Ev (price .emit ≤ _) by upar)
  · rename_i j
    cases j using Fin.cases
    · exact w.vertical.mono (show Ev (price .v ≤ _) by upar)
    · rename_i j
      have g : Cost (price .emit) (sp (sp p) j) := (w.lateral.sunAp j).mono (by upar)
      fin_cases j <;> exact g

lemma drift {t : Hy ℝ} {sh : Hy (V 3)}
    (ht : Cost (0.18*α) t) (h : Cost (price .tag) sh) :
    Cost (0.04*α) (i.drift z (emitAt t p) sh) := by
  have : Fact Scale.Ok := ⟨w.ok⟩
  refine Cost.sunTx ((w.inv_stretch.mul (h.sunAp 0)).mono (by upar)) ?_
  refine Cost.tri ?_ (w.angle ht)
  have he : Cost 0 (emitAt t p 0) := ht.mono (by upar)
  exact ((w.arena.pitch.angle.mul (w.look_screen he h)).mono (by upar)).congr
    (.of_forall (mul_sub ..))

end Window

lemma Valid.venue {i : Hy Input} (v : Valid i)
    {s : Hy ℝ} {z : Hy (V 3)} (hs : Cost 0 s) (b : Box z) :
    Window i z (i.venue s z) :=
  ⟨v, v.arena.zoom_sees ((v.width .ramp).cost.mul_right hs) b, b⟩

lemma Valid.time_price [Fact Scale.Ok] {i : Hy Input} (v : Valid i) {ξ : Hy ℝ}
    (hξ : Cost (-0.005 * α) ξ) : Cost (0.187 * α) (i.stretch * ξ) :=
  (v.stretch.mul hξ).mono (by upar)

lemma Valid.here {i : Hy Input} (v : Valid i) {u : Hy PageVars} (h : Cost 0 u) :
    Window i (loc u) (i.here u) := by
  have : Fact Scale.Ok := ⟨v.ok⟩
  exact v.venue (h.sunAp _) (box_unit (.sunPi fun j => h.sunAp (.space j)))

end Box

/-! ## Certification of the scroll substitutions -/

lemma loc_good {n : ℕ} {T : Test n} : VGood T 0 loc :=
  fun j => .proj (Dict.Var.space j)

namespace Stage
variable [Device] [WriterMap] [Ribbons] [Bench] [Stock] [Annual] [Colors]
  [Playback] [RedRead] [Arena] [Angular] [Projector]
variable [DeviceOK] [RpowAPI] [MarkReady] [ArenaOK] [StencilOK] [AngularOK] [AngularExec]
variable {n : ℕ} {T : Test n} {i : TV Input} (s : Stage T @i)
include s

lemma ceiling : n ≤ YY := by
  cases s with
  | exec _ h _ => exact h.trans (show ReaderLvl ≤ YY by decide)
  | _ => assumption

lemma stretch : T.ok 0 i.stretch :=
  (((s.wave.1.mul_real s.longitudinal).mul_unit_real s.a.2).lower (by upar))

lemma inv_stretch : T.ok (-0.207 * α) (Complex.ofReal i.stretch⁻¹) := by
  simp only [Input.stretch, mul_inv_rev, inv_inv]
  exact (s.a.1.unit_mul_real (s.unlongitudinal.mul_real s.wave.2)).lower (by upar)

lemma reciprocal : GoodReal T 0 i.reciprocal :=
  .mul_unit (.const (((s.width .pole).1.mul_real s.inv_stretch).lower (by upar))) (.proj _)

lemma jog {j : Hy Stamp.Node} (hj : Std n j) : VGood T 0 (fun _ : PageVars => i.jog j) :=
  .const fun b => (((s.width .tag).1.mul_unit_real (.node hj b)).lower (by upar))

lemma here : VGood T ρ i.here :=
  s.repriceV Input.here
    ((VGood.tx (.mul_unit (.const ((s.width .ramp).1.lower (by upar))) (.proj _))
      loc_good).bind s.focus)
    (fun v _ h => (v.here h).size)

lemma here0 : VGood T 0 i.here := s.here.lower (by upar)

lemma there0 : VGood T 0 i.there :=
  VGood.tx (.mul_unit (.const s.stretch) (.proj _)) s.here0.sp

lemma there (a : Fin 4) :
    GoodReal T (price (scaleAt a)) (fun u => i.there u a) := by
  refine s.reprice (fun i u => i.there u a) (s.there0 a) ?_
  intro _ i v u h
  have : Fact Scale.Ok := ⟨v.ok⟩
  exact (v.here h).emission ((v.stretch.mul_right (h.sunAp _)).mono (by upar)) a

lemma turn : GoodReal T ρ i.turn := by
  refine GoodReal.mul_unit ?_ (.proj _)
  refine s.reprice (fun i u => i.beat (loc u) (i.here u))
    ((GoodReal.mul_unit (.const s.longitudinal) (s.here0 _)).sub
      ((loc_good _).lower (by upar))) ?_
  intro _ _ v u h
  have : Fact Scale.Ok := ⟨v.ok⟩
  exact (v.here h).beat.mono (by upar)

private lemma aim : VGood T (-1) (fun u => i.aim (i.there u)) := by
  have snd : GoodReal T (-1) (fun u => i.sound (i.there u)) :=
    (((GoodReal.const s.a.1).mul_unit (s.there0 0)).mul_unit (s.there0 1)).unit_mul (.const s.wave.2)
  have b : VGood T 0 (fun _ : PageVars => slope i.k) :=
    .const fun j => (s.slopeEntry j).lower (by upar)
  exact ((s.there0.bind s.angular).lower (by upar)).add
    ((VGood.smul snd b).lower (by upar))

lemma glide {j : Hy Stamp.Node} (hj : Std n j) :
    VGood T ρ (i.glide j) := by
  have sh := s.jog hj
  have look : VGood T (-1) (fun u => i.look (i.there u) (i.jog j)) :=
    (s.aim.add (sh.sp.lower (by upar))).sub
      ((s.offsetAt ((s.there0 _).add (sh _))).lower (by upar))
  refine s.repriceV (fun i => i.glide j) (r := -2) ?_ ?_
  · exact VGood.tx
      (((GoodReal.const s.inv_stretch).mul_unit (sh _)).lower (by upar))
      ((((VGood.const s.transverse).mul look).lower (by upar)).sub
        (loc_good.sp.lower (by upar)))
  intro _ _ v u h
  have : Fact Scale.Ok := ⟨v.ok⟩
  exact ((v.here h).drift ((v.stretch.mul_right (h.sunAp _)).mono (by upar))
    (v.jog (hj.mono s.ceiling))).mono (by upar)

end Stage

/-! ## Certification: indexing through the turns -/

lemma spin_zero [UIdx] : spin 0 = 1 := by
  rw [spin, Finset.sum_range_succ']
  simp

def twine [UIdx] (m : Stamp.Node) (x : V 4) : ℂ :=
  spin (x 0) * Taylor.mon m (sp x)

lemma twine_zero [UIdx] (m) : twine m 0 = if m = 0 then 1 else 0 := by
  change spin 0 * Taylor.mon m 0 = _
  simp [spin_zero, Taylor.mon_zero, apply_ite Complex.ofReal]

section
variable {n : ℕ} {T : Test n}

lemma turns_std (hn : 1243 ≤ n) : Std n turns :=
  Std.mono (by upar) hn

lemma twine_good (hn : 1243 ≤ n) {m : Hy Stamp.Node} (hm : Std n m) :
    Good T ∅ 0 (fun x _ => twine m x) := by
  refine Good.mul_unit ?_ ((Age.good_mon hm).good.comp (fun _ => .proj _))
  have st := (turns_std hn).map (fun x => Finset.range (x+1))
  refine Good.sum (st.map Finset.card) fun j e => ?_
  have hj := Std.of_mem_fs st e
  have f : T.ok 0 (Complex.ofReal (j.factorial : ℝ)⁻¹) :=
    Test.ok.rational (hj.map (fun j => (j.factorial : ℝ)⁻¹)) (.of_forall ⟨(j.factorial : ℚ)⁻¹, by simp⟩)
  simp only [Complex.ofReal_inv, Complex.ofReal_natCast] at f
  simp only [div_eq_mul_inv]
  exact (((GoodReal.proj _).good.mul_unit (.const .I)).pow_unit hj).mul_unit (.const f)

lemma twine_gap {ι : Type} [Fintype ι] [DecidableEq ι]
    (hn : 1243 ≤ n) {m : Hy Stamp.Node} (hm : Std n m)
    {p : TV ((ι → ℝ) → V 4)} (hp : VGood T ρ p) :
    Good T ∅ ρ (fun x _ => twine m (p x) - twine m 0) := by
  refine ((twine_good hn hm).comp_sub (hp.lower (by upar)).ap VGood.zero.ap (g := ρ) ?_).cast
    (.of_forall (zero_add _))
  intro i
  exact (hp.ap i).cong (.of_forall <| funext fun _ => (sub_zero _).symm)

lemma load_std (hn : 1246 ≤ n) : Std n load :=
  Std.mono (by upar) hn

lemma pins_std (hn : 1246 ≤ n) : Std n pins :=
  Std.mono (by upar) hn

lemma rack_std (hn : 1246 ≤ n) : Std n rack :=
  (pins_std hn).map _

end

/-! ## Exact identities -/

section
variable [Device] [WriterMap] [Ribbons] [Bench] [Stock] [Annual] [Colors]
  [Playback] [RedRead] [Arena] [Angular] [Projector]

namespace Input
variable [UIdx] (i : Input)

lemma scroll_eq (F m c u) :
    i.scroll F m c u =
      ∑ j ∈ rack, i.take F j c u * twine m (tx (i.turn u) (i.glide j u)) := by
  rw [scroll, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [twine, tx_zero, sp_tx, mul_left_comm]

lemma press_sub (F G c T e r t j) :
    i.press (F - G) c T e r t j = i.press F c T e r t j - i.press G c T e r t j :=
  (Stamp.press_sub _ _ _ (Stamp.slice (i.strip F c T e r) t)
    (Stamp.slice (i.strip G c T e r) t))

lemma scroll_sub (F G) : i.scroll (F-G) = i.scroll F - i.scroll G := by
  funext m c u
  simp only [Pi.sub_apply, scroll_eq, take, press_sub, sub_mul, Finset.sum_sub_distrib]

lemma take_glyph (h : 0 < load) (v : SymIx → ℂ) (j c u) :
    i.take (glyph v) j c u = if j = 0 then v c else 0 := by
  rw [take, press, ← Stamp.press_constant h pins]
  apply congrArg
  funext k b
  unfold Stamp.slice strip glyph
  simp only [bead, Fin.prod_univ_succ (n := 3)]
  simp [Function.update_of_ne, white, Stamp.delta, mul_comm]

lemma scroll_glyph (h : 0 < load) (v m c u) :
    i.scroll (glyph v) m c u =
      v c * twine m (tx (i.turn u) (i.glide 0 u)) := by
  simp [scroll_eq, take_glyph _ h, rack, Taylor.mem_through]

lemma scroll_principal (h : 0 < load) (v m c u) :
    (i.scroll (glyph v) - Dict.head v) m c u =
      v c * (twine m (tx (i.turn u) (i.glide 0 u)) - twine m 0) := by
  simp only [Pi.sub_apply, scroll_glyph _ h, Dict.head, mul_sub, twine_zero]
  simp

end Input
end

/-! ## Scroll certification -/

lemma tag_white {n : ℕ} {T : Test n} (i : Hy (Fin 4)) (l j : Hy ℕ) :
    T.ok 0 (Function.update white 0 (Stamp.delta l) i j) := by
  let z : Hy ℂ := Function.update white 0 (Stamp.delta l) i j
  by_cases e : Ev (z = 0)
  · exact Test.ok.zero.cong (.of_ev (e.mono Eq.symm))
  refine Test.ok.one.cong (.of_ev ((ev_not.mpr e).mono ?_))
  intro _ h
  change 1 = z
  unfold z at *
  by_cases p : i = 0
  · simpa [p, Stamp.delta, Pi.single_apply] using h
  · simpa [Function.update_of_ne p, white, Stamp.delta, Pi.single_apply] using h

/-- Column test, through the band truncation. -/
def Tested {n : ℕ} (T : Test n) (r : Hy ℝ) (p : TV (Dict.Input SymIx)) : Prop :=
  ∀ m : Hy Stamp.Node, Ev (m.card ≤ turns) → ∀ c : Hy SymIx,
    Good T ∅ r (fun u _ => p m c u)

lemma turn_index {n : ℕ} (hn : 1243 ≤ n) {m : Hy Stamp.Node} (h : Ev (m.card ≤ turns)) :
    Std n m :=
  Std.of_mem_fs ((turns_std hn).map (Taylor.through (Fin 3))) (h.mono Taylor.mem_through.mpr)

namespace Stage

variable [Device] [WriterMap] [Ribbons] [Bench] [Stock] [Annual] [Colors]
  [Playback] [RedRead] [Arena] [Angular] [Projector]
variable [DeviceOK] [RpowAPI] [MarkReady] [ArenaOK] [StencilOK] [AngularOK] [AngularExec]
variable {n : ℕ} {T : Test n} {i : TV Input} (s : Stage T @i)
include s

variable {r : Hy ℝ} {F : TV (Col SymIx)}

lemma take (hn : 1246 ≤ n) (hf : VG T r F)
    (j : Hy Stamp.Node) (hj : Ev (j ∈ rack)) (c : Hy SymIx) :
    Good T ∅ r (fun u _ => i.take F j c u) := by
  unfold Input.take Input.press
  refine Stamp.good_press (load_std hn) (pins_std hn) hj fun a ha l => ?_
  have g := s.coil (s.here 0) s.there s.reciprocal
    (VGood.const (fun b => Test.ok.node ha b))
  exact ((hf c).comp g.ap).freeze_tags
    (t := Function.update white 0 (Stamp.delta l)) (fun b l' _ => tag_white b l l')

lemma scroll (hn : 1246 ≤ n) (hf : VG T r F) : Tested T r (i.scroll F) := by
  intro m hm c
  simp only [Input.scroll_eq]
  refine Good.sum ((rack_std hn).map Finset.card) fun j hj => (s.take hn hf j hj c).mul_unit ?_
  have g := VGood.tx s.turn (s.glide (Std.of_mem_fs (rack_std hn) hj))
  exact (twine_good s.floor (turn_index s.floor hm)).comp (g.lower (by upar)).ap

lemma principal (hn : 1246 ≤ n) {v : TV (SymIx → ℂ)}
    (hg : VG T (r + ρ) (F - glyph v)) (hv : ∀ c : Hy SymIx, T.ok r (v c)) :
    Tested T (r + ρ) (i.scroll F - Dict.head v) := by
  intro m hm c
  have g := twine_gap s.floor (turn_index s.floor hm)
    (VGood.tx s.turn (s.glide (.const 0)))
  refine ((s.scroll hn hg m hm c).add ((Good.const (hv c)).mul_empty g)).cong ?_
  have e : T.On (0 < load) := .of_ev (by upar)
  refine e.mono fun h => ?_
  funext u _
  dsimp only
  rw [Input.scroll_sub, ← Input.scroll_principal i h]
  simp only [Pi.sub_apply]
  exact sub_add_sub_cancel ..

end Stage

lemma Tested.coeff {T : Test 1248} {r : Hy ℝ} {p : TV (Dict.Input SymIx)}
    (h : Tested T r p) (n : Hy ℕ) (z : Hy Mono) (c : Hy SymIx) :
    T.ok r ((Dict.script length turns p n).coeff z c ()) :=
  Dict.ok_script (by upar) (by upar)
    (fun m hm d _ hj => (h m hm d).eval_empty (.node hj)) n z c

lemma Tested.cost [Scale] {o : Scale.Ok} {r : Hy ℝ} {p : Hy (Dict.Input SymIx)}
    (h : Tested (costTest o (show 1248 ≤ YY by decide)) r p) (n : Hy ℕ) :
    Cost r (Dict.script length turns p n) := by
  refine cost_word_iff_coeff.mpr fun z => ?_
  have e (c : SymIx) : Cost (E := ℂ) r ((Dict.script length turns p n).coeff z c ()) :=
    h.coeff n z c
  exact (Cost.sunPi (x := fun c u => (Dict.script length turns p n).coeff z c u)
    (fun c => Cost.sunPi fun _ => (e c).re)).bound

lemma Tested.poly [Scale] {o : Scale.Ok} {r : Hy ℝ} {p : Hy (Dict.Input SymIx)}
    (h : Tested (costTest o (show 1246 ≤ YY by decide)) r p) :
    Ev (∀ m : Stamp.Node, m.card ≤ turns → ∀ c, Taylor.IsPoly length (p m c)) := by
  refine ev_forall.mpr fun m => ev_imp.mpr fun hm => ev_forall.mpr fun c => ?_
  obtain ⟨d, st, e⟩ := (h m hm c).quality.1
  have le : Ev (d ≤ length) := (st.lt_giant (l := 1247) (by decide)).mono le_of_lt
  exact filter_all _ => ((¡e).poly 0).mono (¡le)

/-! ## Certified words -/

lemma VG.up {α : Type} {k n : ℕ} {le : k ≤ n} {T : Test n} {r : Hy ℝ} {p : TV (Col α)}
    (h : VG (T.shrink le) r p) : VG T r p :=
  fun c => (h c).up

section Certified

variable [Device] [WriterMap] [Ribbons] [Bench] [Stock] [Annual] [Colors]
  [Playback] [RedRead] [Arena] [Angular] [Projector] [Brushes] [Quad.Driver]
variable [Cal.Program] [Built] [Scope] [Ink] [Spec.Pilot] [Meter] [Spec.Shapes]
variable [DeviceOK] [RpowAPI] [MarkReady] [ArenaOK] [StencilOK] [AngularOK] [AngularExec]
  [WriterOK] [BrushesOK] [BrushesExec] [Quad.DriverOK] [AnnualExec]

lemma depth_word :
    Ev (∀ (i : Input) (F : Col SymIx) n, (i.word F n).depth ≤ pulseDepth) := by
  have e : Ev (length + turns + 2 ≤ pulseDepth) := by upar
  exact e.mono fun e _ _ _ => (Dict.depth_script ..).trans e

lemma Stage.word {T : Test 1248} {i : TV Input} (s : Stage T i)
    (b : Bool) (n : Hy ℕ) (z : Hy Mono) (c : Hy SymIx) :
    T.ok 0 ((i.word (i.kick b) n).coeff z c ()) :=
  (s.scroll (by decide) (s.kick b)).coeff n z c

variable [Scale] {i : Hy Input}

lemma Valid.word (v : Valid i) (b : Bool) (n : Hy ℕ) :
    Cost 0 (i.word (i.kick b) n) := by
  have s := Stage.point (n := 1248) (by decide) (by decide) v
  exact (s.scroll (by decide) (s.kick b)).cost n

lemma Valid.scroll_poly (v : Valid i) (b : Bool) :
    Ev (∀ m : Stamp.Node, m.card ≤ turns → ∀ c,
      Taylor.IsPoly length (i.scroll (i.kick b) m c)) := by
  have s := Stage.point (n := 1246) (by decide) (by decide) v
  exact (s.scroll le_rfl (s.kick b)).poly

variable [Schedule] [AnnualOK] [Quad.KernelOK] [Spec.PilotOK] [Spec.ShapesOK] [InkOK] [ListenAPI]

theorem Rich.word (v : Rich i) (b : Bool) (n : Hy ℕ) :
    Cost (i.tax + ρ) (i.word (i.kick b) n -
      if n = 0 then WOp.C (Dict.column (i.strike b)) else 0) := by
  have s := Stage.point (n := 1248) (by decide) (by decide) v.toValid
  have g := s.principal (v := i.strike b) (F := i.kick b) (by decide)
    (VG.up (le := show 1243 ≤ 1248 by decide) (v.kick_gap b))
    (fun c => (v.strike b).sunAp c)
  simpa only [Dict.script_sub, Dict.script_head] using! g.cost n

end Certified

end

/-! ## Sending to the timeline -/

section
variable [Device] [WriterMap] [Ribbons] [Bench] [Stock] [Annual] [Colors]
  [Playback] [RedRead] [Arena] [Angular] [Projector] [Brushes] [Quad.Driver]

/-- The two lines without dark damping. -/
def Input.raw [UIdx] (i : Input) : Lines :=
  fun b => i.word (i.kick b)

def score : Hy (ℤ → Lane → Score) :=
  fun k l m => darkScale k l • Input.raw ⟨k, l, m⟩

@[instance_reducible]
def castPulse : Pulse := Score.castAll gateMark length score

end

attribute [local instance] castPulse

lemma length_std : Std 1248 length := by upar

lemma length_yy : Std YY length := length_std.mono (by decide)

private lemma bool (b : Hy Bool) : ∃ a : Bool, Ev (a = b) := by
  by_cases h : Ev (true = b)
  · exact ⟨_, h⟩
  exact ⟨false, (ev_not.mpr h).mono fun e => by simpa using e⟩

section
variable [Device] [WriterMap] [Ribbons] [Bench] [Stock] [Annual] [Colors]
  [Playback] [RedRead] [Arena] [Angular] [Projector] [Brushes] [Quad.Driver]
variable [Cal.Program] [Built] [Scope] [Ink] [Spec.Pilot] [Meter] [Spec.Shapes]
variable [DeviceOK] [RpowAPI] [MarkReady] [ArenaOK] [StencilOK] [AngularOK] [AngularExec]
  [WriterOK] [BrushesOK] [BrushesExec] [Quad.DriverOK] [AnnualExec]

lemma depth_score :
    Ev (∀ k l m b n, (score k l m b n).depth ≤ pulseDepth) :=
  depth_word.mono fun h _ _ _ _ _ => (WOp.depth_smul ..).trans (h ..)

lemma Stage.score {T : Test 1248} {i : TV Input}
    (s : Stage T i) (b : Hy Bool) (n : Hy ℕ) (z : Hy Mono) (c : Hy SymIx) :
    T.ok 0 ((score i.k i.l i.m b n).coeff z c ()) := by
  simp only [Sun.score, Pi.smul_apply, WOp.coeff_smul, Matrix.smul_apply, smul_eq_mul]
  refine s.dark.mul_unit_real ?_
  obtain ⟨a, e⟩ := bool b
  exact (s.word a n z c).cong ((Test.On.of_ev e).mono fun e => by rw [e]; rfl)

lemma score_good [Scale] {k : Hy ℤ} {l : Hy Lane} (j : Job k l) :
    Score.Good length (score k l) where
  depth := depth_score.mono fun h _ _ _ _ => h ..
  poly b n _ := by
    refine Score.poly_shot (depth_score.mono fun h _ => h ..) fun z _ m hm => ?_
    have s := Stage.arc (n := 1248) (by decide) (by decide) j hm
    refine APoly.pi (f := fun t c u => (score k l (m t) b n).coeff z c u) fun c =>
      APoly.pi fun _ => ?_
    apply APoly.re (f := fun t => (score k l (m t) b n).coeff z c ())
    exact s.score b n z c
  pays m h b n _ := by
    have v : Valid ⟨k, l, m⟩ := ⟨j, h⟩
    obtain ⟨a, e⟩ := bool b
    have d : Cost (E := ℂ) 0 (darkScale k l) := v.stage.dark
    exact (d.re.smul_right (v.word a n)).congr (e.mono fun eq => by rw [eq]; rfl)

lemma score_runs [Session] {W : Work} {k : Var ℤ} (hi : PrintHere W k)
    (hw : ∃ b : Hy Bool, ∃ s : Hy ℕ, WriteHere W k b s)
    {l : Hy Lane} (hl : Ev (l ∈ active)) :
    Score.Runs length W k (score k l) where
  good a := score_good ⟨hi.alive a, hl⟩
  eval {m} h b n _ := by
    have w : Works W k l m := ⟨hw, hl, h⟩
    have s := Stage.exec (n := 1248) (by decide) (show 1248 ≤ ReaderLvl by decide) w
    constructor
    · exact fun _ => Std.of_le (by upar) (depth_score.mono fun h => h ..)
    intro z _
    refine Comp.matrix fun c _ => ?_
    apply Comp.re (z := (score k l m b n).coeff z c ())
    exact s.score b n z c

variable [ReaderExecAPI] [ArenaSlot] [ListenAPI] [RatesExec] [RatesOk] [RedOK]

theorem castExec : PulseExec where
  ready {_ W k _ _} hw l hl t ht := by
    have hi := hw.toPrintHere
    have run := score_runs hi ⟨_, _, hw⟩ hl
    have len : Std (plan .low).k length := length_std.mono (show 1248 ≤ ReaderLvl by decide)
    have time : Comp (plan .low) W (t - gateTime k l) :=
      (ht.comp.sub (MarkReady.comp hw hl).time).congr (.of_all (sub_sub_sub_cancel_right ..))
    have mix (u : Var ℝ) (c : Comp (plan .low) W (u - gateTime k l))
        (h : Here W (Timeline.coord k (gateTime k l) u ∈ slit)) :
        Comp (plan .low) W (RedRead.mixed (cal.labelStack k) u) := by
      refine ((ArenaSlot.comp hw hl).mixed c ?_).congr (.of_all ?_)
      · intro _ a
        have r := Timeline.mic_of_slit (hi.alive a) (h.ev a)
        ugrow [r.1]
      · intro _ _
        unfold gateMixed
        rw [add_sub_cancel]
    exact ⟨Timeline.pulse_comp hi len (run.eval .zero) time mix,
      fun _ hm => Timeline.pulse_comp hi len (run.var_comp hi hl hm) time mix⟩

end

/-! ## Tuning -/

def impulse (v : SymIx → ℂ) : Shot := WOp.C (Dict.column v)

lemma column_scale (c : ℝ) (v : SymIx → ℂ) :
    Dict.column ((c : ℂ) • v) = c • Dict.column v := by
  ext
  simp [Dict.column, mul_left_comm]

lemma impulse_scale (c : ℝ) (v : SymIx → ℂ) :
    impulse ((c : ℂ) • v) = c • impulse v := by
  rw [impulse, column_scale, map_smul]; rfl

lemma impulse_zero : impulse 0 = 0 := by
  simpa using impulse_scale 0 0

lemma impulse_cost [Scale] {v : Hy (SymIx → ℂ)} (hv : Cost 0 v) :
    Cost 0 (impulse v) := by
  have g : Cost 0 (Dict.column v) :=
    Cost.sunPi fun c => Cost.sunPi fun _ =>
      (Cost.const 2).mul_right (hv.sunAp c).re
  unfold impulse Cost
  simpa only [WOp.norm_C] using! g.bound

lemma Lines.Pays.lower [Scale] [Fact Scale.Ok] {d : Hy ℕ} {r r' : Hy ℝ} {p q : Hy Lines}
    (h : Pays d r p) (le : Ev (r' ≤ r)) (e : Ev (p = q)) :
    Pays d r' q :=
  fun b n hn => ((h b n hn).mono le).congr (e.mono fun eq => by dsimp only; rw [eq])

section
variable [Device] [WriterMap] [Ribbons] [Bench] [Stock] [Annual] [Colors]
  [Playback] [RedRead] [Arena] [Angular] [Projector] [Brushes] [Quad.Driver]
variable [Cal.Program] [Built] [Scope] [Ink] [Spec.Pilot] [Meter] [Spec.Shapes]
variable [DeviceOK] [RpowAPI] [MarkReady] [ArenaOK] [StencilOK] [AngularOK] [AngularExec]
  [WriterOK] [BrushesOK] [BrushesExec] [Quad.DriverOK] [AnnualExec]
variable [Schedule] [AnnualOK] [Quad.KernelOK] [Spec.PilotOK] [Spec.ShapesOK] [InkOK] [ListenAPI]

lemma Rich.pays [Scale] {i : Hy Input} (v : Rich i) :
    Lines.Pays length (i.tax + ρ)
      (i.raw - Lines.head (i.gain • impulse (golden i.k i.l))) := by
  intro b n _
  obtain ⟨a, e⟩ := bool b
  refine (v.word a n).congr (e.mono ?_)
  intro _ eq
  rw [← eq]
  change _ - (if _ then impulse (i.strike a) else _) =
    _ - Lines.head _ a n
  apply congrArg
  cases a <;> simp only [Input.strike, impulse_scale, impulse_zero, Lines.head] <;> simp

lemma tuned [Scale] {k : Hy ℤ} {l : Hy Lane} (j : Job k l) :
    Score.Tuned length k l (score k l) (impulse (golden k l)) := by
  have v : Rich ⟨k, l, 0⟩ := ⟨⟨j, .zero⟩, .zero⟩
  have : Fact Scale.Ok := ⟨v.ok⟩
  refine ⟨score_good j, impulse_cost v.golden, ?_, ?_⟩
  · intro e
    refine v.pays.lower (e.mono fun e => ?_) (e.mono fun e => ?_)
    · simp [Input.tax, e]
    · simp [Input.gain, Score.nom, score, darkScale, e]
  · intro e m hm
    have w : Rich ⟨k, l, m⟩ := ⟨⟨j, hm.mono v.ok (by upar)⟩, hm⟩
    have c : Cost (1 - ι) (h k ^ (1 - ι)) := by
      simpa only [one_mul] using! (w.hCost.rpow (b := 1-ι) (by upar)).cost
    refine (w.pays.smul c).lower (e.mono fun e => ?_) (e.mono fun e => ?_)
    · simp only [Input.tax, ite_eq_right e]
      exact le_of_eq (by ring)
    · simp only [score, darkScale, Input.gain, ite_eq_right e, smul_sub, ← Lines.head_smul]
      rw [smul_smul, ← mul_assoc, ← Real.rpow_add (h_pos _), sub_add_cancel, Real.rpow_one]

end

/-! ## The gate time -/

section
variable [Device] [Cal.Program] [Built] [WriterMap] [Bench] [Stock] [Colors] [Annual] [Ribbons]
  [WriterOK] [DeviceOK]
variable [BuiltOK] [StockOK] [ColorsOK] [RibbonsOK]
variable [Scale] {k : Hy ℤ} {l : Hy Lane}

lemma cycle (j : Job k l) (t : Hy ℝ) (m : Mic 0 (gateTime k l) t) :
    Ev (cal.cycle t = cal.write k) :=
  ((RibbonsOK.timing.mark_moment j.gate_mem _).close (show t - gateTime k l ≺[level YY] 1
    from by ugrow [m.1])).cycle

lemma separate (j : Job k l) {l' : Hy Lane} (j' : Job k l')
    (m : Mic 0 (gateTime k l) (gateTime k l')) : Ev (l = l') := by
  have e := RibbonsOK.timing.mark_inj j'.gate_mem j.gate_mem
    (show gateTime k l' - gateTime k l ≺[level YY] 1 from by ugrow [m.1])
  exact filter_all _ =>
    congrArg Prod.snd ((¡WriterOK.valid).inj (cal.stackBank k) (¡e).1.symm)

open Timeline

lemma span_range (j : Job k l) :
    Ev (start k ≤ gateTime k l ∧ gateTime k l + 3*span k ≤ stop k) := by
  have e := cycle j _ (.refl _)
  have c := cycle j (gateTime k l + 3*span k) (coord_mic j.year (by
    refine Budget.Bound.trans (y := 3) (.of_ev_eq (.of_forall ?_)) (by ugrow [])
    intro _
    rw [coord_eq, add_sub_cancel_left, mul_div_cancel_right₀ _ (span_pos _).ne'])).zero
  exact filter_all _ => ⟨cal.le_cycle_iff.mp (¡e).ge,
    (cal.cycle_lt_iff.mp ((¡c).trans_lt (cal.write_lt_check k))).le⟩

end

/-! ## Calibration -/

section

variable [Device] [WriterMap] [Ribbons] [Bench] [Stock] [Annual] [Colors]
  [Playback] [RedRead] [Projector] [Scope] [Ink] [Spec.Shapes] [Spec.Pilot]

lemma invoice_axis [UIdx] (k : ℤ) (l : Lane) (U : Matrix TT TT ℝ)
    (axis : Bridge.proj (cal.labelStack k) (origin k) (gateTime k l) *ᵥ
      real2 (hingeZ k l • plain k l) = (fun i => U i l.a)) (z : Mono) :
    Score.invoice k (gateTime k l) (impulse (golden k l)) z =
      (Bridge.column U l).coeff z := by
  have e : ((RedRead.mixed (cal.labelStack k) (gateTime k l))⁻¹ : ℝ) •
      Dict.column (golden k l) = Dict.column (hingeZ k l • plain k l) := by
    rw [← column_scale, golden, smul_smul, hingeZ, gateMixed, add_zero,
      Complex.ofReal_inv, div_eq_mul_inv, mul_comm, mul_comm (rmark k l : ℂ)]
  rw [Score.invoice, impulse, Bridge.column, WOp.coeff_C, WOp.coeff_C]
  split
  · rw [← Matrix.mul_smul, e]
    exact Matrix.ext fun i _ => congrFun axis i
  · rw [Matrix.mul_zero, smul_zero]

end

/-! ## Assemble -/

variable [Device] [WriterMap] [Ribbons] [Bench] [Stock] [Annual] [Colors]
  [Playback] [RedRead] [Arena] [Angular] [Projector] [Brushes] [Quad.Driver]
variable [Cal.Program] [Built] [Scope] [Ink] [Spec.Pilot] [Meter] [Spec.Shapes]
variable [DeviceOK] [RpowAPI] [MarkReady] [ArenaOK] [StencilOK] [AngularOK] [AngularExec]
  [WriterOK] [BrushesOK] [BrushesExec] [Quad.DriverOK] [AnnualExec]
variable [Schedule] [AnnualOK] [Quad.KernelOK] [Spec.PilotOK] [Spec.ShapesOK] [InkOK] [ListenAPI]
variable [BuiltOK] [StockOK] [ColorsOK] [RibbonsOK]
variable [ArenaSlot] [InkCalibrated] [Motor] [MotorOK] [RatesOk] [RedOK]

theorem castOk : PulseOk where
  cycle j := cycle j
  separate j := separate j
  center j := (ArenaSlot.aligned j).center
  nom j := (tuned j).fires_nom j length_yy
  var j _ hn := (tuned j).fires_var j length_yy hn
  axes hk := by
    obtain ⟨U, V, u, v, vu, hits⟩ := InkCalibrated.columns hk
    refine ⟨U, V, u, v, vu, ?_, ?_⟩
    · intro l j hl z
      refine ((tuned j).nom_bill j length_yy (span_range j) hl z).congr ?_
      exact (hits l j).mono fun e => by rw [invoice_axis _ _ U e]; rfl
    · intro l j hl n hn z
      refine ((tuned j).var_bill j length_yy (span_range j) hl hn z).congr ?_
      exact (hits l j).mono fun e => by rw [invoice_axis _ _ U e]; rfl

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.CPU.Write.Sun.castPulse
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.CPU.Write.Sun.castExec
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.CPU.Write.Sun.castOk

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Write.Sun
