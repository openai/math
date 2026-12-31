module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Beam.HalfBeamAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.HalfVenue
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Beam.Path.HalfRadius
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cov.SpectrumWork
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Roll.API
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Hamel
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWeight
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcLog
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Mass.CohBox
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSymCutoff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.HalfCylinderAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Roll.Gas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.Core
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierCoeff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.SobFourierGauge
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierHaar
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierParamSeries

/-!
# Spools: source symbol and updates

[V] D2–3 radiation construction.
The beam lives on phase space (`Phase`: spacetime in the cylinder
and normalized spatial frequency). Spool = data for generator and
synthesis symbol (`First.Half`). Per annular launch patch. We take:

* As base (`dye`), the stock spool, with a mass symbol as source.
* For a smooth variation of the metric and launch, the corresponding
  linearized spool (`tint`), **clipped** to have economically many
  separated modes. That's `wash`.
* For a rough metric variation, freeze: use those clipped updates on
  constant metric insertions, times spacetime multipliers. That's `paint`.

Here we define these building blocks; check support (`Woven`), patch periodicity,
parameter regularity. And the symbol hypotheses for the stock and linearized
spools: `Ready.reel`. The clip is linear with *negligible* error on
smooth input if the bandwidth is any fixed positive power. We use the
mode decomposition for white prices, starting with the file `Bill`.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cov

set_option autoImplicit false

open scoped Dominance StableAttractors.Price
open Torus Beam Gauge Filter
open scoped ComplexConjugate Topology Accelerate
attribute [local instance] Run.curr Root.matAxes

lemma nfreq [Run] : Ev (freq = N.val) := Ev.all rfl

section
variable {E ι F κ : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Axes F κ]

lemma fits_dilation {P : Gauge} {r : ℋ ℝ} (L : E →L[ℝ] F) (hr : P.Dom r 1)
    (s : ℋ ℝ) (x : ℋ E) :
    P.Fits ⊤ (fun y => r • L y) x (fun _ => s) (fun _ => s) :=
  Fits.of_linear (r • L) fun i j => by
    simp only [smul_apply, map_smul]
    dominance only [hr]

variable {P : Gauge} {s : ℋ ℝ}

lemma fits_fixed (L : E →L[ℝ] F) {x : ℋ E} :
    P.Fits ⊤ (fun y => L y) x (fun _ => s) (fun _ => s) :=
  Fits.of_linear L fun _ _ => by dominance only

lemma fits_fst {x : ℋ (E × F)} :
    P.Fits ⊤ (fun y => y.1) x (fun _ => s) (fun _ => s) :=
  fits_fixed (ContinuousLinearMap.fst ℝ E F)

lemma fits_snd {x : ℋ (E × F)} :
    P.Fits ⊤ (fun y => y.2) x (fun _ => s) (fun _ => s) :=
  fits_fixed (ContinuousLinearMap.snd ℝ E F)

end

/-! ## The prescribed beam source -/

open Set Roll

/-! ### The base stage -/

/-- Pack the background, zeroth-order symbol and intended operator. -/
structure Stage where
  b : Cell
  box : Mass.Box
  op : Stat.MOp

/-- Quality of input at one fixed parameter. -/
structure Ready [Run] (s : ℋ Stage) : Prop where
  bg : Background s.b
  good : Mass.Good s.box
  op : Mass.Represents s.box s.op

/-- Parameter regularity. -/
structure Parade [Run] {A : ℋ Type} [∀ [Cur], TopologicalSpace A]
    (s : ℋ (A → Stage)) : Prop where
  ready : ∀ a : ℋ A, Ready (s a)
  joint : JCell (fun a => (s a).b)
  box : Ev (∀ r k x, x ≠ 0 → ∀ ξ, Continuous (fun a => (s a).box r k (x, ξ)))

/-- Restriction to the annular patch for beam purposes. Like
`Roll.patch`; drop the other components so echoing needs only the first two. -/
def focus (i : ℤ) : Cell →ₗ[ℝ] Cell where
  toFun b := (DSS.patch i b.g, DSS.patch i b.β, 0, 0)
  map_add' _ _ := Prod.ext rfl (Prod.ext rfl
    (Prod.ext (zero_add _).symm (zero_add _).symm))
  map_smul' c _ := Prod.ext rfl (Prod.ext rfl
    (Prod.ext (smul_zero c).symm (smul_zero c).symm))

section
variable [Trial]

/-- From cylinder in patch i to punctured coordinates. -/
def lab (i : ℤ) (z : X 4) : X 4 := (2 : ℝ) ^ i • pun z

def spanR : ℝ := spread 1

lemma span_ge : 1 ≤ spanR := one_le_spread _

def bulb (b : Cell) : Phase → ℝ := amp b.g b.β

/-- Leading profile: Roll amplitude × polarizations. -/
def face (b : Cell) : Phase → Profile := front b.g (bulb b)

/-- Beam characteristic frequency in the mass symbol's units. -/
def massPoint (b : Cell) (p : Phase) : X 4 :=
  freq • (u p.1 • rootP b.g p)

/-- Mass acting on a profile (inside a patch). -/
def massInk (m : Mass.Box) (q : X 4 × X 4) (f : Profile) : Profile :=
  fun a r t => ∑ k : Mass.Index, m (r, t) k q * f a k.1 k.2

/-- Prescribed source, from action of mass on leading profile. We don't
need to vary this symbol. -/
def source (s : Stage) (i : ℤ) (p : Phase) : Profile :=
  let b := focus i s.b
  massInk s.box (lab i p.1, massPoint b p) (face b p)

/-- Base spool. -/
def dye (s : Stage) (i : ℤ) : Spool :=
  stock (focus i s.b) spanR (source s i)

/-- Unclipped spool insertion. -/
def tint (s : Stage) (i : ℤ) : Cell →ₗ[ℝ] Spool :=
  touch (focus i s.b) spanR (source s i) ∘ₗ focus i

lemma lab_len (i : ℤ) (z : X 4) :
    len (lab i z) = 2 ^ i * (u z * S (z 0)) := by
  rw [u, div_mul_cancel₀ _ (S_pos _).ne', lab, len_smul, abs_of_pos (by positivity)]

lemma large_lab (i : ℤ) {z : X 4} (hz : Large z) : lab i z ≠ 0 :=
  smul_ne_zero (by positivity) hz.ne

lemma lab_patch (i : ℤ) (x : X 4) : lab i (atPatch i x) = x := by
  rw [lab, atPatch, DSS.patch, pun_back, zpow_neg, smul_inv_smul₀ (by positivity)]

end

section
variable [Run]

lemma sail : Path.Radius spanR := ⟨.all span_ge, spread_bd (by dominance only)⟩

lemma w_unit (z : ℋ (X 4)) : N.g.Dom (w z) 1 := by
  apply Dom.refl.mono_left
  evt []
  rw [Real.norm_of_nonneg (w_pos _).le, norm_one]
  exact w_le _

lemma background_focus {b : ℋ Cell} (h : Background b) (i : ℋ ℤ) :
    Background (focus i b) :=
  ⟨(h.patch i).inputs, (h.patch i).climate⟩

lemma variation_focus {b : ℋ Cell} {c r : ℋ ℝ} (h : Variation b c r) (i : ℋ ℤ) :
    Variation (focus i b) c r := h.patch i

lemma lab_sym (i : ℋ ℤ) {p : ℋ Phase} (hp : Ev (Large p.1)) :
    N.g.Sym ⊤ (fun p => lab i p.1) p 1 (len (lab i p.1)) := by
  unfold lab
  refine ((Sym.const (Dom.self_norm (x := ((2 : ℝ)^i))))
    |>.smul (thenSym fits_fst (pun_sym hp))).mono ?_
  change N.g.Dom _ (len (lab i p.1))
  simp only [lab_len]
  dominance only [u_mag hp]

lemma box_sym {m : ℋ Mass.Box} (h : Mass.Good m) (r k : Mass.Index)
    (q : ℋ (X 4 × X 4)) (hq : Ev (q.1 ≠ 0)) :
    N.g.Sym ⊤ (m r k) q
      (Sum.elim (fun _ => (len q.1)⁻¹) (fun _ => (br q.2)⁻¹)) 1 := by
  have hc := (h.bounds r k q hq).clm Complex.reCLM
  simp only [DSS.Regime.cap, DSS.standard, Real.rpow_zero, Real.rpow_neg_one,
    one_div, mul_one] at hc
  exact hc

/-- Frequency envelope from the launch. -/
lemma span_scene {g : ℋ Met} (h : Climate g) :
    Ev (∀ p ∈ seed g, Path.scene spanR p) := by
  evt [h.seed_spec.2.1, h.spread_seed] with hs hb
  exact fun p hp => ⟨hs _ hp, hb _ hp⟩

lemma bulb_scene {b : ℋ Cell} (hb : Background b) :
    Ev (∀ p ∈ tsupport (bulb b), Path.scene spanR p) := by
  evt [hb.amp_spec.2.1, span_scene hb.climate] with ha hs
  exact fun p hp => hs _ (ha hp)

lemma bulb_air {b : ℋ Cell} (hb : Background b) {p : ℋ Phase}
    (hp : Ev (p ∈ tsupport (bulb b))) : Path.Active p := by
  apply sail.active_scene
  evt [hp, bulb_scene hb] with hp hs
  exact hs _ hp

section
variable {p : ℋ Phase} (h : Path.Active p)
include h

lemma active_spot {g : ℋ Met} (hg : Climate g) : Path.Spot (g (pun p.1)) p.2 :=
  ⟨hg.banked (h.large.mono fun h => h.ne), h.hard⟩

lemma active_fits {g : ℋ Met} (hg : Climate g) :
    N.g.Fits ⊤ (fun y => (g (pun y.1), y.2)) p 1 1 := by
  have hl : N.g.Sym ⊤ (fun y => g (pun y.1)) p 1 1 :=
    thenSym (g := g ∘ pun) fits_fst (hg.metric_sym h.large)
  exact fits_pair hl.drift.fits_one fits_snd

/-- Symbol bounds on the future covector suffice throughout the active region. -/
lemma root_sym {g : ℋ Met} (hg : Climate g) : N.g.Sym ⊤ (rootP g) p 1 1 :=
  (thenSym (active_fits h hg) (active_spot h hg).cov_sym :)

variable {b : ℋ Cell} (hb : Background b)
include hb

lemma point_sym : N.g.Sym ⊤ (massPoint b) p 1 freq := by
  unfold massPoint rootP
  have hc : N.g.Dom freq freq := by dominance only
  exact ((Sym.const hc).smul
    ((thenSym fits_fst (u_sym h.large)).smul (root_sym h hb.climate))).mono
    (by dominance only)

lemma point_mag : N.Mag 1 (massPoint b p) := by
  have hr : N.Mag 0 (rootP b.g p) := (active_spot h hb.climate).cov_mag
  unfold massPoint
  dominance only [hr, u_mag h.large, nfreq]

lemma active_box {m : ℋ Mass.Box} (hm : Mass.Good m) (r k : Mass.Index) (i : ℋ ℤ) :
    N.g.Sym ⊤ (fun p => m r k (lab i p.1, massPoint b p)) p 1 1 := by
  refine thenSym (f := fun p : Phase => (lab i p.1, massPoint b p))
    ?_ (box_sym hm r k _ (h.large.mono fun h => large_lab i h))
  refine ((lab_sym i h.large).drift.fits ?_).prodMk ((point_sym h hb).drift.fits ?_)
  · intro
    change N.g.Dom ((len (lab i p.1))⁻¹ * len (lab i p.1)) 1
    dominance only
  · have hle : Ev (‖massPoint b p‖ ≤ br (massPoint b p)) := Ev.all (norm_le_br _)
    intro
    change N.g.Dom ((br (massPoint b p))⁻¹ * freq) 1
    dominance only [hle, point_mag h hb, nfreq]

end

end

lemma face_supp [Trial] (b : Cell) : tsupport (face b) ⊆ tsupport (bulb b) :=
  tsupport_smul_subset_left (bulb b) _

lemma source_supp [Trial] (s : Stage) (i : ℤ) :
    tsupport (source s i) ⊆ tsupport (bulb (focus i s.b)) := by
  refine Subset.trans ?_ (face_supp _)
  refine closure_mono fun p hp he => hp ?_
  change face (focus i s.b) p = 0 at he
  funext a r t
  simp [source, massInk, he]

section
variable [Run]

lemma face_damped {b : ℋ Cell} (hb : Background b) : Damped (face b) 1 1 := by
  intro p
  refine Sym.of_tsupport fun hp => ?_
  have ha := bulb_air hb (hp.mono fun h => face_supp b h)
  exact ((hb.amp_spec.1 p).smul (thenSym (active_fits ha hb.climate)
    (active_spot ha hb.climate).frame_sym)).mono (by dominance only)

/-- Input contract for the half-wave construction. -/
lemma Ready.reel {s : ℋ Stage} (hs : Ready s) (i : ℋ ℤ) :
    ReelSpec (focus i s.b) spanR (source s i) := by
  have hb := background_focus hs.bg i
  refine ⟨hb, ?_, ?_, sail.pos, sail.bd, hb.climate.spread_seed⟩
  · intro p
    refine Sym.of_tsupport fun hp => ?_
    have ha := bulb_air hb (hp.mono fun h => source_supp s i h)
    unfold source massInk
    refine Sym.pi fun a => Sym.pi fun r => Sym.pi fun t => Sym.sum _ fun k _ => ?_
    exact ((active_box ha hb hs.good (r, t) k i).mul
      ((((face_damped hb p).apply a).apply k.1).apply k.2)).mono (by dominance only)
  · exact hb.amp_spec.2.1.mono fun h => (source_supp s i).trans h

lemma Ready.dye {s : ℋ Stage} (hs : Ready s) (i : ℋ ℤ) :
    Wound spanR 0 (dye s i) :=
  (hs.reel i).regular

lemma Ready.tint {s : ℋ Stage} (hs : Ready s) (i : ℋ ℤ) {j : ℋ Cell} {e : ℝ}
    (hj : Variation j 1 (freq ^ e)) : Wound spanR e (tint s i j) :=
  (hs.reel i).insertion (variation_focus hj i)

end

/-! ### Annulus periodicity -/

section
variable [Trial]

lemma stretch_echo (i : ℤ) :
    (2 : ℝ) ^ (i + (per : ℤ)) = 2 ^ per * 2 ^ i := by
  rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast, mul_comm]

lemma lab_echo (i : ℤ) (z : X 4) : lab (i + per) z = (2 : ℝ) ^ per • lab i z := by
  simp only [lab, stretch_echo, mul_smul]

def Repeats (b : Cell) : Prop := DSS.Per per b.g ∧ DSS.Per per b.β

lemma Repeats.focus {b : Cell} (h : Repeats b) (i : ℤ) :
    focus (i + per) b = focus i b :=
  Prod.ext (h.1.patch_periodic i) (Prod.ext (h.2.patch_periodic i) rfl)

structure Steady (s : Stage) : Prop where
  rep : Repeats s.b
  box (r k) (x ξ : X 4) :
    s.box r k ((2 : ℝ) ^ per • x, ξ) = s.box r k (x, ξ)

variable {s : Stage} (hs : Steady s)
include hs

lemma Steady.source (i : ℤ) : source s (i + per) = source s i := by
  funext p a r t
  simp only [Cov.source, hs.rep.focus, lab_echo, massInk, hs.box]

lemma Steady.dye (i : ℤ) : dye s (i + per) = dye s i := by
  unfold Cov.dye
  rw [hs.rep.focus, hs.source]

lemma Steady.tint {j : Cell} (hj : Repeats j) (i : ℤ) :
    tint s (i + per) j = tint s i j := by
  simp only [Cov.tint, hs.rep.focus, hs.source, LinearMap.comp_apply, hj.focus]

end

lemma Ready.steady [Run] {s : ℋ Stage} (hs : Ready s) : Ev (Steady s) := by
  have he : Ev (∀ r k, DSS.echoSym per (Mass.entry s.box r k)) :=
    Ev.forall_finite.mpr fun r => Ev.forall_finite.mpr fun k => hs.good.echo r k
  evt [hs.bg.inputs.per_g, hs.bg.inputs.per_β, he] with hg hl hb
  exact ⟨⟨hg, hl⟩, fun r k x ξ => Complex.ofReal_injective (hb r k ξ x)⟩

/-! ### Joint regularity from symbol estimates -/

section
variable {E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable [Axes E ι] [Fintype ι]
variable {A : ℋ Type} [∀ [Cur], TopologicalSpace A] [∀ [Cur], Nonempty A]

/-- Uniform symbol bounds and continuity in the external parameter imply
joint regularity of all fixed orders. -/
lemma family_sym [Run] {f : ℋ (A → E → F)} {t s : ℋ ℝ}
    (hp : Ev (∀ x, Continuous (fun a => f a x)))
    (h : ∀ (a : ℋ A) (x : ℋ E), N.g.Sym ⊤ (f a) x (fun _ => t) s) :
    Family (fun _ => univ) f :=
  families isOpen_univ (c := fun _ => t) (s := fun _ => s)
    (fun a x _ => h a x)
    (Ev.all (fun _ _ => ⟨continuousAt_const, continuousAt_const⟩))
    (hp.mono fun h x _ => h x)

lemma joint_via_sym [Run] {f : ℋ (A → E → F)} {t s : ℋ ℝ}
    (hp : Ev (∀ x, Continuous (fun a => f a x)))
    (h : ∀ (a : ℋ A) (x : ℋ E), N.g.Sym ⊤ (f a) x (fun _ => t) s) :
    Ev (Continuous (Function.uncurry f)) :=
  (family_sym hp h 0).mono fun hf =>
    continuous_iff_continuousAt.mpr fun _ => (hf _ _ trivial).continuousAt

end

section
variable {A : ℋ Type} [∀ [Cur], TopologicalSpace A] [∀ [Cur], Nonempty A]

/-- Pointwise parameter continuity on a set of smooth inputs implies joint regularity. -/
lemma inputs_joint [Run] {b : ℋ (A → Cell)} {c s : ℋ ℝ}
    (hm : Ev (Continuous fun a => (b a).g))
    (hl : Ev (Continuous fun a => (b a).β))
    (hb : ∀ a : ℋ A, Inputs c s (b a).g (b a).β) :
    JCell b :=
  jcell hb (hm.mono fun h x _ => (continuous_apply x).comp h)
    (hl.mono fun h x ξ _ _ => (continuous_apply ξ).comp ((continuous_apply x).comp h))

end

/-! ### Parameter regularity -/

section
variable {A : ℋ Type} [∀ [Cur], TopologicalSpace A]

lemma focus_joint {b : ℋ (A → Cell)} (hb : JCell b) (i : ℋ ℤ) :
    JCell (fun a => focus i (b a)) := ⟨(hb.patch i).metric, (hb.patch i).launch⟩

variable [∀ [Cur], Nonempty A] [Run] {s : ℋ (A → Stage)}

namespace Parade

variable (hs : Parade s)
include hs

private lemma mass_joint {x : ℋ (X 4)} (hx : Ev (x ≠ 0)) :
    Ev (∀ r k, Continuous (fun z : A × X 4 => (s z.1).box r k (x, z.2))) := by
  refine Ev.forall_finite.mpr fun r => Ev.forall_finite.mpr fun k =>
    joint_via_sym (f := fun a ξ => (s a).box r k (x, ξ)) (s := 1) (t := 1) ?_ ?_
  · evt [hs.box, hx] with h hne
    exact h r k _ hne
  intro a ξ
  refine (thenSym ((Fits.const x).prodMk Fits.id) (box_sym (hs.ready a).good r k (x, ξ) hx)).cost ?_
  intro j; change N.g.Dom (br ξ)⁻¹ 1
  dominance only [Ev.all (one_le_br ξ)]

private lemma src_pt (i : ℋ ℤ) (p : ℋ Phase) :
    Ev (Continuous (fun a => source (s a) i p)) := by
  let b : ℋ (A → Cell) := fun a => focus i (s a).b
  have hb (a : ℋ A) : Background (b a) := background_focus (hs.ready a).bg i
  by_cases hz : Ev (∀ a, source (s a) i p = 0)
  · evt [hz] with hz'
    simpa only [hz'] using continuous_const (y := (0 : Profile)) (X := A)
  -- Somewhere nonzero in family, so p in valid region for all b.
  have ha : Path.Active p := by
    rw [Ev.forall_dep] at hz
    obtain ⟨a, h⟩ := not_forall.mp hz
    refine bulb_air (hb a) ?_
    evt [Ev.not_iff.mpr h] with hn
    exact source_supp (s a) i (subset_tsupport _ hn)
  have hne : Ev (p.2 ≠ 0) := by dominance only [ha.hard]
  have ht : Ev (∀ a, Temporal ((b a).g (pun p.1))) :=
    Ev.forall_dep.mpr fun a => (active_spot ha (hb a).climate).temporal
  have hm := mass_joint hs (x := lab i p.1) (ha.large.mono fun h => large_lab i h)
  have hj : JCell b := focus_joint hs.joint i
  evt [ha.large, hne, ht, hm, hj.metric 0, hj.amp_family hb 0] with hp hξ temp m gm ba
  refine continuous_iff_continuousAt.mpr fun a => ?_
  -- Chain the ingredients. Ascriptions suppress expensive unification
  -- against expected type through "b".
  have cg := jointParam (gm a _ hp.ne)
  have cr : ContinuousAt (fun y => rootP (b y).g p) a :=
    ((Ray.cov_reg (temp a) ((Ray.radicand_zero_pos (temp a)).mpr hξ)).continuousAt.comp_of_eq
      (cg.prodMk (continuousAt_const (y := ((0 : ℝ), p.2)))) rfl : _)
  have cp : ContinuousAt (fun y => massPoint (b y) p) a := by
    unfold massPoint
    exact (continuousAt_const (y := freq)).smul ((continuousAt_const (y := u p.1)).smul cr)
  have cf : ContinuousAt (fun y => face (b y) p) a :=
    ((jointParam (ba a p trivial)).smul
      ((Path.Venue.frame_smooth ⟨temp a, hξ⟩).continuousAt.comp_of_eq
        (cg.prodMk (continuousAt_const (y := p.2))) rfl) : _)
  have cm (r k) : ContinuousAt
      (fun y => (s y).box r k (lab i p.1, massPoint (b y) p)) a :=
    ((m r k).continuousAt.comp (continuousAt_id.prodMk cp) : _)
  unfold source massInk
  refine continuousAt_pi.mpr fun j => continuousAt_pi.mpr fun r =>
    continuousAt_pi.mpr fun t => tendsto_finsetSum _ fun k _ => ?_
  have cc := (continuousAt_pi.mp (continuousAt_pi.mp (continuousAt_pi.mp cf j) k.1) k.2)
  exact ((cm (r, t) k).mul cc : _)

lemma source_family (i : ℋ ℤ) : Family (fun _ => univ) (fun a => source (s a) i) := by
  refine family_sym (t := 1) (s := 1) (Ev.forall_iff.mpr (src_pt hs i)) ?_
  intro a p
  refine (((hs.ready a).reel i).damp p).mono ?_
  dominance only [w_unit p.1]

lemma dye_family (i : ℋ ℤ) :
    Family (fun _ => univ) (fun a => dye (s a) i) :=
  stock_family (fun a => (hs.ready a).reel i) (focus_joint hs.joint i) (source_family hs i)

lemma tint_family (i : ℋ ℤ) {j : ℋ (A → Cell)} (hj : JCell j) :
    Family (fun _ => univ) (fun a => tint (s a) i (j a)) :=
  touch_family (fun a => (hs.ready a).reel i) (focus_joint hs.joint i)
    (source_family hs i) (focus_joint hj i)

end Parade

end

/-! ## Clip

Fourier cutoff in **all** phase space variables, after
dilating the relevant region into the fundamental cube (`fold`).
Finish with a product support mask (`cap`) on phase space.
Separated modes: `handle` × `cloth` (tensor assembled by `stitch`).
The mode count has bandwidth-to-the-seventh cost; `Clip.Quiet` and
`Clip.tiny` handle accuracy.
-/

section
variable {d : ℕ}

/-- Fourier analysis with an everywhere-linear extension. -/
def freeFc : (X d → ℂ) →ₗ[ℝ] D d :=
  Hamel.extend fc Continuous

lemma freeFc_eq {f : X d → ℂ} (hf : Continuous f) : freeFc f = fc f :=
  Hamel.extend_eq fc Continuous continuous_const
    (fun h₁ h₂ => h₁.add h₂) (fun _ {_} h => continuous_const.smul h)
    (fun h₁ h₂ => fc_add (integrable_μ h₁) (integrable_μ h₂))
    (fun c {x} _ => fc_smul c x) hf

lemma freeFc_cont {A : Type} [TopologicalSpace A] {f : A → X d → ℂ}
    (hf : Continuous (Function.uncurry f)) (k : Z d) :
    Continuous (fun a => freeFc (f a) k) :=
  (continuous_param_fc hf k).congr fun _ => congrFun (freeFc_eq
    (hf.comp (continuous_const.prodMk continuous_id))).symm k

end

/-! ### Scalar cutoff -/

namespace Clip

def box (L : ℝ) : Finset (Z 7) := (finite_wt (16 * (1 + |L|))).toFinset

lemma box_mem (L : ℝ) (k : Z 7) : k ∈ box L ↔ wt k ≤ 16 * (1 + |L|) :=
  Set.Finite.mem_toFinset _

lemma box_in (L : ℝ) (k : Z 7) (h : ‖k‖ ≤ (1 + |L|) * 1) : k ∈ box L :=
  (box_mem ..).mpr ((wt_le_norm k).trans (by price))

def partialC (L : ℝ) (f : X 7 → ℂ) (x : X 7) : ℂ :=
  ∑ k ∈ box L, wave (lat k) x * freeFc f k

/-- Scalar input supported in the fundamental cube, at cost unit and with given size. -/
structure Quiet [Run] (f : ℋ (X 7 → ℂ)) (e : ℝ) : Prop where
  support : Ev (∀ x ∈ tsupport f, ‖x‖ < Real.pi)
  sym (x : ℋ (X 7)) : N.g.Sym ⊤ f x 1 (freq ^ e)

section
variable [Run] {f : ℋ (X 7 → ℂ)} {e : ℝ} (h : Quiet f e)
include h

lemma Quiet.free : Ev (freeFc f = fc (tile f)) := by
  have hc : Ev (∀ x, ContinuousAt f x) :=
    Ev.forall_iff.mpr fun x => ((h.sym x).uc 0 le_top).mono fun hc => hc.continuousAt
  evt [hc] with hc'
  rw [freeFc_eq (continuous_iff_continuousAt.mpr hc')]
  funext k
  unfold fc
  apply MeasureTheory.integral_congr_ae
  filter_upwards [ae_cube 7] with x hx
  rw [tile_eq _ hx]

lemma Quiet.coeff (k : ℋ (Z 7)) : N.g.Dom (freeFc f k) (freq ^ e) := by
  have hd := dom_fc_decay (G := N.g) (a := freq ^ e) 1 (by evt []; exact fun _ => zero_lt_one)
    (Ev.all (tile_per f)) (fun _ => sym_tile h.support (h.sym _)) k 0
  simp only [pow_zero, inv_one, mul_one] at hd
  exact hd.congr (h.free.mono fun he => congrFun he.symm k)

lemma Quiet.tail {L : ℋ ℝ} {t : ℝ} (ht : N.Lo t L) (ht' : 0 < t)
    (x : ℋ (X 7)) (r : ℝ) :
    N.g.Sym ⊤ (fun y => partialC L f y - tile f y) x 1 (freq ^ r) := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((e-r)/t)
  have hk := sym_tail 1 (Ev.all le_rfl) (Ev.all (tile_per f))
    (fun _ => sym_tile h.support (h.sym _)) (box L)
    (show Ev (0 < 1 + |L|) by evt []; positivity) (Ev.all (box_in L)) x n
  refine (hk.neg.mono ?_).congr ?_
  · simp only [one_pow, mul_one]
    dominance only [ht, (div_lt_iff₀ ht').mp hn, nfreq]
  · evt [h.free] with he
    refine Eventually.of_forall fun y => ?_
    simp only [partialC, he, neg_sub]

end

/-! ### The box -/

def seam : Phase ≃L[ℝ] X 7 :=
  .ofFinrankEq (by simp [Phase, X])

section
variable [Trial]

def width : ℝ := (1 + ‖seam.toContinuousLinearMap‖) * (10*spanR)

lemma width_one : 1 ≤ width := by
  unfold width
  price [span_ge]

def fold : Phase ≃L[ℝ] X 7 :=
  (Units.mk0 width (zero_lt_one.trans_le width_one).ne')⁻¹ • seam

lemma fold_loc (p : Phase) (hz : ‖p.1‖ ≤ 2.5) (hp : len p.2 ≤ 10*spanR) :
    ‖fold p‖ < Real.pi := by
  have hR := span_ge
  have hn : ‖p‖ ≤ 10*spanR :=
    max_le (by price) ((norm_le_len _).trans hp)
  have h : ‖seam.toContinuousLinearMap p‖ ≤ width :=
    (seam.toContinuousLinearMap.le_opNorm p).trans (by unfold width; price)
  change ‖width⁻¹ • seam.toContinuousLinearMap p‖ < Real.pi
  rw [norm_smul, Real.norm_eq_abs]
  price [width_one, Real.two_le_pi]

end

section
variable [Run]

lemma fits_fold (s : ℋ ℝ) (p : ℋ Phase) :
    N.g.Fits ⊤ (fun y => fold y) p (fun _ => s) (fun _ => s) := by
  have h : N.g.Dom width⁻¹ 1 := by dominance only [Ev.all width_one]
  exact fits_dilation seam.toContinuousLinearMap h s p

lemma fits_expand (s : ℋ ℝ) (x : ℋ (X 7)) :
    N.g.Fits ⊤ (fun y => fold.symm y) x (fun _ => s) (fun _ => s) := by
  have h : N.g.Dom width 1 := by unfold width; dominance only [sail.bd]
  simp only [fold, ContinuousLinearEquiv.symm_smul, inv_inv]
  exact fits_dilation seam.symm.toContinuousLinearMap h s x

end

/-! ### Support masks -/

section
variable [Trial]

/-- Support mask for clipping. -/
def cap : Phase → ℝ :=
  veil 1 (4*spanR)

end

section
variable [Run]

lemma four : Path.Radius (4*spanR) := sail.mul _ (by norm_num)

lemma cap_support :
    Ev (∀ p ∈ tsupport cap, p.1 ∈ tsupport (zone 1) ∧
        p.2 ∈ band (8 * spanR) ∧ ‖fold p‖ < Real.pi) := by
  evt [zone_spec 1, sail.pos, four.pos] with hz hr h
  intro p hp
  obtain ⟨h1, h2⟩ := Path.veil_supp 1 h p hp
  rw [show 2 * (4*spanR) = 8*spanR by ring] at h2
  exact ⟨h1, h2, fold_loc p (hz.2.1 _ h1).norm_le (h2.2.trans (by price))⟩

lemma cap_one {D : ℋ Spool} {e : ℝ} (h : Wound spanR e D) :
    Ev (∀ p, D p ≠ 0 → cap p = 1) := by
  evt [four.pos, zone_spec 1, h.1] with hr hz hw
  intro p hp
  obtain ⟨h1, h2⟩ := hw _ (subset_tsupport _ hp)
  exact (Path.veil_eq 1 hr p h2).trans (hz.2.2.2 0 (by decide) _ h1).eq_of_nhds

end

end Clip

/-! ### Pure modes -/

/-- Value space of spool coefficients. -/
abbrev Dye := ℝ × Spin × CProfile

/-- Insert a separated mode. -/
def stitch (b : X 3 → Dye) : (X 4 → ℝ) →ₗ[ℝ] Spool where
  toFun u p := u p.1 • b p.2
  map_add' _ _ := funext fun _ => add_smul ..
  map_smul' r u := funext fun p => smul_assoc r (u p.1) (b p.2)

namespace Clip

abbrev Color := Fin (Module.finrank ℝ Dye)

def dyeBasis : Module.Basis Color ℝ Dye := Module.finBasis ℝ Dye

def coord (i : Color) : Dye →L[ℝ] ℝ :=
  (dyeBasis.coord i).toContinuousLinearMap

def part (b : Bool) : ℂ →L[ℝ] ℝ := if b then Complex.imCLM else Complex.reCLM

def axisI (b : Bool) : ℂ := if b then Complex.I else 1

/-- Colors are real coordinates on `Dye`. Each Fourier mode in each color splits
into four real separated modes since the wave factors (`factor_split`, `two_bits`). -/
abbrev Mode (L : ℝ) := Color × (↥(box L)) × Bool × Bool

def sheet [Trial] (i : Color) : Spool →ₗ[ℝ] X 7 → ℂ where
  toFun D x := coord i (D (fold.symm x))
  map_add' _ _ := funext fun _ => by simp
  map_smul' _ _ := funext fun _ => by simp [Complex.real_smul]

lemma sheet_apply [Trial] (i : Color) (D : Spool) (x : X 7) :
    sheet i D x = coord i (D (fold.symm x)) := rfl

def factor [Trial] (k : Z 7) (p : Phase) : ℂ :=
  wave (lat k) (fold p)

def hue (b c : Bool) : ℂ →L[ℝ] ℝ :=
  Complex.reCLM.comp (ContinuousLinearMap.mul ℝ ℂ (axisI b * axisI c))

/-- The data-dependent (constant in space) coefficient. -/
def coeff [Trial] {L : ℝ} (m : Mode L) : Spool →ₗ[ℝ] ℝ :=
  (hue m.2.2.1 m.2.2.2).toLinearMap ∘ₗ LinearMap.proj (m.2.1 : Z 7) ∘ₗ
    freeFc ∘ₗ sheet m.1

section
variable [Trial]

/-- Spacetime factor. -/
def handle {L : ℝ} (m : Mode L) (z : X 4) : ℝ :=
  Roll.zone 1 z * part m.2.2.1 (factor m.2.1 (z, 0))

/-- Frequency factor. -/
def cloth {L : ℝ} (m : Mode L) (ξ : X 3) : Dye :=
  (visor (4*spanR) ξ * part m.2.2.2 (factor m.2.1 (0, ξ))) • dyeBasis m.1

/-- Low-rank Fourier clip with split masks. -/
def clip (L : ℝ) : Spool →ₗ[ℝ] Spool :=
  ∑ m : Mode L, stitch (cloth m) ∘ₗ (coeff m).smulRight (handle m)

lemma clip_apply (L : ℝ) (D : Spool) :
    clip L D =
      ∑ m : Mode L, stitch (cloth m) (coeff m D • handle m) := by
  rw [clip, LinearMap.sum_apply]; rfl

end

lemma factor_split [Trial] (k : Z 7) (p : Phase) :
    factor k p = factor k (p.1, 0) * factor k (0, p.2) := by
  unfold factor wave
  rw [← Complex.exp_add, ← mul_add, ← Complex.ofReal_add, ← dotProduct_add, ← map_add]
  simp

lemma two_bits (u v w : ℂ) :
    (∑ b : Bool, ∑ c : Bool, hue b c w * (part b u * part c v)) =
      (u * v * w).re := by
  simp [part, hue, axisI]
  ring

section
variable [Trial] (L : ℝ) (D : Spool) (p : Phase)

private lemma bits_term (i : Color) (k : ↥(box L)) :
    (∑ b : Bool, ∑ c : Bool, let m : Mode L := (i, k, b, c)
      stitch (cloth m) (coeff m D • handle m) p) =
      (cap p * (factor k p * freeFc (sheet i D) k).re) • dyeBasis i := by
  rw [factor_split, ← two_bits]
  simp only [Finset.mul_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
  change (hue b c (freeFc (sheet i D) k) *
      (Roll.zone 1 p.1 * part b (factor k (p.1, 0)))) •
      (visor (4*spanR) p.2 * part c (factor k (0, p.2))) • dyeBasis i = _
  rw [smul_smul]
  unfold cap veil
  exact congrArg (· • dyeBasis i) (by ring)

lemma expand_clip :
    clip L D p = ∑ i : Color,
      (cap p * (partialC L (sheet i D) (fold p)).re) • dyeBasis i := by
  rw [clip_apply, Finset.sum_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type, partialC, ← Finset.sum_attach (box L), Complex.re_sum, Finset.mul_sum,
      Finset.sum_smul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Fintype.sum_prod_type]
  exact bits_term ..

end

section
variable [Run] {D : ℋ Spool} {e : ℝ} (h : Wound spanR e D)
include h

lemma quiet (i : Color) : Quiet (sheet i D) e where
  sym x :=
    ((thenSym (fits_expand 1 x) (h.2 _)).clm (coord i)).clm Complex.ofRealCLM
  support := by
    evt [cap_one h, cap_support] with hc hi
    have hs : tsupport (sheet i D) ⊆ fold.symm ⁻¹' tsupport cap := by
      refine closure_minimal (fun x hx => subset_tsupport _ ?_)
        ((isClosed_tsupport _).preimage fold.symm.continuous)
      refine ne_zero_of_eq_one (hc _ (fun he => hx ?_))
      rw [sheet_apply, he, map_zero, Complex.ofReal_zero]
    intro x hx
    rw [← fold.apply_symm_apply x]
    exact (hi _ (hs hx)).2.2

lemma bound {L : ℋ ℝ} (m : ℋ (Mode L)) :
    N.g.Dom (coeff m D) (freq ^ e) := by
  obtain ⟨i, hi⟩ := Ev.exists_const (m.1)
  obtain ⟨b, hb⟩ := Ev.exists_const (m.2.2.1)
  obtain ⟨c, hc⟩ := Ev.exists_const (m.2.2.2)
  refine (((quiet h i).coeff m.2.1).clm (hue b c)).congr ?_
  evt [hi, hb, hc] with hi' hb' hc'
  rw [← hi', ← hb', ← hc']
  rfl

lemma clip_difference (L : ℋ ℝ) :
    Ev (clip L D - D = fun p => ∑ i : Color,
      (cap p * (partialC L (sheet i D) (fold p) - tile (sheet i D) (fold p)).re)
        • dyeBasis i) := by
  evt [cap_one h, cap_support] with hc hi
  funext p
  rw [Pi.sub_apply, expand_clip]
  simp only [Complex.sub_re, mul_sub, sub_smul, Finset.sum_sub_distrib]
  congr 1
  by_cases hz : cap p = 0
  · have he : D p = 0 := by_contra fun hn => one_ne_zero ((hc p hn).symm.trans hz)
    simp [hz, he]
  have hp := mem_cube_of_lt (hi _ (subset_tsupport _ hz)).2.2
  simp only [tile_eq _ hp, sheet_apply, fold.symm_apply_apply, Complex.ofReal_re, ← smul_smul,
    ← Finset.smul_sum]
  change _ = cap p • ∑ i, (dyeBasis.repr (D p)) i • dyeBasis i
  rw [dyeBasis.sum_repr]
  by_cases hn : D p = 0
  · rw [hn, smul_zero]
  · rw [hc p hn, one_smul]

/-- At any positive bandwidth exponent (or higher), clipping changes a smooth
spool by negligible. -/
lemma tiny {L : ℋ ℝ} {t : ℝ} (ht : N.Lo t L) (ht' : 0 < t)
    (p : ℋ Phase) : Roll.TinyAt (clip L D - D) p := by
  intro r
  have he := clip_difference h L
  refine Sym.congr ?_ (he.mono fun e => Filter.Eventually.of_forall (congrFun e))
  refine Sym.sum _ fun i _ => ?_
  have hs := thenSym (fits_fold 1 p)
    ((quiet h i).tail ht ht' _ r)
  exact (((four.veil_sym 1 p).mul (hs.clm Complex.reCLM)).smul (Sym.fixed _)).mono (by dominance only)

end

lemma cont [Trial] {A : Type} [TopologicalSpace A] {D : A → Spool}
    (hc : Continuous (Function.uncurry D)) {L : ℝ} (m : Mode L) :
    Continuous (fun a => coeff m (D a)) :=
  (hue m.2.2.1 m.2.2.2).continuous.comp <|
    freeFc_cont (f := fun a => sheet m.1 (D a))
      (Complex.continuous_ofReal.comp <| (coord m.1).continuous.comp <| hc.comp <|
        continuous_fst.prodMk (fold.symm.continuous.comp continuous_snd))
      (m.2.1 : Z 7)

/-! ### Mode estimates -/

lemma populated (L : ℝ) : Nonempty (Mode L) := by
  have hc : Color := ⟨0, Module.finrank_pos⟩
  exact ⟨hc, ⟨0, (box_mem ..).mpr (by rw [wt_zero]; price)⟩, true, true⟩

structure Bandwidth [Run] (L : ℋ ℝ) (s : ℝ) : Prop where
  nn : 0 ≤ s
  bd : N.Bd s L

section
variable [Run] {L : ℋ ℝ} {s : ℝ} (hL : Bandwidth L s)
include hL

lemma card : N.Bd (7*s) (Nat.cast (R := ℝ) (Fintype.card (Mode L))) := by
  let c : ℝ := Fintype.card Color * (Fintype.card Bool : ℝ) * Fintype.card Bool
  have hu : Ev (Nat.cast (R := ℝ) (Fintype.card (Mode L)) ≤ c * (3 * (16 * (1 + |L|)))^7) := by
    evt []
    simp only [Mode, Fintype.card_prod, Fintype.card_coe, Nat.cast_mul]
    have hb := card_wt (r := 16 * (1 + |L|)) (by price) (box L)
      (fun _ => (box_mem ..).mp)
    unfold c
    calc
      _ = _ := ?_
      _ ≤ _ := mul_le_mul_of_nonneg_left hb (by positivity)
    ring
  have hn : Ev (0 ≤ Nat.cast (R := ℝ) (Fintype.card (Mode L))) := Ev.all (Nat.cast_nonneg _)
  dominance only [hu, hL.nn, hL.bd, hn]

lemma factor_sym (k : ℋ (↥(box L))) (b : ℋ Bool) (p : ℋ Phase) :
    N.g.Sym ⊤ (fun q => part b (factor k q)) p (fun _ => freq ^ s) 1 := by
  have hd (i : Fin 7) : N.g.Dom (lat k i) (freq ^ s) := by
    have h : Ev (|lat k i| ≤ 16 * (1 + |L|)) :=
      Ev.all ((abs_apply_le_wt _ _).trans ((box_mem ..).mp k.property))
    dominance only [h, hL.nn, hL.bd, nfreq]
  have hw := sym_wave N.g (lat (k : Z 7)) (fold p)
  have hw' := hw.cost (c' := fun _ => freq ^ s) hd
  have hs := thenSym (fits_fold (freq ^ s) p) hw'
  unfold factor
  obtain ⟨b₀, hb⟩ := Ev.exists_const b
  refine (hs.clm (part b₀)).congr ?_
  evt [hb] with hb'
  rw [hb']

lemma handle_sym (m : ℋ (Mode L)) (z : ℋ (X 4)) :
    N.g.Sym ⊤ (handle m) z (fun _ => freq ^ s) 1 := by
  unfold handle
  refine mulUnit ((Roll.zone_sym ..).cost ?_) ?_
  · intro _; change N.g.Dom (1 : ℋ ℝ) _
    dominance only [hL.nn, nfreq]
  · exact thenSym (f := fun z => (z, 0)) (fits_pair Fits.id (Fits.const _))
      (factor_sym hL m.2.1 m.2.2.1 _)

lemma cloth_sym (m : ℋ (Mode L)) (ξ : ℋ (X 3)) :
    N.g.Sym ⊤ (cloth m) ξ (fun _ => freq ^ s) 1 := by
  have hd : N.g.Dom (dyeBasis m.1) 1 := by
    obtain ⟨i, hi⟩ := Ev.exists_const m.1
    exact (show N.g.Dom (dyeBasis i) 1 by dominance only).congr
      (hi.mono fun he => congrArg _ he.symm)
  unfold cloth
  refine ((mulUnit ((four.visor_sym _).cost ?_) ?_).smul (Sym.const hd)).mono (by dominance only)
  · intro _; change N.g.Dom (1 : ℋ ℝ) _
    dominance only [hL.nn, nfreq]
  · exact thenSym (f := fun ξ => (0, ξ)) (fits_pair (Fits.const _) Fits.id)
      (factor_sym hL m.2.1 m.2.2.2 _)

end

lemma handle_supp [Trial] {L : ℝ} (m : Mode L) :
    tsupport (handle m) ⊆ tsupport (Roll.zone 1) :=
  tsupport_mul_subset_left

lemma cloth_supp [Run] : Ev (∀ L (m : Mode L), tsupport (cloth m) ⊆ band (8*spanR)) := by
  evt [four.pos] with hr
  intro L m
  rw [show 8*spanR = 2*(4*spanR) by ring]
  exact (tsupport_smul_subset_left ..).trans (tsupport_mul_subset_left.trans (Path.visor_supp hr))

end Clip

/-! ## Spool updates

Use the clipped smooth insertion formula for the lowest frequencies. For
the rough frequencies insert constant tensors, clipped separately, with
variable coefficients. Everything is linear in the update.
-/

/-- A unit stencil. We index by *all* entries, using symmetrization already
on this constant matrix. This lets the high insertion coefficients be
unconstrained; the quadratic and cubic Taylor vertices ignore skew parts. -/
def stencil (k : Mass.Index) : Mat 4 :=
  Tay.sym (fun i j => if k = (i, j) then (1 : ℝ) else 0)

lemma stencil_symm (k : Mass.Index) : (stencil k).Symm := by
  intro i j
  unfold stencil Tay.sym
  rw [add_comm]

lemma stencil_sum (a : Mat 4) :
    ∑ k : Mass.Index, a k.1 k.2 • stencil k = Tay.sym a := by
  funext i j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, stencil, Tay.sym,
    ← mul_div_assoc, mul_add, ← Finset.sum_div, Finset.sum_add_distrib, mul_ite,
    mul_one, mul_zero]
  simp

open Classical in
/-- Unit stencil insertion, with origin convention. -/
def dab (k : Mass.Index) : Cell :=
  (fun x => if x = 0 then 0 else stencil k, 0, 0, 0)

open Classical in
lemma dab_metric (k : Mass.Index) (x : X 4) :
    (dab k).g x = if x = 0 then 0 else stencil k := rfl

lemma dab_per [Trial] (k : Mass.Index) : Repeats (dab k) := by
  refine ⟨fun x => ?_, fun _ => rfl⟩
  rw [dab_metric, dab_metric]
  by_cases hx : x = 0
  · rw [hx, smul_zero]
  · rw [ite_eq_right (smul_ne_zero (by positivity) hx), ite_eq_right hx]

lemma dab_variation [Run] (k : Mass.Index) (r : ℋ ℝ) :
    Variation (r • dab k) 1 r := by
  have hz := variation_zero 1 r
  change Inputs 1 r (r • (dab k).g) (r • (0 : GasDir))
  simp only [smul_zero]
  refine ⟨?_, ?_, hz.gas, hz.launch, ?_, ?_, hz.per_β⟩
  · intro x hx
    have hd : N.g.Dom (r • stencil k) r := by dominance only
    refine (Sym.const hd).congr ?_
    evt [hx] with hx'
    filter_upwards [isOpen_ne.mem_nhds hx'] with y hy
    rw [Pi.smul_apply, dab_metric, ite_eq_right hy]
  · evt []
    intro x hx i j
    simp only [Pi.smul_apply, dab_metric, ite_eq_right hx]
    rw [stencil_symm k i j]
  · evt []
    intro x
    rw [Pi.smul_apply, (dab_per k).1 x, Pi.smul_apply]
  · evt []
    rw [Pi.smul_apply, dab_metric, ite_eq_left rfl, smul_zero]

section
variable [Trial]

/-- Low update at bandwidth L. -/
def wash (s : Stage) (L : ℝ) (i : ℤ) : Cell →ₗ[ℝ] Spool :=
  Clip.clip L ∘ₗ tint s i

/-- Low update coefficient. -/
def shade (s : Stage) (i : ℤ) {L : ℝ} (m : Clip.Mode L) : Cell →ₗ[ℝ] ℝ :=
  Clip.coeff m ∘ₗ tint s i

/-- Weight of a high stencil in this patch (periodicized). -/
def weight (i : ℤ) (k : Mass.Index) : Met →ₗ[ℝ] (X 4 → ℝ) where
  toFun v z := view 2 i v z k.1 k.2
  map_add' _ _ := by rw [map_add]; rfl
  map_smul' _ _ := by rw [map_smul]; rfl

/-- High update at bandwidth H. -/
def paint (s : Stage) (H : ℝ) (i : ℤ) : Met →ₗ[ℝ] Spool where
  toFun v p :=
    ∑ k : Mass.Index, weight i k v p.1 • wash s H i (dab k) p
  map_add' _ _ := funext fun p => by
    simp only [map_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := funext fun p => by
    simp only [map_smul, RingHom.id_apply, Pi.smul_apply, smul_assoc, Finset.smul_sum]

lemma wash_stitch (s : Stage) (L : ℝ) (i : ℤ) (j : Cell) :
    wash s L i j = ∑ m : Clip.Mode L,
      stitch (Clip.cloth m) (shade s i m j • Clip.handle m) :=
  Clip.clip_apply ..

lemma wash_zero (s : Stage) (L : ℝ) (i : ℤ) (j : Cell) {p : Phase} (hp : Clip.cap p = 0) :
    wash s L i j p = 0 := by
  rw [wash, LinearMap.comp_apply, Clip.expand_clip]
  simp [hp]

lemma paint_apply (s : Stage) (H : ℝ) (i : ℤ) (v : Met) (p : Phase) :
    paint s H i v p = ∑ k : Mass.Index, weight i k v p.1 • wash s H i (dab k) p := rfl

lemma paint_stitch (s : Stage) (H : ℝ) (i : ℤ) (v : Met) :
    paint s H i v =
      ∑ k : Mass.Index, ∑ m : Clip.Mode H, stitch (Clip.cloth m)
        (weight i k v * (shade s i m (dab k) • Clip.handle m)) := by
  funext p
  simp only [paint_apply, wash_stitch, Finset.sum_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m _ => ?_
  exact (mul_smul (weight i k v p.1) (shade s i m (dab k) • Clip.handle m p.1) _).symm

lemma weight_echo (i : ℤ) (k : Mass.Index) {v : Met} (h : DSS.Per per v) :
    weight (i + per) k v = weight i k v := by
  funext x
  let z := torCell x
  change (zone 2 z • DSS.patch _ v (pun z)) k.1 k.2 =
    (zone 2 z • DSS.patch _ v (pun z)) k.1 k.2
  rw [show DSS.patch _ v = _ from h.patch_periodic i]

lemma Steady.wash {s : Stage} (hs : Steady s) {j : Cell} (hj : Repeats j) (L : ℝ) (i : ℤ) :
    wash s L (i+per) j = wash s L i j := by
  simp only [Cov.wash, LinearMap.comp_apply, hs.tint hj]

lemma Steady.paint {s : Stage} (hs : Steady s) {v : Met} (hv : DSS.Per per v) (H : ℝ) (i : ℤ) :
    paint s H (i+per) v = paint s H i v := by
  funext p
  rw [paint_apply, paint_apply]
  exact Finset.sum_congr rfl fun k _ => by rw [weight_echo i k hv, hs.wash (dab_per k)]

/-- The common support properties of base and update spools. -/
def Woven (D : Spool) : Prop :=
  ∀ p ∈ tsupport D, p.1 ∈ tsupport (zone 1) ∧ p.2 ∈ band (8 * spanR)

lemma Woven.add {D E : Spool} (h : Woven D) (g : Woven E) : Woven (D + E) := by
  intro p hp
  exact (tsupport_add D E hp).elim (h p) (g p)

end

section
variable [Run]

private lemma weave :
    Ev (∀ D : Spool, (∀ p, Clip.cap p = 0 → D p = 0) → Woven D) := by
  evt [Clip.cap_support] with hc
  intro D h p hp
  have hsub : tsupport D ⊆ tsupport Clip.cap := closure_mono fun _ => mt (h _)
  exact ⟨(hc p (hsub hp)).1, (hc p (hsub hp)).2.1⟩

lemma wound_woven {D : ℋ Spool} {e : ℝ} (h : Wound spanR e D) : Ev (Woven D) := by
  evt [Clip.cap_one h, weave] with hc hw
  exact hw _ fun p he => by_contra fun hn => one_ne_zero ((hc p hn).symm.trans he)

lemma wash_woven : Ev (∀ s L i j, Woven (wash s L i j)) :=
  weave.mono fun hw _ _ _ _ => hw _ fun _ => wash_zero _ _ _ _

lemma paint_woven : Ev (∀ s H i v, Woven (paint s H i v)) := by
  evt [weave] with hw
  intro s H i v
  refine hw _ fun p hp => ?_
  simp [paint_apply, wash_zero _ _ _ _ hp]

namespace Ready
variable {s : ℋ Stage} (hs : Ready s)
  {j : ℋ Cell} {e : ℝ} (hj : Variation j 1 (freq ^ e)) {L : ℋ ℝ}
include hs hj

lemma shade_bound (i : ℋ ℤ) (m : ℋ (Clip.Mode L)) :
    N.Bd e (shade s i m j) := by
  have hd : N.g.Dom (shade s i m j) (freq ^ e) := Clip.bound (hs.tint i hj) m
  dominance only [hd, nfreq]

lemma wash_tiny {t : ℝ} (ht : N.Lo t L) (ht' : 0 < t)
    (i : ℋ ℤ) (p : ℋ Phase) :
    TinyAt (wash s L i j - Cov.tint s i j) p :=
  Clip.tiny (hs.tint i hj) ht ht' p

end Ready

lemma Parade.shade_cont {A : ℋ Type} [∀ [Cur], TopologicalSpace A] [∀ [Cur], Nonempty A]
    {s : ℋ (A → Stage)} (hs : Parade s) {j : ℋ (A → Cell)} (hj : JCell j)
    (i : ℋ ℤ) :
    Ev (∀ L (m : Clip.Mode L), Continuous (fun a => shade (s a) i m (j a))) := by
  evt [hs.tint_family i hj 0] with h
  have hc : Continuous (Function.uncurry (fun a => tint (s a) i (j a))) :=
    continuous_iff_continuousAt.mpr fun _ => (h _ _ trivial).continuousAt
  exact fun _ m => Clip.cont hc m

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cov
