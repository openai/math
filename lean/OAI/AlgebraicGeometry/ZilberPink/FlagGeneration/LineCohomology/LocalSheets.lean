module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.ExtensionAction
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.AnalyticCoordinates

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology

/-!
# Scrolls

Local sheets along a plot in parameter space, letting the line
coordinate vary too.
-/
open _root_.Topology Filter
open scoped Matrix.Norms.Operator
open Matrix LaurentPolynomial
open Polynomial hiding C eval₂
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Transport

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] {ι : Type} [Fintype ι]
variable {B : BoundaryPair E ι} {G : Geometry B} {n : Type} [DecidableEq n] [Fintype n]

namespace Line
variable (L : Line G n)

namespace Setup
variable {L} {M : G.Choice} (h : L.Setup M)
include h
variable {b c : B.U.Mark}

open FiberVariation
local notation "Sp" => n ⊕ G.Index n → ℂ
variable {y : ℂ → B.U.Mark} {t z : ℂ}

abbrev Sheet (M : G.Choice) (y : ℂ → B.U.Mark) :=
  ∀ p : ℂ × ℂ, M.Fiber (y p.1)

structure LocalSheet (σ : Sheet M y) (t z : ℂ) : Prop where
  base : Glass y t
  cont : ∀ᶠ p in 𝓝 (t,z), ContinuousAt (fun q => (σ q).val) p
  coord : ∀ᶠ p : ℂ × ℂ in 𝓝 (t,z), (h.lens _).z (σ p) = p.2

def pairMap (M : G.Choice) (x : G.U.Mark) :=
  (M.openBase.lift x, G.U.eval x G.open.z)

lemma pair_lh : IsLocalHomeomorph (pairMap M) := by
  apply IsLocalHomeomorph.of_comp (g := Prod.map B.U.loc id)
  · rw [show (Prod.map B.U.loc id) ∘ pairMap M = (fun x => (G.open.base.pt x,x G.open.z)) ∘ G.U.loc from
      funext fun x => Prod.ext (h.choice.base_open x).symm rfl]
    exact G.open.isOpenEmbedding_pair.isLocalHomeomorph.comp G.U.covering.isLocalHomeomorph
  · intro x
    obtain ⟨e,m,k⟩ := B.U.covering.isLocalHomeomorph x.1
    rw [k]
    exact ⟨e.prod (.refl ℂ), ⟨m,trivial⟩, rfl⟩
  · exact M.openBase.lift.continuous.prodMk
      ((Sol.continuous_apply _).comp G.U.loc.continuous)

lemma sheet (g : Glass y t) (u : M.Fiber (y t)) :
    ∃ σ, h.LocalSheet σ t ((h.lens _).z u) ∧ σ (t,(h.lens _).z u) = u := by
  classical
  obtain ⟨e,m,k⟩ := h.pair_lh u.val
  let w := (h.lens _).z u
  let f (p : ℂ × ℂ) := (y p.1,p.2)
  have c (p : ℂ × ℂ) (b : Glass y p.1) : ContinuousAt f p :=
    (b.cont.comp (f := Prod.fst) continuousAt_fst).prodMk continuousAt_snd
  have a : f (t,w) = e u.val := by rw [← k]; exact Prod.ext u.prop.symm rfl
  have mem : ∀ᶠ p in 𝓝 (t,w), f p ∈ e.target :=
    (c _ g).eventually (e.open_target.mem_nhds (by rw [a]; exact e.map_source m))
  have eq p (mp : f p ∈ e.target) : pairMap M (e.symm (f p)) = f p := by
    rw [k,e.right_inv mp]
  let σ : Sheet M y := fun p =>
    if mp : f p ∈ e.target then ⟨_,congrArg Prod.fst (eq p mp)⟩ else (h.lens _).ne.some
  have ev : ∀ᶠ p in 𝓝 (t,w), (σ p).val = e.symm (f p) :=
    mem.mono fun _ mp => by simp [σ,mp]
  refine ⟨σ, ⟨g, ?_, ?_⟩, Subtype.ext (ev.self_of_nhds.trans (by rw [a,e.left_inv m]))⟩
  · filter_upwards [mem,ev.eventually_nhds, continuousAt_fst.eventually g.eventually]
      with p mp r b
    exact ((e.symm.continuousAt mp).comp (c _ b)).congr (EventuallyEq.symm r)
  · filter_upwards [mem,ev] with p mp r
    refine congrArg Prod.snd (show pairMap M (σ p) = f p by rw [r,eq p mp])

namespace LocalSheet
variable {h} {σ τ : Sheet M y}

lemma eventually (s : h.LocalSheet σ t z) :
    ∀ᶠ p in 𝓝 (t,z), h.LocalSheet σ p.1 p.2 := by
  filter_upwards [s.cont.eventually_nhds, s.coord.eventually_nhds,
    continuousAt_fst.eventually s.base.eventually] with p c d b
  exact ⟨b,c,d⟩

lemma center (s : h.LocalSheet σ t z) : (h.lens _).z (σ (t,z)) = z :=
  s.coord.self_of_nhds

lemma vertical (s : h.LocalSheet σ t z) : Branch (h.lens (y t)).z (fun w => σ (t,w)) z :=
  have c : Tendsto (fun w => (t,w)) (𝓝 z) (𝓝 (t,z)) :=
    continuousAt_const.prodMk continuousAt_id
  ⟨tendsto_subtype_rng.mpr (s.cont.self_of_nhds.tendsto.comp c), c.eventually s.coord⟩

lemma near (s : h.LocalSheet σ t z) :
    ∀ᶠ u in 𝓝 (σ (t,z)), σ (t,(h.lens _).z u) = u := by
  let V := h.lens (y t)
  obtain ⟨U,o,m,i⟩ := V.lh.isLocallyInjective (σ (t,z))
  have c : Tendsto V.z (𝓝 (σ (t,z))) (𝓝 z) :=
    V.lh.continuous.continuousAt.tendsto.trans (by rw [show V.z _ = _ from s.center])
  filter_upwards [o.mem_nhds m, c.eventually s.vertical.2,
    (s.vertical.1.tendsto.comp c).eventually (o.mem_nhds m)] with u a b d
  exact i d a b

lemma uniq (s : h.LocalSheet σ t z) (r : h.LocalSheet τ t z)
    (e : σ (t,z) = τ (t,z)) :
    ∀ᶠ p in 𝓝 (t,z), σ p = τ p := by
  obtain ⟨U,o,m,i⟩ := h.pair_lh.isLocallyInjective (σ (t,z))
  filter_upwards [s.cont.self_of_nhds.eventually (o.mem_nhds m),
    r.cont.self_of_nhds.eventually (o.mem_nhds (show (τ (t,z)).val ∈ U by rw [← e]; exact m)), s.coord,r.coord]
    with p a b c d
  exact Subtype.ext (i a b (Prod.ext ((σ p).prop.trans (τ p).prop.symm) (c.trans d.symm)))

end LocalSheet

def liftSheet (σ : Sheet M y) (p : ℂ × ℂ) := (h.lens _).see (σ p)

lemma liftSheet_X (σ : Sheet M y) (i) (p) :
    G.H.eval (h.liftSheet σ p) (G.total.X (some i)) = B.U.eval (y p.1) (B.open.X i) := by
  rw [← G.base_X]
  change B.coord (G.base.pt (G.H.loc ((h.lens _).see (σ p)))) i = _
  rw [View.base,place,B.coord_loc]; rfl

namespace LocalSheet
variable {h} {σ τ : Sheet M y}

lemma liftSheet_z (s : h.LocalSheet σ t z) :
    (fun p => G.H.eval (h.liftSheet σ p) (G.total.X none)) =ᶠ[𝓝 (t,z)] Prod.snd :=
  s.coord.mono fun _ e => (View.coord _ _).trans e

lemma glass (s : h.LocalSheet σ t z) : Glass (h.liftSheet σ) (t,z) where
  cont := M.lift.lift.continuous.continuousAt.comp s.cont.self_of_nhds
  hol := G.total.analyticAt (f := fun p => G.H.loc (h.liftSheet σ p)) (by
    intro i; change AnalyticAt ℂ (fun p => G.H.eval (h.liftSheet σ p) (G.total.X i)) _
    cases i
    · exact analyticAt_snd.congr s.liftSheet_z.symm
    · simp_rw [h.liftSheet_X]; exact (s.base.hol _).comp (analyticAt_fst (p := (t,z))))

lemma glow (s : h.LocalSheet σ t z) {i v} (g : CoordinateMotion B.open y t i v) :
    CoordinateMotion G.total (fun r => h.liftSheet σ (r,z)) t (some i) v where
  toGlass := s.glass.comp (f := fun r => (r,z)) (analyticAt_id.prod analyticAt_const)
  here := by simp_rw [h.liftSheet_X]; exact g.here
  there := by
    rintro (_|j) n
    · exact (hasDerivAt_const t z).congr_of_eventuallyEq
        ((tendsto_id.prodMk_nhds tendsto_const_nhds).eventually s.liftSheet_z)
    · simp_rw [h.liftSheet_X]; exact g.there _ fun e => n (congrArg some e)
