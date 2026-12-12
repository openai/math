module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.ConvolutionOppositeSlits
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.VerticalLoops
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.MarkedFibers

/-!
# Configurations of two punctures
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Matrix

namespace MiddleConvolution
open Path.Homotopic.Quotient
open Set Filter _root_.Topology
open scoped unitInterval

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
  {ι : Type} [Finite ι] {P : Plain E ι} {S : P.Strip}
  {s : Set ℂ} {n : Type} [DecidableEq n] [Fintype n]

structure ConfigFamily (S : P.Strip) (s : Set ℂ) where
  finite : s.Finite
  param : C(PuncturedPlane s,P.H.Pt)
  away (t : PuncturedPlane s) (z) : S.Good (param t) z ↔ z ∈ shorter t

namespace ConfigFamily
variable (d : ConfigFamily S s)

def total : C(TwoPointConfig s, S.total.H.Pt) where
  toFun w := S.make (d.param (time w)) (height w) ((d.away ..).mpr (hBase w).property)
  continuous_toFun := S.continuous_make (d.param.continuous.comp (horizontal _).continuous)
    (continuous_subtype_val.comp (configFst _).continuous)
    (h := fun w => (d.away ..).mpr (hBase w).property)

lemma base (w) : S.base.pt (d.total w) = d.param (time w) := S.make_base _ _ ((d.away ..).mpr (hBase w).property)
lemma z (w) : d.total w S.z = height w := S.make_z _ _ ((d.away ..).mpr (hBase w).property)

def band (W : ArithmeticSystem 2 P.H n) (t : PuncturedPlane s) (v : P.H.Mark)
    (e : P.H.loc v = d.param t) : Subgroup (GL n ℂ) :=
  (rep W d.param v e).range

def play (V : ArithmeticSystem 2 S.total.H n) (w) (u : S.total.H.Mark)
    (e : S.total.H.loc u = d.total w) :=
  rep V d.total u e

structure MeridianSigns (w : TwoPointConfig s) (c : ℂ) (r : GroupAt w →* GL n ℂ) : Prop where
  scalar (k) : ∃ a : ℂ, (r (tMap w k)).val = a • 1
  dia : ∃ k, (r (tMap w k)).val = -1 ∧ tProj w (tMap w k) = 1
  x_neg {x} : Fork.Seed (hBase w) c (time w) x → (r (zMap w x)).val = -1
  y_one {y} : Fork.Seed (tBase w) c (height w) y → (r (tMap w y)).val = 1

structure ConfigSigns (c : ℂ) (V : ArithmeticSystem 2 S.total.H n) : Prop where
  hole : c ∈ s
  shines : FullVerticalSpan S.base V
  blink (w u e) : MeridianSigns w c (d.play V w u e)

lemma flash_pull {κ : Type} [Finite κ] {Q : Plain E κ} {T : Q.Strip}
    {c : ℂ} {V : ArithmeticSystem 2 S.total.H n}
    (d' : ConfigFamily T s) (b : Hom Q.H P.H)
    (a : Pass T.total.H S.total.H) (ov : S.Over T b a.toHom)
    (p : ∀ t, b.pt (d'.param t) = d.param t)
    (h : d.ConfigSigns c V) : d'.ConfigSigns c (V.pull a) := by
  have sq w : a.pt (d'.total w) = d.total w := by
    apply S.ext_pt
    · rw [ov.base_pt,d'.base,d.base,p]
    · rw [ov.z_pt,d'.z,d.z]
  refine ⟨h.hole,h.shines.over a ov,fun w u e => ?_⟩
  have eu := a.loc_lift u
  rw [e,sq] at eu
  have eq : d'.play (V.pull a) w u e = d.play V w (a.lift u) eu := by
    apply MonoidHom.ext
    intro g
    unfold play
    obtain ⟨g,rfl⟩ := all_loops g
    exact rep_pull V a _ _ (ContinuousMap.id _) sq u _ rfl e eu (loop g)
  rw [eq]; exact h.blink ..

variable (V : ArithmeticSystem 2 S.total.H n) (w : TwoPointConfig s) (u : S.total.H.Mark)
  (e : S.total.H.loc u = d.total w)

/-- All vertical recoils here are realized on the configuration, and conversely. -/
lemma z_range (M : Matrix n n ℂ) :
    (∃ z ∈ (zMap w).range, (d.play V w u e z).val = M) ↔
    ∃ p, FixedBase S.base.pt p ∧ loopMatrix V u p = M := by
  constructor
  · rintro ⟨_,⟨k,rfl⟩,rfl⟩
    obtain ⟨p,rfl⟩ := all_loops k
    let q : Path w w := p.map (zLine _).continuous
    refine ⟨_, fun i => ?_, (rep_val V d.total u e q).symm⟩
    exact (d.base (q i)).trans (((congrArg S.base.pt e).trans (d.base w)).symm)
  rintro ⟨p,v,rfl⟩
  let y : CurveDetection.Line S (d.param (time w)) := ⟨_,(d.away ..).mpr (hBase w).property⟩
  obtain ⟨q,eq⟩ := onLine_loop _ y _ (fixed_cast v e.symm e.symm)
  let f : C(CurveDetection.Line S (d.param (time w)), shorter (time w)) :=
    ⟨fun z => ⟨_, (d.away ..).mp z.property⟩, continuous_subtype_val.subtype_mk _⟩
  let r : Path (hBase w) (hBase w) := q.map f.continuous
  let a : Path w w := r.map (zLine _).continuous
  have ep : sailPath d.total u e a = p := Path.ext (by have := congrArg DFunLike.coe eq; exact this)
  exact ⟨_,⟨loop r,rfl⟩, (rep_val V d.total u e a).trans (congrArg _ ep)⟩

end ConfigFamily

variable {k : Type} [DecidableEq k] [Fintype k]

def Verticals (S : P.Strip) (L : ArithmeticSystem 2 S.total.H (n ⊕ k))
    (K : Submodule ℂ (k → ℂ)) : Prop :=
  ∀ u w, w ∈ K ↔ ∃ v, rear n k v = w ∧
    ∀ p, FixedBase S.base.pt p → loopMatrix L u p *ᵥ v = v

namespace ConfigFamily

lemma convolution [CocycleExtension] (d : ConfigFamily S s) (f : Pass S.total.H P.H) (b : f.toHom = S.base)
    (g : SimplyConnectedFibers f) {V : ArithmeticSystem 2 S.total.H n} {W : ArithmeticSystem 2 P.H k}
    {L : ArithmeticSystem 2 S.total.H (n ⊕ k)} (t : BlockExtension V (W.pull f) L)
    {c : ℂ} (a : d.ConfigSigns c V) {K : Submodule ℂ (k → ℂ)} (vk : Verticals S L K)
    (z : PuncturedPlane s) (v₀ : P.H.Mark) (ev₀ : P.H.loc v₀ = d.param z) :
    ConvolutionCriterion n (d.band W z v₀ ev₀) K := by
  obtain ⟨w,m,h⟩ := pair d.finite a.hole
  obtain ⟨x,hx⟩ := m.seed
  obtain ⟨y,hy⟩ := h.seed
  have := openSea_pc d.finite
  let p := PathConnectedSpace.somePath z (time w)
  obtain ⟨v,ev,sl⟩ := slide W d.param v₀ ev₀ p
  obtain ⟨u,proj,e⟩ := g.stud b v _ ((d.base w).trans ev.symm)
  have sq k : f.pt (d.total k) = d.param (time k) := by rw [b,d.base]
  have pull l :
      d.play (W.pull f) w u e l = rep W d.param v ev (tProj w l) :=
    rep_pull W f d.total d.param (horizontal _) sq _ _ proj e ev l
  have bk := a.blink w u e
  refine ⟨GroupAt w,inferInstance,d.play L w u e,d.play V w u e,d.play (W.pull f) w u e,
    (zMap w).range,(tMap w).range,zMap w x,tMap w y, {
      block := tandem_rep t _ u e
      acts := ?_
      vert := ?_
      shines := ?_
      scalar := ?_
      dia := ?_
      normal := normal w d.finite
      fixed := ?_
      xm := ⟨_,rfl⟩
      ym := ⟨_,rfl⟩
      x_neg := bk.x_neg hx
      y_one := bk.y_one hy
      sx := sweepZ w hx hy
      sy := sweepT w hx hy
    }⟩
  · intro j
    obtain ⟨q,hq⟩ := all_loops (tProj w j)
    rw [pull,← hq]
    exact ⟨_,sl q⟩
  · rintro _ ⟨j,rfl⟩; rw [pull,vert,map_one]
  · refine Eq.trans (congrArg (Submodule.span ℂ) ?_) (a.shines u)
    exact Set.ext fun M => d.z_range V w u e M
  · rintro _ ⟨j,rfl⟩; exact bk.scalar j
  · obtain ⟨j,l,z⟩ := bk.dia
    exact ⟨_,⟨j,rfl⟩,l, by rw [pull,z,map_one]⟩
  · intro j
    rw [vk u j]
    constructor
    · rintro ⟨v,r,k⟩
      refine ⟨v,r,fun l hl => ?_⟩
      obtain ⟨p,hp,h⟩ := (d.z_range L w u e _).mp ⟨l,hl,rfl⟩
      rw [← h,k _ hp]
    rintro ⟨v,r,k⟩
    refine ⟨v,r,fun p hp => ?_⟩
    obtain ⟨l,hl,h⟩ := (d.z_range L w u e _).mpr ⟨p,hp,rfl⟩
    rw [← h,k _ hl]
