module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.PolynomialShears

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology

/-!
# Loop template
-/
open _root_.Topology Filter
open scoped unitInterval
open OAI.NumberTheory.Transcendence Geo PeriodBounds MarkedSystems
open Transport

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] {ι : Type} [Fintype ι]
variable {B : BoundaryPair E ι} {G : Geometry B}

abbrev Geometry.Params (G : Geometry B) := PlaneShears.Space (G.d+1)

abbrev loopClass {X : Type} [TopologicalSpace X] {x : X} (p : Path x x) :
    FundamentalGroup X x := Path.Homotopic.Quotient.mk p

def Turns {D : Type} (A : Set ℂ) (f : D → ℝ → ℂ) : Prop :=
  ∃ (x : A) (l : D → Path x x),
    (∀ i (t : I), f i t = l i t) ∧
    Subgroup.closure (Set.range (fun i => loopClass (l i))) = ⊤

structure Cart (G : Geometry B) where
  z : G.Params → G.Tag → ℝ → ℂ
  sa (i) : SA Set.univ (fun w : G.Params × ℝ => z w.1 i w.2)
  smooth (i) : ContDiff ℝ 1 (fun w : G.Params × ℝ => z w.1 i w.2)
  start (p i) : z p i 0 = z p none 0
  finish (p i) : z p i 1 = z p i 0
  hits (b : B.U.Mark) : ∃ p, Turns (plane G (place B b)) (z p)

lemma fg_homeo {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X ≃ₜ Y) (x : X) : Function.Surjective (FundamentalGroup.map ⟨f,f.continuous⟩ x) := by
  intro y
  change Path.Homotopic.Quotient (f x) (f x) at y
  induction y with
  | mk p =>
    let q : Path x x := (p.map f.symm.continuous).cast
      (f.symm_apply_apply x).symm (f.symm_apply_apply x).symm
    have e : q.map f.continuous = p := by ext; exact f.apply_symm_apply _
    exact ⟨Path.Homotopic.Quotient.mk q, congrArg Path.Homotopic.Quotient.mk e⟩

lemma loopClass_map {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {x : X} (f : C(X,Y)) (p : Path x x) :
    loopClass (p.map f.continuous) = (FundamentalGroup.map f x) (loopClass p) := rfl

lemma Turns.map {D : Type} {A B : Set ℂ} {f : D → ℝ → ℂ} (h : Turns A f)
    (r : ℂ → ℂ) (e : A ≃ₜ B) (y : ∀ a : A, r a = e a) :
    Turns B (fun i t => r (f i t)) := by
  obtain ⟨x,p,l,m⟩ := h
  refine ⟨e x,fun i => (p i).map e.continuous,
    fun i t => (congrArg r (l i t)).trans (y (p i t)), ?_⟩
  let M : C(A,B) := ⟨_,e.continuous⟩
  have hq : (fun i => loopClass ((p i).map e.continuous)) =
      (FundamentalGroup.map M x) ∘ (fun i => loopClass (p i)) :=
    funext fun i => loopClass_map M _
  rw [hq]
  exact Line.Setup.generators_transport m _ (fg_homeo e x)

namespace Line.Setup

lemma cart {n : Type} [Fintype n] [DecidableEq n] {L : Line G n}
    {M : G.Choice} (h : L.Setup M) : Nonempty (Cart G) := by
  let b₀ : B.U.Mark := Classical.ofNonempty
  let V := h.lens b₀
  let x := V.proj V.ne.some
  obtain ⟨g,r⟩ := h.generators b₀ x
  have o : IsOpen (plane G (place B b₀)) := isOpen_ne_fun (Polynomial.continuous _) continuous_const
  choose p f m l d s using fun i => spoke o (g i)
  have a (i) : f i 0 = x := (l i 0).trans (congrArg Subtype.val (p i).source)
  have c (i) : f i 1 = x := (l i 1).trans (congrArg Subtype.val (p i).target)
  refine ⟨{
    z := fun u i t => PlaneShears.motion u (f i t)
    sa := fun i => PlaneShears.motion_sa.comp
      (show SA Set.univ (fun v : G.Params × ℝ => (v.1,f i v.2)) from by sadef)
    smooth := fun i => PlaneShears.motion_smooth.comp (contDiff_fst.prodMk ((d i).comp contDiff_snd))
    start := fun u i => by rw [a,a]
    finish := fun u i => by rw [c,a]
    hits := ?_
  }⟩
  intro b
  obtain ⟨u,e,y⟩ := PlaneShears.matchSets (Nat.succ_pos _) (h.plane_ncard b₀) (h.plane_ncard b)
  rw [← show (fun i => loopClass (p i)) = g from funext m] at r
  exact ⟨u, Turns.map ⟨x,p,l,r⟩ _ e y⟩
