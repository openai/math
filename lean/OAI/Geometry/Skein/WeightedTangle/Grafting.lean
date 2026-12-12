import OAI.Geometry.Skein.WeightedTangle.PortGerms

/-!
Grafting weighted operations preserves their port conditions. Variable operations supply the
identity inputs.
-/

namespace OAI.Geometry.Skein.WeightedTangle

noncomputable section

set_option backward.isDefEq.respectTransparency false
open Manifold.Gluing Set Function Filter _root_.Topology PhasedTangle FramedFamily
open TangleCategory (Frame support pullFrame)
set_option genInjectivity false

variable {M N : Manifold.Collars.CollaredPiece 2} {P Q : Topology.Prism} {I : Type}
  {L : I → Manifold.Collars.CollaredPiece 2}

variable {t : ∀ i, WeightedTangle.Site (L i)} {s : WeightedTangle.Site M}

lemma ColoredOp.ext {A B : ColoredOp t s} (e : ∀ i, (A.placements i).f = (B.placements i).f)
    (w : A.profile = B.profile) : A = B := by
  have ee : A.placements = B.placements := by
    funext i
    have k := e i
    generalize A.placements i = a at *
    generalize B.placements i = b at *
    cases a; cases b
    cases k
    rfl
  have u : A.fiber = B.fiber := by
    funext c
    let a i := (t i).exists_regularTangle.some.toColoredTangle
    refine Insertion.insertionSample_ext (by rw [A.placements_eq, B.placements_eq, ee])
      (fun i => (a i).fiber c) ?_
    apply DecoratedTangle.unphased_ext
    apply tangle_ext
    change A.fill a c = B.fill a c
    funext y
    rcases A.orOuter y with r | ⟨i,x,rfl⟩
    · rw [A.exterior a c r, B.exterior a c (ee ▸ r), w]
    · exact (A.localDiffeoAt i x).cancel.mp (by rw [A.see, ee, B.see])
  cases A; cases B; congr

lemma AdmissibleOp.ext {A B : AdmissibleOp t s} (h : A.toColoredOp = B.toColoredOp) : A = B := by
  cases A; cases B; congr

lemma RegularOp.ext {A B : RegularOp t s} (h : A.toAdmissibleOp = B.toAdmissibleOp) : A = B := by
  cases A; cases B; congr

structure ColoredOp.Paste (A : ColoredOp t s) (w : ∀ i, Profile (L i)) (v : Profile M) :
    Prop where
  out (c) : EqOn (v c) (A.profile c) (Exterior A.placements)
  read (i c) : pullFrame (Inner (L i)) (A.placements i).f (v c) = w i c

namespace ColoredOp
variable (A : ColoredOp t s) (w : ∀ i, Profile (L i))

private def palette : InteriorPlacements L M :=
  ⟨A.placements, by rw [← A.placements_eq 0]; exact (A.fiber 0).disjoint_ranges, 1⟩

def paste : Profile M :=
  fun c => (A.palette.glueFields (fun i => makeField (w i c) 1) (makeField (A.profile c) 1)).frame

lemma pasted : A.Paste w (A.paste w) where
  out _ _ h := congrArg Fiber.frame ((A.palette.extendsFields _ _).2 h)
  read i _ := congrArg Field.frame ((A.palette.extendsFields _ _).1 i)

lemma pasted_out (c) {y} (hy : y ∈ Exterior A.placements) :
    A.paste w c y = A.profile c y := (A.pasted w).out c hy

lemma pasted_read (i c) :
    pullFrame (Inner (L i)) (A.placements i).f (A.paste w c) = w i c :=
  (A.pasted w).read i c

lemma Paste.unique {v} (h : A.Paste w v) : v = A.paste w :=
  funext fun c => GaugedPlacements.frame_unique (A := A.palette)
    (fun i => (h.read i c).trans (A.pasted_read w i c).symm)
    (fun _ e => (h.out _ e).trans (A.pasted_out w _ e).symm)

lemma pasted_supp (i c x) :
    A.paste w c ((A.placements i).f x) ≠ 0 ↔ w i c x ≠ 0 :=
  ((A.localDiffeoAt i x).same (congrFun (A.pasted_read w i c) x)).symm

lemma pasted_zero (c) (hv : A.profile c = 0) (hw : ∀ i, w i c = 0) : A.paste w c = 0 := by
  funext y
  rcases A.orOuter y with h | ⟨i,x,rfl⟩
  · rw [A.pasted_out w c h, hv]
  exact not_not.mp <| (A.pasted_supp w i c x).not.mpr (fun nz => nz (congrFun (hw i) x))

lemma pasted_disjointWeights (h : DisjointWeights A.profile) (k : ∀ i, DisjointWeights (w i)) :
    DisjointWeights (A.paste w) := by
  intro c d y
  rcases A.orOuter y with r | ⟨i,x,rfl⟩
  · rw [A.pasted_out w c r, A.pasted_out w d r]
    exact h c d _
  rw [A.pasted_supp, A.pasted_supp]; exact k i c d _

end ColoredOp

section sub
variable {J : I → Type} {K : Type} {R : K → Manifold.Collars.CollaredPiece 2}
  {r : ∀ i, J i → K}
variable (A : ColoredOp t s) (u : ∀ k, WeightedTangle.Site (R k)) (hr : InputPartition r)
  (B : ∀ i, ColoredOp (fun j => u (r i j)) (t i))

def Nested (e : Slots R M) :=
  ∀ i j x, (e (r i j)).f x = (A.placements i).f (((B i).placements j).f x)

namespace Nested
variable {A u B} {e : Slots R M}
include hr

lemma exterior_outer (g : Nested A u B e) : Exterior A.placements ⊆ Exterior e := by
  intro x hx h
  obtain ⟨k, y, rfl⟩ := mem_iUnion.mp h
  obtain ⟨⟨i, j⟩, rfl⟩ := hr.2 k
  exact hx (mem_iUnion.mpr ⟨i, _, (g i j y).symm⟩)

lemma exterior_iff (g : Nested A u B e) {i x} :
    (A.placements i).f x ∈ Exterior e ↔ x ∈ Exterior (B i).placements := by
  apply not_congr
  simp only [mem_iUnion, mem_range]
  constructor
  · rintro ⟨k, y, h⟩
    obtain ⟨⟨i', j⟩, rfl⟩ := hr.2 k
    change (e (r i' j)).f y = _ at h
    rw [g] at h
    have d : i = i' := by_contra fun d => A.distinct d x ⟨_, h⟩
    subst i'
    exact ⟨j, y, (A.placements i).inj h⟩
  · rintro ⟨j, y, rfl⟩; exact ⟨_, y, g i j _⟩

lemma handle (g : Nested A u B e) (c) (x : ∀ k, DecoratedTangle ((u k).fiber c)) :
    (Exterior e).indicator (frame (((A.fiber c).insert
      (fun i => ((B i).fiber c).insert (fun j => x (r i j)))))) =
    A.paste (fun i => (B i).profile) c := by
  funext y
  rcases A.orOuter y with h | ⟨i,z,rfl⟩
  · rw [indicator_of_mem (g.exterior_outer hr h), A.pasted_out _ _ h]
    exact (indicator_of_mem h _).symm.trans (congrFun (A.out c _) y)
  apply (A.localDiffeoAt i z).cancel.mp
  rw [A.pasted_read]
  rw [← (B i).out c (fun j => x (r i j))]
  by_cases p : z ∈ Exterior (B i).placements
  · rw [indicator_of_mem p,
        pullFrame_mono (indicator_of_mem ((g.exterior_iff hr).mpr p) _),
        ← A.placements_eq c]
    exact congrFun (congrArg Field.frame ((A.fiber c).pull_insert _ i)) _
  · rw [indicator_of_notMem p]
    exact pullFrame_mono (b' := 0)
      (indicator_of_notMem ((g.exterior_iff hr).not.mpr p) _)

end Nested

private def substitutedFiber (c) : Insertion (fun k => (u k).fiber c) (s.fiber c) :=
  (A.fiber c).subst (fun k => (u k).fiber c) hr (fun i => (B i).fiber c)

private lemma leg_e (c i j) :
    (substitutedFiber A u hr B c).placements (r i j) = ((B i).placements j).comp
      (A.placements i) := by
  unfold substitutedFiber
  rw [Insertion.placements_subst, A.placements_eq, (B i).placements_eq]

def ColoredOp.graft [Finite I] : ColoredOp u s where
  placements := (substitutedFiber A u hr B 0).placements
  fiber := substitutedFiber A u hr B
  placements_eq c := by
    funext k
    obtain ⟨⟨i, j⟩, rfl⟩ := hr.2 k
    exact (leg_e A u hr B c i j).trans (leg_e A u hr B 0 i j).symm
  profile := A.paste (fun i => (B i).profile)
  out c x := Nested.handle hr (by intro i j x; rw [leg_e]; rfl) c x
  finiteWeights := by
    change ∀ᶠ c in cofinite, A.paste _ c = 0
    filter_upwards [eventually_zero A.finiteWeights,
      eventually_all.mpr (fun i => eventually_zero (B i).finiteWeights)]
      with c h k using A.pasted_zero _ _ h k
  nondegenerateInputs k := by
    obtain ⟨⟨i, j⟩, rfl⟩ := hr.2 k
    rcases (B i).nondegenerateInputs j with d | ⟨d,g⟩
    · exact .inl d
    obtain ⟨m, t⟩ := (A.nondegenerateInputs i).resolve_left (fun h => d.false h.some)
    right
    have (i' : I) : Subsingleton (J i') := (t.elim i i') ▸ g
    have : Subsingleton ((k : I) × J k) := ⟨by
      rintro ⟨i, j⟩ ⟨k, l⟩
      cases t.elim i k; cases Subsingleton.elim j l; rfl⟩
    exact ⟨m, hr.2.subsingleton⟩

namespace ColoredOp

lemma nested [Finite I] : Nested A u B (A.graft u hr B).placements :=
  fun i j x => congrArg (fun p => p.f x) (leg_e A u hr B 0 i j)

lemma read_graft [Finite I] (i c) :
    pullFrame (Inner (L i)) (A.placements i).f ((A.graft u hr B).profile c) = (B i).profile c :=
  A.pasted_read ..

lemma graft_fill [Finite I] [∀ i, Finite (J i)]
    (x : ∀ k, ColoredTangle (u k)) :
    (A.graft u hr B).fill x =
      A.fill (fun i => (B i).regularOp (fun j => x (r i j))) := rfl

end ColoredOp

namespace Graft

variable [Finite I]
variable {s : P → WeightedTangle.Site M} {t : P → ∀ i, WeightedTangle.Site (L i)}
  {u : P → ∀ k, WeightedTangle.Site (R k)}
  {A : ∀ p, ColoredOp (t p) (s p)}
  {B : ∀ p i, ColoredOp (fun j => u p (r i j)) (t p i)}

variable (a : ColoredOpPlot A) (b : ∀ i, ColoredOpPlot (fun p => B p i))

local notation "D" => fun p => ColoredOp.graft (A p) (u p) hr (B p)
local notation "BP" i:max => fun p => B p i

variable {p : P} {f : P → PortCoordinates → M.inside.X} {c : ℝ}

lemma relay {i u₀ j v dir} (s₀ : AtInput A p f c dir i u₀)
    (k : carries (BP i) p j v u₀) :
    AtInput (D) p f c dir (r i j) v :=
  ⟨k.1.trans s₀.1, k.2.1.trans s₀.2.1, (s₀.2.2.and k.2.2).mono fun _ ⟨y, z⟩ =>
    (((A _).nested _ hr _ i j _).trans (congrArg _ z)).trans y⟩

include a b hr

omit a [Finite I] in
lemma dom (k) : SitePlot (fun p => u p k) := by
  obtain ⟨⟨i, j⟩, rfl⟩ := hr.2 k
  exact (b i).dom j

variable [∀ i, Finite (J i)]

lemma outside (m : Seam A p f c) : Seam (D) p f c where
  plot := m.plot
  localDiffeoAt := m.localDiffeoAt
  cut := m.cut.mono fun _ h => ((A _).nested _ hr _).exterior_outer hr h
  through := by
    choose x hx using fun k => (dom hr b k).realizable
    have k := m.resolvedTangle a (a := fun p i => (B p i).regularOp
      (fun j => (x (r i j) p).toColoredTangle)) (fun i => (b i).regularOp (fun j => hx _))
    filter_upwards [k] with y ky
    intro rim d
    rw [pullFrame_mono ((D) y.1 |>.exterior (fun k => (x k y.1).toColoredTangle) d rim).symm,
      ColoredOp.graft_fill]
    exact ky d
  sides dir := by
    rcases m.sides dir with h | ⟨i,z,rn,k⟩
    · left
      exact h.mono fun _ h => ((A _).nested _ hr _).exterior_outer hr h
    rcases ((b i).clear p).output z rn with h | ⟨j,v,rv,g⟩
    · left
      refine (k.2.2.and h).mono fun _ ⟨e, l⟩ => ?_
      rw [← e]
      exact (((A _).nested _ hr _).exterior_iff hr).mpr l
    · exact .inr ⟨_, _, rv, relay hr k g⟩

variable {i : I} {g : P → PortCoordinates → (L i).inside.X}

omit a b [∀ i, Finite (J i)] in
lemma bring {j z dir} (s₀ : AtInput (BP i) p g c dir j z) :
    AtInput (D) p (fun q => ((A q).placements i).f ∘ g q) c dir (r i j) z :=
  ⟨s₀.1, s₀.2.1, s₀.2.2.mono fun _ y =>
    ((A _).nested _ hr _ i j _).trans (congrArg _ y)⟩

omit b [∀ i, Finite (J i)] in
lemma inside (m : Seam (BP i) p g c) :
    Seam (D) p (fun q => ((A q).placements i).f ∘ g q) c where
  plot := (a.slot i p _).comp m.plot
  localDiffeoAt := followed m.localDiffeoAt ((A p).localDiffeoAt _ _)
  cut := m.cut.mono fun _ h => (((A _).nested _ hr _).exterior_iff hr).mpr h
  through := by
    filter_upwards [m.through, m.plot.smoothGerm] with y k sy
    intro rim d
    rw [← sy.pullFrame_comp ((A y.1).localDiffeoAt i _).smoothAt, ColoredOp.read_graft]
    exact k ((((A _).nested _ hr _).exterior_iff hr).mp rim) d
  sides dir := by
    rcases m.sides dir with h | ⟨j,v,rv,k⟩
    · left
      exact h.mono fun _ h => (((A _).nested _ hr _).exterior_iff hr).mpr h
    · exact .inr ⟨_, _, rv, bring hr k⟩

omit a b [∀ i, Finite (J i)] in
lemma carry {j v w z}
    (h : carries (BP i) p j v w) (k : carries A p i w z) :
    carries (D) p (r i j) v z :=
  ⟨h.1.trans k.1, h.2.1.trans k.2.1, (h.2.2.and k.2.2).mono fun _ ⟨y, z⟩ =>
    (((A _).nested _ hr _ i j _).trans (congrArg _ y)).trans z⟩

lemma clear : MatchedPorts (D) p where
  input k z rz := by
    obtain ⟨⟨i, j⟩, rfl⟩ := hr.2 k
    rcases ((b i).clear p).input j z rz with ⟨v,rv,n⟩ | ⟨f,m,k⟩
    · rcases (a.clear p).input i v rv with ⟨w,rw,k⟩ | ⟨f,m,k⟩
      · exact .inl ⟨_, rw, carry hr n k⟩
      · right
        rw [n.1, n.2.1]
        exact ⟨f, outside hr a b m, relay hr k n⟩
    · exact .inr ⟨_, inside hr a m, bring hr k⟩
  output v rv := by
    rcases (a.clear p).output v rv with h | ⟨i,w,rw,n⟩
    · exact .inl (h.mono fun _ h => ((A _).nested _ hr _).exterior_outer hr h)
    rcases ((b i).clear p).output w rw with h | ⟨j,z,rz,g⟩
    · left
      filter_upwards [h, n.2.2] with y hy e
      rw [← e]
      exact (((A _).nested _ hr _).exterior_iff hr).mpr hy
    · exact .inr ⟨_, _, rz, carry hr g n⟩
  free_or_seam c y hc hy := by
    change (A p).paste _ c y ≠ 0 at hy
    rcases (A p).orOuter y with r | ⟨i,x,rfl⟩
    · rw [ColoredOp.pasted_out _ _ _ r] at hy
      rcases (a.clear p).free_or_seam c y hc hy with h | ⟨g,m,e⟩
      · exact .inl (h.mono fun _ h => ((A _).nested _ hr _).exterior_outer hr h)
      · exact .inr ⟨_, outside hr a b m, e⟩
    · rw [ColoredOp.pasted_supp] at hy
      rcases ((b i).clear p).free_or_seam c x hc hy with h | ⟨g,m,e⟩
      · left
        exact (a.slot i p x).lift ((A p).localDiffeoAt ..) (h.mono fun _ h =>
          (((A _).nested _ hr _).exterior_iff hr).mpr h)
      · exact .inr ⟨_, inside hr a m, congrArg _ e⟩

end Graft

variable [Finite I] [∀ i, Finite (J i)]
variable {s : P → WeightedTangle.Site M} {t : P → ∀ i, WeightedTangle.Site (L i)}
  {u : P → ∀ k, WeightedTangle.Site (R k)}

lemma ColoredOpPlot.graft {A : ∀ p, ColoredOp (t p) (s p)}
    {B : ∀ p i, ColoredOp (fun j => u p (r i j)) (t p i)}
    (a : ColoredOpPlot A) (b : ∀ i, ColoredOpPlot (fun p => B p i)) :
    ColoredOpPlot (fun p => (A p).graft (u p) hr (B p)) where
  dom k := Graft.dom hr b k
  cod := a.cod
  fiber c := (a.fiber c).subst (fun p k => (u p k).fiber c) hr (fun p i => (B p i).fiber c) (fun i => (b i).fiber c)
  clear _ := Graft.clear hr a b
  uniformlyFiniteWeights := by
    change ∀ᶠ c in cofinite, (fun p => (A p).paste _ c) = 0
    filter_upwards [a.uniformlyFiniteWeights.zero, eventually_all.mpr
        (fun i => (b i).uniformlyFiniteWeights.zero)]
      with c h k
    exact funext fun p => (A p).pasted_zero _ _ (h p) (fun i => k i p)

section points

variable {s : WeightedTangle.Site M} {t : ∀ i, WeightedTangle.Site (L i)}

def AdmissibleOp.graft (A : AdmissibleOp t s) (u : ∀ k, WeightedTangle.Site (R k))
    (hr : InputPartition r)
    (B : ∀ i, AdmissibleOp (fun j => u (r i j)) (t i)) :
    AdmissibleOp u s where
  toColoredOp := A.toColoredOp.graft u hr (fun i => (B i).toColoredOp)
  clear :=
    (ColoredOpPlot.graft (P := Topology.Prism.unit) (u := fun _ => u) (B := fun _ i => (B i).toColoredOp)
      hr (AdmissibleOpPlot.const A) (fun i => AdmissibleOpPlot.const (B i))).clear _

def RegularOp.graft (A : RegularOp t s) (u : ∀ k, WeightedTangle.Site (R k)) (hr : InputPartition r)
    (B : ∀ i, RegularOp (fun j => u (r i j)) (t i)) :
    RegularOp u s where
  toAdmissibleOp := A.toAdmissibleOp.graft u hr (fun i => (B i).toAdmissibleOp)
  disjointWeights := A.pasted_disjointWeights (fun i => (B i).profile) A.disjointWeights (fun i => (B i).disjointWeights)

end points

lemma AdmissibleOpPlot.graft {A : ∀ p, AdmissibleOp (t p) (s p)}
    {B : ∀ p i, AdmissibleOp (fun j => u p (r i j)) (t p i)}
    (a : AdmissibleOpPlot A) (b : ∀ i, AdmissibleOpPlot (fun p => B p i)) :
    AdmissibleOpPlot (fun p => (A p).graft (u p) hr (B p)) :=
  ColoredOpPlot.graft hr a b

lemma RegularOpPlot.graft {A : ∀ p, RegularOp (t p) (s p)}
    {B : ∀ p i, RegularOp (fun j => u p (r i j)) (t p i)}
    (a : RegularOpPlot A) (b : ∀ i, RegularOpPlot (fun p => B p i)) :
    RegularOpPlot (fun p => (A p).graft (u p) hr (B p)) :=
  AdmissibleOpPlot.graft hr a b

end sub

section Null
variable [IsEmpty I]
variable (t)

lemma all_exterior (e : Slots L M) (x) : x ∈ Exterior e :=
  fun h => by obtain ⟨i,_⟩ := mem_iUnion.mp h; exact isEmptyElim i

lemma MatchedPorts.null {s : P → WeightedTangle.Site M} {t : P → ∀ i, WeightedTangle.Site (L i)}
    {A : ∀ p, ColoredOp (t p) (s p)} {p} : MatchedPorts A p where
  input i := isEmptyElim i
  output _ _ := .inl (.of_forall fun _ => all_exterior _ _)
  free_or_seam _ _ _ _ := .inl (.of_forall fun _ => all_exterior _ _)

def AdmissibleOp.null (x : ColoredTangle s) : AdmissibleOp t s where
  placements i := isEmptyElim i
  fiber c := Insertion.null _ (x.fiber c)
  placements_eq _ := funext fun i => isEmptyElim i
  profile := x.profile
  out _ _ := funext fun _ => indicator_of_mem (all_exterior _ _) _
  finiteWeights := x.finiteWeights
  nondegenerateInputs i := isEmptyElim i
  clear := .null

def RegularOp.null (x : RegularTangle s) : RegularOp t s :=
  ⟨AdmissibleOp.null _ x.toColoredTangle, x.disjointWeights⟩

variable {s : P → WeightedTangle.Site M} (t : P → ∀ i, WeightedTangle.Site (L i))

lemma AdmissibleOpPlot.null {x : ∀ p, ColoredTangle (s p)} (a : SitePlot s)
    (h : ColoredTanglePlot x) :
    AdmissibleOpPlot (fun p => AdmissibleOp.null (t p) (x p)) where
  dom i := isEmptyElim i
  cod := a
  fiber c := .null _ (h.1 c)
  clear _ := .null
  uniformlyFiniteWeights := h.2

lemma RegularOpPlot.null {x : ∀ p, RegularTangle (s p)} (a : SitePlot s) (h : RegularTanglePlot x) :
    RegularOpPlot (fun p => RegularOp.null (t p) (x p)) :=
  AdmissibleOpPlot.null t a h

end Null

variable [Subsingleton I]

lemma DisjointWeights.zero {X V : Type} [AddCommMonoid V] : DisjointWeights (0 : ℝ → X → V) :=
  fun _ _ _ h => (h rfl).elim

def ColoredOp.var (t : ∀ i, WeightedTangle.Site (L i)) (i : I) : ColoredOp t (t i) where
  fiber c := Insertion.unit _ i
  placements := (Insertion.unit (fun i => (t i).fiber 0) i).placements
  placements_eq _ := rfl
  profile := 0
  out c x := by
    funext y
    rw [indicator_of_notMem]; rfl
    exact fun h => h (mem_iUnion.mpr ⟨i, y, rfl⟩)
  finiteWeights := by
    change ∀ᶠ c in cofinite, (0 : Profile _ ) c = 0
    exact .of_forall fun _ => rfl
  nondegenerateInputs j := by
    cases Subsingleton.elim i j
    rcases isEmpty_or_nonempty (L i).inside.X with a|a
    · exact .inr ⟨a, inferInstance⟩
    exact .inl a

lemma var_eq (i : I) (x) :
    ((ColoredOp.var t i).placements i).f x = x := rfl

lemma MatchedPorts.var {t : P → ∀ i, WeightedTangle.Site (L i)} (i : I) (p : P) :
    MatchedPorts (fun p => ColoredOp.var (t p) i) p where
  input j z h := by
    cases Subsingleton.elim i j
    exact .inl ⟨z, h, rfl, rfl, .of_forall fun _ => var_eq _ _⟩
  output z h := .inr ⟨i, z, h, rfl, rfl, .of_forall fun _ => var_eq _ _⟩
  free_or_seam _ _ _ k := (k rfl).elim

def AdmissibleOp.var (t : ∀ i, WeightedTangle.Site (L i)) (i : I) : AdmissibleOp t (t i) :=
  ⟨ColoredOp.var t i, .var i _⟩

def RegularOp.var (t : ∀ i, WeightedTangle.Site (L i)) (i : I) : RegularOp t (t i) :=
  ⟨AdmissibleOp.var t i, DisjointWeights.zero⟩

lemma AdmissibleOpPlot.var {t : P → ∀ i, WeightedTangle.Site (L i)} (i : I)
    (a : SitePlot (fun p => t p i)) :
    AdmissibleOpPlot (fun p => AdmissibleOp.var (t p) i) where
  dom j := Subsingleton.elim i j ▸ a
  cod := a
  fiber c := .unit i (a.fiber c)
  uniformlyFiniteWeights := FiniteWeights.const (ColoredOp.var (t P.point) i).finiteWeights P
  clear := MatchedPorts.var i

end

end OAI.Geometry.Skein.WeightedTangle
