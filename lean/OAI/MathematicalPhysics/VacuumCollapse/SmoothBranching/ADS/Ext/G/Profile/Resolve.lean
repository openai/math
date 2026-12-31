module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Profile.Slice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Mono.API

/-!
# Linear solvers on profiles

`ResolveTheory` provides solutions, with estimates, directly in angular
profiles. These are the tools for solving projected nonlinear equations.
The Fourier analysis of the clock masks (including restoration of support)
happens inside this linear result.

* **Certificates** match the angular system to single-mode tests.
  All possible harmonics are tested together. The tests need only hold
  where the profile rules allow this harmonic.
* **Bulk**: solve independently on each high signal.
* **Collar**: solve a full Cauchy problem with boundary condition
  coupling the two legs. Also provides mixed-sector estimates without
  boundary condition.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Profile

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped RealArith

open ZoomCalc
open scoped FastAdd

open AxK Mono
open scoped Matrix

section
variable [Zoom]

variable {I I₀ X X₀ Y Y₀ : Type}

/-! ## Tests on the canvas -/

/-- Parameters plus frequency tokens. Support is given by the mode permissions. -/
def canvas (P : Pad I) (M : Mesh X) (a : I → Prism X) (s : Signal) :
    Desk (I × Token) X where
  P := P.prod tokens
  M := M
  W := {t | Hello s (a t.1.1) t.1.2.1 t.2}

/-- Further restriction of support: silent in N. -/
def mute (D : Desk I X) (N : Set X) : Desk I X :=
  { D with W := {t | t ∈ D.W ∧ t.2 ∉ N} }

variable [Reps I I₀]

/-- Corrected phase differs from the chime by a regular multiplier. -/
def Shift [Reps X X₀] [Arcs X] (D : Desk (I × Token) X) (a : I → Prism X)
    (φ : I × Token → X → K) : Prop :=
  D.Has 0 (fun t x => KC.wave (φ t x - chime (a t.1) t.2 x))

/-- Optical certificate. -/
def Rings (P : Pad I) (M : Mesh (TS K)) (a : I → Prism (TS K))
    (s : Signal) (V : TS K → TS K) : Prop :=
  let D := canvas P M a s
  ∃ φ μ d, Shift D a φ ∧ Optical D (fun _ => V) φ μ d

/-- Exterior certificate, compact metric phase tests.
The single-mode solver can be used in either a mixed or pure case.
For pure waves the support region must keep whole transport lines
(until they meet the silence region, when imposed). -/
def Resounds (P : Pad I) (E : Exterior) (a : I → Prism (KV 4))
    (s : Signal) (T : KV 4 → KV 4) : Prop :=
  let D := canvas P E.sea a s
  ∃ φ μ θ, Shift D a φ ∧ Slice D θ (fun _ => T) ∧
    ((∃ ρ Δ, Mixed D E.inverse φ μ θ ρ Δ) ∨
     (∃ Δ t l, Mono.Pure D E.inverse φ μ θ Δ ∧ Leading D E t l θ ∧
         ∀ h ∈ Set.Icc (0.2:K) 2, Curtain (mute D (Foam h)) E t l))

/-- Collar certificate, covering all high signals. For a pure plus signal,
the bounce test handles it and the paired minus signal. -/
structure Canon (P : Pad I) (r : ℝ) (a : I → Prism (KV 4))
    (g : KV 4 → Sq 4 K) : Prop where
  mixed (s : Signal) : s.both →
    let D := canvas P (Mesh.wall r Yard) a s
    ∃ φ μ θ ρ Δ, Shift D a φ ∧ Mixed D (fun _ => g) φ μ θ ρ Δ
  pure (j : Layer) : j ≠ .low →
    let D := canvas P (Mesh.wall r Yard) a (.solo true j)
    ∃ φ μ θ Δ, Shift D a (φ true) ∧ Shift D (fun i => (a i).swap) (φ false) ∧
      Bounce D (fun _ => g) φ μ θ Δ

/-! ## Resolvers -/

/-- Coarse loss allowed for the resolvers. -/
scoped notation "lossG" => (10^50 : ℝ)

section

variable [Reps X X₀] [Arcs X]
  [AddCommGroup Y] [Module K Y] [Prices Y] [Arcs Y] [Cart Y] [Reps Y Y₀]

/-- Confined to a signal, vanishing in N. -/
structure Along (M : Mesh X) (s : Signal) (N : Set X) (f : Ang → X → Y) : Prop where
  pure : PureOn s f M.s
  silent : ∀ θ, ∀ x ∈ M.s, x ∈ N → f θ x = 0

/-- Bulk solution key for one signal, with optional region of silence.
Solves for whole families and bounds at any one parameter.
We also record forward properties even without signal or silence condition. -/
structure BulkKeyAt (d : ℝ) (P : Pad I) (M : Mesh X) (a : I → Prism X)
    (s : Signal) (N : Set X) (L : (X → Y) → X → Y) : Prop where
  solve {p f} : Stitch P M a p f → (∀ i ∈ P.s, Along M s N (f i)) →
    ∃ h, Stitch P M a (p-d) h ∧ (∀ i ∈ P.s, Along M s N (h i)) ∧
      ∀ i ∈ P.s, ∀ θ, ∀ x ∈ M.s, L (h i θ) x = f i θ x
  bound {i} : i ∈ P.s → ∀ {q h}, Pat M (a i) q h → Along M s N h →
    ∀ {p}, (∀ θ, ∀ x ∈ M.s, Price p (L (h θ) x)) →
    ∀ θ, ∀ x ∈ M.s, Price (p-d) (h θ x)
  stitch {p h} : Stitch P M a p h →
    Stitch P M a (p-d) (fun i θ => L (h i θ))
  comm {i} : i ∈ P.s → ∀ {p h}, Pat M (a i) p h →
    ∀ t θ, ∀ x ∈ M.s,
      L (sectionOf t h θ) x = sectionOf t (fun ρ => L (h ρ)) θ x

abbrev BulkKey (P : Pad I) (M : Mesh X) (a : I → Prism X)
    (s : Signal) (N : Set X) (L : (X → Y) → X → Y) :=
  BulkKeyAt lossG P M a s N L

/-- Wall Cauchy problem, all signals together.
The prescribed trace is data on the collapsed angles, imposed at the
wall. Mixed sectors of an unknown can be bounded even without
boundary condition. -/
structure WallKey (P : Pad I) (M : Mesh (KV 4)) (a : I → Prism (KV 4))
    (L : (KV 4 → Y) → KV 4 → Y) : Prop where
  solve {p f} : Stitch P M a p f →
    ∀ {t}, Stitch P M (fun i => (a i).wall atWall) p t →
    ∃ h, Stitch P M a (p-lossG) h ∧
      (∀ i ∈ P.s, ∀ θ, ∀ x ∈ M.s, L (h i θ) x = f i θ x) ∧
      ∀ i ∈ P.s, ∀ θ, ∀ x ∈ M.s, z x = 0 →
        Cache.traceZ (h i (double θ)) x = t i θ x
  bound {i} : i ∈ P.s → ∀ {q h}, Pat M (a i) q h →
    ∀ {p}, (∀ θ, ∀ x ∈ M.s, Price p (L (h θ) x)) →
    (∀ θ, ∀ x ∈ M.s, z x = 0 → Price p (Cache.traceZ (h (double θ)) x)) →
    ∀ θ, ∀ x ∈ M.s, Price (p-lossG) (h θ x)
  mixed_section {i} : i ∈ P.s → ∀ {q h}, Pat M (a i) q h →
    ∀ {p}, (∀ θ, ∀ x ∈ M.s, Price p (L (h θ) x)) →
    ∀ s : Signal, s.both →
    ∀ θ, ∀ x ∈ M.s, Price (p-lossG) (sectionOf s h θ x)

end

/-- Wave-system coefficient assumptions for the collar. -/
structure WallBounds [Bins Y] (M : Mesh (KV 4)) (b : ℝ) (l : Coeff Y) : Prop where
  symm : ∀ x ∈ M.s, (l.g x).IsSymm
  normal : ∀ x ∈ M.s, Low 0 (dr x ⬝ᵥ (l.g x *ᵥ dr x))
  g : Fringe M.pad 0 l.g
  j (i u v) : Fringe M.pad (-b) (l.j i u v)
  k (u v) : Fringe M.pad (-2*b) (l.k u v)

/-- A trivial prism allowing no angular dependence. This lets us use
the collar resolver even for a soft Cauchy problem. -/
def Prism.blank : Prism X where
  lit _ := ∅
  hosting _ := ∅
  mask _ _ := ∅
  locks _ _ := ∅
  C _ _ := 0
  Ψ _ _ := 0
  ink _ _ _ := 0
  paint _ _ _ := 0

end

/-- Angular linear resolvers. -/
class ResolveTheory : Prop where
  opt [Zoom] {I I₀ : Type} [Reps I I₀] {P : Pad I} {M : Mesh (TS K)}
      {a s V} :
    Sound P M a →
    M.cost ≤ wallFee →
    Fringe M.pad (-100 * σG) V →
    Rings P M a s V →
    BulkKey P M a s ∅ (Opt V)
  rack [Zoom] {I I₀ : Type} [Reps I I₀] {P : Pad I} {E : Exterior}
      {a s T} :
    E.Ready →
    Sound P E.sea a →
    Fringe E.sea.pad (-100 * σG) T →
    Resounds P E a s T →
    BulkKey P E.sea a s ∅ (Waves.Rack E.physical (colorV T))
  aug [Zoom] {I I₀ : Type} [Reps I I₀] {P : Pad I} {E : Exterior}
      {a s T} :
    E.Ready →
    Sound P E.sea a →
    Fringe E.sea.pad (-100 * σG) T →
    Resounds P E a s T →
    ∀ {h}, h ∈ Set.Icc (0.2:K) 2 →
    BulkKey P E.sea a s (Foam h) (Waves.Aug E.physical (colorV T))
  collar [Zoom] {I I₀ Y Y₀ : Type} [Reps I I₀]
      [AddCommGroup Y] [Module K Y] [Module KC Y] [IsScalarTower K KC Y]
      [Prices Y] [Arcs Y] [Cart Y]
      [Reps Y Y₀] [AddCommGroup Y₀] [Module ℝ Y₀] [RepsCart Y Y₀]
      [Bins Y] [Binned Y] [Racked Y]
      {P : Pad I} {M : Mesh (KV 4)} {a r c b} {l : Coeff Y} :
    M = Mesh.cord r c (YardAt c) →
    r ∈ Set.Ioo 0 c →
    c ≤ wallFee →
    Sound P M a →
    Mirror P M a atWall →
    b ∈ Set.Ioo 0 c →
    WallBounds M b l →
    (a = (fun _ => .blank) ∨ (c = wallFee ∧ b = 3*σG ∧ Canon P r a l.g)) →
    WallKey P M a l.yy

/-! ## Certificate operations -/

variable [Zoom] {I I₀ X X₀ Y Y₀ : Type}
variable [Reps I I₀] {P : Pad I} {s : Signal}

section

variable {J J₀ : Type} [Reps J J₀] {Q : Pad J} {j : J → I}

abbrev mapToken (j : J → I) (t : J × Token) := (j t.1, t.2)

theorem canvas_reindex {M : Mesh X} {a} (h : Q.Map P j) :
    (canvas Q M (fun i => a (j i)) s).Pull (canvas P M a s) (mapToken j) where
  pad := (h.comp .left).pair .right
  mesh := le_rfl
  window _ _ _ _ := id
  reg _ hi := ⟨⟨h.maps hi.1.1, hi.1.2⟩, trivial⟩

theorem Shift.pull [Reps X X₀] [Arcs X]
    {D : Desk (I × Token) X} {F : Desk (J × Token) X}
    {a φ} (h : Shift D a φ) (k : F.Pull D (mapToken j)) :
    Shift F (fun i => a (j i)) (fun t => φ (mapToken j t)) :=
  k.has h

theorem mute_pull {F : Desk J X} {D : Desk I X} (k : F.Pull D j) (N : Set X) :
    (mute F N).Pull (mute D N) j where
  pad := k.pad
  mesh := k.mesh
  window i hi x hx h := ⟨k.window i hi x hx h.1, h.2⟩
  reg := k.reg

theorem Rings.reindex {M a V} (r : Rings P M a s V) (h : Q.Map P j) :
    Rings Q M (fun i => a (j i)) s V := by
  obtain ⟨φ, μ, d, v, w⟩ := r
  have k := canvas_reindex (M := M) (a := a) (s := s) h
  exact ⟨_, _, _, v.pull k, w.pull k⟩

theorem Resounds.reindex {E a T} (r : Resounds P E a s T) (h : Q.Map P j) :
    Resounds Q E (fun i => a (j i)) s T := by
  obtain ⟨φ, μ, θ, v, w, d⟩ := r
  have k := canvas_reindex (M := E.sea) (a := a) (s := s) h
  refine ⟨_, fun t => μ (mapToken j t), _, v.pull k, w.pull k, ?_⟩
  rcases d with ⟨ρ, Δ, m⟩ | ⟨Δ, t, l, p, g, c⟩
  · exact .inl ⟨_, _, m.pull k⟩
  · exact .inr ⟨_, _, _, p.pull k, g.pull k, fun _ hw =>
      (c _ hw).pull (mute_pull k _) fun _ _ _ _ => id⟩

theorem Canon.reindex {r a g} (c : Canon P r a g) (h : Q.Map P j) :
    Canon Q r (fun i => a (j i)) g where
  mixed t ht := by
    obtain ⟨φ, μ, θ, ρ, Δ, v, m⟩ := c.mixed t ht
    have k := canvas_reindex (M := Mesh.wall r Yard) (a := a) (s := t) h
    exact ⟨_, _, _, _, _, v.pull k, m.pull k⟩
  pure l hl := by
    obtain ⟨φ, μ, θ, Δ, v, w, b⟩ := c.pure l hl
    have k := canvas_reindex (M := Mesh.wall r Yard) (a := a) (s := .solo true l) h
    exact ⟨fun s t => φ s (mapToken j t), _, _, _, v.pull k, w.pull k, b.pull k⟩

end

section

variable {D : Desk I (KV 4)} {g g' : I → KV 4 → Sq 4 K} (e : D.On fun i x => g i x = g' i x)
include e

omit [Reps I I₀] in
theorem square_congr {φ μ ρ Δ} (h : SquareLaw D g φ μ ρ Δ) :
    SquareLaw D g' φ μ ρ Δ := by
  intro i hi x hx hw
  rw [← e i hi.1 x hx hw]
  exact h i hi x hx hw

theorem mixed_congr {φ μ θ ρ Δ} (h : Mixed D g φ μ θ ρ Δ) :
    Mixed D g' φ μ θ ρ Δ :=
  { h with square := square_congr e h.square }

theorem bounce_congr {φ μ θ Δ} (b : Bounce D g φ μ θ Δ) :
    Bounce D g' φ μ θ Δ :=
  { b with
    pure := fun s => { b.pure s with square := square_congr e (b.pure s).square }
    cross := fun s =>
      { nonzero := by
          intro i hi x hx hw
          rw [← e i hi x hx hw]
          exact (b.cross s).nonzero i hi x hx hw
        has := (b.cross s).has.congr (fun _ ht => by
          simp only [Function.uncurry]
          rw [e _ ht.1.1 _ ht.1.2 ht.2]) } }

end

theorem Canon.congr_g {r a g g'} (c : Canon P r a g) (e : Set.EqOn g g' Yard) :
    Canon P r a g' where
  mixed s hs := by
    obtain ⟨φ, μ, θ, ρ, Δ, v, h⟩ := c.mixed s hs
    exact ⟨φ, μ, θ, ρ, Δ, v, mixed_congr (fun _ _ _ hx _ => e hx) h⟩
  pure l hl := by
    obtain ⟨φ, μ, θ, Δ, v, w, h⟩ := c.pure l hl
    exact ⟨φ, μ, θ, Δ, v, w, bounce_congr (fun _ _ _ hx _ => e hx) h⟩

/-! ## Blank and wall -/

section

variable [Reps X X₀] [Arcs X] {M : Mesh X}

theorem Sound.blank [Prices X] [Sub X] (u : M.Cozy) (c : M.cost ≤ 1) :
    Sound P M (fun _ => .blank) where
  cozy := u
  cost := c
  tuned _ _ :=
    { lit := fun _ _ _ _ _ => Iff.rfl
      hosting := fun _ _ _ _ _ => Iff.rfl
      disjoint := fun _ _ _ _ h => h.elim
      stable := fun _ _ _ _ _ _ => Iff.rfl
      repeat_mask := fun _ _ _ _ _ => Iff.rfl
      repeat_paint := fun _ _ _ _ _ _ => rfl
      ink := fun _ _ _ _ _ _ => rfl }
  rigid _ _ _ _ := rfl
  C _ := .zero
  psi _ := .zero
  paint _ := .zero

omit [Reps I I₀] in
theorem Mirror.blank {w} (u : M.pad.Map M.pad w)
    (v : ∀ x ∈ M.s, Set.MapsTo w (M.hood x) (M.hood (w x))) :
    Mirror P M (fun _ => .blank) w where
  map := u
  hood := v
  prism _ _ :=
    { lit := fun _ _ _ _ _ => Iff.rfl
      hosting := fun _ _ _ _ => Iff.rfl
      mask := fun _ _ _ => rfl
      locks := fun _ _ _ => rfl
      C := fun _ _ _ _ _ => rfl
      psi := fun _ _ _ _ => rfl
      paint := fun _ _ _ _ _ _ => rfl }

variable [AddCommGroup Y] [Module K Y] [Prices Y] [Arcs Y] [Reps Y Y₀]
  {a : I → Prism X} {p : ℝ} {f : I → Ang → X → Y}

theorem Stitch.blank_eq (h : Stitch P M (fun _ => .blank) p f)
    {i} (hi : i ∈ P.s) (θ ρ) {x} (hx : x ∈ M.s) :
    f i θ x = f i ρ x :=
  h.permission i hi x hx θ ρ
    { clk_eq := fun _ t => t.elim
      visitor_eq := fun _ t => t.elim
      lock := fun _ t => t.elim }

theorem Stitch.extract (h : Stitch P M a p f) {g : I → X → Y}
    (e : ∀ i ∈ P.s, ∀ θ, ∀ x ∈ M.s, f i θ x = g i x) :
    Fringe (P.prod M.pad) p (Function.uncurry g) :=
  (h.strip.comp (.pair .left (.pair (.const (b := 0) trivial) .right))).congr
    fun _ ht => e _ ht.1 _ _ ht.2

theorem Stitch.blank_fringe (h : Stitch P M (fun _ => .blank) p f) (θ) :
    Fringe (P.prod M.pad) p (fun t => f t.1 θ t.2) :=
  h.extract (fun _ hi _ _ => h.blank_eq hi _ θ)

theorem Stitch.retract_wall {w}
    (h : Stitch P M (fun i => (a i).wall w) p f)
    (u : M.pad.Map M.pad w) (e : ∀ x ∈ M.s, w (w x) = w x) :
    Stitch P M (fun i => (a i).wall w) p (fun i θ x => f i θ (w x)) :=
  (h.pull u).congr_prismAt (fun _ _ x hx => by
    simp only [Prism.wall, Prism.pull, Set.preimage, Set.mem_ofPred, e x hx])

end

variable [AddCommGroup Y] [Module K Y] [Prices Y] [Arcs Y] [Cart Y] [Reps Y Y₀]

theorem WallKey.mixed {M a} {L : (KV 4 → Y) → KV 4 → Y}
    (k : WallKey P M a L)
    {i} (hi : i ∈ P.s) {q f} (h : Pat M (a i) q f)
    (m : ∀ s : Signal, ¬ s.both → ∀ θ, ∀ x ∈ M.s, sectionOf s f θ x = 0)
    {p} (w : ∀ θ, ∀ x ∈ M.s, Price p (L (f θ) x)) :
    ∀ θ, ∀ x ∈ M.s, Price (p-lossG) (f θ x) := by
  intro θ x hx
  rw [← sum_sectionOf f, Finset.sum_apply, Finset.sum_apply]
  refine .sum fun s _ => ?_
  by_cases b : s.both
  · exact k.mixed_section hi h w s b θ x hx
  · rw [m s b θ x hx]
    exact .zero

variable [Theory] [ArcTheory] [AddCommGroup Y₀] [Module ℝ Y₀] [RepsCart Y Y₀] {p : ℝ}

/-- Spatial derivative in a variable direction. -/
theorem Stitch.diff_var [AddCommGroup X] [Module K X] [Prices X] [Arcs X] [Cart X]
    [Reps X X₀] [AddCommGroup X₀] [Module ℝ X₀] [RepsCart X X₀]
    {M : Mesh X} {f : I → Ang → X → Y} {a}
    (h : Stitch P M a p f) (u : Sound P M a)
    {v : I → Ang → X → X} {q} (hv : Stitch P M a q v) :
    Stitch P M a (p+q-ΛG) (fun i θ x => difZ (f i θ) x (v i θ x)) := by
  let := Fintype.ofFinite (Cart.Index X)
  rw [add_comm p, add_sub_assoc]
  have d : Stitch P M a (q + (p-ΛG)) (fun i θ x =>
      ∑ j, Cart.coord (v i θ x) j • difZ (f i θ) x (Cart.unit j)) :=
    .sum fun j _ => (hv.coord.apply j).smul (h.diff u (Cart.price_unit j))
  exact d.congr (fun _ hi θ _ hx => ((h.holAt u hi θ hx).difZ_eq_sum _).symm)

theorem Stitch.traceZ {f : I → Ang → KV 4 → Y} {M a}
    (h : Stitch P M a p f) (u : Sound P M a) (hd : Fringe M.pad 0 dr) :
    Stitch P M a (p-ΛG) (fun i θ => Cache.traceZ (f i θ)) := by
  refine (h.mono (by rarith : p - ΛG ≤ p)).pair ?_
  have t : Stitch P M a 0 (fun _ _ x => -dr x) := .soft hd.neg.right
  simpa only [add_zero] using h.diff_var u t

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Profile
