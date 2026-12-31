module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Profile.Prism
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.FringeBasic

/-!
# Angular profiles

`Stitch P M a p f` is our profile criterion. It tracks a family of
actual fields, depending on a parameter, angles, and spacetime (or
another space), in that order. These variables respect:

* a **pad** of parameters;
* a **mesh** on spacetime;
* a family of **prisms**, one for each parameter, specifying
  phases and supports (in terms of permissions for angular dependence).

The key regularity test is a fringe bound (with price `p`) *after*
stripping the phases. Other tests are period, permission, and hard
spectrum.

The field values at the angles are physical. Thus equations on
profiles use actual spacetime derivatives, **without** differentiating
in angles. The equations don't mention the prisms; the profile
constraints are on the fields, and the same equation can be used
across regimes.

`Sound` is an assumption on the family of prisms, used to justify the
calculus on these profiles. This file also develops some basic properties
which don't yet need the main calculus results.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Profile

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc
open scoped FastAdd

variable [Zoom]

/-- Mesh cost for angles (after stripping). -/
scoped notation "μG" => (1/1000 : ℝ)
/-- Coarse width cost of physical fields; also cost bound per
derivative. -/
scoped notation "ΛG" => (100 * HG)

/-! ## Basic objects -/

def Pin.cost : Pin → ℝ
  | .key .. | .visitor .. => 0
  | .clk .. | .tag .. => μG

/-- Mesh on (all) angles. Key and visitor angles have width cost zero. -/
def air : Mesh Ang where
  s := Set.univ
  hood θ := {ρ | ∀ i, High i.cost (ρ i - θ i)}
  cost := μG
  self _ i := by rw [sub_self]; exact .zero

abbrev clockMesh : Mesh K := Mesh.disc μG Set.univ

/-- Pad for mode tokens: can vary the dummy frequencies along arcs. -/
def tokens : Pad Token :=
  { (Pad.loose Set.univ).prod (Pad.whole Set.univ) with
    s := {u | Authorized u} }

/-- For specializing versions without parameters. -/
abbrev soloPad : Pad K := Pad.loose Set.univ

variable {I X B I₀ X₀ B₀ : Type} [Reps I I₀] [Reps X X₀] [Reps B B₀] [Arcs X]
    [AddCommGroup B] [Module K B] [Prices B] [Arcs B]

/-- The angular profile criterion. -/
structure Stitch (P : Pad I) (M : Mesh X) (a : I → Prism X)
    (p : ℝ) (f : I → Ang → X → B) : Prop where
  strip : Fringe (P.prod (air.pad.prod M.pad)) p
    (fun t => (a t.1).strip (f t.1) t.2.1 t.2.2)
  periodic : ∀ i ∈ P.s, ∀ x ∈ M.s, PeriodicZ (fun θ => f i θ x)
  permission : ∀ i ∈ P.s, ∀ x ∈ M.s, ∀ θ ρ,
    (a i).MatchHere x θ ρ → f i θ x = f i ρ x
  thin : ∀ i ∈ P.s, ∀ x ∈ M.s, Thin (fun θ => f i θ x)

/-- Criterion on a single profile, with no parameter. -/
abbrev Pat (M : Mesh X) (a : Prism X) (p : ℝ) (f : Ang → X → B) :=
  Stitch soloPad M (fun _ => a) p (fun _ => f)

/-- Stability and consistency of a prism on a mesh. -/
structure Prism.Tuned (a : Prism X) (M : Mesh X) : Prop where
  lit p : M.Sat (a.lit p)
  hosting l : M.Sat (a.hosting l)
  disjoint : ∀ p t m n, t ∈ a.mask p m → t ∈ a.mask p n → m = n
  stable p m : clockMesh.Sat (a.mask p m)
  repeat_mask : ∀ p m n, IntK n → ∀ t, (t+n ∈ a.mask p m ↔ t ∈ a.mask p m)
  repeat_paint : ∀ p n, IntK n → ∀ t, ∀ x ∈ M.s, a.paint p (t+n) x = a.paint p t x
  ink : ∀ p m t, t ∈ a.mask p m → ∀ x ∈ M.s, a.paint p t x = a.ink p m x

/-- A regular prism family over a good mesh and pad. The prism can
vary in the family (with joint lifting of all the phases), but is
constant along each parameter path. -/
structure Sound [Prices X] [Sub X] (P : Pad I) (M : Mesh X)
    (a : I → Prism X) : Prop where
  cozy : M.Cozy
  cost : M.cost ≤ 1
  tuned : ∀ i ∈ P.s, (a i).Tuned M
  rigid : ∀ ⦃g⦄, P.Path g → ∀ t ∈ delta, a (g t) = a (g 0)
  C p : Fringe (P.prod M.pad) (-3) (fun t => (a t.1).C p t.2)
  psi l : Fringe (P.prod M.pad) (-(3 * HG)) (fun t => (a t.1).Ψ l t.2)
  paint p : Fringe (P.prod (clockMesh.pad.prod M.pad)) (-3)
    (fun t => (a t.1).paint p t.2.1 t.2.2)

abbrev Prism.Good [Prices X] [Sub X] (a : Prism X) (M : Mesh X) :=
  Sound soloPad M (fun _ => a)

/-- Enlargement of profile class, on a possibly smaller mesh.
Mask sets can grow; locks can shrink. Ink phases may vary slowly. -/
structure Prism.Widens (a b : Prism X) (M : Mesh X) : Prop where
  lit : ∀ x ∈ M.s, ∀ p, x ∈ a.lit p → x ∈ b.lit p
  hosting : ∀ x ∈ M.s, ∀ l, x ∈ a.hosting l → x ∈ b.hosting l
  mask p m : a.mask p m ⊆ b.mask p m
  locks : ∀ p m, (a.mask p m).Nonempty → b.locks p m ⊆ a.locks p m
  C : ∀ x ∈ M.s, ∀ p, a.C p x = b.C p x
  psi : ∀ x ∈ M.s, ∀ l, x ∈ a.hosting l → a.Ψ l x = b.Ψ l x
  ink : ∀ p m, (a.mask p m).Nonempty →
    ∀ x ∈ M.s, ∀ y ∈ M.hood x,
      High 0 ((b.ink p m y - a.ink p m y) - (b.ink p m x - a.ink p m x))

/-! ## Basic Stitch properties -/

variable {J Y J₀ Y₀ : Type} [Reps J J₀] [Reps Y Y₀] [Arcs Y]
  {P : Pad I} {M : Mesh X} {a : I → Prism X}
  {p q : ℝ} {f : I → Ang → X → B}
  {Q : Pad J} {N : Mesh Y}

namespace Stitch

theorem price (h : Stitch P M a p f) (i) (hi : i ∈ P.s) (θ) (x) (hx : x ∈ M.s) :
    Price p (f i θ x) := by
  have hp := h.strip.price (x := (i, (a i).attach x θ, x)) ⟨hi, trivial, hx⟩
  simpa only [Prism.strip, Prism.off_attach] using hp

theorem reprice (h : Stitch P M a p f)
    (w : ∀ i ∈ P.s, ∀ θ, ∀ x ∈ M.s, Price q (f i θ x)) :
    Stitch P M a q f :=
  { h with strip := h.strip.reprice fun _ hx => w _ hx.1 _ _ hx.2.2 }

theorem mono (h : Stitch P M a p f) (w : q ≤ p) : Stitch P M a q f :=
  { h with strip := h.strip.mono w }

theorem congr (h : Stitch P M a p f) {g}
    (e : ∀ i ∈ P.s, ∀ θ, ∀ x ∈ M.s, f i θ x = g i θ x) :
    Stitch P M a p g := by
  refine ⟨h.strip.congr (fun _ hx => e _ hx.1 _ _ hx.2.2), ?_, ?_, ?_⟩
  all_goals
    intro i hi x hx
    simp_rw [← fun θ => e i hi θ x hx]
  exact h.periodic i hi x hx
  exact h.permission i hi x hx
  exact h.thin i hi x hx

theorem congr_prism (h : Stitch P M a p f) {b}
    (e : Set.EqOn a b P.s) :
    Stitch P M b p f where
  strip := h.strip.congr (fun _ hx => by rw [← e hx.1])
  periodic := h.periodic
  permission i hi := (e hi) ▸ h.permission i hi
  thin := h.thin

theorem reindex (h : Stitch P M a p f) {j} (u : Q.Map P j) :
    Stitch Q M (fun t => a (j t)) p (fun t => f (j t)) where
  strip := h.strip.comp (.pair (u.comp .left) .right)
  periodic _ ht := h.periodic _ (u.maps ht)
  permission _ ht := h.permission _ (u.maps ht)
  thin _ ht := h.thin _ (u.maps ht)

theorem at_param (h : Stitch P M a p f) {i} (hi : i ∈ P.s) :
    Pat M (a i) p (f i) := h.reindex (.const hi)

theorem restrict (h : Stitch P M a p f) {M'} (u : M' ≤ M) :
    Stitch P M' a p f where
  strip := h.strip.restrict (Pad.prod_mono le_rfl (Pad.prod_mono le_rfl (Mesh.pad_mono u)))
  periodic i hi x hx := h.periodic i hi x (u.1 hx)
  permission i hi x hx := h.permission i hi x (u.1 hx)
  thin i hi x hx := h.thin i hi x (u.1 hx)

theorem pull_family (h : Stitch P M a p f) {j : I → Y → X}
    (u : (P.prod N.pad).Map M.pad (Function.uncurry j)) :
    Stitch P N (fun i => (a i).pull (j i)) p
      (fun i θ y => f i θ (j i y)) := by
  have mem i (hi : i ∈ P.s) y (hy : y ∈ N.s) : j i y ∈ M.s :=
    u.maps (x := (i,y)) ⟨hi, hy⟩
  exact
    { strip := h.strip.comp (.pair .left (.pair (Pad.Map.right.fst)
        (u.comp (.pair .left (Pad.Map.right.snd)))))
      periodic := fun i hi y hy => h.periodic i hi _ (mem i hi y hy)
      permission := fun i hi y hy _ _ e =>
        h.permission i hi _ (mem i hi y hy) _ _ ⟨e.clk_eq, e.visitor_eq, e.lock⟩
      thin := fun i hi y hy => h.thin i hi _ (mem i hi y hy) }

theorem pull (h : Stitch P M a p f) {j} (u : N.pad.Map M.pad j) :
    Stitch P N (fun i => (a i).pull j) p (fun i θ y => f i θ (j y)) :=
  h.pull_family (j := fun _ => j) (u.comp .right)

theorem congr_prismAt (h : Stitch P M a p f) {b : I → Prism X}
    (e : ∀ i ∈ P.s, ∀ x ∈ M.s, (a i).pull (fun _ : Unit => x) = (b i).pull (fun _ => x)) :
    Stitch P M b p f where
  strip := h.strip.congr (fun t ht => by
    have hon := congrArg (fun c : Prism Unit => c.off () t.2.1) (e t.1 ht.1 t.2.2 ht.2.2)
    exact congrArg (fun θ => f t.1 θ t.2.2) hon)
  periodic := h.periodic
  permission i hi x hx θ ρ m :=
    have k : ((a i).pull (fun _ : Unit => x)).MatchHere () θ ρ := by
      rw [e i hi x hx]
      exact ⟨m.clk_eq, m.visitor_eq, m.lock⟩
    h.permission i hi x hx θ ρ ⟨k.clk_eq, k.visitor_eq, k.lock⟩
  thin := h.thin

end Stitch

theorem Pat.family {a : Prism X} {f : Ang → X → B} (h : Pat M a p f) :
    Stitch P M (fun _ => a) p (fun _ => f) :=
  h.reindex (.const (b := 0) trivial)

namespace Sound

variable [Prices X] [Sub X]

theorem reindex (h : Sound P M a) {j} (u : Q.Map P j) :
    Sound Q M (fun t => a (j t)) where
  cozy := h.cozy
  cost := h.cost
  tuned _ ht := h.tuned _ (u.maps ht)
  rigid _ hg := h.rigid (u.path hg)
  C p := (h.C p).comp (.pair (u.comp .left) .right)
  psi l := (h.psi l).comp (.pair (u.comp .left) .right)
  paint p := (h.paint p).comp (.pair (u.comp .left) .right)

theorem at_param (h : Sound P M a) {i} (hi : i ∈ P.s) :
    (a i).Good M := h.reindex (.const hi)

theorem restrict (h : Sound P M a) {M'} (u : M' ≤ M)
    (j : M'.Cozy) (c : M'.cost ≤ 1) : Sound P M' a where
  cozy := j
  cost := c
  tuned i hi :=
    let t := h.tuned i hi
    { t with
      lit := fun p _ _ hx hy => t.lit p (u.1 hx) (u.2 hx hy)
      hosting := fun l _ _ hx hy => t.hosting l (u.1 hx) (u.2 hx hy)
      repeat_paint := fun p n hn v x hx => t.repeat_paint p n hn v x (u.1 hx)
      ink := fun p m v hv x hx => t.ink p m v hv x (u.1 hx) }
  rigid := h.rigid
  C p := (h.C p).restrict (Pad.prod_mono le_rfl (Mesh.pad_mono u))
  psi l := (h.psi l).restrict (Pad.prod_mono le_rfl (Mesh.pad_mono u))
  paint p := (h.paint p).restrict (Pad.prod_mono le_rfl (Pad.prod_mono le_rfl (Mesh.pad_mono u)))

theorem pull [Prices Y] [Sub Y] (h : Sound P M a) {j} (u : N.pad.Map M.pad j)
    (v : ∀ y ∈ N.s, Set.MapsTo j (N.hood y) (M.hood (j y)))
    (e : N.Cozy) (c : N.cost ≤ 1) :
    Sound P N (fun i => (a i).pull j) where
  cozy := e
  cost := c
  tuned i hi :=
    let t := h.tuned i hi
    { t with
      lit := fun p _ _ hy hz => t.lit p (u.maps hy) (v _ hy hz)
      hosting := fun l _ _ hy hz => t.hosting l (u.maps hy) (v _ hy hz)
      repeat_paint := fun p n hn s _ hy => t.repeat_paint p n hn s _ (u.maps hy)
      ink := fun p m s hs _ hy => t.ink p m s hs _ (u.maps hy) }
  rigid _ hg _ ht := congrArg (·.pull j) (h.rigid hg _ ht)
  C p := (h.C p).comp (.pair .left (u.comp .right))
  psi l := (h.psi l).comp (.pair .left (u.comp .right))
  paint p := (h.paint p).comp (.pair .left (.pair Pad.Map.right.fst (u.comp Pad.Map.right.snd)))

theorem swap (h : Sound P M a) : Sound P M (fun i => (a i).swap) where
  cozy := h.cozy
  cost := h.cost
  tuned i hi :=
    let t := h.tuned i hi
    ⟨fun _ => t.lit _, fun _ => t.hosting _, fun _ => t.disjoint _, fun _ => t.stable _,
      fun _ => t.repeat_mask _, fun _ => t.repeat_paint _, fun _ => t.ink _⟩
  rigid _ hg _ ht := congrArg Prism.swap (h.rigid hg _ ht)
  C _ := h.C _
  psi _ := h.psi _
  paint _ := h.paint _

theorem wall (h : Sound P M a) {w} (u : M.pad.Map M.pad w)
    (v : ∀ x ∈ M.s, Set.MapsTo w (M.hood x) (M.hood (w x))) :
    Sound P M (fun i => (a i).wall w) := by
  have g := h.pull u v h.cozy h.cost
  refine { g with
    rigid := fun _ hg _ ht => congrArg (·.wall w) (h.rigid hg _ ht)
    tuned := ?_ }
  intro i hi
  have t := g.tuned i hi
  exact
    { t with
      lit := fun p _ _ hx hy => and_congr_right' (t.lit p hx hy)
      hosting := fun l _ _ hx hy => and_congr_right' (t.hosting l hx hy) }

end Sound

theorem Prism.Good.family [Prices X] [Sub X] {a : Prism X} (h : a.Good M) :
    Sound P M (fun _ => a) := h.reindex (.const (b := 0) trivial)

/-! ## Air and rewiring -/

omit [Zoom] in
theorem Pin.cost_le (i : Pin) : i.cost ≤ μG := by cases i <;> simp [cost]

theorem air_cozy : air.Cozy where
  sub _ := Set.subset_univ _
  eq := by
    intro x y _ h
    ext
    constructor
    · intro k i
      simpa only [sub_add_sub_cancel] using (k i).add (h i)
    · intro k i
      simpa only [sub_sub_sub_cancel_right] using (k i).sub (h i)
  disc _ _ h i := ((mem_disc.mp h).apply i).mono i.cost_le

theorem cartInt_ang {k : Ang} : CartInt k ↔ ∀ i, IntK (k i) :=
  ⟨fun h i => cartInt_k.mp (fun j => h ⟨i, j⟩),
    fun h i => cartInt_k.mpr (h i.1) i.2⟩

theorem cartInt_rewire {k : Ang} (σ) (h : CartInt k) : CartInt (rewire σ k) :=
  cartInt_ang.mpr (fun i => cartInt_ang.mp h (i.useLeg _))

theorem rewire_map (σ) : air.pad.Map air.pad (rewire σ) where
  lift := LiftsOn.id.linear _
  path {g} h := by
    refine ⟨⟨h.plot.1.linear _, ?_⟩, fun _ _ => trivial⟩
    intro t ht i
    have e : i.cost = (i.useLeg (σ i.leg)).cost := by cases i <;> rfl
    rw [e]
    exact h.plot.2 ht _

namespace Prism

omit [Reps X X₀] [Arcs X]

theorem off_swap (a : Prism X) (x) (θ) :
    Profile.swap (a.swap.off x θ) = a.off x (Profile.swap θ) := by
  apply ang_ext <;> simp [off, Prism.swap]

theorem swap_match {a : Prism X} {x θ ρ} (h : a.swap.MatchHere x θ ρ) :
    a.MatchHere x (Profile.swap θ) (Profile.swap ρ) where
  clk_eq := by rintro ⟨_ | _,b⟩ hp <;> exact h.clk_eq (_,b) hp
  visitor_eq := by rintro (_|_) hv <;> exact h.visitor_eq _ hv
  lock := by
    rintro ⟨_ | _,b⟩ hp
    · exact h.lock (true,b) hp
    · exact h.lock (false,b) hp

end Prism

theorem Stitch.swap (h : Stitch P M a p f) :
    Stitch P M (fun i => (a i).swap) p (fun i θ => f i (swap θ)) where
  strip :=
    have u : air.pad.Map air.pad Profile.swap := rewire_map _
    (h.strip.comp (.pair .left (.pair (u.comp Pad.Map.right.fst) Pad.Map.right.snd))).congr
      (fun _ _ => by simp only [Prism.strip, Prism.off_swap])
  periodic i hi x hx θ k hk := by
    simp only [map_add]
    exact h.periodic i hi x hx _ _ (cartInt_rewire _ hk)
  permission i hi x hx _ _ m := h.permission i hi x hx _ _ (Prism.swap_match m)
  thin i hi x hx := (h.thin i hi x hx).rewire _

theorem Stitch.collapse (h : Stitch P M a p f) {w}
    (r : M.pad.Map M.pad w)
    (g : ∀ i ∈ P.s, (a i).Mirror M.s w) :
    Stitch P M (fun i => (a i).wall w) p (fun i => collapse w (f i)) where
  strip :=
    have u : air.pad.Map air.pad double := rewire_map _
    (h.strip.comp (.pair .left (.pair (u.comp Pad.Map.right.fst) (r.comp Pad.Map.right.snd)))).congr
      (fun _ ht => by simp only [Prism.strip, Profile.collapse, (g _ ht.1).off_double ht.2.2])
  periodic i hi x hx θ k hk := by
    simp only [Profile.collapse, map_add]
    exact h.periodic i hi _ (r.maps hx) _ _ (cartInt_rewire _ hk)
  permission i hi x hx _ _ m :=
    h.permission i hi _ (r.maps hx) _ _ ((g i hi).double_match hx m)
  thin i hi x hx := (h.thin i hi _ (r.maps hx)).rewire _

namespace Prism

omit [Reps X X₀] [Arcs X]

theorem off_add_int {a : Prism X} (h : a.Tuned M) {x} (hx : x ∈ M.s) (θ) {k} (hk : CartInt k) :
    a.off x (θ + k) = a.off x θ + k := by
  apply ang_ext
  · simp [off, add_sub_right_comm]
  · intro p
    have hp : IntK (clk p k) := cartInt_ang.mp hk (.clk p)
    simp [off, h.repeat_paint p _ hp _ _ hx, add_sub_right_comm]
  · simp [off]
  · simp [off, add_sub_right_comm]

theorem attach_add_int {a : Prism X} (h : a.Tuned M) {x} (hx : x ∈ M.s) (θ)
    {k} (hk : CartInt k) :
    a.attach x (θ + k) = a.attach x θ + k := by
  rw [← a.off_attach x θ, a.attach_off, ← off_add_int h hx _ hk, a.attach_off]

end Prism

theorem Stitch.periodic_strip (h : Stitch P M a p f) {i} (hi : i ∈ P.s) (u : (a i).Tuned M)
    {x} (hx : x ∈ M.s) :
    PeriodicZ (fun θ => (a i).strip (f i) θ x) := by
  intro θ k hk
  simp only [Prism.strip, Prism.off_add_int u hx _ hk]
  exact h.periodic i hi x hx _ _ hk

theorem Stitch.permission_strip (h : Stitch P M a p f) {i} (hi : i ∈ P.s)
    {x} (hx : x ∈ M.s) {θ ρ} (m : (a i).Match x 0 θ ρ) :
    (a i).strip (f i) θ x = (a i).strip (f i) ρ x :=
  h.permission i hi x hx _ _ m.off

/-- Introduce by stripped form. -/
theorem stitch_dress (u : ∀ i ∈ P.s, (a i).Tuned M)
    (h : Fringe (P.prod (air.pad.prod M.pad)) p
      (fun t => f t.1 t.2.1 t.2.2))
    (hper : ∀ i ∈ P.s, ∀ x ∈ M.s, PeriodicZ (fun θ => f i θ x))
    (hmatch : ∀ i ∈ P.s, ∀ x ∈ M.s, ∀ θ ρ,
      (a i).Match x 0 θ ρ → f i θ x = f i ρ x)
    (hthin : ∀ i ∈ P.s, ∀ x ∈ M.s, Thin (fun θ => f i θ x)) :
    Stitch P M a p (fun i => (a i).dress (f i)) where
  strip := by simpa only [Prism.strip_dress] using h
  periodic i hi x hx θ k hk := by
    simp only [Prism.dress, Prism.attach_add_int (u i hi) hx _ hk]
    exact hper i hi x hx _ _ hk
  permission i hi x hx _ _ m := hmatch i hi x hx _ _ m.attach
  thin i hi x hx := (hthin i hi x hx).attach _ _

/-- Wall hypotheses together. -/
structure Mirror (P : Pad I) (M : Mesh X) (a : I → Prism X) (w : X → X) : Prop where
  map : M.pad.Map M.pad w
  hood : ∀ x ∈ M.s, Set.MapsTo w (M.hood x) (M.hood (w x))
  prism : ∀ i ∈ P.s, (a i).Mirror M.s w

theorem Stitch.emit [Prices X] [Sub X] {w}
    (h : Stitch P M (fun i => (a i).wall w) p f)
    (u : Sound P M a) (r : Mirror P M a w) :
    Stitch P M a p (fun i => (a i).emit w (f i)) :=
  stitch_dress u.tuned h.strip
    (fun i hi _ hx => h.periodic_strip hi ((u.wall r.map r.hood).tuned i hi) hx)
    (fun i hi _ hx _ _ m => h.permission_strip hi hx ((r.prism i hi).wall_match hx m))
    (fun i hi x hx => (h.thin i hi x hx).off _ _)

theorem Mirror.reindex {w} (h : Mirror P M a w) {j} (u : Q.Map P j) :
    Mirror Q M (fun t => a (j t)) w :=
  ⟨h.map, h.hood, fun _ ht => h.prism _ (u.maps ht)⟩

/-! ## Linear algebra of profiles -/

namespace Stitch

section
variable [Cart B] [AddCommGroup B₀] [Module ℝ B₀] [RepsCart B B₀]
  {C C₀ : Type} [AddCommGroup C] [Module K C] [Prices C] [Arcs C] [Cart C]
  [Reps C C₀] [AddCommGroup C₀] [Module ℝ C₀] [RepsCart C C₀]

omit [AddCommGroup B₀] [Module ℝ B₀] [RepsCart B B₀] in
theorem zero : Stitch P M a p (fun _ _ _ => (0:B)) where
  strip := .zero
  periodic _ _ _ _ _ _ _ := rfl
  permission _ _ _ _ _ _ _ := rfl
  thin _ _ _ _ := .zero

theorem add (h : Stitch P M a p f) {g} (k : Stitch P M a p g) :
    Stitch P M a p (fun i θ x => f i θ x + g i θ x) where
  strip := h.strip.add k.strip
  periodic i hi x hx _ _ hv :=
    congrArg₂ _ (h.periodic i hi x hx _ _ hv) (k.periodic i hi x hx _ _ hv)
  permission i hi x hx _ _ m :=
    congrArg₂ _ (h.permission i hi x hx _ _ m) (k.permission i hi x hx _ _ m)
  thin i hi x hx := (h.thin i hi x hx).add (k.thin i hi x hx)

theorem sum {ι : Type*} {s : Finset ι} {g : I → Ang → X → ι → B}
    (h : ∀ j ∈ s, Stitch P M a p (fun i θ x => g i θ x j)) :
    Stitch P M a p (fun i θ x => ∑ j ∈ s, g i θ x j) := by
  induction s using Finset.cons_induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact .zero
  | cons j s _ ih =>
    simp only [Finset.sum_cons]
    exact (h j (by simp)).add (ih fun k hk => h k (by simp [hk]))

theorem linearMap (h : Stitch P M a p f) (L : B →ₗ[K] C)
    (k : ∀ ⦃v⦄, Price p v → Price q (L v)) :
    Stitch P M a q (fun i θ x => L (f i θ x)) where
  strip := h.strip.linearMap L k
  periodic i hi x hx _ _ hv := congrArg L (h.periodic i hi x hx _ _ hv)
  permission i hi x hx _ _ m := congrArg L (h.permission i hi x hx _ _ m)
  thin i hi x hx := (h.thin i hi x hx).linearMap L

theorem neg (h : Stitch P M a p f) :
    Stitch P M a p (fun i θ x => -f i θ x) :=
  h.linearMap (-LinearMap.id) (fun _ hv => hv.neg)

theorem sub (h : Stitch P M a p f) {g} (k : Stitch P M a p g) :
    Stitch P M a p (fun i θ x => f i θ x - g i θ x) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

theorem coord (h : Stitch P M a p f) :
    Stitch P M a p (fun i θ x => Cart.coord (f i θ x)) :=
  h.linearMap Cart.coord.toLinearMap (fun _ => Cart.price_coord.mpr)

theorem of_coord (h : Stitch P M a p (fun i θ x => Cart.coord (f i θ x))) :
    Stitch P M a p f :=
  (h.linearMap Cart.coord.symm.toLinearMap (fun _ hv =>
      Cart.price_coord.mp (by rw [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]; exact hv))
  ).congr (fun _ _ _ _ _ => Cart.coord.symm_apply_apply _)

theorem fst {g : I → Ang → X → B × C} (h : Stitch P M a p g) :
    Stitch P M a p (fun i θ x => (g i θ x).1) :=
  h.linearMap (LinearMap.fst ..) (fun _ hv => hv.fst)

theorem snd {g : I → Ang → X → B × C} (h : Stitch P M a p g) :
    Stitch P M a p (fun i θ x => (g i θ x).2) :=
  h.linearMap (LinearMap.snd ..) (fun _ hv => hv.snd)

theorem pair {g : I → Ang → X → C} (h : Stitch P M a p f) (k : Stitch P M a p g) :
    Stitch P M a p (fun i θ x => (f i θ x, g i θ x)) :=
  let u := h.linearMap (LinearMap.inl K B C) (fun _ hv => hv.pair .zero)
  let v := k.linearMap (LinearMap.inr K B C) (fun _ hv => Price.zero.pair hv)
  (u.add v).congr (fun _ _ _ _ _ => Prod.ext (add_zero _) (zero_add _))

variable {m n : Type} [Finite m] [Finite n]

section

variable {D D₀ : m → Type} [∀ j, Reps (D j) (D₀ j)] [∀ j, AddCommGroup (D j)]
  [∀ j, Module K (D j)] [∀ j, Prices (D j)] [∀ j, Arcs (D j)] [∀ j, Cart (D j)]
  [∀ j, AddCommGroup (D₀ j)] [∀ j, Module ℝ (D₀ j)] [∀ j, RepsCart (D j) (D₀ j)]
  {g : I → Ang → X → ∀ j, D j}

theorem apply (h : Stitch P M a p g) (j) :
    Stitch P M a p (fun i θ x => g i θ x j) :=
  h.linearMap (LinearMap.proj j) (fun _ hv => hv j)

theorem pi (h : ∀ j, Stitch P M a p (fun i θ x => g i θ x j)) :
    Stitch P M a p g := by
  classical
  let := Fintype.ofFinite m
  have e : Stitch P M a p (fun i θ x => ∑ j, (Pi.single j (g i θ x j) : ∀ l, D l)) := by
    refine .sum (fun j _ => (h j).linearMap (LinearMap.single ..) ?_)
    intro v hv l
    change Price p ((Pi.single j v : ∀ r, D r) l)
    by_cases s : l = j
    · subst l; rwa [Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne s]; exact .zero
  exact e.congr (fun _ _ _ _ _ => Finset.univ_sum_single _)

end

variable {d : I → Ang → X → Matrix m n B}

theorem entry (h : Stitch P M a p d) (j l) :
    Stitch P M a p (fun i θ x => d i θ x j l) :=
  h.linearMap (Matrix.entryLinearMap K B j l) (fun _ hv => hv j l)

theorem matrix (h : ∀ j l, Stitch P M a p (fun i θ x => d i θ x j l)) :
    Stitch P M a p d :=
  have t : Stitch P M a p (fun i θ x j l => d i θ x j l) :=
    .pi fun j => .pi fun l => h j l
  t.linearMap (Matrix.ofLinearEquiv K).toLinearMap (fun _ hv => hv)

end
end Stitch

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Profile
