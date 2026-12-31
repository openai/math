module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.FringeDiff
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Letter.EdgeLetter

/-!
# Wrapping and averaging jets

Local estimates for `Letter.bundle` and `bundleOpt`: they preserve family
analyticity on a Fringed mesh with the natural losses, and commute with
a parameter integral.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Fringe

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open ZoomCalc Set

open scoped FastInstances
variable [Zoom]

variable {I I₀ Y Y₀ : Type} [Reps I I₀] [Reps Y Y₀] [Prices Y] [Arcs Y]
  {P : Pad I} {μ : MeasureZ I} {p : ℝ}

section
variable {X X₀ : Type} [Reps X X₀] {D : Set I} {Q : Pad X} {f : I × X → Y}

theorem of_loose (l : LiftsOn f (D ×ˢ Q.s))
    (h : ∀ i ∈ D, Fringe Q p (fun x => f (i,x))) :
    Fringe ((Pad.loose D).prod Q) p f :=
  ⟨l, fun hx => (h _ hx.1).price hx.2, fun g =>
    ((h _ g.fst.zero).arc g.snd).congr
      (fun _ ht => congrArg f (Prod.ext (g.fst.plot _ ht).symm rfl))⟩

private theorem flip (h : Fringe (P.prod Q) p f) :
    Fringe (Q.prod P) p (fun a => f (a.2, a.1)) :=
  h.comp (.pair .right .left)

end

variable [AddCommGroup Y] [Module K Y] [Cart Y]
  [AddCommGroup Y₀] [Module ℝ Y₀] [RepsCart Y Y₀]

section
variable {X X₀ : Type} [Reps X X₀] [AddCommGroup X] [Module K X] [Prices X] [Arcs X] [Cart X]
  {M : Mesh X} [IntegrationTheory] [μ.Finite] {f : I × X → Y}

theorem difZ_integral_left (h : Fringe ((Pad.loose μ.set).prod M.pad) p f)
    (c : M.Cozy) {x} (hx : x ∈ M.s) (v : X) :
    difZ (fun y => ∫ᶻ a, f (a, y) ∂μ) x v =
      ∫ᶻ a, difZ (fun y => f (a, y)) x v ∂μ :=
  h.flip.difZ_integral c hx v

variable [AddCommGroup X₀] [Module ℝ X₀] [RepsCart X X₀] [ArcTheory]

private theorem dd (h : Fringe ((Pad.loose μ.set).prod M.pad) p f)
    (c : M.Cozy) {x} (hx : x ∈ M.s) (v) {w} (hw : Price 0 w) :
    difZ (fun z => difZ (fun y => ∫ᶻ a, f (a,y) ∂μ) z w) x v =
      ∫ᶻ a, difZ (fun z => difZ (fun y => f (a,y)) z w) x v ∂μ := by
  refine Eq.trans (difZ_congr ?_ v) ((h.diff_right c hw).difZ_integral_left c hx v)
  exact Filter.mem_of_superset (disc_mem_nhdsZ M.cost) fun _ hz =>
    h.difZ_integral_left c (c.sub hx (c.disc hx hz)) w

end

private theorem unit_dir {n} (i : Fin n) : Price 0 (Pi.single i 1 : KV n) := by
  intro j
  by_cases h : j = i
  · rw [h, Pi.single_eq_same]
    exact .one
  · rw [Pi.single_eq_of_ne h]
    exact .zero

section
open scoped RealArith
variable {M : Mesh (KV 4)} {f : I × KV 4 → Y}
  {r : ℝ} [ArcTheory]

theorem bundle (h : Fringe (P.prod M.pad) p f)
    (c : M.Cozy) (hr : 0 ≤ r) (k : M.cost ≤ r) :
    Fringe (P.prod M.pad) (p - 2*r)
      (fun a => Letter.bundle a.2 (fun y => f (a.1, y))) :=
  (h.mono (by rarith [hr])).pair (.pair
    (.pi fun i => (h.diff_right c (unit_dir i)).mono (by rarith [hr,k]))
    (.pi fun i => .pi fun j =>
      ((h.diff_right c (unit_dir j)).diff_right c (unit_dir i)).mono (by rarith [k])))

theorem bundle_solo {g : KV 4 → Y} (h : Fringe M.pad p g)
    (c : M.Cozy) (hr : 0 ≤ r) (k : M.cost ≤ r) :
    Fringe M.pad (p - 2*r) (fun x => Letter.bundle x g) :=
  (h.right.bundle c hr k).comp (.pair .id .id)

variable [IntegrationTheory] [μ.Finite]

theorem bundle_integral (h : Fringe ((Pad.loose μ.set).prod M.pad) p f)
    (c : M.Cozy) {x} (hx : x ∈ M.s) :
    Letter.bundle x (fun y => ∫ᶻ a, f (a,y) ∂μ) =
      ∫ᶻ a, Letter.bundle x (fun y => f (a,y)) ∂μ := by
  unfold Letter.bundle
  rw [integralZ_pair, integralZ_pair]
  refine Prod.ext rfl (Prod.ext (funext fun i => ?_) (funext fun i => funext fun j => ?_))
  · dsimp only
    rw [integralZ_apply]
    exact h.difZ_integral_left c hx _
  · dsimp only
    rw [integralZ_apply, integralZ_apply]
    exact dd h c hx _ (unit_dir _)

end

section
variable {M : Mesh (TS K)} (s : Stage) {r : ℝ}

theorem bundleOpt [ArcTheory] {g : I × KV 4 → Sq 4 Y} {a : I × TS K → Y}
    (h : Fringe (P.prod M.pad) p a)
    (g0 : Fringe (P.prod M.pad) (p-r) (fun b => g (b.1, s.booth.seat b.2)))
    (c : M.Cozy) (k : M.cost ≤ r) :
    Fringe (P.prod M.pad) (p-r)
      (fun b => Letter.bundleOpt s b.2 (fun y => g (b.1,y), fun y => a (b.1,y))) := by
  have m v (hv : Price 0 v) := (h.diff_right c hv).mono (sub_le_sub_left k p)
  exact g0.pair (.pair (m _ ⟨.one,.zero,.zero⟩) (.pair
    (.pi fun i => m _ ⟨.zero,unit_dir i,.zero⟩)
    (.pi fun i => m _ ⟨.zero,.zero,unit_dir i⟩)))

theorem bundleOpt_solo [ArcTheory] {g : KV 4 → Sq 4 Y} {a : TS K → Y}
    (h : Fringe M.pad p a) (g0 : Fringe M.pad (p-r) (fun x => g (s.booth.seat x)))
    (c : M.Cozy) (k : M.cost ≤ r) :
    Fringe M.pad (p-r) (fun x => Letter.bundleOpt s x (g,a)) :=
  (h.right.bundleOpt (g := fun b => g b.2) s g0.right c k).comp (.pair .id .id)

theorem bundleOpt_integral [IntegrationTheory] [μ.Finite]
    (g : I × KV 4 → Sq 4 Y) {a : I × TS K → Y}
    (h : Fringe ((Pad.loose μ.set).prod M.pad) p a)
    (c : M.Cozy) {x} (hx : x ∈ M.s) :
    Letter.bundleOpt s x (fun y => ∫ᶻ i, g (i,y) ∂μ, fun y => ∫ᶻ i, a (i,y) ∂μ) =
      ∫ᶻ i, Letter.bundleOpt s x (fun y => g (i,y), fun y => a (i,y)) ∂μ := by
  unfold Letter.bundleOpt
  rw [integralZ_pair, integralZ_pair, integralZ_pair]
  refine Prod.ext rfl (Prod.ext (h.difZ_integral_left c hx _) (Prod.ext ?_ ?_))
  all_goals
    funext j
    dsimp only
    rw [integralZ_apply]
    exact h.difZ_integral_left c hx _

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Fringe
