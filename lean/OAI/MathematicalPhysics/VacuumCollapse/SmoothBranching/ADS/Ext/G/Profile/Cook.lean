module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFourierTheory

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Profile.Resolve
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.FringeDiff
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.WavesLocal

/-!
# Acting on profiles by differential operators

With the `Cooks` language it's easy to see how the linear operations
affect profiles and how they commute with angle operations.

* `Turns M p L`: a linear differential operation with coefficients
  satisfying fringe bounds. Price `p` accounts for the (coarse) costs
  of derivatives acting on profiles. Here `L` itself is fixed (no
  parameter).
* `Turns.stitch`, `Turns.comm`.
* `Pair`: angular family with Fourier coefficients.
* Stability of PDE through Fourier series.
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

section
open scoped RealArith
open AxK

/-! ## Bin coordinates -/

variable {I I₀ : Type} [Reps I I₀] {P : Pad I} {p q : ℝ}

section

variable {X X₀ : Type} [Reps X X₀] [Arcs X] {M : Mesh X} {a : I → Prism X}

variable {Y Y₀ : Type} [AddCommGroup Y] [Module K Y] [Prices Y] [Arcs Y] [Cart Y]
  [Reps Y Y₀] [AddCommGroup Y₀] [Module ℝ Y₀] [RepsCart Y Y₀]
  [Module KC Y] [IsScalarTower K KC Y] [Bins Y] [Binned Y] [Racked Y] {f : I → Ang → X → Y}

theorem Stitch.bin (h : Stitch P M a p f) (j : Bins.Belt Y) :
    Stitch P M a p (fun i θ x => bin j (f i θ x)) :=
  h.linearMap (binL j) (fun _ hv => Racked.price_iff.mp hv j)

theorem stitch_bin_iff :
    Stitch P M a p f ↔ ∀ j, Stitch P M a p (fun i θ x => bin j (f i θ x)) := by
  refine ⟨Stitch.bin, fun h => ?_⟩
  have g : Stitch P M a p (fun i θ x => binEquiv (f i θ x)) := .pi h
  refine (g.linearMap binEquiv.symm.toLinearMap ?_).congr (fun _ _ _ _ _ => binEquiv.symm_apply_apply _)
  intro v hv
  exact Racked.price_iff.mpr (fun j => by simpa [binEquiv, binEquivC] using hv j)

end

omit [Zoom] in
theorem domain_nhds {X : Type} [Prices X] [Sub X] {M : Mesh X}
    (c : M.Cozy) {x} (hx : x ∈ M.s) : M.s ∈ nhdsZ x :=
  Filter.mem_of_superset (c.nhds hx) (c.sub hx)

/-! ## Oven on a single mesh -/

section

variable [ArcTheory]
variable {X X₀ : Type} [AddCommGroup X] [Module K X] [Prices X] [Arcs X] [Cart X]
  [Reps X X₀] [AddCommGroup X₀] [Module ℝ X₀] [RepsCart X X₀] {M : Mesh X}

def hearth (M : Mesh X) : Oven Unit X where
  cost := ΛG
  Holds p c := M.Cozy → M.cost ≤ 1 → Fringe M.pad p (c ())
  mono h e u s := (h u s).mono e
  const h _ _ := .const h
  add h g u s := (h u s).add (g u s)
  mul h g u s := (h u s).mul (g u s)
  diff h hv u s := ((h u s).diff u hv).mono (by rarith [s])

/-- A linear differential operator over mesh coefficients. -/
abbrev Turns {Y Z : Type} [Bins Y] [Bins Z]
    (M : Mesh X) (p : ℝ) (L : (X → Y) → X → Z) :=
  Cooks (hearth M) p (fun _ => L)

theorem hearth_tame (u : M.Cozy) (s : M.cost ≤ 1) {x} (hx : x ∈ M.s) :
    (hearth M).Tame () x :=
  fun _ _ h => (h u s).holAt u hx

theorem hearth_holds {c : X → KC} (h : Fringe M.pad p c) :
    (hearth M).Holds p (fun _ => c) :=
  fun _ _ => h

variable {Y Y₀ : Type} [AddCommGroup Y] [Module K Y] [Prices Y] [Arcs Y] [Cart Y]
  [Reps Y Y₀] [AddCommGroup Y₀] [Module ℝ Y₀] [RepsCart Y Y₀]
  [Module KC Y] [IsScalarTower K KC Y] [Bins Y] [Binned Y] [Racked Y]
  {Z Z₀ : Type} [AddCommGroup Z] [Module K Z] [Prices Z] [Arcs Z] [Cart Z]
  [Reps Z Z₀] [AddCommGroup Z₀] [Module ℝ Z₀] [RepsCart Z Z₀]
  [Module KC Z] [IsScalarTower K KC Z] [Bins Z] [Binned Z] [Racked Z]

theorem hearth_keeps {c : X → Y} (h : Fringe M.pad p c) :
    (hearth M).Keeps p (fun _ => c) :=
  fun j => hearth_holds (h.linearMap (binL j) (fun _ hv => Racked.price_iff.mp hv j))

variable {L : (X → Y) → X → Z} {F : Unit → (X → Y) → X → KC}

/-! ## Turns an angular family into one of the same kind -/

variable [Theory]

theorem mixes_stitch (k : Mixes (hearth M) p F)
    {a} (u : Sound P M a) {f} (h : Stitch P M a q f) :
    Stitch P M a (p+q) (fun i θ => F () (f i θ)) := by
  induction k with
  | input j => rw [zero_add]; exact h.bin j
  | zero => exact .zero
  | add _ _ i j => exact i.add j
  | @mul p q c _ e _ i =>
    rw [add_assoc]
    have t : Stitch P M a p (fun _ _ => c ()) := .soft (e u.cozy u.cost).right
    exact t.mul i
  | diff _ hv i =>
    rw [sub_add_eq_add_sub]
    exact i.diff u hv
  | mono _ e i => exact i.mono (by gcongr)

theorem Turns.stitch (k : Turns M p L)
    {a} (u : Sound P M a) {f} (h : Stitch P M a q f) :
    Stitch P M a (p+q) (fun i θ => L (f i θ)) :=
  stitch_bin_iff.mpr (fun j => mixes_stitch (k j) u h)

variable [IntegrationTheory] {a : Prism X} {f : Ang → X → Y}

theorem mixes_comm (k : Mixes (hearth M) p F) (u : a.Good M) (h : Pat M a q f)
    (s : Signal) (θ) {x} (hx : x ∈ M.s) :
    F () (sectionOf s f θ) x = sectionOf s (fun ρ => F () (f ρ)) θ x := by
  induction k generalizing x with
  | input j => exact map_sectionOf (binL j) _ _ _ _
  | zero =>
    change 0 = sectionOf (B := KC) s 0 θ x
    rw [map_zero]; rfl
  | @add _ F G _ _ i j =>
    dsimp only
    rw [i hx, j hx]
    change _ = sectionOf s ((fun ρ => F () (f ρ)) + (fun ρ => G () (f ρ))) θ x
    rw [map_add]; rfl
  | @mul _ _ c F _ _ i =>
    dsimp only
    rw [i hx]
    exact map_slice (LinearMap.mulLeft K (c () x)) s (fun ρ => F () (f ρ) x) θ
  | diff k _ i =>
    refine (difZ_congr (Filter.eventuallyEq_of_mem (domain_nhds u.cozy hx) (fun _ => i)) _).trans ?_
    exact (mixes_stitch k u h).difZ_sectionOf u (i := 0) trivial hx s θ _
  | mono _ _ i => exact i hx

omit [Racked Z]

theorem Turns.comm (k : Turns M p L) (u : a.Good M) (h : Pat M a q f)
    (s : Signal) (θ) {x} (hx : x ∈ M.s) :
    L (sectionOf s f θ) x = sectionOf s (fun ρ => L (f ρ)) θ x := by
  refine bin_ext fun j => ?_
  exact (mixes_comm (k j) u h s θ hx).trans (map_sectionOf (binL j) s _ θ x).symm

theorem Turns.pure (k : Turns M p L) (u : a.Good M) (h : Pat M a q f)
    {s} (e : PureOn s f M.s) : PureOn s (fun θ => L (f θ)) M.s := by
  intro x hx θ
  rw [← k.comm u h s θ hx]
  exact k.congr () (Filter.eventuallyEq_of_mem (domain_nhds u.cozy hx) (fun y hy => e y hy θ))

theorem Turns.along (k : Turns M p L) (u : a.Good M) (h : Pat M a q f)
    {s N} (v : M.Sat N) (e : Along M s N f) : Along M s N (fun θ => L (f θ)) where
  pure := k.pure u h e.pure
  silent θ _ hx hw := k.of_eventually_zero ()
    (Filter.eventually_of_mem (u.cozy.nhds hx) (fun _ hy =>
      e.silent θ _ (u.cozy.sub hx hy) ((v hx hy).mpr hw)))

end

/-! ## Specific operators -/

/-- Intermediate loss used inside the solvers. -/
scoped notation "debitG" => (10^40 : ℝ)

variable [ArcTheory]

theorem turns_opt {M : Mesh (TS K)} {V} (h : Fringe M.pad (-100 * σG) V) :
    Turns M (-debitG) (Mono.Opt V) :=
  (Mono.cooks_opt (V := fun _ => V)
    (hearth_holds h.fst.ofK)
    (fun j => hearth_holds (h.snd.fst.apply j).ofK)
    (fun j => hearth_holds (h.snd.snd.apply j).ofK)).mono (by change _ ≤ _ - ΛG; rarith)

variable {M : Mesh (KV 4)}

theorem WallBounds.turns {Y : Type} [Bins Y] {l : Mono.Coeff Y} {b}
    (w : WallBounds M b l) (e : b ≤ 1) :
    Turns M (-debitG) l.yy := by
  have g : Fringe M.pad 0 (Mono.colorM l.g) := .matrix (fun i j => (w.g.entry i j).ofK)
  refine (Waves.cooks_YY (j := fun _ => l.j) (k := fun _ => l.k)
    (hearth_keeps g)
    (fun _ _ _ => hearth_holds (w.j ..))
    (fun _ _ => hearth_holds (w.k ..))).mono ?_
  change _ ≤ min (0 - ΛG - ΛG) (min (-b - ΛG) _)
  refine le_min ?_ (le_min ?_ ?_) <;> rarith [e]

theorem turns_trace {Y : Type} [Bins Y] (h : Fringe M.pad 0 dr) :
    Turns M (-debitG) (Mono.cookTrace (Y := Y)) :=
  (Mono.cooks_trace (by change 0 ≤ ΛG; rarith)
    (fun j => hearth_holds (h.apply j).neg.ofK)).mono (by change _ ≤ -ΛG; rarith)

theorem turns_exterior {g : Waves.X → Waves.M} {T : KV 4 → KV 4}
    (hg : Fringe M.pad (-100 * σG) g)
    (hu : Fringe M.pad (-100 * σG) (fun x => (g x)⁻¹))
    (ht : Fringe M.pad (-100 * σG) T) :
    Turns M (-debitG) (Waves.Rack g (Mono.colorV T)) ∧
    Turns M (-debitG) (Waves.Aug g (Mono.colorV T)) := by
  have hv : Fringe M.pad (-100 * σG) (Mono.colorV T) := .pi (fun j => (ht.apply j).ofK)
  have step : -ΛG ≤ -100 * σG := by rarith
  have f : Waves.Fetch (hearth M) ΛG (fun _ => g) :=
    { nonneg := by rarith
      cost := le_rfl
      met := hearth_keeps (hg.mono step)
      u := hearth_keeps (hu.mono step) }
  have t := hearth_keeps (hv.mono step)
  exact ⟨(f.rack t).mono (by rarith), (f.aug t).mono (by rarith)⟩

end

/-! ## Fourier pairs for PDE

We also want to commute equations through Fourier series. A `Pair`
packages an actual angle-dependent field with its coefficients. It
only requires a little spatial regularity (each point has some
disc of regularity for all angles). Then any `Turns` operation
preserves pairing.
-/

open Filter

variable {A A₀ : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [Reps A A₀] [AddCommGroup A₀] [Module ℝ A₀] [RepsCart A A₀]
  {X X₀ : Type} [AddCommGroup X] [Module K X] [Prices X] [Arcs X] [Cart X]
  [Reps X X₀] [AddCommGroup X₀] [Module ℝ X₀] [RepsCart X X₀]
  {Y Y₀ : Type} [AddCommGroup Y] [Module K Y] [Prices Y] [Arcs Y] [Cart Y]
  [Reps Y Y₀] [AddCommGroup Y₀] [Module ℝ Y₀] [RepsCart Y Y₀]
variable [Module KC Y] [IsScalarTower K KC Y]

/-- A field `f` depending on angles (of type `A`) and
space (of type `X`), paired with its Fourier coefficients `F`. -/
structure Pair (M : Mesh X) (f F : A → X → Y) : Prop where
  lifts {x} : x ∈ M.s → Lifts (fun θ => f θ x)
  periodic {x} : x ∈ M.s → PeriodicZ (fun θ => f θ x)
  hol {x} : x ∈ M.s → ∀ᶠ r in atTop, ∀ θ, Hol (f θ) (disc r x)
  coeff {x} : x ∈ M.s → ∀ {k}, CartInt k → fourierCoeffZ (fun θ => f θ x) k = F k x

/- The remaining arguments use a uniform Cartesian context, even
where individual lemmas would need fewer typeclasses. These are
internal to the profile resolver. -/

set_option linter.unusedSectionVars false

namespace Pair

variable {M : Mesh X} {f F : A → X → Y}

theorem eq_iff [FourierTheory] (p : Pair M f F) {g G} (q : Pair M g G)
    {x} (hx : x ∈ M.s) :
    (∀ θ, f θ x = g θ x) ↔ (∀ k, CartInt k → F k x = G k x) := by
  constructor
  · intro h k hk
    rw [← p.coeff hx hk, ← q.coeff hx hk, funext h]
  · intro h
    refine congrFun (fourierCoeffZ_inj (p.lifts hx) (p.periodic hx) (q.lifts hx)
      (q.periodic hx) (fun k hk => ?_))
    rw [p.coeff hx hk, q.coeff hx hk, h k hk]

theorem inside (c : M.Cozy) {x} (hx : x ∈ M.s) :
    ∀ᶠ r in atTop, disc r x ⊆ M.s :=
  (eventually_ge_atTop M.cost).mono (fun _ hr =>
    (disc_anti hr).trans ((c.disc hx).trans (c.sub hx)))

theorem congr (p : Pair M f F) (c : M.Cozy)
    {g G} (e : ∀ θ, Set.EqOn (f θ) (g θ) M.s)
    (d : ∀ k, CartInt k → Set.EqOn (F k) (G k) M.s) :
    Pair M g G := by
  refine
    { hol := fun hx => ((p.hol hx).and (inside c hx)).mono (fun _ h θ =>
        (h.1 θ).congr ((e θ).mono h.2))
      lifts := ?_
      periodic := ?_
      coeff := ?_ }
  all_goals
    intro x hx
    rw [← funext (fun θ => e θ hx)]
  exact p.lifts hx
  exact p.periodic hx
  exact fun hk => (p.coeff hx hk).trans (d _ hk hx)

theorem holAt (p : Pair M f F) {x} (hx : x ∈ M.s) (θ) :
    HolAt (f θ) x :=
  holAt_iff.mpr <| (p.hol hx).mono (fun _ h => h θ)

theorem holAt_coeff [FourierTheory] (p : Pair M f F) (c : M.Cozy)
    {x} (hx : x ∈ M.s) {k} (hk : CartInt k) :
    HolAt (F k) x := by
  obtain ⟨r,hf,hr⟩ := ((p.hol hx).and (inside c hx)).exists
  refine ⟨r, fun g hg hd => ?_⟩
  have hs : Set.MapsTo g delta M.s := hd.mono_right hr
  have h := (arc_iff_fourierCoeffZ (fun _ ht => p.lifts (hs ht))
    (fun _ ht => p.periodic (hs ht))).mp (fun θ => hf θ hg hd) k hk
  exact h.congr (fun _ ht => p.coeff (hs ht) hk)

theorem add (p : Pair M f F) {g G} (q : Pair M g G) :
    Pair M (fun θ x => f θ x + g θ x) (fun k x => F k x + G k x) where
  lifts hx := (p.lifts hx).add (q.lifts hx)
  periodic hx θ v hv := congrArg₂ _ (p.periodic hx θ v hv) (q.periodic hx θ v hv)
  hol hx := ((p.hol hx).and (q.hol hx)).mono (fun _ h θ => (h.1 θ).add (h.2 θ))
  coeff hx _ hk := by rw [fourierCoeffZ_add, p.coeff hx hk, q.coeff hx hk]

theorem zero : Pair M (fun (_ : A) _ => (0:Y)) (fun _ _ => 0) where
  lifts _ := .const _
  periodic _ _ _ _ := rfl
  hol _ := Eventually.of_forall (fun _ _ => .const _)
  coeff _ _ _ := fourierCoeffZ_zero _

variable {Z Z₀ : Type} [AddCommGroup Z] [Module K Z] [Prices Z] [Arcs Z] [Cart Z]
  [Reps Z Z₀] [AddCommGroup Z₀] [Module ℝ Z₀] [RepsCart Z Z₀]
variable [Module KC Z] [IsScalarTower K KC Z]

theorem linear (p : Pair M f F) (L : Y →ₗ[KC] Z) :
    Pair M (fun θ x => L (f θ x)) (fun k x => L (F k x)) where
  lifts hx := (p.lifts hx).linear (L.restrictScalars K)
  periodic hx θ v hv := congrArg L (p.periodic hx θ v hv)
  hol hx := (p.hol hx).mono (fun _ h θ => (h θ).linear (L.restrictScalars K))
  coeff hx _ hk := by rw [← map_fourierCoeffZ, p.coeff hx hk]

theorem smul (p : Pair M f F) {c : X → KC} (hc : ∀ x ∈ M.s, HolAt c x) :
    Pair M (fun θ x => c x • f θ x) (fun k x => c x • F k x) where
  lifts {x} hx := (p.lifts hx).linear ((LinearMap.lsmul KC Y (c x)).restrictScalars K)
  periodic hx θ v hv := congrArg _ (p.periodic hx θ v hv)
  hol hx := ((holAt_iff.mp (hc _ hx)).and (p.hol hx)).mono (fun _ h θ => h.1.smul' (h.2 θ))
  coeff hx _ hk := by rw [fourierCoeffZ_smul, p.coeff hx hk]

theorem of_bin [Bins Y] [Binned Y] [Racked Y]
    (p : ∀ j, Pair M (fun θ x => bin j (f θ x)) (fun k x => bin j (F k x))) :
    Pair M f F where
  periodic hx θ v hv := bin_ext fun j => (p j).periodic hx θ v hv
  lifts {x} hx := by
    have d : Lifts (fun θ => binEquiv (f θ x)) := .pi (fun j => (p j).lifts hx)
    exact (d.linear binEquiv.symm.toLinearMap).congr
      (fun _ _ => binEquiv.symm_apply_apply _)
  hol hx := (eventually_all.mpr (fun j => (p j).hol hx)).mono
    (fun _ h θ => Racked.hol_iff.mpr (fun j => h j θ))
  coeff hx _ hk := bin_ext fun j =>
    (map_fourierCoeffZ (binLC j) _ _).trans ((p j).coeff hx hk)

theorem prod (p : Pair M f F) {g G : A → X → Z} (q : Pair M g G) :
    Pair M (fun θ x => (f θ x,g θ x)) (fun k x => (F k x,G k x)) := by
  have t := (p.linear (LinearMap.inl KC _ Z)).add (q.linear (LinearMap.inr KC Y _))
  simpa using t

variable [IntegrationTheory] [ArcTheory]

theorem lifts_diff (p : Pair M f F) (c : M.Cozy) {x} (hx : x ∈ M.s) (v : X) :
    Lifts (fun θ => difZ (f θ) x v) := by
  obtain ⟨r,hf,hr⟩ := ((p.hol hx).and (inside c hx)).exists
  have d (a b) : IntegrableZ (fun θ => difZ (f θ) x v) (boxZ a b) :=
    integrableZ_difZ_hol (f := fun y θ => f θ y) (fun θ _ => hf θ)
      (fun _ hy => ((p.lifts (hr hy)).mono (Set.subset_univ _)).integrableZ) (.disc r x) v
  refine .of_price fun q => ?_
  obtain ⟨u,hu⟩ := exists_lt q
  let e (w : K) : A := Cart.coord.symm (fun _ => w)
  refine (d (e (-mon u)) (e (mon u))).lifts.mono (fun _ h j => ?_)
  simp only [e, LinearEquiv.apply_symm_apply]
  exact Set.mem_uIcc.mpr (.inl (abs_le.mp (((Cart.price_coord.mpr h.2 j).high hu).abs_lt_mon.le)))

theorem diff {f F : A → X → KC} (p : Pair M f F) (c : M.Cozy) (v : X) :
    Pair M (fun θ x => difZ (f θ) x v) (fun k x => difZ (F k) x v) where
  lifts hx := p.lifts_diff c hx v
  periodic hx θ w hw := difZ_congr (eventuallyEq_of_mem (domain_nhds c hx)
    (fun _ hy => p.periodic hy θ w hw)) _
  hol hx := (p.hol hx).mono (fun _ h θ => (h θ).hol_difZ_const (.disc ..) v)
  coeff {x} hx k hk := by
    obtain ⟨r,hf,hr⟩ := ((p.hol hx).and (inside c hx)).exists
    have hw : Lifts (waveZ (-k)) := ((LiftsOn.const (-k)).pairZ .id).wave
    have h := hasDifZ_integralZ_finite_hol (μ := unitZ)
      (f := fun y θ => waveZ (-k) θ * f θ y)
      (fun θ _ => (Hol.const _).mul (hf θ))
      (fun _ hy => (hw.mul (p.lifts (hr hy))).mono (Set.subset_univ _)) (.disc r x) v
    rw [fourierCoeffZ_apply]
    refine Eq.trans ?_ (Eq.trans h.difZ.symm (difZ_congr
      (eventuallyEq_of_mem (domain_nhds c hx) (fun _ hy => ?_)) _))
    · refine integralZ_congr' (fun θ _ => ?_)
      rw [(HolAt.const _).difZ_mul (p.holAt hx θ), difZ_const, zero_mul, zero_add, smul_eq_mul]
    · rw [← p.coeff hy hk, fourierCoeffZ_apply]; rfl

variable [Bins Y] [Binned Y]

open Mono

theorem mixes (p : Pair M f F) (c : M.Cozy) (b : M.cost ≤ 1)
    {w} {L : Unit → (X → Y) → X → KC} (k : Mixes (hearth M) w L) :
    Pair M (fun θ => L () (f θ)) (fun t => L () (F t)) := by
  induction k with
  | input j => exact p.linear (binLC j)
  | zero => exact .zero
  | add _ _ i j => exact i.add j
  | mul hc _ i => exact i.smul (fun _ hx => hearth_tame c b hx hc)
  | diff _ _ i => exact i.diff c _
  | mono _ _ i => exact i

theorem turns [Bins Z] [Binned Z] [Racked Z]
    (p : Pair M f F) (c : M.Cozy) (b : M.cost ≤ 1)
    {w} {L : (X → Y) → X → Z} (k : Turns M w L) :
    Pair M (fun θ => L (f θ)) (fun t => L (F t)) :=
  of_bin (fun j => p.mixes c b (k j))

theorem traceZ [Racked Y] [FourierTheory]
    {M : Mesh (KV 4)} {f F : A → KV 4 → Y}
    (p : Pair M f F) (c : M.Cozy) (b : M.cost ≤ 1)
    (hd : Fringe M.pad 0 AxK.dr) :
    Pair M (fun θ => Cache.traceZ (f θ)) (fun t => Cache.traceZ (F t)) :=
  (p.turns c b (turns_trace hd)).congr c
    (fun _ _ hx => cookTrace_eq (p.holAt hx _))
    (fun _ hk _ hx => cookTrace_eq (p.holAt_coeff c hx hk))

end Pair

/-! ## Two kinds of coupled system

We can then solve equations on either side of the pair.
The resolver's harmonic argument will be generic in the equation
itself, given this stability. Here we provide it both for bulk
equations and for the pair of wall legs.
-/

abbrev Law (β γ X Y : Type) :=
  (β → X → Y) → (γ → X → Y) → Prop

variable {β γ : Type}

/-- Stable under taking Fourier coefficients. -/
def StableAt (A : Type) {A₀ : Type} [AddCommGroup A] [Module K A] [Prices A]
    [Arcs A] [Cart A] [Reps A A₀] (M : Mesh X) (E : Law β γ X Y) : Prop :=
  ∀ ⦃f F : β → A → X → Y⦄ ⦃h H : γ → A → X → Y⦄,
    (∀ j, Pair M (f j) (F j)) → (∀ j, Pair M (h j) (H j)) →
    ((∀ θ, E (fun j => f j θ) (fun j => h j θ)) ↔
      ∀ k, CartInt k → E (fun j => F j k) (fun j => H j k))

structure Stable (M : Mesh X) (E : Law β γ X Y) : Prop where
  ang : StableAt Ang M E
  line : StableAt K M E

/-- Bulk system with one branch. -/
def Body (M : Mesh X) (L : (X → Y) → X → Y) : Law Unit Unit X Y :=
  fun f h => ∀ x ∈ M.s, L (h ()) x = f () x

/-- Bulk data rows (indexed by leg), and Cauchy data rows. -/
abbrev Seats := Bool ⊕ Bool

/-- Two-leg system with Cauchy condition. -/
def Duet (M : Mesh (KV 4)) (L : (KV 4 → Y) → KV 4 → Y) :
    Law Seats Bool (KV 4) Y :=
  fun f h =>
    (∀ l, ∀ x ∈ M.s, L (h l) x = f (.inl l) x) ∧
    ∀ x ∈ M.s, z x = 0 →
      Cache.traceZ (h true) x + Cache.traceZ (h false) x = (f (.inr true) x, f (.inr false) x)

variable [Bins Y] [Binned Y] [Racked Y]
  [IntegrationTheory] [FourierTheory] [ArcTheory] {p : ℝ}

include A₀

theorem stableAt_body {M : Mesh X} {L} (c : M.Cozy) (b : M.cost ≤ 1)
    (k : Turns M p L) :
    StableAt A M (Body (Y := Y) (X := X) M L) := by
  intro f F h H pf ph
  have e := (ph ()).turns c b k
  exact
    ⟨fun s _ ht x hx => (e.eq_iff (pf ()) hx).mp (fun θ => s θ x hx) _ ht,
     fun s _ x hx => (e.eq_iff (pf ()) hx).mpr (fun t ht => s t ht x hx) _⟩

theorem stableAt_duet {M : Mesh (KV 4)} {L} (c : M.Cozy) (b : M.cost ≤ 1)
    (k : Turns M p L) (d : Fringe M.pad 0 AxK.dr) :
    StableAt A M (Duet (Y := Y) M L) := by
  intro f F h H pf ph
  have e (l) := (ph l).turns c b k
  have u := ((ph true).traceZ c b d).add ((ph false).traceZ c b d)
  have v := (pf (.inr true)).prod (pf (.inr false))
  constructor
  · exact fun s _ ht =>
      ⟨fun l x hx => ((e l).eq_iff (pf (.inl l)) hx).mp (fun θ => (s θ).1 l x hx) _ ht,
       fun x hx hz => (u.eq_iff v hx).mp (fun θ => (s θ).2 x hx hz) _ ht⟩
  · exact fun s _ =>
      ⟨fun l x hx => ((e l).eq_iff (pf (.inl l)) hx).mpr (fun t ht => (s t ht).1 l x hx) _,
       fun x hx hz => (u.eq_iff v hx).mpr (fun t ht => (s t ht).2 x hx hz) _⟩

omit A₀

theorem stable_body {M : Mesh X} {L : (X → Y) → X → Y} (c : M.Cozy) (b : M.cost ≤ 1)
    (k : Turns M p L) :
    Stable M (Body M L) :=
  ⟨stableAt_body c b k, stableAt_body c b k⟩

theorem stable_duet {M : Mesh (KV 4)} {L : (KV 4 → Y) → KV 4 → Y} (c : M.Cozy) (b : M.cost ≤ 1)
    (k : Turns M p L) (d : Fringe M.pad 0 AxK.dr) :
    Stable M (Duet M L) :=
  ⟨stableAt_duet c b k d, stableAt_duet c b k d⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Profile
