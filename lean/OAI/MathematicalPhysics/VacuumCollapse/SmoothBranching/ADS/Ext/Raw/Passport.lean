module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BRawSkip
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BRawTuner
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.UniformZ.BRawRegularDif
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Geometry
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationDisc
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Effective layers: averaging, secant bounds, propagation

Proof of `RawTheory`, `RawTune`, `SkipTheory`.
See ADS bchirp, especially “Equations at successive frequency scales.”

Quantities to be averaged need not have any global price. We only use the width to have
some jointly liftable spatial derivatives and to localize the calculation on discs on
which all clock slices pass arc tests. This gives commutation of clock averages through
the jet. Linear curvature operation on this jet commutes too, even on a completely wild
background since spatial points are now treated individually. The resulting rules extend
to several clocks, though the layer propagation itself will only need one at a time.

Second, we prove the recursive estimates for effective operators. In both the
Lipschitz and recovery arguments a joint estimate is obtained using the layer
before the average; we split that estimate into means and oscillations. The
latter give a bootstrap using one-frequency inversion; the former then give
the desired more effective estimate.

Third, see "Prices on a patch" below: local estimates for curvature,
including a second-order error bound.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Raw.Passport

set_option autoImplicit false

@[expose] public section
noncomputable section

section
open ZoomCalc

variable [Zoom]

open Clocks
attribute [local instance 1001] AddCommGroup.toAddCommMonoid

variable {i : Type} [Finite i] {α : Type} {ι : α → Type}
  [LinearOrder α] [Finite α] [∀ a, Finite (ι a)]
variable {w v p : ℝ}

-- Below we keep the full Cartesian and analytic parameter context on these
-- internal lemmas; as with RawTheory's binders, these instances may not be
-- needed individually. This also simplifies the interface at call sites.

set_option linter.unusedSectionVars false
variable [ArcTheory] [IntegrationTheory] [TransferTheory] [FilterTheory] [GenericTheory]

section Averages

variable {B S : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  [Reps B S] [AddCommGroup S] [Module ℝ S] [RepsCart B S]
  {X : Type}

theorem clockMean_price {f : Clock i × X → B} {x : X}
    (hl : Lifts (fun t => f (t, x))) (hp : Price p (fun t => f (t, x))) :
    Price p (Clock.mean f x) := by
  rw [← zero_add p]
  exact price_integralZ_finite (by rw [unitZ_mass]; exact .one) (hl.restrict _) (fun t _ => hp t)

/-- Putting back a clock preserves the width. -/
theorem setting (a : α) :
    UniformZ w (fun z : Clocks ι × Clock (ι a) => Function.update z.1 a z.2) := by
  refine .pi fun b => ?_
  by_cases h : b = a
  · subst b
    simp only [Function.update_self]
    exact .snd .id
  simp only [Function.update_of_ne h]
  exact UniformZ.id.fst.apply b

theorem mem_set (a : α) {t t' : Clocks ι} {s s' : Clock (ι a)}
    (ht : t ∈ disc w t') (hs : s ∈ disc w s') :
    Function.update t a s ∈ disc w (Function.update t' a s') := by
  rw [mem_disc, high_pi_iff]
  intro b
  rw [Pi.sub_apply]
  by_cases h : b = a
  · subst b
    simpa only [Function.update_self] using mem_disc.mp hs
  simp only [Function.update_of_ne h]
  exact (mem_disc.mp ht).apply b

theorem lifts_put (a : α) {f : Clocks ι → B} (hf : Lifts f) :
    Lifts (fun z : Clocks ι × Clock (ι a) => f (Function.update z.1 a z.2)) :=
  (setting (w := 0) a).lifts.post hf

theorem before_bound {f : Clocks ι × X → B} {x : X}
    (hf : Lifts (fun θ => f (θ, x))) (hp : Price p (fun θ => f (θ, x))) (s : Set α) :
    Lifts (fun θ => before s f (θ, x)) ∧ Price p (fun θ => before s f (θ, x)) := by
  induction s using setInduction with
  | empty => rw [before_empty]; exact ⟨hf, hp⟩
  | insertMax a s hs ih =>
    have hl := lifts_put a ih.1
    simp only [before_insert _ hs]
    refine ⟨LiftsOn.integralZ_finite ?_, fun θ => clockMean_price ?_ (fun _ => ih.2 _)⟩
    · exact hl.restrict _
    · exact ((LiftsOn.const θ).pair .id).post hl

variable {R : Type} [AddCommGroup X] [Module K X] [Prices X] [Arcs X] [Cart X]
  [Reps X R] [AddCommGroup R] [Module ℝ R] [RepsCart X R]

theorem mean_uniform {f : Clock i × X → B} (hf : UniformZ w f) :
    UniformZ w (Clock.mean f) := by
  constructor
  · apply LiftsOn.integralZ_finite
    exact (LiftsOn.id.snd.pair (.fst .id)).post hf.lifts
  · intro x
    apply hol_integralZ
    · exact fun t _ => (hf.fix_fst t).hol x
    · exact fun y _ => ((hf.fix_snd y).lifts.restrict _).integrableZ

section Means

variable {f : Clocks ι × X → B}

theorem join_uniform (hf : UniformZ w f) (a : α) :
    UniformZ w (fun z : Clock (ι a) × (Clocks ι × X) =>
      f (Function.update z.2.1 a z.1, z.2.2)) := by
  have h : UniformZ w (fun z : Clock (ι a) × (Clocks ι × X) =>
      Function.update z.2.1 a z.1) := by
    refine (setting (w := w) a).comp
      (f := fun z : Clock (ι a) × (Clocks ι × X) => (z.2.1, z.1))
      (.pair (.fst (.snd .id)) (.fst .id)) (fun x y hy => ?_)
    rw [disc_prod] at hy ⊢
    rw [disc_prod] at hy
    exact ⟨hy.2.1, hy.1⟩
  refine hf.comp (h.pair (.snd (.snd .id))) (fun x y hy => ?_)
  rw [disc_prod] at hy ⊢
  rw [disc_prod] at hy
  exact ⟨mem_set _ hy.2.1 hy.1, hy.2.2⟩

theorem focus_uniform (hf : UniformZ w f) (a : α) (θ : Clocks ι) :
    UniformZ w (focus a f θ) := by
  refine (join_uniform hf a).comp (f := fun z : Clock (ι a) × X => (z.1, θ, z.2))
    (.pair (.fst .id) (.pair (.const _) (.snd .id))) (fun x y hy => ?_)
  rw [disc_prod] at hy ⊢
  rw [disc_prod]
  exact ⟨hy.1, mem_disc_self, hy.2⟩

theorem mean_uniform_all (hf : UniformZ w f) (a : α) : UniformZ w (mean a f) :=
  mean_uniform (join_uniform hf a)

theorem before_uniform (hf : UniformZ w f) (s : Set α) : UniformZ w (before s f) := by
  induction s using setInduction with
  | empty => rwa [before_empty]
  | insertMax a s hs ih => rw [before_insert _ hs]; exact mean_uniform_all ih _

theorem proj_uniform (hf : UniformZ w f) (a : α) : UniformZ w (proj a f) := by
  rw [proj_eq]
  exact (before_uniform hf _).sub' (before_uniform hf _)

theorem before_price (hf : UniformZ w f) (hp : Price p f) (s : Set α) :
    Price p (before s f) :=
  fun z => (before_bound (f := f) ((hf.fix_snd z.2).lifts) (fun θ => hp (θ, z.2)) s).2 z.1

end Means

/-! ## Reducing a commutation rule to a single average -/

section Wire

variable {Θ C : Type}

/-- Apply an operator with shifts frozen. -/
def run (P : (K4 → B) → K4 → C) (f : Θ × K4 → B) : Θ × K4 → C :=
  fun z => P (freeze f z.1) z.2

variable [AddCommGroup C] [Module K C] [Prices C] [Arcs C] [Cart C]

def Wire (P : (K4 → B) → K4 → C) : Prop :=
  ∀ ⦃i : Type⦄ [Finite i] {w : ℝ} {f : Clock i × K4 → B}, UniformZ w f →
    Clock.mean (run P f) = P (Clock.mean f)

variable {P : (K4 → B) → K4 → C} {f : Clocks ι × K4 → B}

theorem Wire.mean_comm (h : Wire P) (hf : UniformZ w f) (a : α) :
    mean a (run P f) = run P (mean a f) := by
  funext ⟨θ, x⟩
  exact congrFun (h (focus_uniform hf a θ)) x

theorem Wire.before_comm (h : Wire P) (hf : UniformZ w f) (s : Set α) :
    before s (run P f) = run P (before s f) := by
  induction s using setInduction with
  | empty => rw [before_empty, before_empty]
  | insertMax a s hs ih =>
    rw [before_insert _ hs, before_insert _ hs, ih]
    exact h.mean_comm (before_uniform hf _) _

theorem Wire.proj_comm (h : Wire P) (hf : UniformZ w f)
    (hsub : ∀ {F G : K4 → B}, UniformZ w F → UniformZ w G → P (F-G) = P F - P G)
    (a : α) :
    proj a (run P f) = run P (proj a f) := by
  rw [proj_eq, proj_eq, h.before_comm hf, h.before_comm hf]
  funext ⟨t, x⟩
  exact (congrFun (hsub ((before_uniform hf (Set.Iio a)).fix_fst t)
    ((before_uniform hf (Set.Iic a)).fix_fst t)) x).symm

theorem Wire.id : Wire (fun g : K4 → B => g) :=
  @fun _ _ _ _ _ => rfl

theorem Wire.pi {j : Type} [Finite j] {Q : (K4 → B) → K4 → j → C}
    (h : ∀ a, Wire (fun g x => Q g x a)) :
    Wire Q := by
  intro i _ w g hg
  funext x a
  exact ((Clock.mean_map (fun _ => LinearMap.proj a) (run Q g) x).symm.trans
    (congrFun (h a hg) x))

variable {D : Type} [AddCommGroup D] [Module K D] [Prices D] [Arcs D] [Cart D]

theorem Wire.post (h : Wire P) (l : K4 → C →ₗ[K] D) :
    Wire (fun g x => l x (P g x)) := by
  intro i _ w g hg
  funext x
  refine (Clock.mean_map l (run P g) x).trans ?_
  rw [h hg]

theorem Wire.pair {Q : (K4 → B) → K4 → D} (hp : Wire P) (hq : Wire Q) :
    Wire (fun g x => (P g x, Q g x)) := by
  intro i _ w g hg
  let k := run (fun u x => (P u x, Q u x)) g
  funext x
  apply Prod.ext
  · exact (Clock.mean_map (fun _ => LinearMap.fst K C D) k x).symm.trans (congrFun (hp hg) x)
  · exact (Clock.mean_map (fun _ => LinearMap.snd K C D) k x).symm.trans (congrFun (hq hg) x)

end Wire

/-! ## Spatial differentiation -/

theorem dx_uniform {f : X × K4 → B} (hf : UniformZ w f) (a : Fin 4) :
    UniformZ w (dx a f) := by
  have e : dx a f = fun z => difZ f z (0, Pi.single a 1) := by
    funext ⟨t, x⟩
    refine difZ_congr_line (Filter.Eventually.of_forall ?_)
    simp only [freeze, Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero, implies_true]
  rw [e]
  exact hf.difZ_dir _

omit [ArcTheory] [IntegrationTheory] [TransferTheory] [FilterTheory] [GenericTheory] in
theorem unit_price (a : Fin 4) : Price 0 (Pi.single a 1 : K4) := by
  intro j
  rw [Pi.single_apply]
  split
  · exact .one
  · exact .zero

theorem dx_price {f : X × K4 → B} (hf : UniformZ w f) (hp : Price p f) (a : Fin 4) :
    Price (p - w) (dx a f) := by
  rintro ⟨t, x⟩
  rw [← add_zero p]
  exact (hf.fix_fst t).price_difZ (fun y => hp (t, y)) (unit_price a) x

theorem D_wire (a : Fin 4) : Wire (Cal.D a (E := B) (F := K)) := by
  intro i _ v g hg
  funext x
  symm
  have h := hasDifZ_integralZ_finite_hol (μ := unitZ) (f := fun y t => g (t, y))
    (fun t _ => (hg.fix_fst t).hol x)
    (fun y _ => (hg.fix_snd y).lifts.restrict _)
    (.disc v x) (Pi.single a 1)
  exact h.difZ

theorem dx_before {f : Clocks ι × K4 → B} (hf : UniformZ w f) (a : Fin 4) (s : Set α) :
    dx a (before s f) = before s (dx a f) := by
  have h := (D_wire a).before_comm hf s
  exact h.symm

theorem dx_proj {f : Clocks ι × K4 → B} (hf : UniformZ w f) (a : Fin 4) (j : α) :
    dx a (proj j f) = proj j (dx a f) := by
  have h := (D_wire a).proj_comm hf (fun hp hq =>
    funext fun x => (hp.holAt x).difZ_sub (hq.holAt x) _) j
  exact h.symm

end Averages

/-! ## The consumed spatial jets -/

variable [Cal.ZoomTheory]

variable {X R : Type} [AddCommGroup X] [Module K X] [Prices X] [Arcs X] [Cart X]
  [Reps X R] [AddCommGroup R] [Module ℝ R] [RepsCart X R]

def first (a : Fin 4) (Y : MF) (x : K4) : KM :=
  EE.Spot.dm Y x a

theorem nice_of_uniform {Y : MF} (hY : UniformZ w Y) (x : K4) : Cal.niceM Y x :=
  Cal.niceM_zoom.mpr (hY.holAt x)

theorem first_eq {Y : MF} (hY : UniformZ w Y) (a : Fin 4) :
    first a Y = Cal.D a Y := by
  ext x j k : 2
  exact ((nice_of_uniform hY x).difZ_D a j k).symm

theorem run_first {Y : Profile X} (hY : UniformZ w Y) (a : Fin 4) :
    run (first a) Y = dx a Y := by
  funext ⟨t, x⟩
  exact congrFun (first_eq (hY.fix_fst t) a) x

theorem first_uniform {Y : Profile X} (hY : UniformZ w Y) (a : Fin 4) :
    UniformZ w (run (first a) Y) := by
  rw [run_first hY]
  exact dx_uniform hY a

theorem first_wire (a : Fin 4) : Wire (first a) := by
  intro i _ w Y hY
  rw [run_first hY, first_eq (mean_uniform hY)]
  exact D_wire a hY

theorem dm_wire : Wire (fun Y : MF => EE.Spot.dm Y) := by
  exact Wire.pi (fun a => first_wire a)

theorem ddm_wire : Wire (fun Y : MF => EE.Spot.ddm Y) := by
  refine Wire.pi (fun a => Wire.pi (fun b => ?_))
  intro i _ w Y hY
  change Clock.mean (run (first a) (run (first b) Y)) = first a (first b (Clock.mean Y))
  rw [first_wire a (first_uniform hY b), first_wire b hY]

theorem dm_uniform {Y : Profile X} (hY : UniformZ w Y) :
    UniformZ w (run EE.Spot.dm Y) :=
  UniformZ.pi fun a => first_uniform hY a

theorem ddm_uniform {Y : Profile X} (hY : UniformZ w Y) :
    UniformZ w (run EE.Spot.ddm Y) :=
  UniformZ.pi fun a => .pi fun b => first_uniform (first_uniform hY b) a

/-! ## Linear operations -/

def Lread (Λ : KC) (g : MF) (x : K4) :
    (KM × (Fin 4 → KM) × (Fin 4 → Fin 4 → KM)) →ₗ[K] KM :=
  ((EE.linDensity_linear Λ (vol g x) (g x) (g x)⁻¹ (EE.Spot.dm g x)
    (EE.Spot.ddm g x)).toLinearMap).restrictScalars K

def divRead (g : MF) (x : K4) :
    (KM × (Fin 4 → KM)) →ₗ[K] (Fin 4 → KC) :=
  ((EE.divDen_linear (gamma g x)).toLinearMap).restrictScalars K

theorem L_wire (Λ : KC) (g : MF) : Wire (L Λ g) := by
  have h := (Wire.id.pair (dm_wire.pair ddm_wire)).post (Lread Λ g)
  exact h

theorem div_wire (g : MF) : Wire (Raw.div g) := by
  have h := (Wire.id.pair dm_wire).post (divRead g)
  exact h

theorem lifts_lin_at {Y : Profile X} (h : UniformZ w Y) (Λ : KC) (g : MF) (x : K4) :
    Lifts (fun t => lin Λ g Y (t, x)) := by
  have h' := h.pair ((dm_uniform h).pair (ddm_uniform h))
  have e := (h'.fix_snd x).lifts.linear (Lread Λ g x)
  exact e

theorem lifts_div_at {Y : Profile X} (h : UniformZ w Y) (g : MF) (x : K4) :
    Lifts (fun t => divergence g Y (t, x)) := by
  have h' := h.pair (dm_uniform h)
  have e := (h'.fix_snd x).lifts.linear (divRead g x)
  exact e

omit [ArcTheory] [IntegrationTheory] [TransferTheory] [FilterTheory] [GenericTheory] in
theorem L_linear (Λ : KC) (g : MF) : EE.Spot.LocalLinear (L Λ g) :=
  EE.Spot.linDensity_linear Λ (vol g) g

omit [ArcTheory] [IntegrationTheory] [TransferTheory] [FilterTheory] [GenericTheory] in
theorem div_linear (g : MF) : EE.Spot.LocalLinear (Raw.div g) :=
  EE.Spot.divDen_linear g

theorem L_zero (Λ : KC) (g : MF) : L Λ g 0 = 0 :=
  funext fun x => (L_linear Λ g).zero x

theorem L_add {Y Z : MF} (hY : UniformZ w Y) (hZ : UniformZ v Z) (Λ : KC) (g : MF) :
    L Λ g (Y + Z) = L Λ g Y + L Λ g Z :=
  funext fun x => (L_linear Λ g).add (nice_of_uniform hY x) (nice_of_uniform hZ x)

theorem L_sub {Y Z : MF} (hY : UniformZ w Y) (hZ : UniformZ v Z) (Λ : KC) (g : MF) :
    L Λ g (Y - Z) = L Λ g Y - L Λ g Z :=
  funext fun x => (L_linear Λ g).sub (nice_of_uniform hY x) (nice_of_uniform hZ x)

theorem mean_lin {Y : MP i} (hY : UniformZ w Y) (Λ : KC) (g : MF) :
    Clock.mean (lin Λ g Y) = L Λ g (Clock.mean Y) :=
  L_wire Λ g hY

theorem before_lin {Y : GM ι} (hY : UniformZ w Y) (Λ : KC) (g : MF) (s : Set α) :
    before s (lin Λ g Y) = lin Λ g (before s Y) :=
  (L_wire Λ g).before_comm hY s

theorem proj_lin {Y : GM ι} (hY : UniformZ w Y) (Λ : KC) (g : MF) (a : α) :
    proj a (lin Λ g Y) = lin Λ g (proj a Y) :=
  (L_wire Λ g).proj_comm hY (fun hf hg => L_sub hf hg Λ g) a

theorem mean_div {Y : MP i} (hY : UniformZ w Y) (g : MF) :
    Clock.mean (divergence g Y) = Raw.div g (Clock.mean Y) :=
  div_wire g hY

theorem before_div {Y : GM ι} (hY : UniformZ w Y) (g : MF) (s : Set α) :
    before s (divergence g Y) = divergence g (before s Y) :=
  (div_wire g).before_comm hY s

/-! ### Joint lift for divergence -/

theorem lifts_sum {f : X → Fin 4 → KC}
    (h : ∀ i, Lifts (fun x => f x i)) : Lifts (fun x => ∑ i, f x i) :=
  LiftsOn.sum (f := fun i x => f x i) (fun i _ => h i)

theorem lifts_gamma {g : MF} (hg : UniformZ v g) (hd : ∀ x, (g x).det ≠ 0) :
    Lifts (gamma g) := by
  have hi : Lifts (fun x => (g x)⁻¹) := by
    simp only [Matrix.inv_def, Ring.inverse_eq_inv]
    exact (hg.det.lifts.inv fun x _ => hd x).smul hg.adjugate.lifts
  have hdm (a : Fin 4) : Lifts (first a g) := by
    rw [first_eq hg]
    exact (hg.difZ_dir _).lifts
  unfold gamma EE.Spot.christ EE.christ
  refine LiftsOn.pi fun i => .pi fun j => .pi fun k => ?_
  refine LiftsOn.mul (.const _) (lifts_sum fun a => ?_)
  exact (hi.entry i a).mul
    ((((hdm j).entry k a).add ((hdm k).entry j a)).sub ((hdm a).entry j k))

theorem lifts_div {F : Profile X} {g : MF} (h : UniformZ w F) (hg : UniformZ v g)
    (hd : ∀ x, (g x).det ≠ 0) : Lifts (divergence g F) := by
  have hl : Lifts (fun z : X × K4 => gamma g z.2) :=
    LiftsOn.id.snd.post (lifts_gamma hg hd)
  unfold divergence Raw.div EE.Spot.divDen EE.divDen
  refine LiftsOn.pi fun i => (lifts_sum fun a => ?_).add (lifts_sum fun a => lifts_sum fun b => ?_)
  · exact ((dm_uniform h).lifts.apply a).entry a i
  · exact (((hl.apply i).apply a).apply b).mul (h.lifts.entry a b)

end

section
open ZoomCalc

variable [Zoom]

open Clock

variable {i : Type} [Finite i] {w p : ℝ}
variable {U : Set K4} {Ω : Set (K4 × K4)} {Λ : KC} {Q : MF → OH}
  {e d c : ℝ}

/-! ## Passing effective operators through a step -/

/-- Like `Pass`, but for proving Lipschitz gains the density needs only be
liftable on clock slices. This makes it possible to include the degenerate
case of no step on one side, for `SkipTheory`. -/
structure Ticket (s : Step i) (prev : Clock i → Layer)
    (g F : MF) (H : OH) (Y A : MP i) (J : OP i) : Prop where
  regular : ∃ w, UniformZ w Y
  lifts (x : K4) : Lifts (fun t => A (t,x))
  dcY : mean Y = 0
  dcA : mean A = F
  vac : s.vac g Y (osc A)
  opt : s.opt g Y J H
  peel (t : Clock i) : prev t (g + freeze Y t) (freeze A t) (freeze J t)

variable {s s' : Step i} {prev prev' : Clock i → Layer}
  {g F g' F' : MF} {H H' : OH} {Y A Y' A' : MP i} {J J' : OP i}

theorem ticket (h : Pass s prev g F H Y A J) : Ticket s prev g F H Y A J :=
  let ⟨_, ha⟩ := h.regularA
  ⟨h.regularY, fun x => (ha.fix_snd x).lifts, h.mean_zero, h.mean, h.vac, h.opt, h.peel⟩

omit [Finite i] in
theorem peel_price (hg : PriceOn U p (g - g')) (hy : Above U p (Y - Y')) (t : Clock i) :
    PriceOn U p ((g + freeze Y t) - (g' + freeze Y' t)) := by
  rw [add_sub_add_comm]
  exact hg.add (hy.freeze t)

omit [Zoom] in
/-- Variant of the bootstrap, with gain, threshold and cost. -/
theorem climb (P : ℝ → Prop) {q : ℝ} (hd : c < d) (hq : q ≤ e - c)
    (h : ∃ b, P b) (mono : ∀ a b, a ≤ b → P b → P a)
    (step : ∀ b, b < q → P b → P (min q (min e (b+d) - c))) :
    P q := by
  refine bootstrap P (sub_pos.mpr hd) h (fun b hb => ?_)
  rcases le_or_gt q b with hb' | hb'
  · exact mono _ _ ((min_le_left ..).trans hb') hb
  refine mono _ _ (le_min (min_le_left ..) ?_) (step b hb' hb)
  apply le_sub_iff_add_le.mpr
  exact le_min ((add_le_add_left (min_le_left ..) _).trans (le_sub_iff_add_le.mp hq))
    ((add_le_add_left (min_le_right ..) _).trans (by rw [add_assoc, sub_add_cancel]))

section Gains
variable [ArcTheory] [IntegrationTheory] [TransferTheory] [FilterTheory] [GenericTheory]

theorem split_estimate {B S : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    [Reps B S] [AddCommGroup S] [Module ℝ S] [RepsCart B S] {f : Clock i × K4 → B}
    (hp : Above U p f) (hl : ∀ x, Lifts (fun t => f (t,x))) :
    PriceOn U p (mean f) ∧ Above U p (osc f) := by
  have hdc : PriceOn U p (mean f) :=
    fun x hx => clockMean_price (hl x) (fun t => hp (t,x) hx)
  exact ⟨hdc, hp.sub hdc.inert⟩

variable [Cal.ZoomTheory]

section Lipschitz

variable (h : Ticket s prev g F H Y A J) (h' : Ticket s' prev' g' F' H' Y' A' J')
  (hs : s.Lip s' Λ U e d c)
  (hl : ∀ t, Layer.Lip (prev t) (prev' t) Λ U e d)
include h h' hs hl

/-- At a price common to both metrics and corrections, obtain the better price,
less the inversion cost, for the corrections. At the same time we already get
the full desired layer estimate at this price. -/
theorem lip_upgrade (hg : PriceOn U p (g - g')) (hy : Above U p (Y - Y')) :
    Above U (min e (p+d) - c) (Y - Y') ∧
    PriceOn U (min e (p+d)) ((F - E Λ g) - (F' - E Λ g')) := by
  have hp : Above U (min e (p+d))
      (((A - inert (E Λ g)) - (A' - inert (E Λ g'))) - lin Λ g (Y - Y')) := by
    refine above_iff.mpr fun t => ?_
    have hr := hl t (h.peel t) (h'.peel t) (peel_price hg hy t)
    have ht := hs.taylor h.vac h'.vac hg hy t
    have id (a u v a' u' v' z : MF) :
        ((a - u) - (a' - u')) + (((u - v) - (u' - v')) - z) =
        ((a - v) - (a' - v')) - z := by abel
    have hi := hr.add ht
    rw [id] at hi
    exact hi
  obtain ⟨u, hu⟩ := h.regular
  obtain ⟨u', hu'⟩ := h'.regular
  have hY : UniformZ (max u u') (Y - Y') :=
    (hu.mono' (le_max_left ..)).sub' (hu'.mono' (le_max_right ..))
  have he := split_estimate hp (fun x => by
    have a := (h.lifts x).sub (LiftsOn.const (E Λ g x))
    have b := (h'.lifts x).sub (LiftsOn.const (E Λ g' x))
    have k := (a.sub b).sub (lifts_lin_at hY Λ g x)
    exact k)
  have zero : mean (lin Λ g (Y - Y')) = 0 := by
    rw [mean_lin hY, mean_sub, h.dcY, h'.dcY, sub_zero, L_zero]
  constructor
  · have hosc := he.2
    rw [osc_sub, osc_sub, osc_sub, osc_sub (f := A'), osc_inert, osc_inert, sub_zero,
      sub_zero, osc_of_mean_zero zero] at hosc
    exact hs.inverts h.vac h'.vac (min_le_left ..) (hs.bound h.vac h'.vac) hosc
  · simpa only [mean_sub, zero, sub_zero, h.dcA, h'.dcA, mean_inert] using he.1

theorem lip_reach (hg : PriceOn U p (g - g')) :
    PriceOn U (min e (p+d) - d) (g - g') ∧
    Above U (min e (p+d) - d) (Y - Y') := by
  have hle : min e (p+d) - d ≤ p := sub_le_iff_le_add.mpr (min_le_right ..)
  refine ⟨hg.mono hle, ?_⟩
  refine climb (fun b => Above U b (Y - Y')) hs.lt
    (sub_le_sub (min_le_left ..) hs.lt.le)
    (hs.bound h.vac h'.vac) (fun _ _ hp hq => hq.mono hp) (fun b hb hy => ?_)
  exact (lip_upgrade h h' hs hl (hg.mono (hb.le.trans hle)) hy).1.mono (min_le_right ..)

theorem lip_end (hg : PriceOn U p (g - g')) :
    Above U (min e (p+d) - c) (Y - Y') ∧
    PriceOn U (min e (p+d)) ((F - E Λ g) - (F' - E Λ g')) := by
  obtain ⟨hx, hy⟩ := lip_reach h h' hs hl hg
  have hfin := lip_upgrade h h' hs hl hx hy
  rwa [sub_add_cancel, min_eq_right (min_le_left ..)] at hfin

theorem light_end (hg : PriceOn U p (g - g'))
    (ha : s.Light s' U Ω Q e d)
    (hb : ∀ t, Layer.Light (prev t) (prev' t) U Ω Q e d) :
    PriceOn Ω (min e (p+d)) ((H - Q g) - (H' - Q g')) := by
  obtain ⟨hx, hy⟩ := lip_reach h h' hs hl hg
  have hle : min e (p+d) - d + d ≤ e := by rw [sub_add_cancel]; exact min_le_left ..
  rw [← sub_add_cancel (min e (p+d)) d]
  refine ha h.vac h.opt h'.vac h'.opt hle hx hy (fun t => ?_)
  have hpeel := hb t (h.peel t) (h'.peel t) (peel_price hx hy t)
  rwa [min_eq_right hle] at hpeel

end Lipschitz

theorem price_sub_Y (h : Pass s prev g F H Y A J) (h' : Pass s' prev' g' F' H' Y' A' J')
    (hs : s.Lip s' Λ U e d c)
    (hl : ∀ t, Layer.Lip (prev t) (prev' t) Λ U e d) (hg : PriceOn U p (g - g')) :
    Above U (min e (p+d) - c) (Y - Y') :=
  (lip_end (ticket h) (ticket h') hs hl hg).1

theorem lip_more (hs : s.Lip s' Λ U e d c)
    (hl : ∀ t, Layer.Lip (prev t) (prev' t) Λ U e d) :
    Layer.Lip (more s prev) (more s' prev') Λ U e d := by
  rintro _ _ _ _ _ _ _ ⟨_, _, _, h⟩ ⟨_, _, _, h'⟩ hg
  exact (lip_end (ticket h) (ticket h') hs hl hg).2

theorem light_more (ha : s.Light s' U Ω Q e d)
    (hb : ∀ t, Layer.Light (prev t) (prev' t) U Ω Q e d)
    (hs : s.Lip s' Λ U e d c)
    (hl : ∀ t, Layer.Lip (prev t) (prev' t) Λ U e d) :
    Layer.Light (more s prev) (more s' prev') U Ω Q e d := by
  rintro _ _ _ _ _ _ _ ⟨_, _, _, h⟩ ⟨_, _, _, h'⟩ hg
  exact light_end (ticket h) (ticket h') hs hl hg ha hb

end Gains

/-! ## Recovery

The peeled divergence is small by recovery on the preceding layer. Changing
the connection preserves its price. The resulting estimate splits into means
(for effective recovery) and oscillations (for pricing the peeled densities).
-/

-- Also in Raw.Divergence, price_div_forward; repeated here to limit imports.

theorem connection {S : MF} {x : K4} (h : Price d (gamma g x - gamma g' x))
    (hp : Price p (S x)) : Price (p+d) (Raw.div g S x - Raw.div g' S x) := by
  intro i
  simp only [Pi.sub_apply, Raw.div, EE.Spot.divDen, EE.divDen,
    add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, ← sub_mul]
  rw [add_comm p]
  exact Price.sum fun a _ => Price.sum fun b _ => (h i a b).mul (hp a b)

theorem rejoin {p : ℝ} (h : Pass s prev g F H Y A J)
    (ho : Above U p (osc A)) (hf : PriceOn U p F) : Above U p A := by
  rw [osc, h.mean] at ho
  simpa only [sub_add_cancel] using ho.add hf.inert

section Recovery
variable [ArcTheory] [IntegrationTheory] [TransferTheory] [FilterTheory] [GenericTheory] [Cal.ZoomTheory]

theorem osc_div (hA : UniformZ w A) (g : MF) :
    osc (divergence g A) = divergence g (osc A) := by
  rw [osc, mean_div hA, osc]
  funext ⟨t, x⟩
  have hs := (div_linear g).sub (nice_of_uniform (hA.fix_fst t) x)
    (nice_of_uniform (mean_uniform hA) x)
  exact hs.symm

section

variable (h : Pass s prev g F H Y A J)
  (hs : s.Rec U e d c) (hr : ∀ t, Layer.Rec (prev t) U e d)
include h hs hr

theorem rec_upgrade (ha : Above U p A) :
    Above U (min e (p+d) - c) (osc A) ∧ PriceOn U (min e (p+d)) (Raw.div g F) := by
  have hp : Above U (min e (p+d)) (divergence g A) := by
    rintro ⟨t, x⟩ hx
    have hp := hr t (h.peel t) (ha.freeze t) x hx
    have hg := hs.small h.vac t x hx
    have hmove := connection (S := freeze A t) hg (ha (t,x) hx)
    have hh := hp.sub (hmove.mono (min_le_right ..))
    rw [sub_sub_cancel] at hh
    exact hh
  obtain ⟨v, hv⟩ := h.regularA
  obtain ⟨hdc, ho⟩ := split_estimate hp (lifts_div_at hv g)
  rw [osc_div hv] at ho
  rw [mean_div hv, h.mean] at hdc
  exact ⟨hs.recInv h.vac (min_le_left ..) ho, hdc⟩

theorem price_A (hf : PriceOn U p F) : Above U (min p (e-c)) A := by
  have hb : ∃ b, Above U b A := by
    obtain ⟨b, hb⟩ := hs.bound h.vac
    exact ⟨min b p, rejoin h (hb.mono (min_le_left ..)) (hf.mono (min_le_right ..))⟩
  refine climb (fun b => Above U b A) hs.lt (min_le_right ..) hb
    (fun _ _ hle ha => ha.mono hle) (fun _ _ ha => ?_)
  exact rejoin h ((rec_upgrade h hs hr ha).1.mono (min_le_right ..))
    ((hf.mono (min_le_left ..)).mono (min_le_left ..))

end

theorem rec_more (hs : s.Rec U e d c) (hr : ∀ t, Layer.Rec (prev t) U e d) :
    Layer.Rec (more s prev) U e d := by
  rintro _ _ _ p ⟨_, _, _, h⟩ hf
  refine (rec_upgrade h hs hr (price_A h hs hr hf)).2.mono (le_min (min_le_left ..) ?_)
  rcases le_total p (e - c) with hl | hl
  · rw [min_eq_left hl]
    exact min_le_right ..
  rw [min_eq_right hl]
  exact (min_le_left ..).trans (sub_le_iff_le_add.mp (sub_le_sub_left hs.lt.le _))

end Recovery

/-! ## Skipping one of the steps -/

variable {r : Layer}

def idle : Step i where
  vac _ Y B := Y = 0 ∧ B = 0
  opt _ _ J H := J = inert H

theorem idle_ticket (h' : r g' F' H') :
    Ticket (idle (i := i)) (fun _ => r) g' F' H' 0 (inert F') (inert H') where
  regular := ⟨0, .const 0⟩
  lifts x := LiftsOn.const (F' x)
  dcY := mean_zero
  dcA := mean_inert _
  vac := ⟨rfl, osc_inert _⟩
  opt := rfl
  peel t := by rwa [freeze_zero, add_zero, freeze_inert, freeze_inert]

omit [Finite i] in
theorem lip_idle (h : s.LipSkip Λ U e d c) : s.Lip idle Λ U e d c where
  lt := h.lt
  inverts := by
    rintro _ _ _ _ _ _ _ hv ⟨rfl, rfl⟩ ht
    simp only [sub_zero]
    exact h.inverts hv ht
  bound := by
    rintro _ _ _ _ _ _ hv ⟨rfl, rfl⟩
    rw [sub_zero]
    exact h.bound hv
  taylor := by
    rintro _ _ _ _ _ _ _ hv ⟨rfl, rfl⟩ _
    simp only [sub_zero, freeze_zero, add_zero, sub_self]
    exact h.taylor hv

omit [Finite i] in
theorem light_idle (h : s.LightSkip U Ω Q e d) : s.Light idle U Ω Q e d := by
  rintro _ _ _ _ _ g' _ _ _ H' _ hv ho ⟨rfl, rfl⟩ rfl hp _
  simp only [sub_zero, freeze_zero, freeze_inert, add_zero]
  exact fun hy => h hv ho hp hy (H' - Q g')

end

section
open ZoomCalc

theorem skip [ArcTheory] [IntegrationTheory] [TransferTheory] [FilterTheory] [GenericTheory]
    [Cal.ZoomTheory] : SkipTheory where
  lip_more_skip := by
    intro z i _ _ _ _ _ _ _ _ _ hs hl
    rintro _ _ _ _ _ _ _ ⟨_, _, _, h⟩ h' hg
    exact (lip_end (ticket h) (idle_ticket h') (lip_idle hs) hl hg).2
  light_more_skip := by
    intro z i _ _ _ _ _ _ _ _ _ _ _ ha hb hs hl
    rintro _ _ _ _ _ _ _ ⟨_, _, _, h⟩ h' hg
    exact light_end (ticket h) (idle_ticket h') (lip_idle hs) hl hg (light_idle ha) hb
  price_Y_skip := by
    intro z i _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h' hs hl hg
    have hY := (lip_end (ticket h) (idle_ticket h') (lip_idle hs) hl hg).1
    rwa [sub_zero] at hY

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Raw.Passport.skip
end

/-!
## Prices on a patch

This finishes the proof of `RawTheory` and `RawTune` (ADS bchirp).
In particular we need a second difference bound for curvature with
crude derivative losses; a mechanism to estimate a secant by a tangent
at a third point handles all such bounds. We work with the actual
density polynomial (in an extended list of variables) and track the
second-order errors starting at the metric jet.

* First we give the price bookkeeping for this comparison, including
  implicit steps for inverse and square root.
* Transfer it through the density calculation at a point.
* Verify the starting prices for fields on discs, then apply the result.
* Finally we use Bianchi; to allow an error we need a derivative bound
  so we also establish arc regularity of the density on a smaller disc.
-/

section
open scoped RealArith
open ZoomCalc
open scoped DualNumber

variable [Zoom] {w p r : ℝ}

/-! ### Right half-plane and price division -/

/-- Real part available as a lower bound at price `w`. -/
structure Bright (w : ℝ) (z : KC) : Prop where
  pos : 0 < z.re
  substantial : Low w z.re

variable {z z' : KC}

theorem Bright.low (h : Bright w z) : Low w z :=
  fun g => h.substantial g.re

theorem Bright.add (h : Bright w z) (k : Bright w z') : Bright w (z + z') := by
  constructor
  · rw [KC.add_re]; exact add_pos h.pos k.pos
  refine h.substantial.of_abs_le ?_
  rw [KC.add_re, abs_of_pos h.pos]
  exact (le_add_of_nonneg_right k.pos.le).trans (le_abs_self _)

theorem Bright.shift (h : Bright w z) (hs : High w (z' - z)) : Bright w z' := by
  have ha := hs.re
  rw [KC.sub_re] at ha
  have hb := ha.abs_lt h.substantial
  rw [abs_of_pos h.pos] at hb
  constructor
  · simpa only [sub_add_cancel, neg_add_cancel] using add_lt_add_left (abs_lt.mp hb).1 z.re
  · simpa only [add_sub_cancel] using h.substantial.add ha

theorem Bright.root (h : Bright w z) (hw : 0 ≤ w) : Bright w z.sqrt := by
  refine ⟨KC.sqrt_re_pos h.pos, ?_⟩
  rw [KC.sqrt_re]
  have ht : z.re ≤ (z.abs + z.re) / 2 :=
    (le_div_iff₀ zero_lt_two).mpr (by
      rw [mul_two]
      exact add_le_add_left ((le_abs_self _).trans z.abs_re_le_abs) _)
  have hl := h.substantial.of_abs_le
    ((abs_of_pos h.pos).le.trans (ht.trans (le_abs_self _)))
  exact (hl.sqrt (h.pos.le.trans ht)).mono (by rarith [hw])

theorem cancel (hz : Low w z) (h : Price (p + w) (z * z')) : Price p z' := by
  simpa only [mul_div_cancel_left₀ _ hz.ne_zero, add_sub_cancel_right] using h.div hz

/-! ### Tracking errors

Dual number (`a`): value at the anchor and linear variation.
Pair (`b`): values at the endpoints of the secant.
Input difference prices: `p` between endpoints, `r` from anchor to endpoints.
`u` records accumulated costs.
-/

def err (a : KC[ε]) (b : Bool → KC) : KC :=
  (b true - b false) - a.snd

structure Sec (p r u : ℝ) (a : KC[ε]) (b : Bool → KC) : Prop where
  anchor : Price (-u) a.fst
  tip (i : Bool) : Price (-u) (b i)
  gap (i : Bool) : Price (r-u) (b i - a.fst)
  span : Price (p-u) (b true - b false)
  rem : Price (p+r-u) (err a b)

variable {a c : KC[ε]} {b d : Bool → KC} {u v : ℝ}

namespace Sec

theorem mono (h : Sec p r u a b) (hu : u ≤ v) : Sec p r v a b :=
  ⟨h.anchor.mono (neg_le_neg hu), fun i => (h.tip i).mono (neg_le_neg hu),
   fun i => (h.gap i).mono (sub_le_sub_left hu _), h.span.mono (sub_le_sub_left hu _),
   h.rem.mono (sub_le_sub_left hu _)⟩

theorem const (hz : Price (-u) z) : Sec p r u (EE.duo z 0) (fun _ => z) := by
  refine ⟨hz, fun _ => hz, ?_, ?_, ?_⟩
  all_goals simp [err, Price.zero]

theorem neg (h : Sec p r u a b) : Sec p r u (-a) (-b) where
  anchor := h.anchor.neg
  tip i := (h.tip i).neg
  gap i := by simpa only [neg_sub'] using! (h.gap i).neg
  span := by simpa only [neg_sub'] using! h.span.neg
  rem := by simpa only [err, neg_sub'] using! h.rem.neg

theorem add (h : Sec p r u a b) (k : Sec p r u c d) :
    Sec p r u (a+c) (b+d) where
  anchor := h.anchor.add k.anchor
  tip i := (h.tip i).add (k.tip i)
  gap i := by simpa only [sub_add_sub_comm] using! (h.gap i).add (k.gap i)
  span := by simpa only [sub_add_sub_comm] using! h.span.add k.span
  rem := by simpa only [err, sub_add_sub_comm] using! h.rem.add k.rem

/-- Mixed terms of second-order size. -/
def cross (a : KC[ε]) (b : Bool → KC) (c : KC[ε]) (d : Bool → KC) : KC :=
  (b true - a.fst) * (d true - d false) + (b true - b false) * (d false - c.fst)

theorem err_mul :
    err (a*c) (b*d) = a.fst * err c d + c.fst * err a b + cross a b c d := by
  simp only [err, Pi.mul_apply, cross]
  change _ - (a.fst * c.snd + a.snd * c.fst) = _
  ring

theorem cross_price (hb : Price (r-u) (b true - a.fst)) (hd : Price (r-v) (d false - c.fst))
    (hp : Price (p-u) (b true - b false)) (hq : Price (p-v) (d true - d false)) :
    Price (p+r-(u+v)) (cross a b c d) :=
  ((hb.mul hq).mono (by rarith)).add ((hp.mul hd).mono (by rarith))

theorem diff {x x' y y' : KC}
    (hx : Price (-u) x) (hy : Price (-v) y')
    (hd : Price (p-u) (x-x')) (he : Price (p-v) (y-y')) :
    Price (p-(u+v)) (x*y - x'*y') := by
  rw [← sub_add_sub_cancel (x*y) (x*y'), ← mul_sub, ← sub_mul]
  exact ((hx.mul he).mono (by rarith)).add ((hd.mul hy).mono (by rarith))

theorem mul (h : Sec p r u a b) (k : Sec p r v c d) :
    Sec p r (u+v) (a*c) (b*d) where
  anchor := (h.anchor.mul k.anchor).mono (by rarith)
  tip i := ((h.tip i).mul (k.tip i)).mono (by rarith)
  gap i := diff (h.tip i) k.anchor (h.gap i) (k.gap i)
  span := diff (h.tip _) (k.tip _) h.span k.span
  rem := by
    rw [err_mul]
    apply Price.add _ (cross_price (h.gap _) (k.gap _) h.span k.span)
    exact ((h.anchor.mul k.rem).mono (by rarith)).add ((k.anchor.mul h.rem).mono (by rarith))

/-! ### Implicit steps

In the remainder estimate for an inverse or a square root, we can solve
for the unknown error in `err_mul`: the cross term uses only first-order
bounds.
-/

theorem inv_gap (h : Price (p - 4*w) (z - z')) (ha : Low w z) (hb : Low w z') :
    Price (p - 6*w) (z⁻¹ - z'⁻¹) := by
  rw [inv_sub_inv ha.ne_zero hb.ne_zero, ← neg_sub z]
  exact (h.neg.div (ha.mul hb)).mono (by rarith)

theorem inv (h : Sec p r (4*w) a b) (ha : Low w a.fst) (hb : ∀ i, Low w (b i))
    (hw : 0 ≤ w) (eqn : a*c = 1) :
    Sec p r (11*w) c b⁻¹ := by
  have eq' : b * b⁻¹ = 1 := funext fun i => mul_inv_cancel₀ (hb i).ne_zero
  have fst : c.fst = a.fst⁻¹ :=
    Eq.symm (inv_eq_of_mul_eq_one_right (congrArg TrivSqZeroExt.fst eqn))
  have anchor : Price (-w) c.fst := fst.symm ▸ ha.inv
  have gap (i) : Price (r - 6*w) (b⁻¹ i - c.fst) := by
    rw [fst]
    exact inv_gap (h.gap i) (hb i) ha
  have span : Price (p - 6*w) (b⁻¹ true - b⁻¹ false) := inv_gap h.span (hb _) (hb _)
  refine ⟨anchor.mono (by rarith [hw]), fun i => (hb i).inv.mono (by rarith [hw]),
    fun i => (gap i).mono (by rarith [hw]), span.mono (by rarith [hw]), cancel ha ?_⟩
  have zero : err (a*c) (b*b⁻¹) = 0 := by rw [eqn, eq']; simp [err]
  rw [err_mul, add_assoc] at zero
  rw [eq_neg_of_add_eq_zero_left zero]
  exact (((anchor.mul h.rem).mono (by rarith [hw])).add
    ((cross_price (h.gap true) (gap false) h.span span).mono (by rarith))).neg

theorem sq_price (hw : 0 ≤ w) (h : Price (-(4*w)) (z*z)) : Price (-(11*w)) z := by
  by_contra hz
  have hl := Low.of_not hz
  -- For w=0 mere low isn't enough; use exact price.
  obtain ⟨q, he⟩ := exists_exact hl.ne_zero
  exact hz (he.price.mono (by rarith [h.le (he.low.mul he.low), hw]))

theorem sq_gap (h : Price (p - 4*w) (z*z - z'*z')) (ha : Bright w z) (hb : Bright w z') :
    Price (p - 5*w) (z - z') := by
  apply cancel (ha.add hb).low
  rw [← sq_sub_sq, sq, sq]
  exact h.mono (by rarith)

theorem of_square (h : Sec p r (4*w) (a*a) (b*b))
    (ha : Bright w a.fst) (hb : ∀ i, Bright w (b i)) (hw : 0 ≤ w) :
    Sec p r (11*w) a b := by
  have gap (i) : Price (r - 5*w) (b i - a.fst) := sq_gap (h.gap i) (hb i) ha
  have sp : Price (p - 5*w) (b true - b false) := sq_gap h.span (hb _) (hb _)
  refine ⟨sq_price hw h.anchor, fun i => sq_price hw (h.tip i),
    fun i => (gap i).mono (by rarith [hw]), sp.mono (by rarith [hw]),
    cancel (ha.add ha).low ?_⟩
  have hc : Price (p+r-11*w+w) (cross a b a b) :=
    (cross_price (gap _) (gap _) sp sp).mono (by rarith)
  have hd := ((h.rem).mono (by rarith [hw])).sub hc
  rwa [err_mul, add_sub_cancel_right, ← add_mul] at hd

end Sec

/-! ### Polynomial operations with dual numbers and pairs -/

def cost (w : ℝ) (n : ℕ) : ℝ := n * w

def algebra (p r : ℝ) (hw : 0 ≤ w) : EE.Rel KC[ε] (Bool → KC) where
  r n a b := Sec p r (cost w n) a b
  mono h he := h.mono (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr he) hw)
  add h k := h.add k
  neg h := h.neg
  mul h k := by
    rw [cost, Nat.cast_add, add_mul]
    exact h.mul k
  zero := Sec.const Price.zero
  one := Sec.const (by simpa only [cost, Nat.cast_zero, zero_mul, neg_zero] using Price.one (A := KC))
  half := by
    refine Sec.const ?_
    simpa [cost, EE.half, map_ofNat] using (Price.real (2:ℝ)⁻¹).ofK

section Polynomials

abbrev DualM := Matrix (Fin 4) (Fin 4) KC[ε]

def tracks (p r u : ℝ) (a : DualM) (b : Bool → KM) : Prop :=
  ∀ i j, Sec p r u (a i j) (fun s => b s i j)

theorem tracks.mono {a : DualM} {b : Bool → KM} (h : tracks p r u a b) (he : u ≤ v) :
    tracks p r v a b :=
  fun i j => (h i j).mono he

section
variable {m : DualM} {n : Bool → KM}

theorem tracks.det (h : tracks p r w m n) (hw : 0 ≤ w) :
    Sec p r (4*w) m.det (fun i => (n i).det) := by
  have g := (algebra p r hw).det_pi (p := 1) (g := m) (g' := n)
    (h.mono (by simp [cost]))
  rw [Fintype.card_fin, mul_one] at g
  exact g

theorem tracks.adjugate (h : tracks p r w m n) (hw : 0 ≤ w) :
    tracks p r (4*w) m.adjugate (fun i => (n i).adjugate) := by
  have g := (algebra p r hw).adjugate_pi (p := 1) (g := m) (g' := n)
    (h.mono (by simp [cost]))
  rw [Fintype.card_fin, mul_one] at g
  exact g

theorem tracks.inv (h : tracks p r w m n) (hm : Low w m.det.fst) (hn : ∀ i, Low w (n i).det)
    (unit : IsUnit m.det) (hw : 0 ≤ w) :
    tracks p r (15*w) m⁻¹ (fun i => (n i)⁻¹) := by
  have den := (h.det hw).inv hm hn hw (Ring.mul_inverse_cancel _ unit)
  simp only [Matrix.inv_def, Ring.inverse_eq_inv]
  exact fun i j => (den.mul (h.adjugate hw i j)).mono (by rarith)

end

/-! ### Transfer through the density at a point -/

open EE

/-- Anchor `g`, infinitesimal metric variation `h`, endpoints `f`.
We only care about their two-jets at the point. -/
structure Assets (w p r : ℝ) (x : K4) (g h : MF) (f : Bool → MF) : Prop where
  nonneg : 0 ≤ w
  metric : IsMetric (g x)
  anchor : Bright w (-(g x).det)
  tip (s : Bool) : Bright w (-(f s x).det)
  base : tracks p r w (duoM (g x) (h x)) (fun s => f s x)
  first (i : Fin 4) :
    tracks p r (15*w) (duoM (Spot.dm g x i) (Spot.dm h x i)) (fun s => Spot.dm (f s) x i)
  second (i j : Fin 4) :
    tracks p r (15*w) (duoM (Spot.ddm g x i j) (Spot.ddm h x i j))
      (fun s => Spot.ddm (f s) x i j)

namespace Assets

variable {x : K4} {g h : MF} {f : Bool → MF} (t : Assets w p r x g h f)
include t

theorem inverse :
    tracks p r (15*w) (duoM (g x)⁻¹ (linInv (g x)⁻¹ (h x))) (fun s => (f s x)⁻¹) := by
  have hu := t.metric.isUnit_det
  rw [← inv_duoM hu]
  exact t.base.inv (by rw [det_duoM hu]; exact low_neg_iff.mp t.anchor.low)
    (fun s => low_neg_iff.mp (t.tip s).low) (isUnit_det_duoM hu _) t.nonneg

theorem volume :
    Sec p r (15*w) (duo (vol g x) (linVol (vol g x) (g x)⁻¹ (h x))) (fun s => vol (f s) x) := by
  have hb : vol g x ^ 2 = -1 * (g x).det := by
    rw [neg_one_mul]
    exact KC.sq_sqrt t.anchor.pos
  have hc : (duo (-1) 0 : KC[ε]) = -1 := by rw [one_duo, duo_neg, neg_zero]
  have hd : (fun s => vol (f s) x) * (fun s => vol (f s) x) = -(fun s => (f s x).det) := by
    funext s
    rw [Pi.mul_apply, ← sq]
    exact KC.sq_sqrt (t.tip s).pos
  refine Sec.mono (Sec.of_square ?_ (t.anchor.root t.nonneg)
    (fun s => (t.tip s).root t.nonneg) t.nonneg) (by rarith [t.nonneg])
  rw [← sq, duo_sq_eq t.metric hb, hc, neg_one_mul, hd]
  exact (t.base.det t.nonneg).neg

theorem christ (i j k) :
    Sec p r (30*w) (duo (gamma g x i j k) (Spot.linChrist g h x i j k))
      (fun s => gamma (f s) x i j k) := by
  have hp := (algebra p r t.nonneg).christ_pi (p := 15)
    (dg := fun a => duoM (Spot.dm g x a) (Spot.dm h x a))
    (dg' := fun s => Spot.dm (f s) x) t.inverse t.first i j k
  rw [christ_duo] at hp
  exact hp

theorem density {Λ : KC} (hΛ : Price (-w) Λ) :
    tracks p r (135*w) (duoM (E Λ g x) (L Λ g h x)) (fun s => E Λ (f s) x) := by
  have hb : w ≤ 15*w := by rarith [t.nonneg]
  have hp := (algebra p r t.nonneg).density_pi (p := 15)
    (dg := fun a => duoM (Spot.dm g x a) (Spot.dm h x a))
    (ddg := fun a b => duoM (Spot.ddm g x a b) (Spot.ddm h x a b))
    (dg' := fun s => Spot.dm (f s) x)
    (ddg' := fun s => Spot.ddm (f s) x)
    ((Sec.const hΛ).mono hb) t.volume (t.base.mono hb) t.inverse t.first t.second
  rw [density_duo] at hp
  exact hp

end Assets
end Polynomials

open EE

/-! ### On a patch

Only the anchor needs symmetry.
-/

structure Region (w : ℝ) (g : MF) (x : K4) : Prop where
  hol : Hol g (disc w x)
  price : PriceOn (disc w x) (-w) g
  bright : Bright w (-(g x).det)

variable {x : K4} {g g' Y Y' : MF} {Λ : KC}

theorem region (h : Patch w g x) : Region w g x :=
  ⟨h.hol, h.price, h.pos, h.low⟩

theorem metric (h : Patch w g x) : IsMetric (g x) :=
  ⟨h.symm _ mem_disc_self, (low_neg_iff.mp (region h).bright.low).ne_zero.isUnit⟩

theorem nice (h : Hol g (disc w x)) : Cal.niceM g x :=
  Cal.niceM_zoom.mpr ⟨w, h⟩

theorem det_price {m : KM} (h : Price (-w) m) : Price (-(4*w)) (-m.det) := by
  simpa only [Fintype.card_fin, Nat.cast_ofNat, mul_neg] using h.detZ.neg

section
variable [ArcTheory]

theorem det_delta {m n : KM} (hw : 0 ≤ w) (h : Price (-w) m) (hd : High (4*w) (n-m)) :
    High w (-n.det - -m.det) := by
  have hp : ∀ a ∈ disc (-w) m, Price (-(4*w)) (-a.det) := fun a ha =>
    det_price (by simpa only [sub_add_cancel] using (mem_disc.mp ha).price.add h)
  have hh := Hol.id.detZ.neg.high_sub_disc hp (mem_disc.mpr (hd.mono (by rarith [hw])))
    mem_disc_self hd
  exact hh.mono (by rarith)

theorem surround (hg : Patch w g x) (hY : Hol Y (disc w x))
    (hp : PriceOn (disc w x) r Y) (hr : 100*w < r) : Region w (g+Y) x := by
  refine ⟨hg.hol.add hY, hg.price.add (hp.mono (by rarith [hr, hg.nonneg])),
    (region hg).bright.shift (det_delta hg.nonneg (hg.price x mem_disc_self) ?_)⟩
  rw [Pi.add_apply, add_sub_cancel_left]
  exact (hp x mem_disc_self).high (by rarith [hr, hg.nonneg])

theorem patch_add (hg : Patch w g x) (hY : Hol Y (disc w x))
    (hs : ∀ y ∈ disc w x, (Y y).IsSymm)
    (hp : PriceOn (disc w x) r Y) (hr : 100*w < r) : Patch w (g+Y) x :=
  let h := surround hg hY hp hr
  ⟨hg.nonneg, h.hol, h.price, fun y hy => (hg.symm y hy).add (hs y hy),
    h.bright.pos, h.bright.substantial⟩

variable [Cal.ZoomTheory]

omit [ArcTheory] in
theorem first_at (h : Hol g (disc w x)) (i : Fin 4) {y : K4} (hy : y ∈ disc w x) :
    difZ g y (Pi.single i 1) = first i g y := by
  ext j k : 1
  exact (nice (h.mono (disc_subset hy))).difZ_D i j k

theorem first_hol (h : Hol g (disc w x)) (i : Fin 4) : Hol (first i g) (disc w x) :=
  (h.hol_difZ_const (.disc ..) _).congr (fun _ => first_at h i)

theorem first_price (h : Hol g (disc w x)) (hp : PriceOn (disc w x) p g) (i : Fin 4) :
    PriceOn (disc w x) (p-w) (first i g) := by
  intro y hy
  rw [← first_at h _ hy, ← add_zero p]
  exact h.price_difZ_disc hp hy (unit_price i)

section Starting

variable {f : Bool → MF}
  (anchor : Patch w g x) (tips : ∀ s, Region w (f s) x)
  (gaps : ∀ s, PriceOn (disc w x) r (f s - g))
  (span : PriceOn (disc w x) p (f true - f false))
include anchor tips gaps span

omit [ArcTheory] [Cal.ZoomTheory] in
/-- Estimate for any of the jet projections. Here the error vanishes. -/
theorem start (J : MF → KM) {fee : ℝ}
    (sub : ∀ {f g}, Cal.niceM f x → Cal.niceM g x → J (f - g) = J f - J g)
    (cost : ∀ {q f}, Hol f (disc w x) → PriceOn (disc w x) q f → Price (q-fee) (J f))
    (hle : w + fee ≤ u) :
    tracks p r u (duoM (J g) (J (f true - f false))) (fun s => J (f s)) := by
  have diff {q f g} (hf : Hol f (disc w x)) (hg : Hol g (disc w x))
      (h : PriceOn (disc w x) q (f-g)) : Price (q-u) (J f - J g) := by
    rw [← sub (nice hf) (nice hg)]
    exact (cost (hf.sub hg) h).mono (by rarith [anchor.nonneg, hle])
  rw [sub (nice (tips true).hol) (nice (tips false).hol)]
  intro i j
  have reduce : -u ≤ -w - fee := by rarith [hle]
  exact ⟨(cost anchor.hol anchor.price).mono reduce i j,
    fun s => (cost (tips s).hol (tips s).price).mono reduce i j,
    fun s => diff (tips s).hol anchor.hol (gaps s) i j,
    diff (tips true).hol (tips false).hol span i j, by simp [err, Price.zero]⟩

theorem assets : Assets w p r x g (f true - f false) f where
  nonneg := anchor.nonneg
  metric := metric anchor
  anchor := (region anchor).bright
  tip s := (tips s).bright
  base := start anchor tips gaps span (fun f => f x) (fee := 0) (fun _ _ => rfl)
    (fun _ h => by rw [sub_zero]; exact h _ mem_disc_self) (by rw [add_zero])
  first i := start anchor tips gaps span (fun f => Spot.dm f x i) (fee := w)
    (fun hf hg => congrFun (Spot.dm_sub hf hg) i)
    (fun hf hp => first_price hf hp i x mem_disc_self) (by rarith [anchor.nonneg])
  second i j := start anchor tips gaps span (fun f => Spot.ddm f x i j) (fee := w+w)
    (fun hf hg => congrFun (congrFun (Spot.ddm_sub hf hg) i) j)
    (fun hf hp => by
      rw [← sub_sub]
      exact first_price (first_hol hf j) (first_price hf hp j) i x mem_disc_self)
    (by rarith [anchor.nonneg])

end Starting

/-! ### Secant lemma and applications -/

variable {b₁ b₂ : MF}

def tips (b₁ b₂ : MF) (s : Bool) : MF := if s then b₁ else b₂

theorem triangle (hg : Patch w g x) (h₁ : Region w b₁ x) (h₂ : Region w b₂ x)
    (s₁ : PriceOn (disc w x) r (b₁ - g)) (s₂ : PriceOn (disc w x) r (b₂ - g))
    (d : PriceOn (disc w x) p (b₁ - b₂)) :
    Assets w p r x g (b₁ - b₂) (tips b₁ b₂) := by
  refine assets (f := tips b₁ b₂) hg ?_ ?_ ?_
  · rintro (_|_)
    · exact h₂
    · exact h₁
  · rintro (_|_)
    · exact s₂
    · exact s₁
  · exact d

/-- Error of replacing a secant by a tangent at a third metric, at
the center of a patch. -/
theorem secant (hg : Patch w g x) (hΛ : Price (-w) Λ)
    (h₁ : Region w b₁ x) (h₂ : Region w b₂ x)
    (s₁ : PriceOn (disc w x) r (b₁ - g)) (s₂ : PriceOn (disc w x) r (b₂ - g))
    (d : PriceOn (disc w x) p (b₁ - b₂)) :
    Price (p + r - 10000*w) (E Λ b₁ x - E Λ b₂ x - L Λ g (b₁ - b₂) x) := by
  have a := (triangle hg h₁ h₂ s₁ s₂ d).density hΛ
  exact fun i j => (a i j).rem.mono (by rarith [hg.nonneg])

omit [ArcTheory] [Cal.ZoomTheory] in
theorem gap_self : PriceOn (disc w x) r (g - g) := by
  rw [sub_self]
  exact .zero

theorem cut (hg : Patch w g x) (h' : Region w g' x) (h : PriceOn (disc w x) p (g - g')) :
    Assets w p p x g (g - g') (tips g g') :=
  triangle hg (region hg) h' gap_self h.sub_symm h

theorem gamma_price (hg : Patch w g x) : Price (-(10000*w)) (gamma g x) := by
  have a := cut hg (region hg) (gap_self (r := 0))
  exact fun i j k => (a.christ i j k).anchor.mono (by rarith [hg.nonneg])

theorem gamma_sub (hg : Patch w g x) (hg' : Patch w g' x)
    (h : PriceOn (disc w x) p (g - g')) :
    Price (p - 10000*w) (gamma g x - gamma g' x) := by
  have a := cut hg (region hg') h
  exact fun i j k => (a.christ i j k).span.mono (by rarith [hg.nonneg])

theorem error_plain (hg : Patch w g x) (hg' : Region w g' x)
    (hΛ : Price (-w) Λ) (h : PriceOn (disc w x) p (g - g')) :
    Price (p - 10000*w) (E Λ g x - E Λ g' x) := by
  have a := (cut hg hg' h).density hΛ
  exact fun i j => (a i j).span.mono (by rarith [hg.nonneg])

theorem E_sub (hg : Patch w g x) (hg' : Patch w g' x)
    (hΛ : Price (-w) Λ) (h : PriceOn (disc w x) p (g - g')) :
    Price (p - 10000*w) (E Λ g x - E Λ g' x) :=
  error_plain hg (region hg') hΛ h

omit [ArcTheory] in
theorem L_diff (g : MF) (Λ : KC) (hY : Hol Y (disc w x)) (hY' : Hol Y' (disc w x)) :
    L Λ g (Y - Y') x = L Λ g Y x - L Λ g Y' x :=
  (L_linear Λ g).sub (nice hY) (nice hY')

/-- Compare two increments, priced at `r`, when the two situations
agree through price `p`. We pay for estimating secants either along
the increments or across them, taking whichever secants are shorter. -/
theorem E_sub_sub (hg : Patch w g x) (hg' : Patch w g' x) (hΛ : Price (-w) Λ)
    (hY : Hol Y (disc w x)) (hY' : Hol Y' (disc w x))
    (hv : PriceOn (disc w x) r Y) (hv' : PriceOn (disc w x) r Y') (hr : 100*w < r)
    (hd : PriceOn (disc w x) p (g - g')) (he : PriceOn (disc w x) p (Y - Y')) :
    Price (p+r - 10000*w)
      (((E Λ (g+Y) x - E Λ g x) - (E Λ (g'+Y') x - E Λ g' x)) - L Λ g (Y - Y') x) := by
  have a := surround hg hY hv hr
  have a' := surround hg' hY' hv' hr
  have gap : PriceOn (disc w x) r (g+Y - g) := by rwa [add_sub_cancel_left]
  have gap' : PriceOn (disc w x) r (g'+Y' - g') := by rwa [add_sub_cancel_left]
  rcases le_total p r with hp | hp
  · have e := secant hg hΛ a (region hg) (gap.mono hp) gap_self gap
    have e' := secant hg hΛ a' (region hg')
      ((gap'.mono hp).sub_trans hd.sub_symm) hd.sub_symm gap'
    rw [add_sub_cancel_left] at e e'
    rw [L_diff g Λ hY hY', sub_sub_sub_comm, add_comm p r]
    exact e.sub e'
  · have e := secant hg hΛ (region hg) (region hg') gap_self (hd.sub_symm.mono hp) hd
    have h : PriceOn (disc w x) p ((g+Y) - (g'+Y')) := by
      rw [add_sub_add_comm]; exact hd.add he
    have e' := secant hg hΛ a a' gap (gap'.sub_trans (hd.sub_symm.mono hp)) h
    have id : Y-Y' = ((g+Y) - (g'+Y')) - (g-g') := by abel
    rw [sub_sub_sub_comm (E Λ (g+Y) x), id, L_diff (w := w), sub_sub_sub_comm]
    · exact e'.sub e
    · exact a.hol.sub a'.hol
    · exact hg.hol.sub hg'.hol

/-- On shrinking a secant in the direction `Y` and scaling back,
we get a quantity with a good price and high accuracy at any anchor
agreeing through price `p`. -/
theorem bridge {q : ℝ} (hg : Patch w g x) (hΛ : Price (-w) Λ) (p : ℝ)
    (hY : Hol Y (disc w x)) (hp : PriceOn (disc w x) q Y) :
    ∃ B : KM, Price (q - 10000*w) B ∧
    ∀ g', Patch w g' x → PriceOn (disc w x) p (g-g') →
      Price (p + q - 10000*w) (B - L Λ g' Y x) := by
  obtain ⟨s, hs⟩ := exists_gt (max p (100*w) - q)
  rw [sub_lt_iff_lt_add, max_lt_iff] at hs
  let c : KC := (mon s : K)
  have hc : ExactPrice s c := (ExactPrice.mon s).ofK
  have a : Region w (g + c • Y) x :=
    surround hg (Hol.const c |>.smul' hY) (fun x hx => hc.price.smul (hp x hx)) hs.2
  have gap : PriceOn (disc w x) (s+q) (g + c • Y - g) := by
    rw [add_sub_cancel_left]
    exact fun x hx => hc.price.smul (hp x hx)
  have ht := (error_plain hg a hΛ gap.sub_symm).sub_symm
  refine ⟨_, (hc.inv.price.smul ht).mono (by rarith), fun g' hg' d => ?_⟩
  have e := secant hg' hΛ a (region hg) ((gap.mono hs.1.le).sub_trans d) d gap
  have escale : L Λ g' (c • Y) x = c • L Λ g' Y x := (L_linear Λ g').smul c (nice hY)
  have e' := hc.inv.price.smul e
  rw [add_sub_cancel_left, escale, smul_sub, inv_smul_smul₀ hc.ne_zero] at e'
  exact e'.mono (by rarith)

theorem L_price (hg : Patch w g x) (hΛ : Price (-w) Λ)
    (hY : Hol Y (disc w x)) (hp : PriceOn (disc w x) p Y) :
    Price (p - 10000*w) (L Λ g Y x) := by
  obtain ⟨_, hb, h⟩ := bridge hg hΛ 0 hY hp
  rw [zero_add] at h
  simpa only [sub_sub_cancel] using hb.sub (h g hg gap_self)

theorem L_change {q : ℝ} (hg : Patch w g x) (hg' : Patch w g' x)
    (hΛ : Price (-w) Λ) (hd : PriceOn (disc w x) p (g - g'))
    (hY : Hol Y (disc w x)) (hp : PriceOn (disc w x) q Y) :
    Price (p + q - 10000*w) (L Λ g Y x - L Λ g' Y x) := by
  obtain ⟨_, _, h⟩ := bridge hg hΛ p hY hp
  exact (h g hg gap_self).sub_symm.sub_trans (h g' hg' hd)

end

/-! ### Bianchi -/

def holRel (U : Set K4) : EE.Rel KC (K4 → KC) where
  r _ _ b := Hol b U
  mono h _ := h
  add h k := h.add k
  mul h k := h.mul k
  neg h := h.neg
  zero := .const 0
  one := .const 1
  half := .const EE.half

theorem holRel_mat {U : Set K4} (h : Hol g U) :
    (holRel U).mat_pi 0 0 g :=
  fun i j _ hf hm => h hf hm i j

theorem narrow (hw : 0 ≤ w) : disc (6*w) x ⊆ disc w x :=
  disc_anti (by rarith [hw])

theorem metricAt (hg : Patch w g x) : Spot.IsMetricAt g x where
  nice := nice hg.hol
  eventually_isSymm := by
    rw [Cal.hood_zoom]
    exact Filter.mem_of_superset (disc_mem_nhdsZ w) (fun _ => hg.symm _)
  det_ne := (metric hg).isUnit_det.ne_zero

variable [ArcTheory]

theorem det_local (hg : Patch w g x) {y : K4} (hy : y ∈ disc (6*w) x) :
    High w (-(g y).det - -(g x).det) := by
  have h := hg.hol.high_sub_disc hg.price (narrow hg.nonneg hy) mem_disc_self (mem_disc.mp hy)
  exact det_delta hg.nonneg (hg.price x mem_disc_self) (h.mono (by rarith))

theorem bright_local (hg : Patch w g x) {y : K4} (hy : y ∈ disc (6*w) x) :
    Bright w (-(g y).det) :=
  (region hg).bright.shift (det_local hg hy)

theorem inv_local (hg : Patch w g x) : Hol (fun y => (g y)⁻¹) (disc (6*w) x) := by
  have hl := (region hg).bright.low
  obtain ⟨q, he⟩ := exists_exact hl.ne_zero
  refine (hg.hol.mono (narrow hg.nonneg)).matrix_invZ (p := q) (fun y hy => ?_)
  have ey := he.add ((det_local hg hy).mono (he.price.le hl))
  simpa only [add_sub_cancel, neg_neg] using ey.neg

variable [ElemTheory]

theorem vol_local (hg : Patch w g x) : Hol (vol g) (disc (6*w) x) := by
  have h := hol_csqrt (region hg).bright.low
  exact h.comp (hg.hol.mono (narrow hg.nonneg)).detZ.neg
    (fun _ hy => ⟨det_local hg hy, (bright_local hg hy).pos⟩)

variable [Cal.ZoomTheory]

theorem vol_good (hg : Patch w g x) : Spot.IsVolumeAt g (vol g) x := by
  apply (metricAt hg).isVolumeAt_of_sq_neg (Cal.nice_zoom.mpr ⟨_, vol_local hg⟩)
  rw [Cal.hood_zoom]
  exact Filter.mem_of_superset (disc_mem_nhdsZ (6*w)) (fun _ hy =>
    KC.sq_sqrt (bright_local hg hy).pos)

theorem E_hol (hg : Patch w g x) (Λ : KC) : Hol (E Λ g) (disc (6*w) x) := by
  have h := hg.hol.mono (narrow hg.nonneg)
  have e := (holRel (disc (6*w) x)).density_pi
    (Λ := 0) (μ := 0) (Λ' := fun _ => Λ) (μ' := vol g) (dg := 0) (ddg := 0)
    (dg' := Spot.dm g) (ddg' := Spot.ddm g)
    (Hol.const Λ) (vol_local hg) (holRel_mat h) (holRel_mat (inv_local hg))
    (fun i => holRel_mat (first_hol h i))
    (fun i j => holRel_mat (first_hol (first_hol h j) i))
  exact fun _ hf hm i j => e i j hf hm

variable [EE.Theory]

theorem div_E (hg : Patch w g x) (Λ : KC) : Raw.div g (E Λ g) x = 0 :=
  (metricAt hg).divDen_density Λ (vol_good hg)

theorem div_of_error {F : MF} (hg : Patch w g x) (hF : Hol F (disc w x))
    (hp : PriceOn (disc w x) p (F - E Λ g)) :
    Price (p - 10000*w) (Raw.div g F x) := by
  have small := narrow (x := x) hg.nonneg
  have hE := E_hol hg Λ
  have hv : Raw.div g (F - E Λ g) x = Raw.div g F x := by
    have h := (div_linear g).sub (nice hF) (nice hE)
    rw [div_E hg, sub_zero] at h
    exact h
  rw [← hv]
  have hs : Hol (F - E Λ g) (disc (6*w) x) := (hF.mono small).sub hE
  have hd := first_price hs (hp.subset small)
  intro i
  refine Price.add (Price.sum (fun a _ => ?_)) (Price.sum fun a _ => Price.sum fun b _ => ?_)
  · exact (hd a x mem_disc_self a i).mono (by rarith [hg.nonneg])
  · exact ((gamma_price hg i a b).mul (hp x mem_disc_self a b)).mono (by rarith)

end

open ZoomCalc

theorem raw [ArcTheory] [IntegrationTheory] [TransferTheory]
    [FilterTheory] [GenericTheory] [Cal.ZoomTheory] [ElemTheory]
    [EE.Theory] : RawTheory where
  mono := UniformZ.mono'
  of_const := UniformZ.const
  linear := UniformZ.linear'
  add := UniformZ.add'
  neg := UniformZ.neg'
  mul := UniformZ.mul'
  uniform_matrix := UniformZ.matrix_iff
  uniform_of_convs h h' := UniformZ.of_convs h h'
  freeze := UniformZ.fix_fst
  inert := UniformZ.pre_snd
  dx := dx_uniform
  dx_price := dx_price
  clockMean := mean_uniform
  clockMean_price := clockMean_price
  focus := focus_uniform
  mean := mean_uniform_all
  before := before_uniform
  proj := proj_uniform
  before_price_at h h' s := (before_bound h h' s).2
  before_price := before_price
  dx_before := dx_before
  dx_proj := dx_proj
  L_zero := L_zero
  L_add := L_add
  L_sub := L_sub
  clockMean_lin := mean_lin
  before_lin := before_lin
  proj_lin := proj_lin
  gamma_sub := gamma_sub
  E_sub := E_sub
  E_sub_sub := E_sub_sub
  patch_add := patch_add
  L_price := L_price
  L_change := L_change
  div_of_error := div_of_error
  lip_more := lip_more
  rec_more := rec_more
  light_more := light_more
  price_sub_Y := price_sub_Y
  price_A := price_A

theorem tune [ArcTheory] [IntegrationTheory] [TransferTheory]
    [FilterTheory] [GenericTheory] [Cal.ZoomTheory] [ElemTheory]
    [EE.Theory] : RawTune where
  div_E := div_E
  lifts_divergence_at := lifts_div_at
  lifts_divergence := lifts_div
  before_divergence := before_div

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Raw.Passport.raw SmoothBranching.ADS.Ext.Raw.Passport.tune

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Raw.Passport
