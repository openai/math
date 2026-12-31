module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.Fast.Model
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.ProfileFog
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.ProfileModes

/-!
# Diffraction comparison and fast solver

Here we justify modeling the physical transport by our simpler
diffraction operator. This finishes the fast solver theorem.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.Fast

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
open SmoothBranching.Extensions
open scoped Extensions.Matrix DecArith FilterAll PolyFamily
open CEFE Ultra
open scoped Matrix Matrix.Norms.Elementwise _root_.ContDiff
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise Fleet

sb_fix_matrix

open _root_.Filter Topology

/-!
## Decorations in ray coordinates

Coefficients with the background regularity in the unscaled chart.
-/

section Decor

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

abbrev Decorand (E : Type) := [UIdx] → [Load] → Fld E

variable [Setup] {n : ℕ}

/-- Regularity of fields in the *unscaled* chart coordinates. -/
structure Decor (n : ℕ) (f : Decorand E) : Prop where
  cts : Ev (Cts (vary f))
  per : Ev (∀ p, RayPer (vary f p))
  season [Pick] {z : Hy (V 4)} : Ev (z ∈ slab ∩ disc r) → SeasonAt q₀ n f z

namespace Decor

variable {f g : Decorand E}

lemma mono {m : ℕ} (hf : Decor n f) (h : m ≤ n) : Decor m f :=
  ⟨hf.cts, hf.per, fun hz => (hf.season hz).mono h⟩

protected lemma pd (hf : Decor (n+1) f) (i : Fin 4) : Decor n (pd i f) :=
  ⟨filter_all _ => (¡hf.cts).pd i, filter_all _ => fun p => ((¡hf.per) p).pd i,
   fun hz => (hf.season hz).pd i⟩

lemma add (hf : Decor n f) (hg : Decor n g) : Decor n (fun z => f z + g z) :=
  ⟨filter_all _ => (¡hf.cts).add ¡hg.cts,
   filter_all _ => fun p z k => congrArg₂ (· + ·) ((¡hf.per) p z k) ((¡hg.per) p z k),
   fun hz => (hf.season hz).add (hg.season hz)⟩

lemma pair {g : Decorand F} (hf : Decor n f) (hg : Decor n g) :
    Decor n (fun z => (f z, g z)) :=
  ⟨filter_all _ => fun p z => ((¡hf.cts) p z).prodMk ((¡hg.cts) p z),
   filter_all _ => fun p z k => Prod.ext ((¡hf.per) p z k) ((¡hg.per) p z k),
   fun hz => (hf.season hz).pair (hg.season hz)⟩

lemma sum4 {f : [UIdx] → [Load] → Fin 4 → Fld E}
    (hf : ∀ i, Decor n (f i)) : Decor n (fun z => ∑ i, f i z) := by
  simp only [Fin.sum_univ_four]
  exact (((hf _).add (hf _)).add (hf _)).add (hf _)

lemma smooth [FiniteDimensional ℝ E] (hf : Decor n f) {h : E → F} (d : ContDiff ℝ ∞ h) :
    Decor n (fun z => h (f z)) :=
  ⟨filter_all _ => fun p z => ((¡hf.cts) p z).andThen d.contDiffAt.tendsCAt,
   filter_all _ => fun p z k => congrArg h ((¡hf.per) p z k),
   fun hz => (hf.season hz).smooth d⟩

lemma lin (hf : Decor n f) (L : E →L[ℝ] F) : Decor n (fun z => L (f z)) :=
  ⟨filter_all _ => fun p z => ((¡hf.cts) p z).andThen L.contDiff.contDiffAt.tendsCAt,
   filter_all _ => fun p z k => congrArg L ((¡hf.per) p z k),
   fun hz => (hf.season hz).lin L⟩

lemma comp [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]
    {f : Decorand (F →L[ℝ] G)} {g : Decorand (E →L[ℝ] F)}
    (hf : Decor n f) (hg : Decor n g) : Decor n (fun z => (f z).comp (g z)) :=
  (hf.pair hg).smooth (contDiff_fst.clm_comp contDiff_snd)

section
variable [Ready]

lemma pull (s : Bool) (hc : Ev (Cts (vary f)))
    (hf : ∀ [Pick] {x : Hy (V 4)}, Ev (x ∈ slab) → SeasonAt q₀ 19 f x) :
    Decor 19 (f ∘ chart s) :=
  ⟨filter_all _ => fun p z => ((¡rack).chartCts s p z).andThen ((¡hc) p _),
   filter_all _ => fun p z k => let _ := data p
     congrArg f ((((¡rack).loaded p).ray s).turn z k),
   fun hz => (hf (RayPt.of_chart s hz).slabX).comp ((chart_season s hz).mono (by decide))⟩

lemma static (s : Bool) (hf : Lines.Static f) : Decor 19 (f ∘ chart s) :=
  pull s (filter_all _ => (¡hf.family).cts) hf.season

lemma across (s : Bool) (i : Fin 4) : Decor 19 (across s i ∘ chart s) :=
  pull s (filter_all _ => ((¡rack).across_family s i).cts) (across_season s i)

lemma ref (s : Bool) : Decor 19 (refSol ∘ chart s) :=
  pull s (filter_all _ => (¡Ready.inputs).refFamily.cts) fun hx =>
    (given.refTame.season hx (filter_all _ =>
      ((¡Ready.inputs).refFamily.cts.cd param).contDiffAt)).mono (by decide)

end

variable [Pick] {z : Hy (V 4)}

lemma cd (hf : Decor n f) : Ev (ContDiff ℝ ∞ f) :=
  filter_all _ => (¡hf.cts).cd param

lemma tilt (hf : Decor n f) (hz : Ev (z ∈ slab ∩ disc r)) :
    TiltAt loss (w^(0:ℝ)) (fun _ => w^(-q₀)) f z := by
  simpa only [Real.rpow_zero] using (hf.season hz).tilt.mono_budget (Budget.base_le loss)

lemma val (hf : Decor n f) (hz : Ev (z ∈ slab ∩ disc r)) : Size 0 (f z) :=
  (hf.tilt hz).val

lemma delta (hf : Decor n f) (hz : RayCore z) : Size 0.9 (f z - f (middleRay z)) :=
  (tilt_mvt q₀_pos.le hz.distance (fun _ hy => hf.tilt (hz.midsegment hy).1)).mono
    (by norm_num [q₀])

end Decor

/-! ### Freezing -/

def freeze (f : Fld E) : Fld E := f ∘ middleRay

omit [Setup] [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma frozen (f : Fld E) : Frozen (freeze f) := by
  intro z y
  simp only [freeze, Function.comp_apply, middleRay, page_zero, page_one]

lemma middle_condense [UIdx] (z : V 4) : middleRay (condense z) = middleRay z := by
  rw [middleRay, condense_time, show condense z 1 = z 1 from one_mul _, ← middleRay]

omit [Setup] in
lemma middle_deck (z : V 4) (k : ℤ) : middleRay (z + deck k) = middleRay z + deck k := by
  change center _ = center z + deck k
  rw [center.map_add]
  congr 1
  funext i; fin_cases i <;> rfl

lemma middle_slab {z : Hy (V 4)} (hz : Ev (z ∈ slab)) : Ev (middleRay z ∈ slab ∩ disc r) :=
  filter_all _ => ⟨¡hz, by simpa [disc, transverse_middle] using Setup.r_pos⟩

namespace Decor
variable {f : Decorand E}

lemma ice (hf : Decor (n+1) f) : Decor (n+1) (freeze f) := by
  refine ⟨filter_all _ => fun p _ =>
    center.contDiff.contDiffAt.tendsCAt.andThen ((¡hf.cts) p _), ?_, ?_⟩
  · filter_upwards [hf.per] with i h p z k
    change vary f p (middleRay _) = vary f p (middleRay z)
    rw [middle_deck, h p]
  · intro _ z hz
    refine (hf.season (middle_slab (ev_and.mp hz).1)).comp_centered ?_
    simpa only [center.map_sub] using! (SeasonAt.displacement (x := z) (n := n+1)
      q₀_pos.le).lin center

variable [Pick]

lemma coat (hf : Decor (n+1) f) : Coat 0 (freeze f) := by
  have h {z} (hz : OnBox z) : Stamp z 0 (freeze f) := by
    have h := stamp_of_tilt ((hf.ice.tilt hz.disc).mono_rate fun i =>
      (wp_bound (neg_le_neg q_lo)).trans
        (.of_le (.of_forall (wppos _).le) (.of_forall (cost_ge q _ i))))
    simpa only [freeze, Function.comp_def, middle_condense] using! h
  exact ⟨hf.ice.cd, fun hz _ => h hz, fun hz => ⟨_,h hz⟩⟩

lemma lower (hf : Decor n f) : ∃ K : ℝ, 0 < K ∧ Ev (∀ z ∈ slab, ‖freeze f z‖ ≤ K) := by
  obtain ⟨C,hb,_,h⟩ := Budget.base.uniform (· ∈ slab) (fun z => ‖freeze f z‖) (fun _ => 1)
    fun _ hz => Budget.bound_base.mpr (hf.season (middle_slab hz)).val
  simp only [abs_norm, abs_one, mul_one] at h
  obtain ⟨c,hc⟩ := bound_one_iff.mp hb
  exact ⟨max c 1, one_pos.trans_le (le_max_right ..), filter_all _ => fun z hz =>
    ((¡h) z hz).trans (((le_abs_self C).trans ¡hc).trans (le_max_left ..))⟩

end Decor

end Decor

/-!
## The coefficients of the diffraction equation

Here we set up the real fields used to compute the predicted
cokernel residual on polarized waves. We work in the unscaled
chart coordinates for that computation.

Then we specify the coefficients in our model approximation.
These are frozen at the axis.
-/

section Score

namespace Score
open scoped Ultra.Grow

abbrev Flux := Two HP
abbrev Row := Tri HP
abbrev TT := V 2
/-- TT and longitudinal parts, for a polarized amplitude. -/
abbrev Pair := TT × LorAlg
abbrev Voice := Pair →L[ℝ] Flux

def kineticB : Split →L[ℝ] Pot →L[ℝ] Flux :=
  (show IsBilinearMap ℝ (fun (u : Split) => kinetic u.e) by poly_fam).toContinuousBilinearMap

def lowerB : Split →L[ℝ] Flux →L[ℝ] Row :=
  (show IsBilinearMap ℝ (fun (u : Split) => Hℓ u.U) by poly_fam).toContinuousBilinearMap

def wedgeB : V 4 →L[ℝ] Flux →L[ℝ] Row :=
  Lines.bi_wedge₂.toContinuousBilinearMap

def longB : V 4 →L[ℝ] LorAlg →L[ℝ] Pot :=
  (show IsBilinearMap ℝ (long4 (E := LorAlg)) by poly_fam).toContinuousBilinearMap

def contractB : V 4 →L[ℝ] Pot →L[ℝ] LorAlg :=
  (show IsBilinearMap ℝ (contract4 (E := LorAlg)) by poly_fam).toContinuousBilinearMap

def insertTT : TT →L[ℝ] Pair := ContinuousLinearMap.inl ℝ _ _

def unit : Pair := insertTT 1

def both : (TT →L[ℝ] TT) →L[ℝ] Rate :=
  playC_bi.toContinuousBilinearMap

/-! ### Two flux computations -/

variable [Setup] (s : Bool)

section
variable [Load]

def send : Fld (Pair →L[ℝ] Pot) := fun z =>
  (Lines.send s (chart s z)).coprod (longB (optic s (chart s z)))

def hear : Fld (Pot →L[ℝ] Pair) := fun z =>
  (Lines.hear s (chart s z)).prod (contractB (Lines.axis s (chart s z)))

def kin : Fld (Pot →L[ℝ] Flux) :=
  kineticB ∘ refSol ∘ chart s

def lower : Fld (Flux →L[ℝ] Row) :=
  lowerB ∘ refSol ∘ chart s

def wedge (i : Fin 4) : Fld (Flux →L[ℝ] Row) :=
  wedgeB ∘ across s i ∘ chart s

def clear : Fld (Row →L[ℝ] Pot) :=
  Lines.clear s ∘ chart s

def cok : Fld (Row →L[ℝ] TT) :=
  Lines.soundOut s ∘ chart s

/-- Zeroth order emission from a flux with coefficient v. -/
def low (v : Fld Voice) : Fld (Pair →L[ℝ] Row) := fun z =>
  (lower s z).comp (v z) + ∑ i, (wedge s i z).comp (pd i v z)

/-- First order emission. -/
def high (i : Fin 4) (v : Fld Voice) : Fld (Pair →L[ℝ] Row) := fun z =>
  (wedge s i z).comp (v z)

/-- Flux from the amplitude. -/
def first : Fld Voice :=
  fun z => (kin s z).comp (send s z)

/-- Complement response followed by new flux. -/
def again : Fld (Row →L[ℝ] Flux) :=
  fun z => (kin s z).comp (clear s z)

def againLow : Fld Voice :=
  fun z => (again s z).comp (low s (first s) z)

def againHigh (j : Fin 4) : Fld Voice :=
  fun z => (again s z).comp (high s j (first s) z)

/-- Zeroth order term from the first flux divergence. -/
def localB : Fld (Pair →L[ℝ] TT) :=
  fun z => (cok s z).comp (low s (first s) z)

def ttB : Fld (TT →L[ℝ] TT) :=
  fun z => (localB s z).comp insertTT

/-- Second order term from the second flux divergence. -/
def dispersion (i j : Fin 4) : Fld (Pair →L[ℝ] TT) :=
  fun z => (cok s z).comp (high s i (againHigh s j) z)

def symmD (i j : Fin 4) : Fld (Pair →L[ℝ] TT) :=
  fun z => (2:ℝ)⁻¹ • (dispersion s i j z + dispersion s j i z)

/-- The transverse part acts through the projection to TT
and is scalar there; read off the scalar coefficient. -/
def sideG (i j : Side) : Fld ℝ :=
  fun z => symmD s (sideIx i) (sideIx j) z unit 0

end

def pace [UIdx] (k : Charge) := (beat s k)⁻¹

def studio [Load] [UIdx] : Studio where
  B := freeze (both ∘ ttB s)
  G k i j := pace s k • freeze (sideG s i j)

def crew [UIdx] (p : Par) := let _ := data p; studio s

/-! ### Coefficient regularity -/

variable [Ready]

lemma kin_d : Decor 19 (kin s) := (Decor.ref s).lin kineticB

lemma lower_d : Decor 19 (lower s) := (Decor.ref s).lin lowerB

lemma wedge_d (i : Fin 4) : Decor 19 (wedge s i) := (Decor.across s i).lin wedgeB

variable {n : ℕ} {v : Decorand Voice}

lemma low_d (hn : n ≤ 19) (d : Decor (n+1) v) : Decor n (low s v) :=
  (((lower_d s).mono hn).comp (d.mono (Nat.le_succ _))).add
    (Decor.sum4 fun i => ((wedge_d s i).mono hn).comp (d.pd i))

lemma high_d (hn : n ≤ 19) (d : Decor n v) (i : Fin 4) : Decor n (high s i v) :=
  ((wedge_d s i).mono hn).comp d

variable [SymAPI]

lemma send_d : Decor 19 (send s) := by
  let L : Pair →L[ℝ] TT := ContinuousLinearMap.fst ..
  let R : Pair →L[ℝ] LorAlg := ContinuousLinearMap.snd ..
  have a := Decor.static s (SymAPI.send s)
  have b : Decor 19 (optic s ∘ chart s) :=
    Decor.pull s (filter_all _ => ((¡rack).optic_family s).cts) (optic_season s)
  exact (a.smooth (contDiff_id.clm_comp (contDiff_const (c := L)))).add
    ((b.lin longB).smooth (contDiff_id.clm_comp (contDiff_const (c := R))))

lemma hear_d : Decor 19 (hear s) :=
  ((Decor.static s (SymAPI.hear s)).pair
    ((Decor.static s (SymAPI.axis s)).lin contractB)).lin
      (ContinuousLinearMap.prodL ℝ).toContinuousLinearMap

lemma clear_d : Decor 19 (clear s) := Decor.static s (SymAPI.clear s)

lemma cok_d : Decor 19 (cok s) := Decor.static s (SymAPI.soundOut s)

lemma first_d : Decor 19 (first s) := (kin_d s).comp (send_d s)

lemma again_d : Decor 19 (again s) := (kin_d s).comp (clear_d s)

lemma againLow_d : Decor 18 (againLow s) :=
  ((again_d s).mono (by decide)).comp (low_d s (by decide) (first_d s))

lemma againHigh_d (i : Fin 4) : Decor 19 (againHigh s i) :=
  (again_d s).comp (high_d s le_rfl (first_d s) i)

lemma localB_d : Decor 18 (localB s) :=
  ((cok_d s).mono (by decide)).comp (low_d s (by decide) (first_d s))

lemma ttB_d : Decor 18 (ttB s) :=
  (localB_d s).smooth (contDiff_id.clm_comp (contDiff_const (c := insertTT)))

lemma disp_d (i j : Fin 4) : Decor 19 (dispersion s i j) :=
  (cok_d s).comp (high_d s le_rfl (againHigh_d s j) i)

lemma symmD_d (i j : Fin 4) : Decor 19 (symmD s i j) :=
  ((disp_d s i j).add (disp_d s j i)).smooth (contDiff_id.const_smul (2:ℝ)⁻¹)

lemma sideG_d (i j : Side) : Decor 19 (sideG s i j) :=
  (symmD_d s _ _).smooth ((contDiff_apply ℝ ℝ (0 : Fin 2)).comp
    (contDiff_id.clm_apply (contDiff_const (c := unit))))

lemma B_d : Decor 18 (both ∘ ttB s) :=
  (ttB_d s).lin both

/-! ### Stability of the chosen equation -/

lemma slick : Ev (Slick (crew s)) := by
  have g : Ev (∀ i j, Cts (vary (freeze (sideG s i j))) ∧
      ∀ p, RayPer (vary (freeze (sideG s i j)) p)) :=
    eventually_all.mpr fun i => eventually_all.mpr fun j =>
      (sideG_d s i j).ice.cts.and (sideG_d s i j).ice.per
  filter_upwards [(B_d s).ice.cts, (B_d s).ice.per, g] with t hb hp hg
  refine ⟨hb, fun k i j p z => ((hg i j).1 p z).andThen
    (contDiff_id.const_smul (pace s k)).contDiffAt.tendsCAt, hp,
    fun p k i j z n => congrArg (pace s k • ·) ((hg i j).2 p z n),
    fun p z u => ?_, fun p k i j => ?_⟩
  · let _ := data p
    exact Prod.ext rfl ((ttB s (middleRay z)).map_neg _)
  · let _ := data p
    change (beat s (-k))⁻¹ • freeze (sideG s i j) = _
    rw [beat_neg, inv_neg, neg_smul]
    rfl

variable {s} {k : Hy Charge}
omit [SymAPI] in
lemma pace_size (hs : Ev (Single s k)) (h : Ev (Band k)) : Size 0 (pace s k) := by
  simp only [pace, Size.real, Real.rpow_zero]
  ugrow [band_beat h (hs.mono fun he => he.1)]

lemma stability [Pick] (hs : Ev (Single s k)) (h : Ev (Band k)) :
    Profiled (studio s).B ((studio s).G k) where
  coatB := (B_d s).coat
  coatG i j := ((Coat.const (pace_size hs h)).bi (sideG_d s i j).coat
    (ContinuousLinearMap.mul ℝ ℝ)).mono (by norm_num)
  frozen := filter_all _ => ⟨frozen (both ∘ ttB s), fun i j z y =>
    congrArg (pace s k • ·) (frozen (sideG s i j) z y)⟩
  lower := (B_d s).lower

end Score

end Score

/-!
## Divergence of a polar wave

Here we compute the slow kinetic cokernel emission for a polarized
wave in chart variables, and likewise for the first complement
correction. This is the exact computation before estimating. Key
terms: transport along time (in the chosen ray chart) and scalar
transverse dispersion.
-/

section Concert

namespace Score

/-! ### Slow row -/

variable {a b : Fld Pot}

private lemma apply_fine {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Fld (E →L[ℝ] F)} {u : Fld E}
    (hf : Fine f) (hu : Fine u) : Fine (fun x => f x (u x)) where
  cd := hf.cd.clm_apply hu.cd
  periodic x y := by beta_reduce; rw [hf.periodic, hu.periodic]

def exterior : (Fin 4 → Flux) →L[ℝ] Row := Lines.asCL d₂

section
variable [Load]

def flux (a : Fld Pot) : Fld Flux :=
  fun x => kineticB (refSol x) (a x)

lemma slow_eq (x : V 4) :
    slowR a x = exterior (parts (flux a) x) + lowerB (refSol x) (flux a x) := rfl

variable (r : Fine refSol)

include r

lemma flux_fine (h : Fine a) : Fine (flux a) :=
  apply_fine (r.lin kineticB) h

lemma slow_fine (h : Fine a) : Fine (slowR a) :=
  ((flux_fine r h).parts.lin exterior).add (apply_fine (r.lin lowerB) (flux_fine r h))

lemma slow_mix (ha : Fine a) (hb : Fine b) (c : ℝ) (x : V 4) :
    slowR (a + c • b) x = slowR a x + c • slowR b x := by
  have e : flux (a + c • b) = flux a + c • flux b := by
    funext y
    rw [flux, Pi.add_apply, map_add, Pi.smul_apply, map_smul]
    rfl
  have p : parts (flux a + c • flux b) x =
      parts (flux a) x + c • parts (flux b) x := by
    funext i
    rw [parts, pd_add ((flux_fine r ha).diff _) (((flux_fine r hb).diff _).const_smul c),
      pd_const_smul]
    rfl
  rw [slow_eq, e, p, Pi.add_apply, Pi.smul_apply, map_add, map_smul, map_add, map_smul,
    add_add_add_comm, ← smul_add, ← slow_eq, ← slow_eq]

end

lemma exterior_long (v : V 4) (f : Flux) :
    exterior (fun i => v i • f) = wedgeB v f := by
  change d₂ (fun i => v i • f) = w12 (· • ·) v f
  unfold d₂ w12
  exact congrArg cyc (funext fun i => funext fun j => funext fun k =>
    (plin% (fun z : Flux => Two.get z j k)).map_smul _ _)

/-! ### Ray-coordinate divergence -/

variable [Setup] {s : Bool} {z : V 4}

section
variable [Load]

def diverge (s : Bool) (f : Fld Flux) : Fld Row :=
  fun z => lower s z (f z) + ∑ i, wedge s i z (pd i f z)

lemma div_add {f g : Fld Flux} (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    diverge s (f+g) z = diverge s f z + diverge s g z := by
  simp only [diverge, Pi.add_apply, pd_add hf hg, map_add, Finset.sum_add_distrib]
  rw [add_add_add_comm]

lemma div_sum {f : Fin 4 → Fld Flux} (hf : ∀ i, DifferentiableAt ℝ (f i) z) :
    diverge s (∑ i, f i) z = ∑ i, diverge s (f i) z := by
  simp only [diverge, Finset.sum_apply, pd_sum (fun i _ => hf i), map_sum,
    Finset.sum_add_distrib]
  rw [Finset.sum_comm]

def act (s : Bool) (v : Fld Voice) (u : Fld Pair) : Fld Row :=
  fun z => low s v z (u z) + ∑ i, high s i v z (pd i u z)

lemma div_mul {v : Fld Voice} {u : Fld Pair}
    (hv : DifferentiableAt ℝ v z) (hu : DifferentiableAt ℝ u z) :
    diverge s (fun y => v y (u y)) z = act s v u z := by
  simp only [diverge, pd_clm_apply hv hu, map_add, Finset.sum_add_distrib,
    act, low, add_apply, sum_apply]
  rw [← add_assoc]; rfl

end

def zone [UIdx] : Set (V 4) := slab ∩ disc (r/2)

section
variable [UIdx]

lemma zone_disc (hz : z ∈ zone) : z ∈ disc r :=
  disc_mono (half_lt_self Setup.r_pos).le hz.2

variable [Load]

lemma zone_collar (L : Loaded) (hz : z ∈ zone) :
    chart s z ∈ slab ∩ Lines.collar s := by
  constructor
  · simpa only [slab, slabTo, Set.mem_ofPred, (L.ray s).time] using hz.1
  · exact ⟨z, disc_mono (by darith [Setup.r_pos]) hz.2, (onRay_chart s (zone_disc hz)).tile⟩

lemma dot_across (L : Loaded) (hz : z ∈ zone) (i : Fin 4) :
    dot4 (across s i (chart s z)) (beam s (chart s z)) = if i = 0 then 1 else 0 := by
  have h := L.dual_frame
    (tube_mono (by darith [Setup.r_pos]) (zone_collar (s := s) L hz).2) i 0
  rw [← h]
  generalize across s i (chart s z) = v
  change dot4 v (beam s _) = v ⬝ᵥ beam s _
  rw [dotProduct, Fin.sum_univ_four, dot4, dot, add_assoc, add_assoc, sum3, add_assoc]
  rfl

lemma slow_zone (L : Loaded) (ha : Fine a)
    {f : Fld Flux} (hf : DifferentiableAt ℝ f z)
    (he : Set.EqOn (flux a ∘ chart s) f zone) (hz : z ∈ zone) :
    slowR a (chart s z) = diverge s f z := by
  have h := onRay_chart s (zone_disc hz)
  have hw := flux_fine L.refFine ha
  have hu : UniqueDiffWithinAt ℝ zone z :=
    L.toSpan.start.unique.inter (disc_open _) z hz
  have ed (j) : pd j (flux a ∘ chart s) z = pd j f z := by
    rw [← pdWithin_eq_pd hu (((hw.cd.comp (L.chartCd s)).differentiable (by simp)) z),
      ← pdWithin_eq_pd hu hf, he.pdWithin j hz]
  have ep : parts (flux a) (chart s z) =
      ∑ j, fun i => across s j (chart s z) i • pd j f z := by
    have hr : ‖transverse z‖ ≤ 0.9*r :=
      le_of_lt (disc_mono (by darith [Setup.r_pos]) hz.2)
    funext i
    simp only [parts, h.pd_formula L hw i, ed, Finset.sum_apply, h.across_eq L hr]
  rw [slow_eq, ep, map_sum, add_comm]
  simp only [exterior_long]
  rw [show flux a (chart s z) = f z from he hz]
  rfl

end

/-! ### Symbol identities -/

variable [Load]

lemma send_apply (u : Pair) :
    send s z u = Lines.send s (chart s z) u.1 + long4 (optic s (chart s z)) u.2 := rfl

omit [Setup] in
lemma kin_wedge (p : V 4) (v : Pot) :
    Wave.kin (frame (chart s z)) p v = wedgeB p (kin s z v) :=
  Wave.kin_eq ..

section
variable (h : Lines.Illuminated s (chart s z))

include h

lemma polar_inv {v : Pot} (hv : Lines.Polar s (chart s z) v) :
    v = send s z (hear s z v) := by
  have e := h.clear_kin v
  rw [hv, map_zero, sub_sub, add_comm] at e
  exact sub_eq_zero.mp e.symm

lemma send_polar (u : Pair) : Lines.Polar s (chart s z) (send s z u) := by
  rw [Lines.Polar, kin_wedge, send_apply, map_add, map_add, ← kin_wedge, ← kin_wedge,
    h.kin_send, h.kin_long, add_zero]

lemma hear_send (u : Pair) : Lines.hear s (chart s z) (send s z u) = u.1 := by
  rw [send_apply, map_add, h.hear_send, h.hear_long, add_zero]

lemma transport [UIdx] (L : Loaded) (hz : z ∈ zone) (i : Fin 4) (u : Pair) :
    cok s z (high s i (first s) z u) = if i = 0 then u.1 else 0 := by
  have e := h.soundOut_angle (send_polar h u) (across s i (chart s z))
  rw [kin_wedge, hear_send h, dot_across L hz, ite_smul, one_smul, zero_smul] at e
  exact e

private def pairD (s : Bool) (z p q : V 4) (u : Pair) : TT :=
  cok s z (wedgeB p (again s z (wedgeB q (first s z u))))

private lemma diagonal {p : V 4} (hp : dot4 p (beam s (chart s z)) = 0) :
    ∃ r : ℝ, ∀ u, pairD s z p p u = r • u.1 :=
  ⟨_, fun u => by
    have e := h.dispersion (send_polar h u) hp
    rw [kin_wedge, kin_wedge, hear_send h] at e
    exact e⟩

private lemma cross {p q : V 4} (hp : dot4 p (beam s (chart s z)) = 0)
    (hq : dot4 q (beam s (chart s z)) = 0) :
    ∃ r : ℝ, ∀ u, pairD s z p q u + pairD s z q p u = r • u.1 := by
  have ht : dot4 (p + q) (beam s (chart s z)) = 0 := by
    rw [(plin% (fun v => dot4 v (beam s (chart s z)))).map_add, hp, hq, add_zero]
  obtain ⟨a,ha⟩ := diagonal h hp
  obtain ⟨b,hb⟩ := diagonal h hq
  obtain ⟨c,hc⟩ := diagonal h ht
  refine ⟨c - a - b, fun u => ?_⟩
  rw [sub_smul, sub_smul, ← hc, ← ha, ← hb]
  simp only [pairD, map_add, add_apply]
  abel

omit h in
private lemma dispersion_pair (i j : Fin 4) (u : Pair) :
    dispersion s i j z u =
      pairD s z (across s i (chart s z)) (across s j (chart s z)) u := by
  simp only [dispersion, high, againHigh, wedge, Function.comp_apply,
    ContinuousLinearMap.comp_apply, pairD]

lemma side_dispersion [UIdx] (L : Loaded) (hz : z ∈ zone) (i j : Side) (u : Pair) :
    symmD s (sideIx i) (sideIx j) z u = sideG s i j z • u.1 := by
  have he (i) : dot4 (across s (sideIx i) (chart s z)) (beam s (chart s z)) = 0 := by
    rw [dot_across L hz, ite_eq_right (by fin_cases i <;> decide)]
  obtain ⟨r,e⟩ := cross h (he i) (he j)
  have e' (u : Pair) :
      symmD s (sideIx i) (sideIx j) z u = ((2:ℝ)⁻¹*r) • u.1 := by
    rw [symmD, smul_apply, add_apply, dispersion_pair, dispersion_pair, e, mul_smul]
  rw [e', sideG, e', Pi.smul_apply, show unit.1 0 = 1 from rfl, smul_eq_mul, mul_one]

end

/-! ### Emissions -/

def partsOf (s : Bool) (a : Fld Pot) : Fld Pair :=
  fun z => hear s z (a (chart s z))

def response (s : Bool) (a : Fld Pot) : Fld Pot :=
  fun x => Lines.clear s x (slowR a x)

def once (s : Bool) (a : Fld Pot) : Fld TT :=
  fun z => cok s z (slowR a (chart s z))

def twice (s : Bool) (a : Fld Pot) : Fld TT :=
  once s (response s a)

/-- Lower order payment on second emission. -/
def spill (s : Bool) (u : Fld Pair) : Fld Row :=
  fun z => act s (againLow s) u z + ∑ j, low s (againHigh s j) z (pd j u z)

lemma sum_symm {u : Fld Pair} (du : ContDiffAt ℝ 2 u z) :
    ∑ j, ∑ i, dispersion s i j z (pd i (pd j u) z) =
      ∑ j, ∑ i, symmD s i j z (pd i (pd j u) z) := by
  have e : ∑ j, ∑ i, dispersion s j i z (pd i (pd j u) z) =
      ∑ j, ∑ i, dispersion s i j z (pd i (pd j u) z) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
      congrArg _ (pd_comm du j i)
  simp only [symmD, smul_apply, add_apply, ← Finset.smul_sum, Finset.sum_add_distrib]
  rw [e, ← two_smul ℝ, inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)]

variable [UIdx]

/-- Hypotheses for the identities. -/
structure Solo (s : Bool) (a : Fld Pot) : Prop where
  loaded : Loaded
  lit : ∀ z ∈ zone, Lines.Illuminated s (chart s z)
  fine : Fine a
  polar : ∀ x ∈ slab, Lines.Polar s x (a x)
  clear : Fine (Lines.clear s)
  parts : ContDiff ℝ ∞ (partsOf s a)
  one : ContDiff ℝ ∞ (first s)
  againCd : ContDiff ℝ ∞ (againLow s)
  highCd (i : Fin 4) : ContDiff ℝ ∞ (againHigh s i)

namespace Solo

variable (h : Solo s a)
include h
local notation "u" => partsOf s a

lemma responds : Fine (response s a) :=
  apply_fine h.clear (slow_fine h.loaded.refFine h.fine)

lemma first_act (hz : z ∈ zone) :
    slowR a (chart s z) = act s (first s) u z := by
  have dv := h.one.differentiable (by simp) z
  have du := h.parts.differentiable (by simp) z
  rw [← div_mul dv du]
  refine slow_zone h.loaded h.fine (dv.clm_apply du) ?_ hz
  intro y hy
  have e := polar_inv (h.lit y hy) (h.polar _ (zone_collar h.loaded hy).1)
  exact congrArg (kin s y) e

lemma first_emission (hz : z ∈ zone) :
    once s a z = localB s z (u z) + (pd 0 u z).1 := by
  rw [once, h.first_act hz, act, map_add, map_sum]
  simp only [transport (h.lit z hz) h.loaded hz, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]
  rfl

lemma response_flux (hz : z ∈ zone) :
    flux (response s a) (chart s z) =
      againLow s z (u z) + ∑ j, againHigh s j z (pd j u z) := by
  change again s z (slowR a (chart s z)) = _
  rw [h.first_act hz, act, map_add, map_sum]
  rfl

lemma second_act (hz : z ∈ zone) :
    slowR (response s a) (chart s z) =
      spill s u z + ∑ j, ∑ i, high s i (againHigh s j) z (pd i (pd j u) z) := by
  have du := h.parts.differentiable (by simp) z
  have dj (j) := (h.parts.pd (m := ∞) j (by simp)).differentiable (by simp) z
  have dl := h.againCd.differentiable (by simp) z
  have dv (j) := (h.highCd j).differentiable (by simp) z
  have df := dl.clm_apply du
  have dg (j) := (dv j).clm_apply (dj j)
  have dh := DifferentiableAt.sum («u» := Finset.univ) (fun j _ => dg j)
  rw [slow_zone h.loaded h.responds (df.add dh) _ hz]
  · rw [div_add df dh, div_sum dg, div_mul dl du, spill]
    simp only [div_mul (dv _) (dj _), act, Finset.sum_add_distrib]
    rw [← add_assoc]
  · intro y hy
    simp only [Function.comp_apply, Pi.add_apply, Finset.sum_apply]
    rw [h.response_flux hy]

lemma second_emission (hz : z ∈ zone) :
    twice s a z = cok s z (spill s u z) +
      ∑ j, ∑ i, symmD s i j z (pd i (pd j u) z) := by
  rw [twice, once, h.second_act hz, map_add,
    ← sum_symm (h.parts.contDiffAt.of_le (by decide))]
  simp only [map_sum, dispersion, ContinuousLinearMap.comp_apply]

end Solo

/-! ### Both components -/

def realPart (A : Fld Light) := fun x => (A x).1

def imagPart (A : Fld Light) := fun x => (A x).2

variable {k : Charge} {A : Fld Light}

lemma prediction (hs : Single s k) (hm : Lines.Shape k)
    (hr : Solo s (realPart A)) (hi : Solo s (imagPart A)) :
    predict k A (chart s z) =
      (once s (realPart A) z - pace s k • w^2 • twice s (imagPart A) z,
       once s (imagPart A) z + pace s k • w^2 • twice s (realPart A) z) := by
  let c := pace s k * w^2
  have er : (fun x => (correct k A x).1) = realPart A + (-c) • response s (imagPart A) := by
    funext x
    rw [correct, Prod.fst_add, Prod.smul_fst, rotC]
    change _ + _ • (- (Lines.cmpH k x (slowR (imagPart A) x))) = _
    rw [hm.cmpH_single hs, smul_neg, smul_smul, mul_comm, ← neg_smul]
    rfl
  have ei : (fun x => (correct k A x).2) = imagPart A + c • response s (realPart A) := by
    funext x
    rw [correct, Prod.snd_add, Prod.smul_snd, rotC]
    change _ + _ • (Lines.cmpH k x (slowR (realPart A) x)) = _
    rw [hm.cmpH_single hs, smul_smul, mul_comm]
    rfl
  rw [predict, hm.cok_single hs, slow, er, ei,
    slow_mix hr.loaded.refFine hr.fine hi.responds,
    slow_mix hr.loaded.refFine hi.fine hr.responds, playC]
  simp only [mapC, map_add, map_neg, map_smul, neg_smul, c, mul_smul, sub_eq_add_neg]
  rfl

end Score

end Concert

/-!
## Recording the signal

We estimate the error of approximating the slow kinetic emission
of a polarized amplitude by the simpler model PPC (principal,
projected, with coefficients at the center). At this stage it
is convenient still to use unscaled ray variables.

Only the TT component is heard at top transport and dispersion
order. At zeroth order in transport a longitudinal component is
also heard; in the pure TT case this drops out, and we gain a power.
-/

section Record

namespace Score
open scoped Toll.Tactic

variable [Setup]

section
variable [Load]

/-- Model transport. -/
def plain (s : Bool) (u : Fld Pair) (z : V 4) :=
  (pd 0 u z).1 + freeze (ttB s) z (u z).1

/-- Model dispersion, before scaling. -/
def deep (s : Bool) (u : Fld Pair) (z : V 4) :=
  ∑ i, ∑ j, freeze (sideG s i j) z • (pd (sideIx i) (pd (sideIx j) u) z).1

end

/-! ### Estimating mixed derivatives -/

def fee (i : Fin 4) : ℝ := if i < 2 then -q else -1

variable {z : Hy (V 4)}

lemma fee_cost (i : Fin 4) : Size (fee i) (Tube.cost q z i) := by
  rw [Size.real]
  by_cases h : i < 2
  · simp only [fee, Tube.cost, ite_eq_left h]; exact .rfl
  · simp only [fee, ite_eq_right h, Real.rpow_neg_one]
    exact (cost_rate i).trans (rate_bound q_one)

omit [Setup] in
lemma fee_low (i : Fin 4) : -1 ≤ fee i := by
  unfold fee
  split <;> norm_num [q]

section
variable {E : Type} [NormedAddCommGroup E] {c : ℝ}

private lemma sum4 {f : Hy (Fin 4 → E)} (h : ∀ i, Size c (f i)) :
    Size c (∑ i, f i) := by
  simp only [Fin.sum_univ_four]
  exact (((h _).add (h _)).add (h _)).add (h _)

private lemma sum_side {f : Hy (Side → E)} (h : ∀ i, Size c (f i)) :
    Size c (∑ i, f i) := by
  simp only [Fin.sum_univ_two]; exact (h _).add (h _)

/-- Discard the nontransverse slots. -/
private lemma trim {f : Hy (Fin 4 → E)} {g : Hy (Side → E)}
    (h : ∀ i, i < 2 → Size c (f i))
    (hs : ∀ i, Size c (f (sideIx i) - g i)) :
    Size c ((∑ i, f i) - ∑ i, g i) := by
  apply (((h 0 (by decide)).add (h 1 (by decide))).add (sum_side hs)).congr
  filter_upwards with a
  simp only [Finset.sum_sub_distrib, ← add_sub_assoc, Fin.sum_univ_four,
    Fin.sum_univ_two]
  rw [← add_assoc]; rfl

end

lemma in_zone (hz : RayCore z) : Ev (z ∈ zone) := by
  filter_upwards [hz.1, hz.2.test (by norm_num : (0.5:ℝ)<1),
    wp_lt (by norm_num : (0:ℝ)<0.5) (half_pos Setup.r_pos)] with i h e f
  exact ⟨h.1, e.trans_lt f⟩

section
variable [Pick]

/-- Real component of a polarized amplitude. -/
structure Soloist (s : Bool) (a : HF Pot) : Prop where
  amp : Speck q s 0 a
  polar : Ev (∀ x ∈ slab, Lines.Polar s x (a x))

namespace Soloist

variable [Ready] [SymAPI] {s : Bool} {a : HF Pot} (h : Soloist s a)

local notation "u" => partsOf s a
include h

lemma solo : Ev (Solo s a) := by
  have g : Ev (∀ i, ContDiff ℝ ∞ (againHigh s i)) :=
    eventually_all.mpr fun i => (againHigh_d s i).cd
  exact filter_all _ =>
    ⟨¡loaded, fun z hz => (¡SymAPI.illuminates) s _ (zone_collar ¡loaded hz),
     ¡h.amp.fine, ¡h.polar, (¡(SymAPI.clear s).spot.fine),
     (¡(hear_d s).cd).clm_apply ((¡h.amp.fine).cd.comp ((¡loaded).chartCd s)),
     ¡(first_d s).cd, ¡(againLow_d s).cd, ¡g⟩

variable (hz : RayCore z)
include hz

lemma tilt : TiltAt loss (w^(0:ℝ)) (Tube.cost q z) u z := by
  have d := ((hear_d s).tilt hz.1).mono_rate (fun i =>
    (wp_bound (neg_le_neg q_lo)).trans (slow_cost (z := z) i))
  simpa only [Real.rpow_zero, one_mul] using! d.clm_apply (h.amp.tilt hz.1)

lemma val : Size 0 (u z) := (h.tilt hz).val

lemma slope (i : Fin 4) : Size (-1) (pd i u z) :=
  (Size.smaller ((Size.wp 0).product (fee_cost i)) ((h.tilt hz).pd i).val).mono
    (by rw [zero_add]; exact fee_low _)

lemma bend (i j : Fin 4) : Size (fee j + fee i) (pd i (pd j u) z) := by
  simpa only [zero_add] using
    Size.smaller (((Size.wp 0).product (fee_cost j)).product (fee_cost i))
      (((h.tilt hz).pd j).pd i).val

/-! ### Transport error -/

lemma once_error : Size 0 (once s a z - plain s u z) := by
  have v : Size 0 (u z).1 := (h.val hz).lin (ContinuousLinearMap.fst ..)
  have h₁ := ((localB_d s).val hz.1).app (h.val hz)
  have h₂ := ((ttB_d s).ice.val hz.1).app v
  apply ((h₁.sub h₂).mono (by norm_num)).congr
  filter_upwards [h.solo, in_zone hz] with i hi he
  rw [hi.first_emission he, plain, add_comm, add_sub_add_left_eq_sub]

lemma once_tt (hp : Ev ((u z).2 = 0)) : Size 0.9 (once s a z - plain s u z) := by
  have v : Size 0 (u z).1 := (h.val hz).lin (ContinuousLinearMap.fst ..)
  apply ((((ttB_d s).delta hz).app v).mono (by norm_num)).congr
  filter_upwards [h.solo, in_zone hz, hp] with i hi he ep
  rw [hi.first_emission he, plain, sub_apply, ttB, ContinuousLinearMap.comp_apply,
    show insertTT (u z).1 = u z from Prod.ext rfl ep.symm, add_comm,
    add_sub_add_left_eq_sub]
  rfl

/-! ### Dispersion error -/

lemma spill_cost : Size (-1) (spill s u z) := by
  have d := againLow_d s
  have v := (low_d s (by decide) d).val hz.1
  unfold spill act
  refine .add (.add ((v.app (h.val hz)).mono (by norm_num)) (sum4 fun i => ?_))
    (sum4 fun j => ?_)
  · exact (((high_d s (by decide) d i).val hz.1).app (h.slope hz i)).mono (by norm_num)
  · exact (((low_d s (by decide) (againHigh_d s j)).val hz.1).app
      (h.slope hz j)).mono (by norm_num)

lemma slow_axis (i j : Fin 4) (he : i < 2 ∨ j < 2) :
    Size (-1.1) (symmD s i j z (pd i (pd j u) z)) := by
  refine (((symmD_d s i j).val hz.1).app (h.bend hz i j)).mono ?_
  unfold fee
  split_ifs <;> norm_num [q]
  grind

lemma side_axis (i j : Side) :
    let v : Hy Pair := pd (sideIx i) (pd (sideIx j) u) z
    Size (-1.1) (symmD s (sideIx i) (sideIx j) z v - freeze (sideG s i j) z • v.1) := by
  intro v
  have hv : Size (-2) v := (h.bend hz _ _).mono (by
    darith [fee_low (sideIx i), fee_low (sideIx j)])
  have he : Size (-1.1) ((sideG s i j z - sideG s i j (middleRay z)) • v.1) := by
    toll [(sideG_d s i j).delta hz, hv]
  apply he.congr
  filter_upwards [h.solo, in_zone hz] with k hk e
  rw [side_dispersion (hk.lit z e) hk.loaded e, sub_smul]
  rfl

lemma total :
    Size (-1.1)
      ((∑ i, ∑ j, symmD s i j z (pd i (pd j u) z)) - deep s u z) := by
  unfold deep
  exact trim (fun i hi => sum4 fun j => h.slow_axis hz i j (.inl hi)) fun i =>
    trim (fun j hj => h.slow_axis hz _ j (.inr hj)) (fun j => h.side_axis hz i j)

lemma twice_error : Size 0.9 (w^2 • (twice s a z - deep s u z)) := by
  have v : Size (-1.1) (twice s a z - deep s u z) := by
    apply (((((cok_d s).val hz.1).app (h.spill_cost hz)).mono (by norm_num)).add
      (h.total hz)).congr
    filter_upwards [h.solo, in_zone hz] with i hi e
    rw [hi.second_emission e, add_sub_assoc, Finset.sum_comm]
  simp only [sq]
  toll [v, Size.width]

end Soloist
end

/-- Combined model output. -/
def simple [Load] [UIdx] (s : Bool) (k : Charge) (A : Fld Light) (z : V 4) : Signal :=
  let u := partsOf s (realPart A)
  let v := partsOf s (imagPart A)
  (plain s u z - pace s k • w^2 • deep s v z, plain s v z + pace s k • w^2 • deep s u z)

variable [Pick] {s : Bool} {k : Hy Charge} {A : HF Light} {t : HF Signal}

section
variable [Ready] (m : Model s k t A)
include m

lemma soloist_real : Soloist s (realPart A) :=
  ⟨m.amp.map (L := Prod.fst) (by poly_fam), filter_all _ => fun x h => ((¡m.polar) x h).1⟩

lemma soloist_imag : Soloist s (imagPart A) :=
  ⟨m.amp.map (L := Prod.snd) (by poly_fam), filter_all _ => fun x h => ((¡m.polar) x h).2⟩

variable [SymAPI] (hz : RayCore z)
include hz
local notation "u" => partsOf s (realPart A)
local notation "v" => partsOf s (imagPart A)

lemma pure (h : Ev (PureTT k A)) : Ev ((u z).2 = 0 ∧ (v z).2 = 0) := by
  filter_upwards [h, m.single, (soloist_real m).solo, in_zone hz, SymAPI.shape]
    with i ht hs g e shp
  let x := chart s z
  have ha := ht x (zone_collar g.loaded e).1
  rw [tt_single hs (shp k)] at ha
  have hok (a : Pot) (t : TT) (h : Lines.send s x t = a) :
      (hear s z a).2 = 0 := h ▸ (g.lit z e).axis_send t
  exact ⟨hok _ _ (congrArg Prod.fst ha), hok _ _ (congrArg Prod.snd ha)⟩

lemma error :
    let e : Hy Signal := predict k A (chart s z) - simple s k A z
    Size 0 e ∧ (Ev (PureTT k A) → Size (b/10) e) := by
  intro e
  have r := soloist_real m
  have i := soloist_imag m
  have main {c} (l : c ≤ 0.9)
      (a : Size c (once s (realPart A) z - plain s u z))
      (d : Size c (once s (imagPart A) z - plain s v z)) : Size c e := by
    have h : Size c
        (once s (realPart A) z - plain s u z -
           pace s k • w^2 • (twice s (imagPart A) z - deep s v z),
         once s (imagPart A) z - plain s v z +
           pace s k • w^2 • (twice s (realPart A) z - deep s u z)) := by
      toll [a, d, (r.twice_error hz).mono l, (i.twice_error hz).mono l,
        pace_size m.single m.band]
    apply h.congr
    filter_upwards [m.single, SymAPI.shape, r.solo, i.solo] with j hs g sr si
    dsimp only [e]
    rw [prediction hs (g k) sr si]
    simp only [simple, smul_sub, Prod.mk_sub_mk]
    exact Prod.ext (sub_sub_sub_comm ..) (sub_add_sub_comm ..)
  refine ⟨main (by norm_num) (r.once_error hz) (i.once_error hz), fun p => ?_⟩
  obtain ⟨pr,pi⟩ := ev_and.mp (pure m hz p)
  exact (main le_rfl (r.once_tt hz pr) (i.once_tt hz pi)).mono (by darith [Setup.b_le])

end
end Score

end Record

/-!
## Playing back at physical scale

The simplified signal (`Record`) is precisely the output of the
diffraction operator from `Studio`, on the core, after scaling.
This completes the comparison and the fast solver proof.
-/

section Replay

namespace Score

variable [Setup]

section
variable [Load] [UIdx] (s : Bool) (k : Charge)
variable {u v : Fld Pair} {t : Fld Signal} {z : V 4}
    (du : ContDiff ℝ ∞ u) (dv : ContDiff ℝ ∞ v)
    (e : t =ᶠ[𝓝 z] (fun x => ((u x).1, (v x).1)) ∘ condense)

omit [Load] in
lemma side_factor (i : Side) : factor (sideIx i) = w :=
  ite_eq_right (by fin_cases i <;> decide)

include du dv e

omit [Load] in
lemma jet (l : Word) :
    pds l t z = (l.map factor).prod •
      ((pds l u (condense z)).1, (pds l v (condense z)).1) := by
  have h : (l.length : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  have a := (du.of_le h).contDiffAt (x := condense z)
  have b := (dv.of_le h).contDiffAt (x := condense z)
  rw [(e.pds l).eq_of_nhds, pds_condense (du.fst.prodMk dv.fst),
    pds_prodMk a.fst b.fst, pds_fst a, pds_fst b]

lemma wind_eq :
    wind (studio s).B t z = (plain s u (condense z), plain s v (condense z)) := by
  have h := jet du dv e [0]
  simp only [pds_cons, pds_nil, List.map_cons, List.map_nil, List.prod_cons,
    show factor 0 = 1 from rfl, List.prod_nil, one_mul, one_smul] at h
  rw [wind, h, e.eq_of_nhds]
  simp only [plain, freeze, Function.comp_apply, middle_condense]
  rfl

lemma terms (i j : Side) :
    term ((studio s).G k) t i j z =
      (-(pace s k • w^2 • freeze (sideG s i j) (condense z) •
          (pd (sideIx i) (pd (sideIx j) v) (condense z)).1),
        pace s k • w^2 • freeze (sideG s i j) (condense z) •
          (pd (sideIx i) (pd (sideIx j) u) (condense z)).1) := by
  have h := jet du dv e [sideIx i, sideIx j]
  simp only [List.map_cons, List.map_nil, List.prod_cons, side_factor, List.prod_nil,
    mul_one, ← sq, pds_cons, pds_nil] at h
  let g := freeze (sideG s i j) (condense z)
  have a : (studio s).G k i j z = pace s k * g := by
    simp only [g, freeze, Function.comp_apply, middle_condense]
    rfl
  rw [term, a, hess, h]
  simp only [rotC, Prod.smul_mk, smul_neg, ← mul_smul, mul_assoc, mul_comm g]
  rfl

lemma replay :
    propagate (studio s).B ((studio s).G k) t z =
      (plain s u (condense z) - pace s k • w^2 • deep s v (condense z),
       plain s v (condense z) + pace s k • w^2 • deep s u (condense z)) := by
  rw [propagate, Pi.add_apply, wind_eq s du dv e]
  apply Prod.ext <;>
    simp only [Prod.fst_add, Prod.snd_add, Finset.sum_apply, terms s k du dv e,
      Prod.fst_sum, Prod.snd_sum, Finset.sum_neg_distrib, deep, sub_eq_add_neg,
      Finset.smul_sum]

omit du dv e in
lemma replay_simple {A : Fld Light} (hz : ‖w • transverse z‖ < r/6)
    (hr : Solo s (realPart A)) (hi : Solo s (imagPart A)) :
    propagate (studio s).B ((studio s).G k) (listen s A) z =
      simple s k A (condense z) :=
  replay s k hr.parts hi.parts (Take.germ s (voice s A) hz)

end

theorem right [Ready] [SymAPI] (s : Bool) : Right s (crew s) where
  slick := slick s
  stability := stability
  localize := by
    intro _ k t A m z hz hn
    obtain ⟨a,d⟩ := error m (hn.core hz)
    have h := (soloist_real m).solo
    have g := (soloist_imag m).solo
    refine ⟨a.congr ?_, fun p => (d p).congr ?_⟩ <;>
      exact filter_all _ => congrArg (_ - ·) (replay_simple s k ¡hn.inner ¡h ¡g).symm

end Score

lemma proof [SymAPI] : FastAPI :=
  ⟨fun {_} {_} => extend (fun s => Score.crew s) Score.right⟩

end Replay

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Tube.Fast.proof

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.Fast
