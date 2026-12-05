module

public import OAI.DifferentialTopology.Handles.CriticalCollars

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
open GeometricTopology.SmoothEmbedding
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

variable {X : Type}
 [TopologicalSpace X] [SmoothRetract X]
variable {p q : ℕ} {t R c : ℝ} {z : morseCoordinates p q}

def scaleToRadius (t : ℝ) (z : euclidean p) := (t / ‖z‖) • z

def shiftLevel (w : ℝ × morseCoordinates p q) : morseCoordinates p q :=
   (scaleToRadius (levelRadius (radiusSq w.2) (-(w.1+morseForm w.2))) w.2.1,
    scaleToRadius (levelRadius (radiusSq w.2) (w.1+morseForm w.2)) w.2.2)

lemma levelRadius_eq_norm (z : morseCoordinates p q) :
    levelRadius (radiusSq z) (-morseForm z) = ‖z.1‖ ∧
    levelRadius (radiusSq z) (morseForm z) = ‖z.2‖ :=
 ⟨by unfold levelRadius radiusSq morseForm; rw [show _ / (2 : ℝ) = ‖z.1‖^2 by ring,
       Real.sqrt_sq (norm_nonneg _)],
  by unfold levelRadius radiusSq morseForm; rw [show _ / (2 : ℝ) = ‖z.2‖^2 by ring,
       Real.sqrt_sq (norm_nonneg _)]⟩

lemma scaleToRadius_norm (z : euclidean p) : scaleToRadius ‖z‖ z = z := by
 by_cases h : z = 0
 · simp [scaleToRadius, h]
 simp [scaleToRadius, norm_ne_zero_iff.mpr h]

lemma flow_zero (x : morseCoordinates p q) : shiftLevel (0, x) = x := by
 simp [shiftLevel, (levelRadius_eq_norm x).1, (levelRadius_eq_norm x).2, scaleToRadius_norm]

lemma shiftLevel_smoothAt (h : |morseForm z| < radiusSq z) : SmoothAt shiftLevel (0, z) := by
 have n := (levelRadius_eq_norm z).1 ▸ step_pos (abs_lt_neg' h)
 have m := (levelRadius_eq_norm z).2 ▸ step_pos h
 have k := abs_lt.mp h
 unfold shiftLevel levelRadius scaleToRadius
 have y := norm_pos_iff.mp n
 have w := norm_pos_iff.mp m
 fun_prop (disch := first | positivity |dsimp ; linarith)

lemma norm_scaleToRadius {z : euclidean p} (p : 0 ≤ t) (n : 0 < ‖z‖) : ‖scaleToRadius t z‖ = t := by
 simp [scaleToRadius, norm_smul, abs_of_nonneg, n.ne', p]

lemma shiftLevel_near (h : |morseForm z| < radiusSq z) :
    ∀ᶠ w in 𝓝 (0,z), radiusSq (shiftLevel w) = radiusSq w.2 ∧ morseForm (shiftLevel w) = w.1+morseForm w.2 := by
 have C := isOpen_lt
    (((continuous_fst (Y := morseCoordinates p q)).add (morseForm_cont.comp continuous_snd)).abs)
    (length_cont.comp continuous_snd)
 have D := isOpen_lt (morseForm_cont (p := p) (q := q)).abs length_cont
 filter_upwards [C.eventually_mem (show ((0 : ℝ), z) ∈ _ from show |0+morseForm z| < radiusSq z by simpa using h),
     continuousAt_snd.eventually (D.eventually_mem h)] with w k t
 have n := step_pos (abs_lt_neg' t)
 have m := step_pos t
 change |morseForm w.2| < radiusSq w.2 at t
 change |w.1 + morseForm w.2| < radiusSq w.2 at k
 rw [(levelRadius_eq_norm w.2).1] at n
 rw [(levelRadius_eq_norm w.2).2] at m
 rw [radiusSq, morseForm, shiftLevel, norm_scaleToRadius (step_pos k).le m, norm_scaleToRadius (step_pos (abs_lt_neg' k)).le n,
     step_sq k, step_sq (abs_lt_neg' k)]
 constructor <;> ring

lemma scaleToRadius_rad {r : ℝ} (x : unitEuclideanSphere p) (h : 0 < t) :
   scaleToRadius r (t • x.val) = r • x.val := by
 rw [scaleToRadius, smul_smul, show ‖t • x.val‖ = t from norm_fromPolar (q := (x, t)) h.le,
    div_mul_cancel₀ _ h.ne']
lemma shiftLevel_cornerParametrization (e : |(0 : ℝ)| < R) (x : cornerSphereProduct p q) :
   shiftLevel (t, cornerParametrization R 0 x) = cornerParametrization R t x := by
 rw [shiftLevel, cornerParametrization_length x e, cornerParametrization_morseForm x e, add_zero, cornerParametrization,
     scaleToRadius_rad _ (step_pos (abs_lt_neg' e)), scaleToRadius_rad _ (step_pos e), cornerParametrization]

variable {g : morseCoordinates p q → X} {f : X → ℝ}
namespace MorseBlock

lemma mem_chartExterior_eventually (a : MorseBlock f g c R) {x} (h : x ∈ closedCoordinateBall p q R) :
   ∀ᶠ y in 𝓝 x, g y ∈ chartExterior g R ↔ R ≤ radiusSq y := by
 obtain ⟨U, o, d, Q⟩ := a.diffeoOn.extends_to_open (round_compact _ _ _)
 filter_upwards [o.eventually_mem (d h)] with y m
 exact ⟨fun n => not_lt.mp (fun e => n ⟨_, e, rfl⟩), fun e t => by
   obtain ⟨w, b, p⟩ := t
   have i := Q.injOn (d (show w ∈ _ from (show radiusSq w < R from b).le)) m p
   subst y; exact e.not_gt b⟩

abbrev centralBoundary (g : morseCoordinates p q → X) (R : ℝ) :=
    g '' {z | radiusSq z = R ∧ morseForm z = 0}

lemma centralBoundary_sub (a : MorseBlock f g c R) :
   centralBoundary g R ⊆ restrictedLevel (chartExterior g R) f c := by
 rintro _ ⟨z, ⟨p, q⟩, rfl⟩
 exact ⟨(a.mem p.le).mpr p, (a.localForm _ p.le).eq_of_nhds.trans (by simp [q])⟩

lemma centralBoundary_compact (a : MorseBlock f g c R) : IsCompact (centralBoundary g R) :=
   have sub : {z : morseCoordinates p q | radiusSq z = R ∧ morseForm z = 0} ⊆ closedCoordinateBall p q R :=
     fun _ m => m.1.le
   ((round_compact p q R).of_isClosed_subset
      ((isClosed_eq length_cont continuous_const).inter
        (isClosed_eq morseForm_cont continuous_const)) sub).image_of_continuousOn (a.diffeoOn.cont.mono sub)

lemma interior_of_chartExterior (a : MorseBlock f g c R) {x : X}
    (w : x ∈ restrictedLevel (chartExterior g R) f c) (m : x ∉ centralBoundary g R) :
    ∀ᶠ y in 𝓝 x, y ∈ chartExterior g R := by
 have h : x ∉ g '' closedCoordinateBall p q R := by
    rintro ⟨z, r, rfl⟩
    refine m ⟨z, ⟨(a.mem r).mp w.1,?_⟩, rfl⟩
    simpa using (a.localForm _ r).eq_of_nhds.symm.trans (show f (g z) = c from w.2)
 filter_upwards [((round_compact p q R).image_of_continuousOn
    a.diffeoOn.cont).isClosed.compl_mem_nhds h] with y n
 rintro ⟨z, r, rfl⟩
 exact n ⟨_, (show radiusSq z < R from r).le, rfl⟩

def shiftInChart (g : morseCoordinates p q → X) (r : X → morseCoordinates p q) (z : ℝ × X) :=
  g (shiftLevel (z.1, r z.2))

lemma on_centralBoundary (a : MorseBlock f g c R) {r : X → morseCoordinates p q}
   (b : ∀ x ∈ closedCoordinateBall p q R, InverseGerms g r x) (x) (i : x ∈ centralBoundary g R) :
   TransverseFlow f (shiftInChart g r) x ∧ ∀ᶠ z in 𝓝 (0,x),
       z.2 ∈ chartExterior g R ↔ shiftInChart g r z ∈ chartExterior g R := by
 obtain ⟨y, ⟨p, q⟩, rfl⟩ := i
 have j := b _ p.le
 have d : |morseForm y| < radiusSq y := by simpa [q, p] using a.radius_pos
 let m (z : ℝ × X) := (z.1, r z.2)
 have m0 : m (0, g y) = (0, y) := Prod.ext rfl j.leftInverse_apply
 have n : SmoothAt m (0, g y) := (.fst _ : SmoothAt _ _).mk ((SmoothAt.snd _).thenComp j.inverseSmoothAt)
 have t : Tendsto m (𝓝 (0, g y)) (𝓝 (0, y)) := m0 ▸ n.continuousAt.tendsto
 have u : Tendsto (fun z => shiftLevel (m z)) (𝓝 (0, g y)) (𝓝 y) :=
    (show Tendsto shiftLevel (𝓝 (0, y)) (𝓝 y) by simpa [flow_zero] using (shiftLevel_smoothAt d).continuousAt.tendsto).comp t

 refine ⟨⟨(n.thenComp (g := shiftLevel) (by rw [m0]; exact shiftLevel_smoothAt d)).thenComp
          (g := g) (by rw [comp_apply, m0, flow_zero]; exact j.smoothAt),?_,?_⟩,?_⟩
 · simpa [shiftInChart, flow_zero, Function.comp_def] using j.rightInverseNear
 · filter_upwards [u.eventually (a.localForm _ p.le),
       (continuousAt_snd.tendsto.comp t).eventually (a.localForm _ p.le),
       continuousAt_snd.eventually j.rightInverseNear, t.eventually (shiftLevel_near d)]
       with z e h r B
   change f (g (m z).2) = _ at h
   change g (m z).2 = z.2 at r
   rw [r] at h
   exact e.trans (by rw [h, B.2]; change c+(z.1+_) = z.1 + (c + morseForm (m z).2) ; ring)
 · filter_upwards [u.eventually (a.mem_chartExterior_eventually p.le),
       (continuousAt_snd.tendsto.comp t).eventually (a.mem_chartExterior_eventually p.le),
       continuousAt_snd.eventually j.rightInverseNear, t.eventually (shiftLevel_near d)]
       with z e h r B
   change g (m z).2 ∈ _ ↔ R ≤ radiusSq (m z).2 at h
   change g (m z).2 = z.2 at r
   rw [r] at h
   rw [B.1] at e
   exact h.trans e.symm

theorem sorted_near_critical_value [P : MorseData f] (a : MorseBlock f g c R) :
   ∀ᶠ δ in 𝓝 (0:ℝ), SortedLevelTrace f (c-δ) (c+δ) := by
 obtain ⟨r, j⟩ := a.diffeoOn.embeddingOn.exists_leftInverseGerms (round_compact p q R)
 have b (x) (m : x ∈ closedCoordinateBall p q R) :=
    (j x m).inverseGerms_of_dim_eq ((a.diffeoOn.localDiffeoAt _ m).same)
 obtain ⟨u, h, e⟩ :=
   exists_relative_transverse_flow P.morsePresentation.smoothAt (restrictedLevel_compact (isClosed_chartExterior a.diffeoOn) c)
     a.regularOutside a.centralBoundary_compact a.centralBoundary_sub (v := shiftInChart g r)
     (fun x m => (a.on_centralBoundary b x m).1)
 apply a.trivialize_exterior_band h
 · intro x m
   by_cases w : x ∈ centralBoundary g R
   · filter_upwards [e _ w, (a.on_centralBoundary b _ w).2] with z v d
     rw [v, d]
   have i := a.interior_of_chartExterior m w
   filter_upwards [continuousAt_snd.eventually i,
      (h _ m).smoothAt.continuousAt.eventually (show _ by rw [(h _ m).initial.eq_of_nhds]; exact i)] with z v d
      using iff_of_true v d
 intro z
 let x := cornerParametrization R 0 z
 have H : |(0 : ℝ)| < R := by rw [abs_zero]; exact a.radius_pos
 have L : radiusSq x = R := cornerParametrization_length _ H
 have i := b _ L.le
 let A (w : (ℝ × ℝ) × cornerSphereProduct p q) := cornerParametrization w.1.1 0 w.2
 have t : Tendsto A (𝓝 ((R, 0), z)) (𝓝 x) :=
    cornerParametrization_cont.continuousAt.tendsto.comp ((continuousAt_fst.fst).prodMk
         (continuousAt_const.prodMk continuousAt_snd))
 filter_upwards [t.eventually (i.leftInverseNear.and ((a.localForm _ L.le).and (a.mem_chartExterior_eventually L.le))),
    ((continuousAt_fst.snd.tendsto.prodMk_nhds (i.smoothAt.continuousAt.tendsto.comp t)).eventually
       (e _ ⟨x, ⟨L, cornerParametrization_morseForm _ H⟩, rfl⟩)),
    continuousAt_fst.fst.eventually (lt_mem_nhds H)] with w n eq d
 have n0 : r (g (A w)) = A w := n.1
 refine ⟨eq.trans ?_, fun B => ⟨?_,?_⟩⟩
 · change g (shiftLevel (_, r (g (A w)))) = _
   rw [n0]; exact congr_arg _ (shiftLevel_cornerParametrization d _)
 · exact n.2.2.mpr (B.trans_eq (cornerParametrization_length w.2 d).symm)
 · exact n.2.1.trans (by unfold A; rw [cornerParametrization_morseForm _ d, add_zero])

end MorseBlock

end DifferentialTopology.Handles

end

end

end OAI
