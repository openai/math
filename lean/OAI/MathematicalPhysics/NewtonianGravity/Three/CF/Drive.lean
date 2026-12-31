module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.FlowSpec
public import OAI.MathematicalPhysics.NewtonianGravity.Three.CalDefs
import OAI.MathematicalPhysics.NewtonianGravity.Analytic
import OAI.MathematicalPhysics.NewtonianGravity.Three.Cal.Model.Scalar
import OAI.MathematicalPhysics.NewtonianGravity.Three.GermFlow

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CF
open Filter Cal

open scoped FastCore

variable {D : Dim} {ι : Type} {l : Filter ι}

/-- The Hamiltonian for an ordered factor. The time variable is slow time;
the speed in it is `τ`. Concrete representatives, for convenience with the
two domains and with proving locality. -/
structure Drive (D : Dim) (ι : Type) where
  h : ι → ℝ × D.NPhase → ℝ

variable (M : Model D l)

/-- Speed of the slow variable, X^(-0.0005). Unrelated to the aperture τ in the lab. -/
def τ : ι → ℝ := M.w (-0.0005)

/-- Offset enlargement factor. -/
def zoom : ι → ℝ := M.w 0.04

namespace Drive
variable (d : Drive D ι)

def germ (d : Drive D ι) : LGerm l (BCH.slow D.phaseDom) ℝ :=
  AGerm.safe d.h

def rawField (i : ι) (w : ℝ × D.NPhase) : D.NPhase :=
  Symp.Sharp.ham (phaseTensor (M.nb i).tensor D.d (M.sFun i))
    (fun x => d.h i (w.1, x)) w.2

def field : LGerm l (BCH.slow D.phaseDom) D.NPhase :=
  AGerm.safe (d.rawField M)

def extended : LGerm l (BCH.slow D.phaseDom) (ℝ × D.NPhase) :=
  (AGerm.const (τ M)).pair (d.field M)

def enlarge (i : ι) (w : ℝ × D.NPhase) : ℝ :=
  d.h i (w.1, w.2.1, zoom M i • w.2.2)

def freeze (a : ℚ) (z : D.Z) (i : ι) (x : D.NB) : ℝ :=
  d.h i (a * τ M i, x, z)

/-- Sample germ at time `a` (so slow time a τ), normalized offset `z`. -/
def sample (a : ℚ) (z : D.Z) : NGerm D l ℝ :=
  AGerm.safe (d.freeze M a z)

def start : LMap l D.phaseDom (BCH.slow D.phaseDom) :=
  (LMap.const 0 (Set.mem_singleton _)).pair 1

/-- Ordered factor, the flow at time one (slow time τ),
starting at time zero. -/
def flow : LGEnd l D.phaseDom :=
  LMap.snd.comp ((flowExp (d.extended M)).val.comp start)

structure Good (N c r : ι → ℝ) : Prop where
  enlarged : LocEst l (BCH.slow D.phaseDom) (M.w 1) (d.enlarge M)
  field : LocEst l (BCH.slow D.phaseDom) (M.w (-0.0008)) (d.rawField M)
  quality (a) : Model.Quality M c r (fun z => AGerm.const N * d.sample M a z)

end Drive

end OAI.MathematicalPhysics.NewtonianGravity.Three.CF
end
end

/-!
## Working with drives

Projection to small support and interpolation will use linearity of
`Model.Quality` data (including the response counts) and stability under
reindexing.

We also record analyticity and estimates for the Hamiltonians, fields,
samples and flows, and naturality under reindexing.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CF

open Filter Asymptotics Cal
open scoped Topology FastCore

variable {D : Dim} {ι κ : Type} {l : Filter ι} {u : Filter κ} {ρ : κ → ι}

variable (M : Model D l)

theorem tendsto_τ : Tendsto (τ M) l (𝓝 0) :=
  M.scale.tendsto_w_neg (by norm_num)

theorem tendsto_zoom : Tendsto (zoom M) l atTop :=
  M.scale.tendsto_w_pos (by norm_num)

theorem τ_pos (i : ι) : 0 < τ M i := M.scale.w_pos _ _

theorem zoom_pos (i : ι) : 0 < zoom M i := M.scale.w_pos _ _

variable {M}

namespace Drive

@[expose] def reindex (d : Drive D ι) (ρ : κ → ι) : Drive D κ :=
  ⟨d.h ∘ ρ⟩

variable {d : Drive D ι} {N c r w : ι → ℝ}

theorem start_rep :
    (start (D := D) (l := l)).Rep (fun _ x => (0, x)) :=
  (LMap.const_rep _ (Set.mem_singleton _)).pair LMap.one_rep

/-- Start with slow time `a * τ`. -/
def slice (M : Model D l) (a : ℚ) : LMap l D.phaseDom (BCH.slow D.phaseDom) :=
  let t : ι → ℝ := fun i => a * τ M i
  have ht : Tendsto t l (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_τ M).const_mul (a : ℝ)
  let T : LMap l D.phaseDom ({0} : Set ℝ) :=
    { toG := AGerm.const t
      est := GEst.const ((isLittleO_one_iff ℝ).mpr ht).isBigO
      lands := (AGerm.const_rep _).to_lands
        fun _ _ _ hv => ⟨_, Set.mem_singleton _, ht.mono_left hv⟩ }
  T.pair 1

theorem slice_rep (M : Model D l) (a : ℚ) :
    (slice M a).Rep (fun i x => (a * τ M i, x)) := by
  unfold slice
  exact LMap.Rep.pair (by exact AGerm.const_rep _) LMap.one_rep

theorem slice_zero (M : Model D l) : slice M 0 = start := by
  apply (slice_rep ..).eq start_rep
  simp

/-! ### Sampling -/

/-- Estimate on the ordinary offset range from the enlarged one. -/
theorem each_h
    (h : LocEst l (BCH.slow D.phaseDom) w (d.enlarge M)) :
    LocEst l (BCH.slow D.phaseDom) w d.h := by
  let φ (i) (x : ℝ × D.NPhase) := (x.1, x.2.1, (zoom M i)⁻¹ • x.2.2)
  have ht := tendsto_inv_atTop_zero.comp (tendsto_zoom M)
  have ha : LocEst l (BCH.slow D.phaseDom) 1 φ := by
    intro x _
    have pos : ∀ᶠ _ in l, (0 : ℝ) < 1 := .of_forall fun _ => zero_lt_one
    have hi := AEst.id pos (isBigO_const_one ℝ x l)
    refine hi.fst.prodMk (hi.snd.fst.prodMk ?_)
    simpa only [mul_one, Function.comp_apply] using
      (AEst.const pos ((isLittleO_one_iff ℝ).mpr ht).isBigO).smul hi.snd.snd
  have lim (x : ℝ × D.NPhase) :
      Tendsto (φ · x) l (𝓝 (x.1, x.2.1, (0 : ℝ) • x.2.2)) :=
    tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds (ht.smul_const _))
  refine (h.comp ha fun x hx => Lands.of_tendsto (lim x) ?_).congr ?_
  · exact ⟨hx.1, hx.2.1, trivial⟩
  exact .of_forall fun x => by
    simp only [Function.comp_apply, φ, enlarge, smul_inv_smul₀ (zoom_pos M x.1).ne']

theorem germ_rep (h : LocEst l (BCH.slow D.phaseDom) w d.h) :
    (d.germ (l := l)).Rep d.h :=
  h.safe_rep

theorem germ_reindex (h : LocEst l (BCH.slow D.phaseDom) w d.h)
    (e : Tendsto ρ u l) :
    (d.reindex ρ).germ = d.germ.reidx e :=
  (h.reidx_safe e).symm

theorem each_freeze (M : Model D l)
    (h : LocEst l (BCH.slow D.phaseDom) w d.h) (a : ℚ) (z : D.Z) :
    LocEst l D.nbDom w (d.freeze M a z) :=
  (h.pre (slice_rep M a)).pre (LMap.one_rep.pair (LMap.const_rep z (Set.mem_univ z)))

theorem sample_rep (M : Model D l)
    (h : LocEst l (BCH.slow D.phaseDom) w d.h) (a : ℚ) (z : D.Z) :
    (d.sample M a z).Rep (d.freeze M a z) :=
  (each_freeze M h a z).safe_rep

theorem sample_reindex (M : Model D l)
    (h : LocEst l (BCH.slow D.phaseDom) w d.h)
    (e : Tendsto ρ u l) (a : ℚ) (z : D.Z) :
    (d.reindex ρ).sample (M.reindex e) a z = (d.sample M a z).reidx e :=
  ((each_freeze M h a z).reidx_safe e).symm

/-! ### Fields and flows -/

theorem field_rep (h : LocEst l (BCH.slow D.phaseDom) w (d.rawField M)) :
    (d.field M).Rep (d.rawField M) :=
  h.safe_rep

/-- Definitional; explicit to help avoid expensive unfolding. -/
theorem rawField_reindex (M : Model D l) (d : Drive D ι) (e : Tendsto ρ u l) :
    (d.reindex ρ).rawField (M.reindex e) = d.rawField M ∘ ρ := by
  funext i x
  rw [Function.comp_apply, rawField, rawField]
  rfl

theorem field_reindex (h : LocEst l (BCH.slow D.phaseDom) w (d.rawField M))
    (e : Tendsto ρ u l) :
    (d.reindex ρ).field (M.reindex e) = (d.field M).reidx e := by
  rw [field, rawField_reindex]
  exact (h.reidx_safe e).symm

theorem extended_rep (h : LocEst l (BCH.slow D.phaseDom) w (d.rawField M)) :
    (d.extended M).Rep (fun i x => (τ M i, d.rawField M i x)) :=
  (AGerm.const_rep _).pair (field_rep h)

theorem extended_reindex (h : LocEst l (BCH.slow D.phaseDom) w (d.rawField M))
    (e : Tendsto ρ u l) :
    (d.reindex ρ).extended (M.reindex e) = (d.extended M).reidx e := by
  rw [extended, extended, AGerm.reidx_pair, field_reindex h, AGerm.reidx_const]
  rfl

section

variable (h : LocEst l (BCH.slow D.phaseDom) (M.w (-0.0008)) (d.rawField M))
include h

theorem extended_gest : GEst (τ M) (d.extended M) :=
  (GEst.const (isBigO_refl _ _)).pair (h.gest.mono (M.scale.big (by norm_num)))

theorem extended_small : GSmall (d.extended M) :=
  (extended_gest h).small (tendsto_τ _)

theorem flow_reindex (e : Tendsto ρ u l) :
    (d.reindex ρ).flow (M.reindex e) = (d.flow M).reidx e := by
  have e₁ : (start (D := D)).reidx e = start := (start_rep.reidx e).eq' start_rep
  have e₂ : (LMap.snd : LMap l (BCH.slow D.phaseDom) D.phaseDom).reidx e = LMap.snd :=
    (LMap.snd_rep.reidx e).eq' LMap.snd_rep
  rw [flow, flow, LMap.reidx_comp, LMap.reidx_comp, e₁, e₂, extended_reindex h,
    (extended_small h).complete.exp_reidx]

theorem flow_near : LMap.Near (τ M) (d.flow M) 1 := by
  have hbase : LMap.snd.comp ((1 : LGEnd l (BCH.slow D.phaseDom)).comp start) = 1 :=
    (LMap.snd_rep.comp (LMap.one_rep.comp start_rep)).eq' LMap.one_rep
  rw [← hbase]
  have hflow := flow_near_one (extended_small h).complete (extended_gest h)
  exact .comp (.refl _ _) (hflow.comp (.refl _ _))

end

theorem Good.each_h (h : d.Good M N c r) :
    LocEst l (BCH.slow D.phaseDom) (M.w 1) d.h :=
  Drive.each_h h.enlarged

theorem Good.reindex (h : d.Good M N c r) (e : Tendsto ρ u l) :
    (d.reindex ρ).Good (M.reindex e) (N ∘ ρ) (c ∘ ρ) (r ∘ ρ) where
  enlarged := h.enlarged.reindex e
  field := by rw [rawField_reindex]; exact h.field.reindex e
  quality a := by
    simpa only [sample_reindex _ h.each_h, AGerm.reidx_mul, AGerm.reidx_const] using
      (h.quality a).reindex e

end Drive

end OAI.MathematicalPhysics.NewtonianGravity.Three.CF
