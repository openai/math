module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.SpacetimeVolumeAndDivergence
public import OAI.Analysis.AsymptoticField.CompactKernelFamilies
public import OAI.Analysis.AsymptoticField.Tropical.NormRules
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.PlaneKinematics
public import OAI.Analysis.AsymptoticField.MovingDomain.RegularizedNewtonPotential
import OAI.Analysis.AsymptoticField.ElemJet


open OAI.Analysis.AsymptoticField.SmoothRepresentative
open OAI.Analysis.AsymptoticField.SpatialIntegral
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.PressureLaw
open Analysis.AsymptoticField Set
open scoped FastCol Matrix Matrix.Norms.Elementwise Quick

variable [Scale]

/-!
## Sweeping out a label

Jets in the remaining parameter are obtained by integrating jets
of the integrand. Crucially one may differentiate after shifting
the source label (`dirDerivWithin_sweep`). One can then put derivatives on the
_relative displacement_ in the kernel, getting a pointwise kernel bound
that suffices for estimating integrals (`SharpAt`, `Source.sharp`).

If the kernel has g extra powers of length to spend,
we can pay for g extra target derivatives without shifting the source.
This is our source of derivative gain.
-/

open Filter

section

variable {P : Type} {P₀ : ℕ → Type} [Model P P₀]
    [NormedAddCommGroup P] [NormedSpace 𝓡 P] [ModelVectorSpace P P₀] [FiniteDimensional 𝓡 P]
variable {E : Type} {E₀ : ℕ → Type} [Model E E₀]
    [NormedAddCommGroup E] [NormedSpace 𝓡 E] [ModelVectorSpace E E₀]
variable {U : Set P} {Ω : Set AsymptoticVector3} {f : P × AsymptoticVector3 → E} {p : P}

/-- Integrate out a label in Ω. -/
def sweep (Ω : Set AsymptoticVector3) (f : P × AsymptoticVector3 → E) (p : P) : E :=
  labelIntegral Ω (fun y => f (p, y))

namespace Payload

variable (hu : OpenRep U) (ho : OpenRep Ω)
include hu ho

omit [ModelVectorSpace P P₀] [FiniteDimensional 𝓡 P] [ModelVectorSpace E E₀] in
theorem lading (hf : Payload U Ω f) : MovingDomain.Lading U (U ×ˢ Ω) f := by
  obtain ⟨K, hk, hs, hi⟩ := hf.packed
  have h : MovingDomain.Inset Ω K := ⟨K, hk, .rfl, hs⟩
  exact ⟨hf.reg, _, .prod hu ho h, fun _ hp hn => ⟨hp.1, hi _ hp.1 _ hp.2 hn⟩⟩

/-- We may shift the derivative inside the integral by any constant
source-label translation since the integrand is compactly supported. -/
theorem dirDerivWithin_sweep (hf : Payload U Ω f) (hp : p ∈ U) (v : P × AsymptoticVector3) :
    dirDerivWithin univ v.1 (sweep Ω f) p = sweep Ω (dirDerivWithin univ v f) p := by
  have h := labelIntegral_add ho ((hf.deriv hu.isOpen ho.isOpen v).source hp)
    ((hf.source hp).deriv ho (-v.2))
  have hz : labelIntegral Ω (dirDerivWithin univ (-v.2) (fun y => f (p, y))) = 0 :=
    (hf.source hp).integral_dirDerivWithin ho _
  rw [hz, add_zero] at h
  refine (hf.cds_labelIntegral hu ho hp [v.1]).trans
    ((labelIntegral_congr fun y hy => ?_).trans h)
  have hr := hf.reg.regAt ((hu.prod ho).isOpen.mem_nhds (show (p, y) ∈ U ×ˢ Ω from ⟨hp, hy⟩))
  rw [show dirDerivWithin univ v f (p, y) =
    _ from hr.dirDerivWithin_pair v.1 v.2, cds_singleton, dirDerivWithin_neg_dir,
    add_neg_cancel_right]

theorem cds_sweep (hf : Payload U Ω f) (hp : p ∈ U) (vs : List (P × AsymptoticVector3)) :
    cds univ (vs.map Prod.fst) (sweep Ω f) p = sweep Ω (cds univ vs f) p := by
  induction vs generalizing p with
  | nil => rfl
  | cons v vs ih =>
    exact (dirDerivWithin_congr_near
      (eventually_of_mem (hu.isOpen.mem_nhds hp) fun _ hx => ih hx) _).trans
      ((hf.derivs hu.isOpen ho.isOpen vs).dirDerivWithin_sweep hu ho hp v)

end Payload

variable {s : Shot} {A : ℝ}

/-- Sweeping-point bill (when multiplied by cube of the separation, density cost applies). -/
def SharpAt (s : Shot) (z : AsymptoticVector3) (y : AsymptoticVector3) (h A : ℝ) : Prop :=
  ‖z - s.Y y‖ ^ 3 * h ≤ ‖s.density y‖ * A

/-- Integrate under a borderline pointwise bound at no loss in valuation,
by change of variables and the centered integral estimate. -/
theorem Source.sharp {g : AsymptoticVector3 → E} (hg : Source Ω g) (ho : OpenRep Ω)
    (hs : s.OK Ω) (ha : 0 ≤ A) (z : AsymptoticVector3)
    (h : ∀ y ∈ Ω, SharpAt s z y ‖g y‖ A) :
    ‖labelIntegral Ω g‖ ≤ A := by
  let g' y := (s.density y)⁻¹ • g y
  have hn : ∀ y ∈ Ω, s.density y ≠ 0 := fun _ hy => (hs.density_pos hy).ne'
  have hg' : Source Ω g' := hg.smul_left ((hs.regDensity ho).inv hn)
  have e : s.vol Ω g' = labelIntegral Ω g :=
    labelIntegral_congr fun y hy => smul_inv_smul₀ (hn y hy) _
  rw [← e, ← hs.spaceIntegral_push ho hg']
  refine norm_spaceIntegral_le_of_center (hs.space_push ho hg') z fun x => ?_
  by_cases hx : x ∈ s.Y '' Ω
  · obtain ⟨y, hy, rfl⟩ := hx
    rw [Shot.push, (hs.toIsChange ho).chartPush_apply hy, norm_sub_rev]
    unfold g'
    have := h y hy
    unfold SharpAt at this
    rw [norm_smul, norm_inv]
    trop [ha, this, norm_pos_iff.mpr (hn y hy)]
  · rw [Shot.push, chartPush, indicator_of_notMem hx, norm_zero, mul_zero]
    exact ha

namespace Payload

variable (hu : OpenRep U) (ho : OpenRep Ω) (hs : s.OK Ω)
    {thin thick : Set P} {k g : ℕ}
include hu ho hs

/-- Joint sweep; no derivative gain. -/
theorem pass_sweep (hf : Payload U Ω f) (hp : p ∈ U) (ha : 0 ≤ A)
    (z : AsymptoticVector3) (L : P → P × AsymptoticVector3) (hl : ∀ v, (L v).1 = v)
    (h : ∀ y ∈ Ω, ∃ B,
      MixedJet (L '' thin) (L '' thick) k f (p, y) B ∧ SharpAt s z y B A) :
    MixedJet thin thick k (sweep Ω f) p A := by
  refine MixedJet.of_bound ((hf.reg_labelIntegral hu ho).regAt (hu.isOpen.mem_nhds hp))
    fun us vs h₁ h₂ lk => ?_
  have e : ((us ++ vs).map L).map Prod.fst = us ++ vs := by
    rw [List.map_map, show Prod.fst ∘ L = id from funext hl, List.map_id]
  rw [← e, hf.cds_sweep hu ho hp, List.map_append]
  refine ((hf.derivs hu.isOpen ho.isOpen _).source hp).sharp ho hs ha z fun y hy => ?_
  obtain ⟨_, hb, hb'⟩ := h y hy
  refine (mul_le_mul_of_nonneg_left (hb.bound _ _ ?_ ?_ (by simpa)) (by positivity)).trans hb'
  · exact List.forall_mem_map.mpr fun v hv => mem_image_of_mem L (h₁ v hv)
  · exact List.forall_mem_map.mpr fun v hv => mem_image_of_mem L (h₂ v hv)

/-- Gain g extra directions. Shrink extra target directions by a
source-dependent factor; don't shift the source at all for these directions.
Require the price to gain the gth power of that factor. -/
theorem gain_sweep (hf : Payload U Ω f) (hp : p ∈ U) (ha : 0 ≤ A)
    (z : AsymptoticVector3) (L : P → P × AsymptoticVector3) (hl : ∀ v, (L v).1 = v)
    (h : ∀ y ∈ Ω, ∃ (B : ℝ) (a : 𝓡), 0 < ‖a‖ ∧ ‖a‖ ≤ 1 ∧
      MixedJet ((L '' thin) ∪ ((fun v => a • (v, 0)) '' thick)) (L '' thick)
        k f (p, y) (‖a‖ ^ g * B) ∧ SharpAt s z y B A) :
    MixedJet thin thick (k + g) (sweep Ω f) p A := by
  induction g generalizing f with
  | zero =>
    refine hf.pass_sweep hu ho hs hp ha z L hl fun y hy => ?_
    obtain ⟨B, a, h₀, h₁, m, sharp⟩ := h y hy
    rw [pow_zero, one_mul] at m
    exact ⟨_, m.restrict subset_union_left .rfl le_rfl, sharp⟩
  | succ g ih =>
    refine .succ (ih hf ?_).cjet fun v hv => ?_
    · intro y hy
      obtain ⟨B, a, h₀, h₁, m, sharp⟩ := h y hy
      rw [pow_succ', mul_assoc] at m
      have hb := nonneg_of_mul_nonneg_right m.nonneg h₀
      exact ⟨B, a, h₀, h₁, m.mono (mul_le_of_le_one_left hb h₁), sharp⟩
    refine (ih (hf.deriv hu.isOpen ho.isOpen (v, 0)) ?_).congr
      (eventually_of_mem (hu.isOpen.mem_nhds hp) fun _ hq => hf.dirDerivWithin_sweep hu ho hq (v, 0))
    intro y hy
    obtain ⟨B, a, h₀, h₁, m, sharp⟩ := h y hy
    exact ⟨B, a, h₀, h₁, (m.charge (inv_pos.mpr h₀) le_rfl
      ⟨a, (inv_inv _).symm, Or.inl (Or.inr ⟨v, hv, rfl⟩)⟩).mono
        (by rw [pow_succ', mul_assoc, inv_mul_cancel_left₀ h₀.ne']), sharp⟩

end Payload
end

/-!
## Pricing the Plummer kernel

Insert a regularized displacement with jets at the scale
R = max(|displacement|, regularizer length). Kernel coefficients then
cost what homogeneity predicts. Brackets with linear functions
add powers of length (`spike`).
-/

open MovingDomain.Plummer

variable {P : Type} {P₀ : ℕ → Type} [Model P P₀]
    [NormedAddCommGroup P] [NormedSpace 𝓡 P]

namespace Kernel

/-- Kernel of a commuted Newton gradient. -/
def spike (i : Fin 3) (n : AsymptoticVector3) (j : ℕ) (d : 𝓡) (x : AsymptoticVector3) :=
  first i d x * (n ⬝ᵥ x) ^ j

theorem regular_spike (i n j) {d} (hd : 0 < d) : Regular (spike i n j d) :=
  RegularOn.mul (regular_first hd i) (((RegularOn.const n).dot RegularOn.id).pow j)

/-- Regularized displacement at scale R. -/
structure Shape (D : Set P) (p : P) (d : 𝓡) (r : P → AsymptoticVector3) (R : ℝ) : Prop where
  pos : 0 < d
  radius : max ‖r p‖ ‖d‖ = R
  jet : JetBound D r p R

def distance (d : 𝓡) (x : AsymptoticVector3) := csqrt (x ⬝ᵥ x + d ^ 2)

namespace Shape

variable {D : Set P} {p : P} {d : 𝓡} {r : P → AsymptoticVector3} {R : ℝ}
  (h : Shape D p d r R)
include h

theorem radius_pos : 0 < R := by
  rw [← h.radius]
  exact (norm_pos_iff.mpr h.pos.ne').trans_le (le_max_right ..)

theorem positive (x : AsymptoticVector3) : 0 < distance d x :=
  csqrt_pos.mpr (quad_pos (.inr h.pos.ne'))

theorem norm_distance : ‖distance d (r p)‖ = R :=
  inv_injective <| by rw [← norm_inv, ← h.radius]; exact norm_rad ..

theorem distance_jet : JetBound D (fun q => distance d (r q)) p R := by
  have hj := (h.jet.dot h.jet).add (.const (d ^ 2))
  have hp := quad_pos (x := r p) (.inr h.pos.ne')
  rw [← h.norm_distance]
  refine hj.csqrt hp ?_
  rw [quad_norm]
  trop [h.radius]

theorem rad_jet : JetBound D (fun q => rad d (r q)) p R⁻¹ :=
  h.distance_jet.inv (h.positive _).ne' (ge_of_eq h.norm_distance)

theorem first_jet (i) :
    JetBound D (fun q => first i d (r q)) p (R⁻¹ ^ 2) :=
  (((JetBound.const (-coeff)).mul (h.jet.apply i)).mul (h.rad_jet.pow 3)).mono
    (by trop [norm_coeff, h.radius_pos])

theorem second_jet (i j) :
    JetBound D (fun q => second i j d (r q)) p (R⁻¹ ^ 3) := by
  let δ := if i = j then (1 : 𝓡) else 0
  have hd : ‖δ‖ ≤ 1 := by unfold δ; split <;> simp
  have p := (((JetBound.const (3 : 𝓡)).mul (h.jet.apply i)).mul (h.jet.apply j)).mul
    (h.rad_jet.pow 5)
  have q := (JetBound.const δ).mul (h.rad_jet.pow 3)
  exact ((JetBound.const coeff).mul (p.sub q)).mono
    (by trop [norm_coeff, hd, h.radius_pos])

theorem spike_jet (i) {n} (hn : ‖n‖ ≤ 1) (j) :
    JetBound D (fun q => spike i n j d (r q)) p (R⁻¹ ^ 2 * R ^ j) :=
  (h.first_jet i).mul ((((JetBound.const n).dot h.jet).mono
    (mul_le_of_le_one_left h.radius_pos.le hn)).pow _)

end Shape

private theorem pass_sum {thin thick : Set P} {k p A}
    {f : Fin 3 → P → 𝓡} (h : ∀ i, MixedJet thin thick k (f i) p A) :
    MixedJet thin thick k (fun x => ∑ i, f i x) p A := by
  simp only [Fin.sum_univ_three]
  exact (((h 0).add (h 1)).add (h 2)).mono (by simp)

theorem Shape.leray_pass {thin thick : Set P} {p : P} {d : 𝓡} {r : P → AsymptoticVector3} {R : ℝ}
    (h : Shape (thin ∪ thick) p d r R)
    {a : P → AsymptoticVector3} {k A} (ha : MixedJet thin thick k a p A) :
    MixedJet thin thick k (fun q => leray d (r q) (a q)) p (R⁻¹ ^ 3 * A) := by
  have prod (i j l) := (MixedJet.of_cjet (h.second_jet i j)
    subset_union_left subset_union_right).mul (ha.apply l)
  refine MixedJet.pi (by trop [ha.nonneg, h.radius_pos]) fun i => ?_
  exact ((pass_sum (fun j => prod i j j)).sub (pass_sum (fun j => prod j j i))).mono (by simp)

/-!
## Differencing kernels
-/

private theorem singleton_tab {D : Set P} {p : P} {A : ℝ}
    {F : Type} {F₀ : ℕ → Type} [Model F F₀] [NormedAddCommGroup F] [NormedSpace 𝓡 F]
    {f : P → F} (h : JetBound D f p A) :
    Tab (Box.jet {p} D) f A := by
  obtain ⟨_, _, hp, hr⟩ := h.reg
  refine .of_cjet rfl (hr.mono (singleton_subset_iff.mpr hp)) h.nonneg ?_
  rintro x (hx : x = p) -
  exact hx.symm ▸ h

private theorem pair_pow {b : Box P} {f g : P → 𝓡} {E A : ℝ}
    (h : PairTab b f g E A) (j : ℕ) :
    PairTab b (fun q => f q ^ j) (fun q => g q ^ j) E (A ^ j) := by
  induction j with
  | zero => simpa using PairTab.const (b := b) h.nonneg (1 : 𝓡)
  | succ _ ih => simp only [pow_succ]; exact ih.mul h

namespace Shape

variable {D : Set P} {p : P} {d : 𝓡} {r : P → AsymptoticVector3} {R : ℝ}
  (h : Shape D p d r R)
include h

private theorem square (x : AsymptoticVector3) : distance d x ^ 2 = x ⬝ᵥ x + d ^ 2 :=
  sq_csqrt (quad_pos (.inr h.pos.ne')).le

variable {d' : 𝓡} {r' : P → AsymptoticVector3}
  {E : ℝ} (he : 0 ≤ E) (hd : ‖d' - d‖ ≤ E * R)
  (hr : JetBound D (fun q => r' q - r q) p (E * R))
include he hd hr

private theorem rad_diff {R'} (h' : Shape D p d' r' R') (le : R ≤ R') :
    JetBound D (fun q => rad d' (r' q) - rad d (r q)) p (E * R⁻¹) := by
  -- Difference of distances via difference of squares.
  have hb : JetBound D (fun q => distance d' (r' q) - distance d (r q)) p (E * R) := by
    have hp q : 0 < distance d' (r' q) + distance d (r q) :=
      add_pos (h'.positive _) (h.positive _)
    have i := (h'.distance_jet.add h.distance_jet).inv (hp p).ne' (by
      rw [norm_add_of_nonneg (h'.positive _).le (h.positive _).le,
        h.norm_distance, h'.norm_distance])
    have s := (hr.dot (h'.jet.add h.jet)).add (.const ((d' + d) * (d' - d)))
    refine ((s.mul i).mono ?_).congr (Eventually.of_forall fun q => ?_)
    · trop [h.radius, h'.radius, h'.radius_pos, he, le, hd]
    · dsimp only
      rw [← div_eq_mul_inv, eq_div_iff (hp q).ne', mul_comm, ← sq_sub_sq, h'.square, h.square,
        sub_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm (r q) (r' q),
        ← sq_sub_sq]
      abel
  refine (((h'.rad_jet.mul hb.neg).mul h.rad_jet).mono ?_).congr
    (Eventually.of_forall fun q => ?_)
  · trop [h.radius_pos, he, le]
  · dsimp only
    rw [neg_sub]
    exact inv_sub_inv' (h'.positive _).ne' (h.positive _).ne'

/-- Move the displacement and/or change the regularization.
The new distance may be larger (not smaller!), as long as
the new displacement is controlled at the old scale R.
The relative error budget E can be arbitrary. -/
theorem spike_diff (i) {n} (hn : ‖n‖ ≤ 1) (j)
    (pos : 0 < d') (le : R ≤ max ‖r' p‖ ‖d'‖)
    (tight : JetBound D r' p R) :
    JetBound D (fun q => spike i n j d' (r' q) - spike i n j d (r q))
      p (E * (R⁻¹ ^ 2 * R ^ j)) := by
  -- Use PairTab calculus on jets at a single point.
  have h' : Shape D p d' r' _ := ⟨pos, rfl, tight.mono le⟩
  have rt : PairTab (Box.jet {p} D) r r' E R :=
    ⟨singleton_tab h.jet, singleton_tab tight, singleton_tab hr, he⟩
  have bt : PairTab (Box.jet {p} D)
      (fun q => rad d (r q)) (fun q => rad d' (r' q)) E R⁻¹ :=
    ⟨singleton_tab h.rad_jet, singleton_tab (h'.rad_jet.mono (inv_anti₀ h.radius_pos le)),
      singleton_tab (h.rad_diff he hd hr h' le), he⟩
  have u := ((PairTab.const he (-coeff)).mul (rt.apply i)).mul (pair_pow bt 3)
  have v := pair_pow (((PairTab.const he n).dot rt).mono
    (mul_le_of_le_one_left h.radius_pos.le hn)) j
  exact ((u.mul v).diff.cjet rfl trivial).mono
    (by trop [norm_coeff, h.radius_pos, he, pow_pos h.radius_pos j])

end Shape
end Kernel
end PressureFeedback.PressureLaw

end

end OAI.MathematicalPhysics.NavierStokes
