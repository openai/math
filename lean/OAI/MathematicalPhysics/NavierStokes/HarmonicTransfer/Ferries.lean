module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Duct
public import OAI.Analysis.AsymptoticField.Vector
public import OAI.Analysis.AsymptoticField.Flow.Peano
import OAI.Analysis.AsymptoticField.Flow.Linear
import OAI.Analysis.AsymptoticField.Flow.Lyap
import OAI.Analysis.AsymptoticField.Flow.Quantitative
import Mathlib.Analysis.Calculus.Deriv.Prod
import OAI.Analysis.AsymptoticField.KSet

/-!
# Ferries: control of tangent fields

In a band with a stable velocity field (`Ferries`), along any trajectory,
transport of mass preserves positivity and has bounded cost.

For verifying stability, it's enough to have transported labels with
nondegenerate spatial Jacobian. In fact this is a path-local criterion
and tolerates small errors, useful at the final stage of the emission.

For the stability criterion with imperfect labels: given a tangent
field, carry it back to label space. Its derivative there is governed
by the differentiated transport defect, so it closes by a small field
argument. In particular one doesn't have to control the frequency
of the velocity for this stability.

For the density bound (used to verify the layer), use the usual mass
identity with the determinant of a fundamental matrix.
-/

open OAI.Analysis.AsymptoticField.Flow
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer
open Set Function Analysis.AsymptoticField
open scoped Matrix.Norms.Elementwise

namespace Ferry

variable [Scale]

/-- Stability estimate tested on a segment. -/
def Test (v : 𝓡 → AsymptoticVector3 → AsymptoticVector3)
    (p : 𝓡 → AsymptoticVector3) (s t : 𝓡) (C : ℝ) : Prop :=
  ∀ z, CTraj (clin v p) z (uIcc s t) → ‖z t‖ ≤ C * ‖z s‖

abbrev jac (f : 𝓡 × AsymptoticVector3 → AsymptoticVector3)
    (q : 𝓡 × AsymptoticVector3) : AsymptoticMatrix3 :=
  jacobianWithin univ (curry f q.1) q.2

abbrev D (v : 𝓡 → AsymptoticVector3 → AsymptoticVector3)
    {E : Type} [NormedAddCommGroup E] [NormedSpace 𝓡 E]
    (f : 𝓡 × AsymptoticVector3 → E) (q : 𝓡 × AsymptoticVector3) : E :=
  dirDerivWithin univ (1, uncurry v q) f q

/-- Exact transport of mass. -/
structure Mass (S : Set (𝓡 × AsymptoticVector3)) (v : 𝓡 → AsymptoticVector3 → AsymptoticVector3)
    (m : 𝓡 × AsymptoticVector3 → 𝓡) : Prop where
  reg : RegularOn m S
  eqn (q) : q ∈ S → D v m q = -m q * cdiv univ (v q.1) q.2

end Ferry

open Ferry
open scoped Matrix Topology

variable [Scale] {b : Band} {I : Set 𝓡} {v : 𝓡 → AsymptoticVector3 → AsymptoticVector3} {C : ℝ}
variable {p : 𝓡 → AsymptoticVector3} {s t : 𝓡}

namespace Band.Ferries

theorem mono {I' C'} (h : b.Ferries I v C) (sub : I' ⊆ I)
    (le : C ≤ C') : b.Ferries I' v C' :=
  fun _ hs _ ht _ hp hm => (h _ (sub hs) _ (sub ht) _ hp hm).weaken le

theorem congr {w} (h : b.Ferries I v C) (ho : I.OrdConnected)
    (e : EqOn (uncurry v) (uncurry w) (I ×ˢ b.space)) : b.Ferries I w C := by
  intro s hs t ht p hp hm
  have sub := ho.uIcc_subset hs ht
  have hp' : CTraj v p (uIcc s t) := hp.congr_field fun r hr =>
    e (x := (r, p r)) ⟨sub hr, hm hr⟩
  refine (h _ hs _ ht _ hp' hm).congr (fun r hr => ?_)
  have eq := Filter.eventually_of_mem (b.open_space.mem_nhds (hm hr))
    (show ∀ x ∈ b.space, v r x = w r x from fun x hx => e (x := (r, x)) ⟨sub hr, hx⟩)
  unfold clin
  rw [Filter.EventuallyEq.fderiv_eq eq]

theorem test (h : b.Ferries I v C) (hs : s ∈ I) (ht : t ∈ I)
    (hp : CTraj v p (uIcc s t)) (hm : MapsTo p (uIcc s t) b.space) :
    Test v p s t C :=
  fun _ hz => (h _ hs _ ht _ hp hm).end_bound hz

abbrev Tests (b : Band) (I : Set 𝓡) (v : 𝓡 → AsymptoticVector3 → AsymptoticVector3) (C : ℝ) :=
  ∀ s ∈ I, ∀ t ∈ I, ∀ p, CTraj v p (uIcc s t) →
    MapsTo p (uIcc s t) b.space → Test v p s t C

theorem mk (ho : I.OrdConnected) (hI : IsOpen I)
    (hv : RegularOn (uncurry v) (I ×ˢ b.space))
    (h : Tests b I v C) : b.Ferries I v C := by
  intro s hs t ht p hp hm
  have sub := ho.uIcc_subset hs ht
  refine ⟨?_, ?_, fun _ _ => ⟨_, rfl⟩, fun u hu z hz => ?_⟩
  · have seg := uIcc_subset_uIcc_left (left_mem_uIcc (a := s) (b := t))
    have k := h _ hs _ hs _ (hp.mono seg) (hm.mono_left seg) (fun _ => asymptoticUnitVec 0)
      ⟨.const _, by simp; exact HasFDerivWithinAt.singleton⟩
    rw [norm_asymptoticUnitVec, mul_one] at k
    exact zero_le_one.trans k
  · have hj : NearlyInternalOn (fun r => jacobianWithin univ (v r) (p r)) (uIcc s t) :=
      (hv.jacobianWithin_slice (hI.prod b.open_space)).ni.comp (.prod .id hp.ni)
        fun _ hr => ⟨sub hr, hm hr⟩
    change NearlyInternalOn (fun x : 𝓡 × AsymptoticVector3 => clin v p x.1 x.2) _
    simp only [clin_eq_dirDerivWithin, ← jacobianWithin_mulVec]
    exact (hj.comp NearlyInternalOn.id.fst (fun _ hr => hr.1)).mulVec NearlyInternalOn.id.snd
  · replace hz := uIcc_subset_uIcc hu right_mem_uIcc hz
    exact h _ (sub hu) _ (sub hz) p (hp.mono (uIcc_subset_uIcc hu hz))
      (hm.mono_left (uIcc_subset_uIcc hu hz))

theorem fuse {C' : ℝ} {a}
    (h : Tests b (I ∩ Iic a) v C) (h' : Tests b (I ∩ Ici a) v C')
    (ho : I.OrdConnected) (hI : IsOpen I) (hv : RegularOn (uncurry v) (I ×ˢ b.space))
    (hC : 1 ≤ C) (hC' : 1 ≤ C') : b.Ferries I v (C * C') := by
  apply mk ho hI hv
  intro s hs t ht p hp hm z hz
  have step {u w} (hu : u ∈ uIcc s t) (hw : w ∈ uIcc s t)
      {J M} (hM : Tests b (I ∩ J) v M) (l : u ∈ J) (r : w ∈ J) :
      ‖z w‖ ≤ M * ‖z u‖ :=
    hM _ ⟨ho.uIcc_subset hs ht hu, l⟩ _ ⟨ho.uIcc_subset hs ht hw, r⟩ _
      (hp.mono (uIcc_subset_uIcc hu hw))
      (hm.mono_left (uIcc_subset_uIcc hu hw)) _ (hz.mono (uIcc_subset_uIcc hu hw))
  rcases le_total s a with l | l <;> rcases le_total t a with r | r
  · exact (step left_mem_uIcc right_mem_uIcc h l r).trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (by positivity) hC') (norm_nonneg _))
  · have ha := mem_uIcc.mpr (.inl ⟨l, r⟩)
    rw [mul_comm C, mul_assoc]
    exact (step ha right_mem_uIcc h' le_rfl r).trans (mul_le_mul_of_nonneg_left
      (step left_mem_uIcc ha h l le_rfl) (by positivity))
  · have ha := mem_uIcc.mpr (.inr ⟨r, l⟩)
    rw [mul_assoc]
    exact (step ha right_mem_uIcc h le_rfl r).trans (mul_le_mul_of_nonneg_left
      (step left_mem_uIcc ha h' l le_rfl) (by positivity))
  · exact (step left_mem_uIcc right_mem_uIcc h' l r).trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left (by positivity) hC) (norm_nonneg _))

theorem glue {C' : ℝ} {a}
    (h : b.Ferries (I ∩ Iic a) v C) (h' : b.Ferries (I ∩ Ici a) v C')
    (ho : I.OrdConnected) (hI : IsOpen I) (hv : RegularOn (uncurry v) (I ×ˢ b.space))
    (hC : 1 ≤ C) (hC' : 1 ≤ C') : b.Ferries I v (C * C') :=
  fuse (fun _ hs _ ht _ => h.test hs ht) (fun _ hs _ ht _ => h'.test hs ht) ho hI hv hC hC'

end Band.Ferries

namespace Ferry

theorem small {L} (hv : ∀ r ∈ uIcc s t, ‖jacobianWithin univ (v r) (p r)‖ ≤ L)
    (lt : L * ‖t - s‖ < 1) : Test v p s t 1 := by
  intro z hz
  rw [one_mul]
  refine (hz.ni.small_gronwall hz.deriv ?_ ((norm_nonneg _).trans (hv _ left_mem_uIcc)) lt).1
  intro r hr
  rw [clin_eq_dirDerivWithin, ← jacobianWithin_mulVec]
  exact norm_mulVec_le_of_le (hv _ hr) le_rfl

theorem backward {S : Set (𝓡 × AsymptoticVector3)} {A ε} (hS : IsOpen S)
    (hv : RegularOn (uncurry v) S) (hp : CTraj v p (uIcc s t))
    (hm : MapsTo (fun r => (r, p r)) (uIcc s t) S)
    (hA : RegularOn A S) (hC : 1 ≤ C)
    (hb : ∀ r ∈ uIcc s t, ‖jac A (r, p r)‖ ≤ C)
    (hd : ∀ r ∈ uIcc s t, C⁻¹ ≤ ‖(jac A (r, p r)).det‖)
    (he : ∀ r ∈ uIcc s t, ‖jac (D v A) (r, p r)‖ ≤ ε)
    (lt : ε * C ^ 3 * ‖t - s‖ < 1) :
    Test v p s t (C ^ 4) := by
  intro z hz
  have inn r (hr : r ∈ uIcc s t) y : ‖y‖ ≤ C ^ 3 * ‖jac A (r, p r) *ᵥ y‖ := by
    have pos : 0 < C⁻¹ := by positivity
    have unit := isUnit_iff_ne_zero.mpr (norm_pos_iff.mp (pos.trans_le (hd _ hr)))
    rw [pow_succ']
    exact norm_le_inv_mulVec (Matrix.nonsing_inv_mul _ unit)
      (norm_inv_matrix_bound' (by positivity) (hd _ hr) (hb _ hr)) y
  rw [pow_succ]
  refine Lyap.cost_bound ?_ (hb _ left_mem_uIcc) (by positivity) (inn _ right_mem_uIcc)
  simp only [jac, jacobianWithin_mulVec]
  have e := (norm_nonneg _).trans (he _ left_mem_uIcc)
  refine (Material.variation (u := v) (G := curry A) hS hA hp.ni hz.ni
    hp.deriv hz.deriv (fun _ hr => hm hr)
    (fun _ hr => Material.slice (hv.regAt (hS.mem_nhds (hm hr)))) ?_ (by positivity) lt).1
  intro r hr
  simp only [clin_eq_dirDerivWithin, sub_self, dirDerivWithin_zero_dir, norm_zero]
  exact ⟨by
    rw [← jacobianWithin_mulVec, mul_assoc, ← jacobianWithin_mulVec]
    exact norm_mulVec_le_of_le (he r hr) (inn r hr _), by positivity, by positivity⟩

variable {S : Set (𝓡 × AsymptoticVector3)} {m : 𝓡 × AsymptoticVector3 → 𝓡}

theorem Mass.rate (hm : Mass S v m) (hS : IsOpen S) (hp : CTraj v p I)
    {r} (hr : r ∈ I) (hq : (r, p r) ∈ S) :
    HasDerivWithinAt (fun t => m (t, p t))
      (-m (r, p r) * cdiv univ (v r) (p r)) I r :=
  (((hm.reg.regAt (hS.mem_nhds hq)).cdat _).along
    (hasDerivWithinAt_timeGraph (hp.deriv r hr))).congr_deriv
    (hm.eqn _ hq)

/-- Volume identity: a tangent-frame determinant times density is constant. -/
theorem volume {D m tr : 𝓡 → 𝓡} (nd : NearlyInternalOn D (uIcc s t))
    (nm : NearlyInternalOn m (uIcc s t))
    (hd : ∀ r ∈ uIcc s t, HasDerivWithinAt D (D r * tr r) (uIcc s t) r)
    (hm : ∀ r ∈ uIcc s t, HasDerivWithinAt m (-m r * tr r) (uIcc s t) r) :
    D t * m t = D s * m s :=
  (nd.mul nm).eq_of_deriv_zero fun r hr => ((hd r hr).mul (hm r hr)).congr_deriv (by ring)

private lemma lower (ls : LinStable (clin v p) s t C)
    {d : 𝓡 → 𝓡} (hn : NearlyInternalOn d (uIcc s t))
    (hd : ∀ r ∈ uIcc s t, HasDerivWithinAt d (-d r * cdiv univ (v r) (p r)) (uIcc s t) r) :
    ‖d s‖ ≤ C ^ 3 * ‖d t‖ := by
  choose z hz he using fun j => (ls.good (asymptoticUnitVec j)).exists_traj
  let M r : AsymptoticMatrix3 := Matrix.of fun i j => z j r i
  have nM : NearlyInternalOn M (uIcc s t) := .of_entry fun i j => (hz j).ni.apply i
  have derivM (r) (hr : r ∈ uIcc s t) :
      HasDerivWithinAt M (jacobianWithin univ (v r) (p r) * M r) (uIcc s t) r := by
    refine hasDerivWithinAt_pi.mpr (fun i => hasDerivWithinAt_pi.mpr (fun j => ?_))
    have g := (hz j).deriv r hr
    rw [clin_eq_dirDerivWithin, ← jacobianWithin_mulVec] at g
    exact hasDerivWithinAt_pi.mp g i
  have Ms : M s = 1 := by ext; simp [M, he, asymptoticUnitVec, Matrix.one_apply, Pi.single_apply]
  have Mt : ‖M t‖ ≤ C := by
    refine (Matrix.norm_le_iff ls.nonneg).mpr (fun i j => ?_)
    exact (norm_le_pi_norm (z j t) i).trans ((ls.end_bound (hz j)).trans
      (by simp [he, norm_asymptoticUnitVec]))
  have e := volume nM.det hn (fun r hr => det_rate (derivM r hr)) hd
  rw [Ms, Matrix.det_one, one_mul] at e
  rw [← e, norm_mul]
  have detle := norm_det_le (M t)
  rw [Fintype.card_fin] at detle
  exact mul_le_mul_of_nonneg_right (detle.trans (pow_le_pow_left₀ (norm_nonneg _) Mt 3))
    (norm_nonneg _)

/-- Push a path and variation forward by an affine semiconjugacy. -/
theorem project {E : Type} {E₀ : ℕ → Type} [Model E E₀]
    [NormedAddCommGroup E] [NormedSpace 𝓡 E] [ModelVectorSpace E E₀]
    (hp : CTraj v p I) {d} (hd : CTraj (clin v p) d I)
    (F : AsymptoticVector3 → E) (L : AsymptoticVector3 →L[𝓡] E)
    (aff : ∀ x z, F (x + z) = F x + L z)
    (R : E → AsymptoticVector3) (inv : ∀ y, L (R y) = y)
    (zero : R 0 = 0) (diff : DifferentiableAt 𝓡 R 0)
    (hv : ∀ t ∈ I, DifferentiableAt 𝓡 (v t) (p t))
    {w : 𝓡 → E → E} (he : ∀ t ∈ I, w t ∘ F =ᶠ[𝓝 (p t)] L ∘ v t) :
    CTraj w (F ∘ p) I ∧ CTraj (clin w (F ∘ p)) (L ∘ d) I := by
  have form : F = fun x => F 0 + L x := funext fun x => by simpa using aff 0 x
  have df x : HasFDerivAt F L x := by rw [form]; exact L.hasFDerivAt.const_add _
  refine ⟨⟨?_, fun t ht => ?_⟩, ⟨hd.ni.clm L, fun t ht => ?_⟩⟩
  · rw [form]; exact NearlyInternalOn.add (.const _) (hp.ni.clm L)
  · exact ((df _).comp_hasDerivWithinAt _ (hp.deriv t ht)).congr_deriv
      (he t ht).eq_of_nhds.symm
  · have a := (L.hasFDerivAt.comp _ (hv t ht).hasFDerivAt).congr_of_eventuallyEq (he t ht)
    have hw : DifferentiableAt 𝓡 (w t) (F (p t)) := by
      let G y := p t + R (y - F (p t))
      have b : DifferentiableAt 𝓡 G (F (p t)) :=
        (differentiableAt_const _).add
          (DifferentiableAt.comp _ (by simpa using diff) (differentiableAt_id.sub_const _))
      have e : w t = (w t ∘ F) ∘ G := funext fun y => by simp [G, aff, inv]
      rw [e]
      exact DifferentiableAt.comp _ (by simpa [G, zero] using a.differentiableAt) b
    exact (L.hasFDerivAt.comp_hasDerivWithinAt t (hd.deriv t ht)).congr_deriv
      (DFunLike.congr_fun (a.unique (hw.hasFDerivAt.comp _ (df _))) (d t))

end Ferry

/-- Quantitative positivity of density propagates by stable transport. -/
theorem Band.Ferries.mass (h : b.Ferries I v C) (hc : 1 ≤ C)
    (duct : b.Duct I (uncurry v)) (hI : IsOpen I) {m} (hmass : Mass (I ×ˢ b.space) v m)
    (hs : s ∈ I) {A} (start : ∀ x ∈ b.space, 0 < m (s, x) ∧ ‖m (s, x)‖⁻¹ ≤ A)
    {q} (hq : q ∈ I ×ˢ b.space) :
    0 < m q ∧ ‖m q‖⁻¹ ≤ A * C ^ 3 := by
  rcases q with ⟨t, x⟩
  obtain ⟨p, rfl, hp, hm⟩ := duct.walk (s := t) (x := x) hq.1 hs hq.2
  rw [uIcc_comm] at hp hm
  obtain ⟨pos, a⟩ := start _ (hm left_mem_uIcc)
  let d r := m (r, p r)
  have sub := duct.ord.uIcc_subset hs (show t ∈ I from hq.1)
  have ni : NearlyInternalOn d (uIcc s t) :=
    hmass.reg.ni.comp (.prod .id hp.ni) fun _ hr => ⟨sub hr, hm hr⟩
  have bound {w} (hw : w ∈ uIcc s t) : ‖d s‖ ≤ C ^ 3 * ‖d w‖ := by
    have i := uIcc_subset_uIcc_left hw
    refine lower (h _ hs _ (sub hw) _ (hp.mono i) (hm.mono_left i))
      (ni.mono i) (fun r hr => ?_)
    exact hmass.rate (hI.prod b.open_space) (hp.mono i) hr ⟨sub (i hr), hm (i hr)⟩
  constructor
  · by_contra! bad
    obtain ⟨r, hr, e⟩ := ni.ivt (mem_uIcc.mpr (.inr ⟨bad, pos.le⟩))
    have bnd := bound hr
    rw [e, norm_zero, mul_zero, norm_le_zero_iff] at bnd
    exact pos.ne' bnd
  · have le := (inv_anti₀ (norm_pos_iff.mpr pos.ne') (bound right_mem_uIcc)).trans a
    rwa [mul_comm, ← inv_mul_le_iff₀ (by positivity), ← mul_inv]

end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
