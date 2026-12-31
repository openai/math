module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.MaterialKernel.Identities
import OAI.Analysis.AsymptoticField.MatrixJet
import OAI.Analysis.AsymptoticField.Param
import OAI.Analysis.AsymptoticField.Tropical.NormRules

/-!
# Sharp aperture kernel bounds

* Pair estimates: the two cofactor factors together cost about 2k,
  because each cofactor is a sum of products over two distinct columns.
  The Hessian contributes inverse cube of the physical separation,
  canceling the 2k using two powers of the normal gap (and leaving
  one for the third-coordinate gap).
* Ray estimates: we desingularize at the secant, whose norm has
  a lower bound with exponent close to k. We control the secant's
  jet relative to its value; the Hessian jet contributes about -3k,
  giving the whole kernel jet about -k. In particular, we can
  afford ray differentiation directions with exponent near k
  for the tangential components of X.
* First variations: we include a deformation parameter in all the jets,
  deducing the bounds on the first variations by evaluating one
  more derivative.
-/

open OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

public noncomputable section
namespace StableCascade.MaterialKernel

open Analysis.AsymptoticField Set Filter Controls
open Motion (affine_zero)
open Frozen (jet_hessian)
open scoped FastNormed FastCol FastMatrix Matrix Matrix.Norms.Elementwise Topology

variable [Scale]
open Real (exp)

variable {P : Type} {P₀ : ℕ → Type} [Model P P₀] [NormedAddCommGroup P]
variable [NormedSpace 𝓡 P]

/-! ## Shrinking directional boxes and taking variations -/

section
variable {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀] [NormedAddCommGroup Y]
variable [NormedSpace 𝓡 Y] {p : P} {s s' : Set P} {R : ℝ}

private lemma jet_dirDerivWithin {f : P → Y} (hf : JetBound s f p R)
    {v : P} {r : ℝ} (hv : cpowN r • v ∈ s) :
    JetBound s (dirDerivWithin univ v f) p (R / exp r) := by
  simpa using hf.dirDerivWithin_of_smul_mem (cpowN_pos _).ne' hv

private lemma jet_shrink {f : P → Y} (hf : JetBound s f p R)
    {A r : ℝ} (h : s' ⊆ s) (h' : ∀ v ∈ s', cpowN r • v ∈ s)
    (hA : R / exp r ≤ A) :
    PositiveOrderJetBound s' f p {z | ‖z‖ ≤ A} := by
  refine ⟨hf.reg, ?_⟩
  rintro (_ | ⟨v, vs⟩) hv hne
  · contradiction
  · obtain ⟨hm, rest⟩ := List.forall_mem_cons.mp hv
    exact (jet_dirDerivWithin (hf.cds vs (fun _ h₁ => h (rest _ h₁))) (h' _ hm)).norm.trans hA

private lemma jet_variation [ModelVectorSpace P P₀] {f : P × 𝓡 → Y} {r : ℝ}
    (hf : JetBound (s ×ˢ disk r) f (p, 0) R) (hs : 0 ∈ s) :
    JetBound s (fun z => f (z, 0)) p R ∧
    JetBound s (fun z => dirDerivWithin univ 1 (fun e => f (z, e)) 0) p (R / exp r) := by
  have h : cpowN r • ((0, 1) : P × 𝓡) ∈ s ×ˢ disk r := by simp [hs, disk]
  have hi (v) (hv : v ∈ s) : (v, 0) ∈ s ×ˢ disk r := ⟨hv, zero_mem_disk⟩
  refine ⟨hf.left hi, ((jet_dirDerivWithin hf h).left hi).congr ?_⟩
  have hc : ContinuousAt (fun z : P => (z, (0 : 𝓡))) p := by fun_prop
  filter_upwards [hc.eventually hf.reg.eventually] with z hz using hz.dirDerivWithin_right 1

end

variable {a : Aperture} {m : Motion} (c : Controls a m)
variable {t : 𝓡} {k : ℝ} (hs : Stretch a m t k)
variable {x : AsymptoticVector3}

/-! ## Entries and cofactors -/

private def wt (k : ℝ) (j : Fin 3) : ℝ := if j = 1 then k else 0

omit [Scale] in
private lemma wt_bounds (hk : 0 ≤ k) (j : Fin 3) :
    1 ≤ exp (wt k j) ∧ exp (wt k j) ≤ exp k := by
  unfold wt
  split <;> simp [hk]

omit [Scale] in
private lemma wt_sum (hk : 0 ≤ k) {i j : Fin 3} (h : i ≠ j) :
    exp (wt k i + wt k j) ≤ exp k := by
  by_cases hi : i = 1
  · subst i
    simp [wt, Ne.symm h]
  · simpa [wt, hi] using (wt_bounds hk j).2

private lemma dirs_asymptoticUnitVec (a : Aperture) (hk : 0 ≤ k) (j : Fin 3) :
    cpowN (-a.α - wt k j) • asymptoticUnitVec j ∈ a.dirs k := by
  constructor
  · rw [norm_smul, norm_cpowN, norm_asymptoticUnitVec]
    trop [wt_bounds hk j]
  · by_cases hj : j = 1
    · subst j
      simp [asymptoticUnitVec, wt]
      linarith
    · simp [asymptoticUnitVec, Ne.symm hj, Real.exp_nonneg]

include hs

private lemma jet_A_entry (hx : x ∈ a.domain) (i j) :
    JetBound (a.dirs k) (fun z => m.A t z i j) x (exp (2 * a.α + wt k j)) :=
  ((jet_dirDerivWithin (hs.jet_F _ hx) (dirs_asymptoticUnitVec a hs.nonneg j)).apply i).mono
    (by trop [])

private lemma jet_dA_entry (hx : x ∈ a.domain) (i j) :
    JetBound (a.dirs k) (fun z => m.dA t z i j) x
      (exp (k + a.d / 10^4 + a.α + wt k j)) :=
  ((jet_dirDerivWithin (hs.jet_Y _ hx) (dirs_asymptoticUnitVec a hs.nonneg j)).apply i).mono
    (by trop [])

lemma Stretch.jet_A (hx : x ∈ a.domain) :
    JetBound (a.dirs k) (m.A t) x (exp (2 * a.α + k)) :=
  JetBound.of_entry (Real.exp_nonneg _) fun i j =>
    (jet_A_entry hs hx i j).mono (by trop [wt_bounds hs.nonneg j])

variable {p : P} {D : Set P}

private lemma jet_mat {e : P → 𝓡} {b : P → AsymptoticVector3}
    (he : JetBound D e p (exp (-k - a.d / 10^4)))
    (hb : PositiveOrderJetBound D b p (a.dirs k)) (hx : b p ∈ a.domain) (i j) :
    JetBound D (fun z => m.mat t (e z) (b z) i j) p (exp (2 * a.α + wt k j)) :=
  (((jet_A_entry hs hx i j).comp (f := b) hb).add
    (he.smul ((jet_dA_entry hs hx i j).comp (f := b) hb))).mono (by trop [lin% a.α_pos])

omit hs

-- Only one column can pay the normal stretch.
private lemma jet_adj (hk : 0 ≤ k) {M : P → AsymptoticMatrix3}
    (h : ∀ i j, JetBound D (fun z => M z i j) p (exp (2 * a.α + wt k j))) :
    JetBound D (fun z => (M z).adjugate) p (exp (4 * a.α + k)) := by
  refine JetBound.of_entry (Real.exp_nonneg _) fun i j => ?_
  simp only [Matrix.adjugate_fin_succ_eq_det_submatrix, Matrix.det_fin_two, Matrix.submatrix_apply]
  refine ((JetBound.const _).mul (((h _ _).mul (h _ _)).sub ((h _ _).mul (h _ _)))).mono ?_
  simp only [norm_pow, norm_neg, norm_one, one_pow, one_mul]
  have hij : i.succAbove 0 ≠ i.succAbove 1 :=
    Fin.succAbove_right_injective.ne (by decide)
  trop [wt_sum hk hij]

include c hs in
private lemma jet_invA (ht : t ∈ m.I) (hx : x ∈ a.domain) :
    JetBound (a.dirs k) (fun z => (m.A t z)⁻¹) x (exp (4 * a.α + k)) := by
  apply (jet_adj hs.nonneg (jet_A_entry hs hx)).congr
  filter_upwards [a.isOpen_domain.mem_nhds hx] with z hz using inv_eq c ht hz

include c in
lemma Controls.jet_cum (ht : t ∈ m.I) (hx : x ∈ a.domain) :
    JetBound (a.dirs a.q) (m.cum t) x (exp (3 * a.q)) := by
  have hsub : uIcc m.star t ⊆ m.I := (ordConnected_Icc).uIcc_subset c.star ht
  have hreg := (reg_invA c).mono (prod_mono Subset.rfl hsub)
  have hlen : ‖t - m.star‖ ≤ 1 := by
    refine le_trans ?_ c.length
    exact norm_le_norm_of_abs_le_abs (abs_sub_le_of_uIcc_subset_uIcc
      (hsub.trans Icc_subset_uIcc))
  unfold Motion.cum
  refine (JetBound.ci ?_ a.isOpen_domain hx ?_).mono
    (mul_le_of_le_one_left (Real.exp_nonneg _) hlen)
  · exact hreg.matMul hreg.transpose
  intro s hsI
  obtain ⟨k, hs⟩ := c.stretch s (hsub hsI)
  have hj := (jet_invA c hs (hsub hsI) hx).mono_set (show a.dirs a.q ⊆ a.dirs k from
    box_subset (sub_le_sub (neg_le_neg hs.le) le_rfl) le_rfl)
  exact (hj.matMul hj.transpose).mono (by trop [a.budget, lin% hs.le])

/-! ## Anisotropic pair estimates -/

section Pair
variable {l s : ℝ} {y : AsymptoticVector3} (h : a.Gap x y l s)
include hs

private def broad (a : Aperture) (k : ℝ) :=
  (a.dirs k ×ˢ a.dirs k) ×ˢ disk (-k - a.d / 10^4)

private def sep (m : Motion) (t : 𝓡) (z : (AsymptoticVector3 × AsymptoticVector3) × 𝓡) :=
  m.affine t z.2 z.1.1 - m.affine t z.2 z.1.2

private lemma jet_affine {e : P → 𝓡} {b : P → AsymptoticVector3}
    (he : JetBound D e p (exp (-k - a.d / 10^4)))
    (hb : PositiveOrderJetBound D b p (a.dirs k)) (hx : b p ∈ a.domain) :
    JetBound D (fun z => m.affine t (e z) (b z)) p (exp a.α) :=
  (((hs.jet_F _ hx).comp (f := b) hb).add
    (he.smul ((hs.jet_Y _ hx).comp (f := b) hb))).mono (by trop [lin% a.α_pos])

include h

private lemma sep_lower :
    exp (k + l - a.α) ≤ ‖sep m t ((x, y), 0)‖ ∧
    exp (s - a.α) ≤ ‖sep m t ((x, y), 0)‖ := by
  simp only [sep, affine_zero]
  have hnorm : exp (k + l - a.α) ≤ ‖m.F t x - m.F t y‖ := by
    trop [hs.normal _ h.rx _ h.tx, h.normal]
  refine ⟨hnorm, ?_⟩
  rcases h.third with rfl | h3
  · trop [hnorm, lin% hs.nonneg]
  · trop [hs.third _ h.rx _ h.tx, h3]

private lemma pair_subset :
    a.pairDirs l s ×ˢ disk (-10 * a.q) ⊆ broad a k := by
  have hd : box (l - 100 * a.α) (s - 100 * a.α) ⊆ a.dirs k := by
    refine box_subset (Real.exp_le_exp.mp ?_) (Real.exp_le_exp.mp ?_)
    · trop [a.budget, lin% h.normal_scale_le, lin% hs.le]
    · trop [a.budget, lin% h.scale_le]
  refine prod_mono (prod_mono hd hd) (disk_subset (Real.exp_le_exp.mp ?_))
  trop [a.budget, lin% hs.le]

-- Zoom in the directions by the separation (relative to the broad bound).
-- This controls nonzero-order jets by that very separation, not a coarse cap.
private lemma sharp_sep
    (hb : JetBound (broad a k) (sep m t) ((x, y), 0) (exp a.α)) :
    PositiveOrderJetBound (a.pairDirs l s ×ˢ disk (-10 * a.q)) (sep m t)
      ((x, y), 0) {z | ‖z‖ ≤ ‖sep m t ((x, y), 0)‖} := by
  let r := a.α - Real.log ‖sep m t ((x, y), 0)‖
  have hl := sep_lower hs h
  have hr : exp r = exp a.α / ‖sep m t ((x, y), 0)‖ := by
    rw [Real.exp_sub, Real.exp_log]
    exact (Real.exp_pos _).trans_le hl.1
  refine jet_shrink (r := r) hb (pair_subset hs h) ?_ (by trop [hl, hr])
  have hv (v : AsymptoticVector3) (hv : v ∈ box (l - 100 * a.α) (s - 100 * a.α)) :
      cpowN r • v ∈ a.dirs k := by
    constructor
    · trop [hv.1, hl, hr, lin% a.α_pos]
    · rw [Pi.smul_apply]
      trop [hv.2, hl, hr, lin% a.α_pos]
  rintro ⟨⟨u, v⟩, e⟩ hdir
  refine ⟨⟨hv _ hdir.1.1, hv _ hdir.1.2⟩, ?_⟩
  have he : ‖e‖ ≤ exp (-10 * a.q) := hdir.2
  change ‖cpowN r • e‖ ≤ _
  trop [a.budget, lin% h.lower, he, hl, hr]

private lemma jet_two :
    JetBound (a.pairDirs l s ×ˢ disk (-10 * a.q))
      (fun z => m.twoPoint t z.2 z.1.1 z.1.2) ((x, y), 0)
      (exp (100 * a.α - 2 * l - s)) := by
  have h0 : 0 ∈ broad a k := ⟨⟨zero_mem_box, zero_mem_box⟩, zero_mem_disk⟩
  have hi := PositiveOrderJetBound.refl ((x, y), 0) h0
  have he := hi.snd.cjet (by simp [Real.exp_nonneg])
  have hx := hi.fst.fst
  have hy := hi.fst.snd
  have hs' := pair_subset hs h
  have hl := (jet_adj hs.nonneg (jet_mat hs he hx h.rx)).mono_set hs'
  have hr := (jet_adj hs.nonneg (jet_mat hs he hy h.tx)).mono_set hs'
  have hd := sharp_sep hs h
    (((jet_affine hs he hx h.rx).sub (jet_affine hs he hy h.tx)).mono (max_le le_rfl le_rfl))
  have hn := norm_pos_iff.mp ((Real.exp_pos _).trans_le (sep_lower hs h).1)
  refine ((hl.matMul ((jet_hessian hn).comp (f := sep m t) hd)).matMul hr.transpose).mono ?_
  trop [sep_lower hs h, lin% a.α_pos]

omit hs
include c

lemma Controls.jet_pair (ht : t ∈ m.I) :
    JetBound (a.pairDirs l s) (fun z => m.K t z.1 z.2) (x, y) (exp (100 * a.α - 2 * l - s)) ∧
    JetBound (a.pairDirs l s) (fun z => m.dK t z.1 z.2) (x, y) (exp (100 * a.q)) := by
  obtain ⟨k, hs⟩ := c.stretch _ ht
  obtain ⟨h1, h2⟩ := jet_variation (jet_two hs h) ⟨zero_mem_box, zero_mem_box⟩
  refine ⟨h1, h2.mono ?_⟩
  trop [a.budget, lin% h.lower, lin% h.le]

end Pair

/-! ## Rays

Wide boxes first, then shrink to pay for composing with the Hessian.
Keep track in particular of the saving from the small normal
component relative to the wide angle: in `target_mat` this compensates
for the possible high cost of the corresponding column of the Jacobian.
-/

section Rays
variable {r : 𝓡} {X : AsymptoticVector3}

private def wide (a : Aperture) (k : ℝ) : Set ((AsymptoticVector3 × 𝓡 × AsymptoticVector3) × 𝓡) :=
  (a.dirs k ×ˢ disk (-k - 5 * a.α) ×ˢ box 0 (k + a.α)) ×ˢ disk (-k - a.d / 10^4)

private structure RayJet (a : Aperture) (k : ℝ) (D : Set P)
    (x : P → AsymptoticVector3) (r : P → 𝓡) (X : P → AsymptoticVector3) (p : P) : Prop where
  ray : (x p, r p, X p) ∈ a.rays
  x_map : PositiveOrderJetBound D x p (a.dirs k)
  r_jet : JetBound D r p (exp (-k - 5 * a.α))
  X_jet : JetBound D X p (exp (k + a.α))
  normal : JetBound D (fun z => X z 1) p 1

section
variable {xx : P → AsymptoticVector3} {rr : P → 𝓡} {XX : P → AsymptoticVector3}

private lemma RayJet.scale (j : RayJet a k D xx rr XX p) {s : 𝓡} (hs' : ‖s‖ ≤ 1) :
    RayJet a k D xx (fun z => s * rr z) XX p where
  ray := Aperture.ray_scale j.ray hs'
  x_map := j.x_map
  r_jet := ((JetBound.const s).mul j.r_jet).mono (by trop [hs'])
  X_jet := j.X_jet
  normal := j.normal

private lemma RayJet.target (j : RayJet a k D xx rr XX p) :
    PositiveOrderJetBound D (fun z => xx z - rr z • XX z) p (a.dirs k) := by
  refine PositiveOrderJetBound.sub (Q' := a.dirs k) j.x_map ?_ ?_
  · have h := j.r_jet.smul j.X_jet
    have h1 := j.r_jet.smul j.normal
    refine ⟨h.reg, fun vs hv _ => ⟨?_, ?_⟩⟩
    · exact (h.bound vs hv).trans (by trop [lin% a.α_pos])
    · rw [← h.reg.cdr.cds_apply]
      exact (h1.bound vs hv).trans (by trop [lin% a.α_pos])
  · intro u hu v hv
    constructor
    · trop [hu.1, hv.1]
    · rw [Pi.sub_apply]
      trop [hu.2, hv.2]

include hs in
private lemma target_mat (j : RayJet a k D xx rr XX p) {e : P → 𝓡}
    (he : JetBound D e p (exp (-k - a.d / 10^4))) :
    JetBound D (fun z => m.mat t (e z) (xx z - rr z • XX z) *ᵥ XX z) p (exp (k + 3 * a.α)) := by
  refine JetBound.pi (Real.exp_nonneg _) fun i => ?_
  simp only [Matrix.mulVec, dotProduct]
  refine JetBound.sum (Real.exp_nonneg _) fun l _ => ?_
  have h := jet_mat hs he j.target (Aperture.ray_source j.ray) i l
  by_cases hl : l = 1
  · subst l
    refine (h.mul j.normal).mono ?_
    simp only [wt, ↓reduceIte]
    trop [lin% a.α_pos]
  · refine (h.mul (j.X_jet.apply l)).mono ?_
    simp only [wt, hl, ↓reduceIte]
    trop []

end

private abbrev RayP := (AsymptoticVector3 × 𝓡 × AsymptoticVector3) × 𝓡

private lemma wide_zero : (0 : RayP) ∈ wide a k :=
  ⟨⟨zero_mem_box, zero_mem_disk, zero_mem_box⟩, zero_mem_disk⟩

private lemma wide_id (z : RayP) :
    PositiveOrderJetBound (wide a k) (fun z => z) z (wide a k) :=
  PositiveOrderJetBound.refl _ wide_zero

private lemma wide_e (v : AsymptoticVector3 × 𝓡 × AsymptoticVector3) :
    JetBound (wide a k) (fun z => z.2) (v, 0) (exp (-k - a.d / 10^4)) :=
  (wide_id _).snd.cjet (by simp [Real.exp_nonneg])

variable (h : (x, r, X) ∈ a.rays)

include hs h

private lemma ray_jet : RayJet a k (wide a k) (fun z => z.1.1)
    (fun z => z.1.2.1) (fun z => z.1.2.2) ((x, r, X), 0) := by
  have hi := (wide_id (a := a) (k := k) ((x, r, X), 0)).fst
  have hr := hi.snd.fst
  have hX := hi.snd.snd
  have hn : ‖X‖ ≤ exp (k + a.α) := by trop [a.budget, h.2.2.1, lin% hs.nonneg]
  refine ⟨h, hi.fst, hr.cjet ?_, ?_, ?_⟩
  · have hr' : ‖r‖ ≤ exp (-a.q - a.β) := h.2.1
    change ‖r‖ ≤ _
    trop [a.budget, hr', lin% hs.le]
  · apply PositiveOrderJetBound.cjet _ hn
    exact hX.mono fun _ hv => hv.1
  · refine PositiveOrderJetBound.cjet ⟨hX.reg.apply 1, fun vs hv hn => ?_⟩ h.2.2.2.le
    rw [hX.reg.cdr.cds_apply, mem_ofPred]
    simpa only [Real.exp_zero] using (hX.maps vs hv hn).2

include c in
private lemma jet_secant :
    JetBound (wide a k)
      (fun z => m.secant t z.2 z.1.1 z.1.2.1 z.1.2.2) ((x, r, X), 0) (exp (k + 3 * a.α)) := by
  unfold Motion.secant
  refine (JetBound.ci (a := 0) (b := 1) ?_ isOpen_univ (mem_univ _) ?_).mono
    (mul_le_of_le_one_left (Real.exp_nonneg _) (by simp))
  · have hi : Regular (fun z : RayP => z) := by fun_prop
    have hreg := regular_integrand_joint c (show Regular (fun _ : RayP => t) by fun_prop)
      hi.snd hi.fst.fst hi.fst.snd.fst hi.fst.snd.snd
    exact hreg
  · intro s hs'
    have hn : ‖s‖ ≤ 1 := (dc_norm_step hs').trans_eq norm_one
    exact target_mat hs ((ray_jet hs h).scale hn) (wide_e _)

omit h hs

private def fine (a : Aperture) (k : ℝ) :=
  a.rayDirs k ×ˢ disk (-k - a.d / 5000)

private lemma fine_scale (b : 𝓡) (hb : ‖b‖ ≤ exp (5 * a.α)) :
    ∀ v ∈ fine a k, b • v ∈ wide a k := by
  rintro ⟨⟨x, r, X⟩, e⟩ ⟨⟨hx, hr, hX⟩, he⟩
  simp only [box, disk, mem_ofPred] at hx hr hX he
  rw [wide]
  simp only [Prod.smul_mk, mem_prod, Aperture.dirs, box, disk, mem_ofPred, Pi.smul_apply]
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩, ?_⟩
  · trop [hb, hx.1, lin% a.α_pos]
  · trop [hb, hx.2, lin% a.α_pos]
  · trop [hb, hr, lin% a.α_pos]
  · trop [hb, hX.1, lin% a.α_pos]
  · trop [hb, hX.2, lin% a.α_pos]
  · trop [hb, he, a.budget]

private lemma fine_subset : fine a k ⊆ wide a k := by
  intro v hv
  simpa only [one_smul] using fine_scale 1 (by trop [lin% a.α_pos]) v hv

include c hs h

private lemma jet_blown :
    JetBound (fine a k)
      (fun z => m.blown t z.2 z.1.1 z.1.2.1 z.1.2.2) ((x, r, X), 0) (exp (100 * a.α - k)) := by
  have j := ray_jet hs h
  have he := wide_e (a := a) (k := k) (x, r, X)
  have hl := (jet_adj hs.nonneg (jet_mat hs he j.x_map h.1)).mono_set fine_subset
  have hr := (jet_adj hs.nonneg (jet_mat hs he j.target
    (Aperture.ray_source h))).mono_set fine_subset
  have hn := secant_lower c hs h
  have hd := jet_shrink (jet_secant c hs h) fine_subset
    (fine_scale _ (norm_cpowN _).le)
    (le_trans (by trop [lin% a.α_pos]) hn)
  have hh := jet_hessian (norm_pos_iff.mp ((Real.exp_pos _).trans_le hn))
  have jm := hh.comp
    (f := fun z : RayP => m.secant t z.2 z.1.1 z.1.2.1 z.1.2.2) (x := ((x, r, X), 0)) hd
  refine ((hl.matMul jm).matMul hr.transpose).mono ?_
  trop [hn, lin% a.α_pos]

lemma Controls.jet_ray :
    JetBound (a.rayDirs k) (fun z => m.B t z.1 z.2.1 z.2.2) (x, r, X) (exp (100 * a.α - k)) ∧
    JetBound (a.rayDirs k) (fun z => m.dB t z.1 z.2.1 z.2.2) (x, r, X) (exp (a.d / 1000)) := by
  obtain ⟨h1, h2⟩ := jet_variation (jet_blown c hs h)
    ⟨zero_mem_box, zero_mem_disk, zero_mem_box⟩
  refine ⟨h1, h2.mono ?_⟩
  trop [a.budget]

end Rays

end StableCascade.MaterialKernel

end

end OAI.MathematicalPhysics.NavierStokes
