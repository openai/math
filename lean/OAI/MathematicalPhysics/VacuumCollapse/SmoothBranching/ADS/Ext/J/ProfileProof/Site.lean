module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.FieldAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.PlaneAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMean

/-!
# Site translations

Towards ProfileTheory. This file proves SiteLaw and develops tools
for finer width analysis and covariance. Site translations are
isometries of the plane (PlaneAPI); here we need their action on
characters, general tensors, gauges, pairings, support and width.

* Site matrix calculus (including its price at large x).
* Disc bounds; an important point is that ξ, ξ' and W are 1-Lipschitz
  in the price sense on geometric discs, without paying even a
  geometric cost.
* Preservation of uniform regularity. The site translation does
  not have bounded Jacobian globally (x appears multiplying a
  function of s, in the U shift); we use either short support of
  the field being pulled back, or U independence.
* Behavior of the rest fields by site changes, reversal and dilation
  (algebra here; for differential covariance see separate proofs).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.ProfileProof

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Filter
open scoped ComplexConjugate Matrix

-- Internal lemmas here share assumptions for convenience.

set_option linter.unusedSectionVars false

variable [Zoom] [ArcTheory] [ElemTheory] [TransferTheory] [FilterTheory]
  [Cal.ZoomTheory] [PlaneTheory]

open Plane (getFour byFour)

variable {p : Plane} {w : ℝ} (hp : p.Valid w)
include hp

/-! ## Matrix calculus -/

theorem reg_site (d) : Reg (p.site d) :=
  ⟨_,hp.geometry.site_uniform d⟩

theorem jac_zero (X) : Cal.Jac (p.site 0) X = 1 := by
  rw [hp.geometry.site_jac]
  apply Matrix.ext
  simp only [Plane.siteMatrix, Matrix.of_apply, zero_mul, neg_zero, zero_pow (by decide : 2 ≠ 0),
    zero_div, sub_self]
  apply byFour <;> apply byFour <;> rfl

theorem jac_add (d e X) :
    Cal.Jac (p.site (d+e)) X = Cal.Jac (p.site d) (p.site e X) * Cal.Jac (p.site e) X := by
  simpa only [Plane.site_site] using
    Cal.Jac_comp ((reg_site hp d).niceV _) ((reg_site hp e).niceV X)

theorem jac_inv (d X) :
    (Cal.Jac (p.site d) X)⁻¹ = Cal.Jac (p.site (-d)) (p.site d X) := by
  apply Matrix.inv_eq_left_inv
  rw [← jac_add hp, neg_add_cancel, jac_zero hp]

omit hp in
theorem sleeve_angle {r} {u} (hu : Plane.Reg u w) :
    Sleeve r w (fun X => u (X 3)) :=
  .angle hu.uniform hu.periodic

theorem sleeve_jac (r d) :
    Sleeve r w (Cal.Jac (p.site d)) := by
  rw [funext (hp.geometry.site_jac d)]
  have hξ := sleeve_angle (r := r) hp.ξ_reg
  have hf := sleeve_angle (r := r) hp.calculus.f
  have h1 := hf.sub ((sleeve_angle hp.calculus.k).mul hξ)
  have ht := (Sleeve.div (.const 1) ((sleeve_angle hp.A_reg).pow 2)
    (fun X => ((hp.bounds.A_unit _).pow 2).exactPrice)).sub (hf.mul hξ)
  have hv := Sleeve.angle (r := r) (hp.ξ_reg.uniform.difZ_dir 1) hp.ξ_reg.dif_periodic
  apply Sleeve.matrix
  simp only [Plane.siteMatrix, Matrix.of_apply]
  apply byFour <;> apply byFour <;> simp only [getFour]
  all_goals try exact .const _
  · exact .mul (.const _) ht
  · exact .mul (.const _) hv
  · exact .sub (.mul (.mul (.const _) h1) .x)
      (.mul (.const _) (((h1.mul hξ).add (hv.pow 2)).add ht))
  · exact .mul (.const _) hv

theorem sleeve_inv_jac (r d) :
    Sleeve r w (fun X => (Cal.Jac (p.site d) X)⁻¹) :=
  (sleeve_jac hp r d).inv_matrix (fun X => (hp.geometry.site_det d X).symm ▸ ExactPrice.one)

omit hp in
theorem pmul0 {A : Type} [Prices A] [Mul A] [PriceMul A] {r : ℝ} {a b : A}
    (ha : Price r a) (hb : Price 0 b) : Price r (a*b) :=
  (ha.mul hb).mono (add_zero r).symm.le

omit hp in
theorem low_two : Low 0 (2 : K) := ((Shadows.ofNat 2).exactPrice (by norm_num)).low

theorem price_site_x {r} {d} {X : K4} (hd : Price r d) (hx : Price r (X 2)) :
    Price r (p.site d X 2) :=
  hx.add (pmul0 hd (hp.bounds.ξ_unit _).price)

theorem limited_t (s) :
    Limited (1 / p.A s ^ 2 - p.f s * p.ξ s) := by
  rw [one_div]
  exact ((hp.bounds.A_unit _).pow 2).inv.limited.sub
    ((hp.bounds.f.value _).mul (hp.bounds.ξ.value _))

theorem price_jac {R} (hR : 0 ≤ R) {y} (hy : Price (-R) y)
    {X} (hx : Price (-R) ((X : K4) 2)) : Price (-2*R) (Cal.Jac (p.site y) X) := by
  have ht := limited_t hp (X 3)
  have hv := hp.bounds.ξ.dif (X 3)
  have hξ := hp.bounds.ξ.value (X 3)
  have hv' := (hp.bounds.f.value (X 3)).sub ((hp.bounds.k.value (X 3)).mul hξ)
  have hy2 : Price (-2*R) y := hy.mono (by linarith)
  rw [hp.geometry.site_jac]
  change ∀ i j, Price _ (p.siteMatrix y X i j)
  simp only [Plane.siteMatrix, Matrix.of_apply]
  have h1 : Price (-2*R) (1 : K) := Price.one.mono (by linarith)
  apply byFour <;> apply byFour <;> simp only [getFour] <;> try first | exact h1 | exact Price.zero
  · exact pmul0 hy2 ht.price
  · exact hy2.neg
  · exact pmul0 hy2.neg hv.price
  · exact .sub (((pmul0 hy.neg hv'.price).mul hx).mono (by linarith))
      (pmul0 (((hy.pow 2).div low_two).mono (by push_cast; linarith))
        (((hv'.mul hξ).add (hv.pow 2)).add ht).price)
  · exact pmul0 hy2 hv.price

theorem price_inv_jac {R} (hR : 0 ≤ R) {y} (hy : Price (-R) y)
    {X} (hx : Price (-R) ((X : K4) 2)) : Price (-2*R) ((Cal.Jac (p.site y) X)⁻¹) := by
  rw [jac_inv hp]
  exact price_jac hp hR hy.neg (price_site_x hp hy hx)

/-! ## Disc estimates -/

omit hp in
theorem price_shift {A : Type} [AddCommGroup A] [Prices A] [PriceGroup A]
    {r} {x y : A} (hx : Price r x) (hy : Price r (y-x)) :
    Price r y := sub_add_cancel y x ▸ hy.add hx

omit hp in
theorem price_x_shift {r b} {X Y : K4} (hx : Price r (X 2)) (hy : Y ∈ disc b X)
    (h : r ≤ b) : Price r (Y 2) :=
  price_shift hx (((mem_disc.mp hy).apply 2).price.mono h)

theorem site_mapsTo {B b r} (hB : 0 ≤ B) (hw : w ≤ b) (hr : r + 2*B ≤ b) {d}
    (hd : Price (-B) d) {X : K4} (hx : Price (-B) (X 2)) :
    Set.MapsTo (p.site d) (disc b X) (disc r (p.site d X)) := by
  intro Y hy
  refine mem_disc.mpr (high_pi_iff.mpr fun i => ?_)
  have hol := ((hp.geometry.site_uniform d).mono' hw).hol X
  refine ((hol.apply i).high_sub_of_difZ (p := -2*B) ?_ hy mem_disc_self
    (mem_disc.mp hy)).mono (by linarith)
  intro Z hz v hv
  rw [Cal.difZ_eq_sum_D (((reg_site hp d).apply i).nice Z)]
  have hj := price_jac hp hB hd (price_x_shift hx hz (by linarith [hp.nonneg]))
  exact .sum fun j _ => ((hv j).smul (hj i j)).mono (zero_add _).symm.le

omit hp in
theorem high_sub_one {f : K → K} (hf : UniformZ w f)
    (hd : ∀ x, Price 0 (difZ f x 1)) {r} (hr : w ≤ r) {x y} (hy : High r (y-x)) :
    High r (f y - f x) := by
  refine ((hf.hol x).high_sub_of_difZ ?_ (mem_disc.mpr (hy.mono hr)) mem_disc_self hy).mono
    (zero_add _).symm.le
  intro z _ v hv
  rw [(hf.holAt _).difZ_eq_smul]
  exact pmul0 hv (hd z)

theorem ξ_sub {r} (hr : w ≤ r) {x y} (hy : High r (y-x)) :
    High r (p.ξ y - p.ξ x) :=
  high_sub_one hp.ξ_reg.uniform (fun x => (hp.bounds.ξ.dif x).price) hr hy

theorem W_sub {r} (hr : w ≤ r) {x y} (hy : High r (y-x)) :
    High r (p.W y - p.W x) :=
  high_sub_one hp.calculus.W_uniform (by
    intro s; rw [hp.calculus.W_dif]; exact (limited_t hp s).price) hr hy

theorem v_sub {r} (hr : w ≤ r) {x y} (hy : High r (y-x)) :
    High r (difZ p.ξ y 1 - difZ p.ξ x 1) :=
  high_sub_one (hp.ξ_reg.uniform.difZ_dir 1) (by
    intro s; simpa only [iterZ_succ, iterZ_zero] using
      (hp.bounds.ξ.iter 2 (by decide) s).price) hr hy

/-! ## Centering scalar fields -/

section
variable {A R : Type} {u : K4 → A}

omit hp in
theorem centered_centered (p : Plane) (c d : K) (u : K4 → A) :
    p.centered d (p.centered c u) = p.centered (c+d) u := by
  funext X
  exact congrArg u (p.site_site c d X)

omit hp in
theorem centered_zero (p : Plane) (u : K4 → A) :
    p.centered 0 u = u := funext fun X => congrArg u (p.site_zero X)

theorem still_centered (hu : Still u) (d) : Still (p.centered d u) := by
  intro X y v k hk
  simp only [Plane.centered, hp.geometry.site_shift _ _ _ _ _ hk]
  exact hu _ _ _ _ hk

theorem flo_centered [SMul KC A] {l} (hu : Flo l u) (d) :
    Flo (p.retune d l) (p.centered d u) := by
  intro X y v k hk
  simp only [Plane.centered, hp.geometry.site_shift _ _ _ _ _ hk,
    hu _ _ _ _ hk, Plane.ph_site]

theorem short_centered [Zero A] (hu : Short u) (d) : Short (p.centered d u) := by
  obtain ⟨r,hr⟩ := hu
  obtain ⟨b,hb⟩ := exists_price d
  refine ⟨min b r, fun X hx => ?_⟩
  simpa only [Plane.site_site, neg_add_cancel, Plane.site_zero] using
    (price_site_x hp (hb.neg.mono (min_le_left ..))
      ((hr (p.site d X) hx).mono (min_le_right b r)))

theorem lifts_centered [Reps A R] (hu : Lifts u) (d) : Lifts (p.centered d u) :=
  (hp.geometry.site_uniform d).lifts.post hu

theorem reg_centered_short [Arcs A] [Reps A R] [Zero A]
    (hu : Reg u) (hs : Short u) (d) : Reg (p.centered d u) := by
  obtain ⟨r,hr⟩ := short_centered hp hs d
  obtain ⟨b,hb⟩ := exists_price d
  obtain ⟨t,ht⟩ := hu
  obtain ⟨B,hB,hd,hBr⟩ : ∃ B : ℝ, 0 ≤ B ∧ Price (-B) d ∧ -B ≤ r := by
    refine ⟨max 0 (-min b r), le_max_left .., hb.mono ?_, ?_⟩ <;>
    rw [neg_le] <;> exact le_max_of_le_right (by simp)
  let c := max w (t+2*B)
  have hw : w ≤ c := le_max_left ..
  refine ⟨c,lifts_centered hp ht.lifts d, fun X => ?_⟩
  by_cases hx : Price (-B) (X 2)
  · exact (ht.hol _).comp (((hp.geometry.site_uniform d).mono' hw).hol X)
      (site_mapsTo hp hB hw (le_max_right ..) hd hx)
  refine (Hol.const 0).congr (fun Y hy => Eq.symm (by
    by_contra h
    exact hx (price_x_shift ((hr Y h).mono hBr)
      (mem_disc.mpr (mem_disc.mp hy).sub_symm) (by linarith only [hB,hw,hp.nonneg]))))

omit hp in
-- Generic so that kernel conversion between tuple projections does not
-- compare two site coordinates by unfolding.
private theorem pull_free [Arcs A] {s : K4 → K4} {X c t} (hs : Hol s (disc c X))
    (hu : Hol u (disc t (s X))) (hf : ∀ V z, u (V + shift4 0 z 0) = u V)
    (hd : ∀ Y ∈ disc c X,
      High t (s Y 0 - s X 0) ∧ High t (s Y 2 - s X 2) ∧ High t (s Y 3 - s X 3)) :
    Hol (fun Y => u (s Y)) (disc c X) := by
  let F (Y : K4) := ![s Y 0, s X 1, s Y 2, s Y 3]
  have hF : Hol F (disc c X) := by
    apply hol_pi_iff.mpr
    apply byFour
    · exact hs.apply 0
    · exact .const _
    · exact hs.apply 2
    · exact hs.apply 3
  have hm : Set.MapsTo F (disc c X) (disc t (s X)) := by
    intro Y hy
    obtain ⟨h₀,h₂,h₃⟩ := hd Y hy
    refine mem_disc.mpr (high_pi_iff.mpr ?_)
    simp only [Pi.sub_apply, F]
    apply byFour <;> simp only [getFour]
    · exact h₀
    · rw [sub_self]; exact .zero
    · exact h₂
    · exact h₃
  refine (hu.comp hF hm).congr (fun Y _ => ?_)
  have e : F Y = s Y + shift4 0 (s X 1 - s Y 1) 0 := by
    apply funext
    simp only [F, shift4, Pi.add_apply, mul_zero]
    apply byFour <;> simp [getFour]
  exact (congrArg u e).trans (hf _ _)

theorem reg_centered_free [Arcs A] [Reps A R]
    (hu : Reg u) (hf : ∀ X z, u (X + shift4 0 z 0) = u X) (d) :
    Reg (p.centered d u) := by
  obtain ⟨b,hb⟩ := exists_price d
  obtain ⟨t,ht⟩ := hu
  obtain ⟨c,hw,hc,hbc⟩ : ∃ c : ℝ, w ≤ c ∧ t ≤ c ∧ t ≤ b+c :=
    ⟨max w (max t (t-b)), le_max_left .., le_max_of_le_right (le_max_left ..),
      (sub_le_iff_le_add'.mp (le_max_of_le_right (le_max_right ..)))⟩
  refine ⟨c, lifts_centered hp ht.lifts d, fun X => ?_⟩
  apply pull_free (((hp.geometry.site_uniform d).mono' hw).hol X) (ht.hol _) hf
  intro Y hy
  have hy' (i) : High c (Y i-X i) := (mem_disc.mp hy).apply i
  refine ⟨?_, ?_, (hy' 3).mono hc⟩
  · change High t (Y 0 + d * p.W (Y 3) - (X 0 + d * p.W (X 3)))
    rw [add_sub_add_comm, ← mul_sub]
    exact ((hy' 0).mono hc).add ((hb.mul_high (W_sub hp hw (hy' 3))).mono hbc)
  · change High t (Y 2 + d * p.ξ (Y 3) - (X 2 + d * p.ξ (X 3)))
    rw [add_sub_add_comm, ← mul_sub]
    exact ((hy' 2).mono hc).add ((hb.mul_high (ξ_sub hp hw (hy' 3))).mono hbc)

theorem reg_centered [Zero A] [Arcs A] [Reps A R]
    (hu : Reg u) (h : Short u ∨ Still u) (d) :
    Reg (p.centered d u) :=
  h.elim (fun hu' => reg_centered_short hp hu hu' d)
    (fun hu' => reg_centered_free hp hu (fun X _ => hu' X _ _ _ .zero) d)

theorem profile_centered [Zero A] [SMul KC A] [Arcs A] [Reps A R]
    {l} (hu : Profile l u) (d) : Profile (p.retune d l) (p.centered d u) :=
  ⟨reg_centered_short hp hu.reg hu.short d, short_centered hp hu.short d,
   flo_centered hp hu.flo d⟩

theorem pave_centered [IntegrationTheory] {u : K4 → KC} (hu : Profile 0 u) (d) :
    pave (p.centered d u) = pave u := by
  unfold pave
  refine congrArg _ (funext fun t => ?_)
  let s := 2 * K.pi * t
  exact nint_shift hu.reg.lifts hu.short hu.flo.still (p.site d) s s (d * p.ξ s)
    (fun _ => rfl) (fun _ => rfl)

theorem hol_site_slice {r N} (hw : w ≤ N) (d x s) :
    Hol (fun z : K × K => (z.1+d*p.ξ z.2,z.2)) (disc r x ×ˢ disc N s) :=
  .pair (.add (.fst .id) (.mul (.const _) ((hp.ξ_reg.hol s).comp (.snd .id)
    (fun _ hz => disc_anti hw hz.2)))) (.snd .id)

theorem site_slice_mapsTo {r N} (hw : w ≤ N) {d} (hd : Price (r-N) d) (x s) :
    Set.MapsTo (fun z : K × K => (z.1+d*p.ξ z.2,z.2)) (disc r x ×ˢ disc N s)
      (disc r (x+d*p.ξ s) ×ˢ disc N s) := by
  intro z hz
  refine ⟨mem_disc.mpr ?_,hz.2⟩
  change High r (z.1+d*p.ξ z.2-(x+d*p.ξ s))
  rw [add_sub_add_comm, ← mul_sub]
  exact (mem_disc.mp hz.1).add
    ((hd.mul_high (ξ_sub hp hw (mem_disc.mp hz.2))).mono (by simp))

theorem sleeve_centered [Arcs A] [Reps A R] {r} (hu : Sleeve r w u) {d}
    (hd : Price (r-w) d) : Sleeve r w (p.centered d u) :=
  ⟨still_centered hp hu.still d, lifts_centered hp hu.lifts d, fun x s =>
    ((hu.hol _ _).comp (hol_site_slice hp le_rfl d x s)
      (site_slice_mapsTo hp le_rfl hd x s)).congr
        (fun z _ => hu.still.section_eq (p.site d (section4 z.1 z.2)))⟩

end

/-! ## Algebra of pullbacks -/

section
omit hp

abbrev M4 (A : Type) := Matrix (Fin 4) (Fin 4) A

variable {A : Type} [CommRing A] [Algebra K A]

abbrev cM (A : Type) [CommRing A] [Algebra K A] (J : M4 K) : M4 A :=
  J.map (algebraMap K A)

theorem cM_mul (J H : M4 K) : cM A (J * H) = cM A J * cM A H := Matrix.map_mul

theorem cM_one : cM A 1 = 1 := Matrix.map_one _ (map_zero _) (map_one _)

theorem cM_self (J : M4 K) : cM K J = J := rfl

theorem cM_diag (d : K4) :
    cM A (Matrix.diagonal d) = Matrix.diagonal (fun i => algebraMap K A (d i)) := by
  apply Matrix.ext
  intro i j
  simp only [cM, Matrix.map_apply, Matrix.diagonal_apply]
  split
  · rfl
  · rw [map_zero]

def down (J : M4 K) (T : M4 A) : M4 A := (cM A J)ᵀ * T * cM A J

def up (J : M4 K) (T : M4 A) : M4 A := cM A J⁻¹ * T * (cM A J⁻¹)ᵀ

theorem up_down (J : M4 K) (T : M4 A) : up J T = down J⁻¹ᵀ T := rfl

theorem down_mul (J H : M4 K) (T : M4 A) :
    down (J * H) T = down H (down J T) := by
  simp only [down, cM_mul, Matrix.transpose_mul, Matrix.mul_assoc]

theorem up_mul (J H : M4 K) (T : M4 A) :
    up (J * H) T = up H (up J T) := by
  rw [up_down, Matrix.mul_inv_rev, Matrix.transpose_mul, down_mul, ← up_down, ← up_down]

theorem down_sym (J : M4 K) {T : M4 A} (h : T.IsSymm) : (down J T).IsSymm := by
  unfold Matrix.IsSymm down
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, h, Matrix.mul_assoc]

theorem down_one (T : M4 A) : down 1 T = T := by
  rw [down, cM_one, Matrix.transpose_one, one_mul, mul_one]

theorem up_one (T : M4 A) : up 1 T = T := by
  rw [up_down, show (1 : M4 K)⁻¹ = 1 by simp, Matrix.transpose_one, down_one]

theorem down_diag (d : K4) (T : M4 A) (i j) :
    down (Matrix.diagonal d) T i j = (d i * d j) • T i j := by
  rw [down, cM_diag, Matrix.diagonal_transpose, Matrix.mul_diagonal, Matrix.diagonal_mul,
    Algebra.smul_def, map_mul, mul_right_comm]

theorem pair_trace (T U : M4 A) : EE.pair T U = (T * Uᵀ).trace := rfl

theorem pair_down_up {J : M4 K} (h : IsUnit J.det) (T U : M4 A) :
    EE.pair (down J T) (up J U) = EE.pair T U := by
  have e : cM A J * cM A J⁻¹ = 1 := by
    rw [← cM_mul, Matrix.mul_nonsing_inv _ h, cM_one]
  have f : (cM A J⁻¹)ᵀ * (cM A J)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, e, Matrix.transpose_one]
  rw [pair_trace, pair_trace, down, up, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose]
  -- Jᵀ * T * J * (H * (Uᵀ * Hᵀ))
  rw [mul_assoc, ← mul_assoc (cM A J), e, one_mul, ← mul_assoc,
    Matrix.trace_mul_comm]
  simp only [← mul_assoc, f, one_mul]

theorem conj_cM (J : M4 K) : (cM KC J).map conj = cM KC J := by
  apply Matrix.ext
  intro i j
  change conj (J i j : KC) = _
  exact KC.conj_ofK _

theorem down_conj (J : M4 K) (T : M4 KC) :
    (down J T).map conj = down J (T.map conj) := by
  rw [down, down, Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map, conj_cM]

def revM : M4 K := Matrix.diagonal revWeight

theorem revM_inv : revM⁻¹ = revM := by
  apply Matrix.inv_eq_left_inv
  rw [revM, Matrix.diagonal_mul_diagonal]
  simp [revWeight_self]

theorem revF_down (T : K4 → M4 A) (X) : revF T X = down revM (T (rev X)) :=
  Matrix.ext fun i j => (down_diag _ _ i j).symm

theorem revF_up (T : K4 → M4 A) (X) : revF T X = up revM (T (rev X)) := by
  rw [revF_down, up_down, revM_inv, revM, Matrix.diagonal_transpose]

theorem jac_diag (d : K4) (X) :
    Cal.Jac (fun Y : K4 => fun i => d i * Y i) X = Matrix.diagonal d := by
  apply Matrix.ext
  intro i j
  have h := ((HolAt.id (x := X)).apply i).difZ_const_smul (d i) (Pi.single j 1)
  rw [HolAt.id.difZ_apply, difZ_id] at h
  refine h.trans ?_
  rw [smul_eq_mul, Pi.single_apply, Matrix.diagonal_apply]
  split <;> simp

theorem jac_rev (X) : Cal.Jac rev X = revM := by
  rw [funext (fun X => funext (rev_apply X)), jac_diag]
  rfl

theorem reg_rev : Reg rev := Reg.id.pre_rev

end

/-! ## Site pullback rules -/

theorem jac_rev_site (d X) :
    Cal.Jac (p.site d) (rev X) * revM = revM * Cal.Jac (p.site d) X := by
  have h := (reg_site hp d).niceV
  simpa only [hp.geometry.site_rev, Cal.Jac_comp (reg_rev.niceV _) (h X), jac_rev] using
    (Cal.Jac_comp (h _) (reg_rev.niceV X)).symm

section
variable {A : Type} [Field A] [Algebra K A]

omit hp in
theorem siteF_eq (p : Plane) (d) (u : K4 → M4 A) (X) :
    p.siteF d u X = down (Cal.Jac (p.site d) X) (u (p.site d X)) := rfl

theorem zero_siteF (u : K4 → M4 A) : p.siteF 0 u = u := by
  funext X
  rw [siteF_eq, jac_zero hp, Plane.site_zero, down_one]

theorem add_siteF (u : K4 → M4 A) (c d) :
    p.siteF (c+d) u = p.siteF d (p.siteF c u) := by
  funext X
  simp only [siteF_eq, Plane.site_site, jac_add hp, down_mul]

theorem rev_siteF (u : K4 → M4 A) (d) :
    revF (p.siteF d u) = p.siteF d (revF u) := by
  funext X
  simp only [revF_down, siteF_eq, hp.geometry.site_rev, ← down_mul, jac_rev_site hp]

omit hp in
theorem siteDen_eq (p : Plane) (d) (u : K4 → M4 A) (X) :
    p.siteDen d u X = up (Cal.Jac (p.site d) X) (u (p.site d X)) := rfl

theorem zero_siteDen (u : K4 → M4 A) : p.siteDen 0 u = u := by
  funext X
  rw [siteDen_eq, jac_zero hp, Plane.site_zero, up_one]

theorem add_siteDen (u : K4 → M4 A) (c d) :
    p.siteDen (c+d) u = p.siteDen d (p.siteDen c u) := by
  funext X
  simp only [siteDen_eq, Plane.site_site, jac_add hp, up_mul]

theorem rev_siteDen (u : K4 → M4 A) (d) :
    revF (p.siteDen d u) = p.siteDen d (revF u) := by
  funext X
  simp only [revF_up, siteDen_eq, hp.geometry.site_rev, ← up_mul, jac_rev_site hp]

omit hp in
theorem sym_siteF {u : K4 → M4 A} (hu : SymF u) (d) : SymF (p.siteF d u) :=
  fun X => down_sym _ (hu (p.site d X))

omit hp in
theorem sym_siteDen {u : K4 → M4 A} (hu : SymF u) (d) : SymF (p.siteDen d u) :=
  fun X => down_sym (Cal.Jac (p.site d) X)⁻¹ᵀ (hu (p.site d X))

end

section
omit hp

theorem bar_siteF (p : Plane) (u : MF) (d) : bar (p.siteF d u) = p.siteF d (bar u) :=
  funext fun X => down_conj _ (u (p.site d X))

theorem bar_siteDen (p : Plane) (u : MF) (d) : bar (p.siteDen d u) = p.siteDen d (bar u) :=
  funext fun X => down_conj (Cal.Jac (p.site d) X)⁻¹ᵀ (u (p.site d X))

variable {r} {J : K4 → M4 K} (hJ : Sleeve r w J) {l : Label} {u : MF}

theorem sleeve_transpose {A R : Type} [Arcs A] [Reps A R] {T : K4 → M4 A}
    (h : Sleeve r w T) : Sleeve r w (fun X => (T X)ᵀ) :=
  .matrix (fun i j => h.entry j i)

include hJ

theorem sleeve_cM : Sleeve r w (fun X => cM KC (J X)) :=
  .matrix (fun i j => (hJ.entry i j).ofK)

theorem reg_down (hu : Reg u) : Reg (fun X => down (J X) (u X)) :=
  ((sleeve_transpose (sleeve_cM hJ)).reg.matMul hu).matMul (sleeve_cM hJ).reg

theorem profile_down (hu : Profile l u) : Profile l (fun X => down (J X) (u X)) := by
  have h := sleeve_cM hJ
  have t := sleeve_transpose h
  exact (hu.still_mul t.still t.reg).mul_still h.still h.reg

theorem flo_down (hu : Flo l u) : Flo l (fun X => down (J X) (u X)) := by
  intro X y v k hk
  dsimp only [down]
  rw [hJ.still _ _ _ _ hk, hu _ _ _ _ hk, mul_smul_comm, smul_mul_assoc]

end

theorem sleeve_dual (r d) :
    Sleeve r w (fun X => (Cal.Jac (p.site d) X)⁻¹ᵀ) :=
  sleeve_transpose (sleeve_inv_jac hp r d)

theorem pair_site (u v : MF) (d X) :
    EE.pair (p.siteF d u X) (p.siteDen d v X) = EE.pair (u (p.site d X)) (v (p.site d X)) :=
  pair_down_up (show IsUnit (Cal.Jac (p.site d) X).det by simp [hp.geometry.site_det]) _ _

theorem listen_site [IntegrationTheory] {u v : MF} {l} (hu : Profile l u) (hv : Profile l v) (d) :
    listen (p.siteF d u) (p.siteDen d v) = listen u v := by
  simp only [listen, couple, bar_siteF, pair_site hp]
  exact pave_centered hp (u := fun X => EE.pair (bar u X) (v X))
    (neg_add_cancel l ▸ hu.bar.eePair hv) d

theorem jac_column (d X) {i} (hi : i ≠ 1) :
    cM KC (Cal.Jac (p.site d) X) i 1 = 0 := by
  rw [cM, Matrix.map_apply, hp.geometry.site_jac]
  have h : p.siteMatrix d X i 1 = 0 := by
    revert i
    apply byFour
    · intro; rfl
    · exact fun h => (h rfl).elim
    · intro; rfl
    · intro; rfl
  rw [h, map_zero]

theorem light_siteF {u : MF} (hu : Light u) (d) : Light (p.siteF d u) := by
  refine ⟨sym_siteF hu.sym d, fun X j => ?_⟩
  simp only [siteF_eq, down, Matrix.mul_apply, Matrix.transpose_apply]
  apply Finset.sum_eq_zero
  intro k _
  apply mul_eq_zero_of_left
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : i = 1
  · rw [hi, hu.row, mul_zero]
  · rw [jac_column hp _ _ hi, zero_mul]

theorem keepOff_siteDen (u : MF) (d) :
    keepOff 1 (p.siteDen d (keepOff 1 u)) = keepOff 1 (p.siteDen d u) := by
  rw [keepOff_eq_iff]
  intro X i j hi hj
  simp only [siteDen_eq, up, Matrix.mul_apply, Matrix.transpose_apply, jac_inv hp d X]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk : k = 1
  · rw [hk, jac_column hp _ _ hj, mul_zero, mul_zero]
  refine congrArg (· * _) (Finset.sum_congr rfl fun m _ => ?_)
  by_cases hm : m = 1
  · rw [hm, jac_column hp _ _ hi, zero_mul, zero_mul]
  · rw [keepOff_apply, ite_eq_right (not_or.mpr ⟨hm,hk⟩)]

theorem siteLaw [IntegrationTheory] : SiteLaw p where
  reg_site := reg_site hp
  reg_jac := (sleeve_jac hp 0 · |>.reg)
  still_jac := hp.geometry.site_jac_still
  still_centered := still_centered hp
  flo_centered := flo_centered hp
  short_centered := short_centered hp
  reg_centered := reg_centered hp
  profile_centered := profile_centered hp
  pave_centered := pave_centered hp
  zero_siteF := zero_siteF hp
  add_siteF := add_siteF hp
  rev_siteF := rev_siteF hp
  reg_siteF := fun hu h d => reg_down (sleeve_jac hp 0 d)
    (reg_centered hp hu h d)
  flo_siteF := fun hu d => flo_down (sleeve_jac hp 0 d)
    (flo_centered hp hu d)
  profile_siteF := fun hu d => profile_down (sleeve_jac hp 0 d)
    (profile_centered hp hu d)
  bar_siteF := bar_siteF p
  sym_siteF := sym_siteF
  zero_siteDen := zero_siteDen hp
  add_siteDen := add_siteDen hp
  rev_siteDen := rev_siteDen hp
  reg_siteDen := fun hu h d => reg_down (sleeve_dual hp 0 d)
    (reg_centered hp hu h d)
  flo_siteDen := fun hu d => flo_down (sleeve_dual hp 0 d)
    (flo_centered hp hu d)
  profile_siteDen := fun hu d => profile_down (sleeve_dual hp 0 d)
    (profile_centered hp hu d)
  bar_siteDen := bar_siteDen p
  sym_siteDen := sym_siteDen
  light_siteF := light_siteF hp
  keepOff_siteDen := keepOff_siteDen hp
  pair_site := pair_site hp
  listen_site := listen_site hp

/-! ## Transformed rest fields -/

variable {G : Rest}

omit hp in
theorem down_det (J T : M4 K) :
    (down J T).det = J.det ^ 2 * T.det := by
  rw [down, cM_self, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  ring

omit hp in
theorem cM_down {A : Type} [CommRing A] [Algebra K A] (J T : M4 K) :
    cM A (down J T) = down J (cM A T) := by
  rw [down, down, cM_self, cM_mul, cM_mul]
  rfl

omit hp in
theorem site_gc (p : Plane) (G : Rest) (d) :
    (G.site p d).gc = p.siteF d G.gc :=
  funext fun X => cM_down _ (G.g (p.site d X))

theorem site_det (G : Rest) (d X) :
    ((G.site p d).g X).det = (G.g (p.site d X)).det := by
  change (down _ _).det = _
  rw [down_det, hp.geometry.site_det, one_pow, one_mul]

theorem site_mu (G : Rest) (d X) :
    (G.site p d).mu X = G.mu (p.site d X) := by
  unfold Rest.mu EE.Spot.vol
  rw [site_det hp]

theorem valid_site (hG : G.Valid) (d) : (G.site p d).Valid := by
  have hj := sleeve_jac hp w d
  have t := sleeve_transpose hj
  have rg := reg_centered hp hG.reg (.inr hG.still) d
  have st := still_centered hp hG.still d
  exact
    { reg := (t.reg.matMul rg).matMul hj.reg
      still := (t.still.mul st).mul hj.still
      sym := sym_siteF hG.sym d
      neg := fun X => by rw [site_det hp]; exact hG.neg _
      det := fun X => by rw [site_det hp]; exact hG.det _ }

theorem site_reversible (hg : G.Reversible) (d) : (G.site p d).Reversible := by
  change revF (p.siteF d G.g) = p.siteF d G.g
  rw [rev_siteF hp, hg]

theorem coat_site {r} (h : G.Coat r w) {y} (hy : Price (r-w) y) :
    (G.site p y).Coat r w :=
  have hj := sleeve_jac hp r y
  ⟨valid_site hp h.toValid y,
    ((sleeve_transpose hj).matMul (sleeve_centered hp h.sleeve hy)).matMul hj⟩

theorem plane_site (y) : p.rest.site p y = p.rest :=
  Rest.ext rfl (funext (hp.geometry.site_isometry y))

omit hp

theorem revM_det : revM.det = -1 := by
  rw [revM, Matrix.det_diagonal, Fin.prod_univ_four, revWeight]
  simp only [getFour]
  ring

theorem rev_down (hg : G.Reversible) (X) :
    down revM (G.g (rev X)) = G.g X :=
  (revF_down _ _).symm.trans (congrFun hg X)

theorem rev_gc (hg : G.Reversible) : revF G.gc = G.gc := by
  funext X
  rw [revF_down]
  change down _ (cM KC _) = _
  rw [← cM_down, rev_down hg]
  rfl

theorem rev_mu (hg : G.Reversible) (X) : G.mu (rev X) = G.mu X := by
  unfold Rest.mu EE.Spot.vol
  rw [← rev_down hg X, down_det, revM_det, neg_sq, one_pow, one_mul]

/-- Frame weights in pen pullbacks (actual Jacobian entries divided by a). -/
def penW (a : K) (i : Fin 4) : K := dilWeight a i / a

def penM (a : K) : M4 K := Matrix.diagonal (penW a)

variable {a : K}

theorem penW_eq (ha : a ≠ 0) : penW a = ![1,a,1,a⁻¹] := by
  apply funext
  apply byFour <;>
    simp only [penW, dilWeight, getFour, div_self ha, one_div, sq,
      mul_div_cancel_right₀ _ ha]

theorem penM_det (ha : a ≠ 0) : (penM a).det = 1 := by
  rw [penM, Matrix.det_diagonal, Fin.prod_univ_four, penW_eq ha]
  simp only [getFour, one_mul, mul_one, mul_inv_cancel₀ ha]

theorem jac_pen (ha : a ≠ 0) (X) :
    Cal.Jac (dil a) X = a • penM a := by
  unfold dil
  rw [jac_diag, penM]
  apply Matrix.ext
  intro i j
  simp only [Matrix.diagonal_apply, Matrix.smul_apply, penW, smul_eq_mul]
  split
  · field_simp
  · rw [mul_zero]

theorem penF_down {A : Type} [CommRing A] [Algebra K A] (a)
    (T : K4 → M4 A) (X) : penF a T X = down (penM a) (T (dil a X)) := by
  apply Matrix.ext
  intro i j
  rw [penF_apply, penM, down_diag, penW, penW, div_mul_div_comm, sq]

theorem inv_penM (ha : a ≠ 0) :
    (penM a)⁻¹ = Matrix.diagonal (fun i => a / dilWeight a i) := by
  apply Matrix.inv_eq_left_inv
  rw [penM, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  change a / _ * (_ / a) = 1
  have := dilWeight_ne_zero ha i
  field_simp

theorem penDen_up {A : Type} [CommRing A] [Algebra K A] (ha : a ≠ 0)
    (T : K4 → M4 A) (X) : penDen a T X = a^2 • up (penM a) (T (dil a X)) := by
  rw [up_down, inv_penM ha, Matrix.diagonal_transpose]
  apply Matrix.ext
  intro i j
  rw [penDen_apply, Matrix.smul_apply, down_diag, smul_smul,
    div_mul_div_comm, ← mul_div_assoc, ← sq, ← pow_add]

theorem pen_det (G : Rest) (ha : a ≠ 0) (X) :
    ((G.pen a).g X).det = (G.g (dil a X)).det := by
  rw [Rest.pen_g, penF_down, down_det, penM_det ha, one_pow, one_mul]

theorem pen_mu (G : Rest) (ha : a ≠ 0) (X) :
    (G.pen a).mu X = G.mu (dil a X) := by
  unfold Rest.mu EE.Spot.vol
  rw [pen_det _ ha]

theorem pen_gc (G : Rest) (a) : (G.pen a).gc = penF a G.gc := by
  funext X
  change cM KC ((G.pen a).g X) = _
  rw [Rest.pen_g, penF_down, penF_down, cM_down]
  rfl

theorem live_pen (hG : G.Live) (ha : a ≠ 0) : (G.pen a).Live where
  reg := hG.reg.penF a
  sym := hG.sym.penF a
  neg X := by rw [pen_det _ ha]; exact hG.neg _
  det X := by rw [pen_det _ ha]; exact hG.det _

theorem valid_pen (hG : G.Valid) (ha : a ≠ 0) : (G.pen a).Valid :=
  { live_pen hG.live ha with still := hG.still.penF a }

theorem pen_gaussian (hg : G.Gaussian) (ha : a ≠ 0) : (G.pen a).Gaussian := by
  intro X i
  rw [Rest.pen_g, penF_down, penM, down_diag, penW_eq ha, hg]
  split
  · rename_i hi
    rw [hi]
    simp only [getFour, one_mul, one_smul]
  · exact smul_zero _

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.ProfileProof
