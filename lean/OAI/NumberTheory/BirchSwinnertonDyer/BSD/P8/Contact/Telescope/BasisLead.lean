module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Contact.Ratio
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.Weil

/-!
# Coefficients at a pole

A tiny calculus for the arguments on the explicit quintic basis.
At a point x of the smooth cubic, using the local uniformizer τ = t(v−x),
we write `Lead x n f a` to mean τⁿ f is regular with value a at x.
In particular if a ≠ 0 this calculates the pole order n of f and
its leading coefficient a at once.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Contact.Telescope
open BSD.Common Cubic Ratio

set_option backward.isDefEq.respectTransparency false

attribute [local instance] Ratio.integral

variable {K : Type} [Field K] {W : WeierstrassCurve K}

abbrev F (W : WeierstrassCurve K) := (sm W).space.ff
abbrev Pt (W : WeierstrassCurve K) := (sm W).pts K

variable (x : Pt W)

abbrev p := (sm W).space.support x
abbrev O := (sm W).space.stalk (p x)
abbrev i : O x →ₐ[K] F W := (sm W).space.stalkFF _
abbrev v : (sm W).pts (O x) := (sm W).space.localPt _

lemma residue_ex :
    ∃ j : O x →ₐ[K] K, (sm W).mapPts j (v x) = x ∧ IsLocalHom j.toRingHom := by
  obtain ⟨k,e,h,l⟩ := Sch.exists_map_localPt_of_eq (rfl : (sm W).space.support x = p x)
  exact ⟨⟨k,DFunLike.congr_fun e⟩,h,l⟩

def j := (residue_ex x).choose

lemma resid : (sm W).mapPts (j x) (v x) = x := (residue_ex x).choose_spec.1
instance : IsLocalHom (j x).toRingHom := (residue_ex x).choose_spec.2

lemma gen : (sm W).mapPts (i x) (v x) = η W := (sm W).space.map_stalkFF _

lemma nunit {a : O x} : ¬ IsUnit a ↔ j x a = 0 := by
  rw [← isUnit_map_iff (j x).toRingHom _]
  rw [isUnit_iff_ne_zero, not_ne_iff]; rfl

def zoom (z : Pt W) := v x - (sm W).extend K _ z
def translate (x : Pt W) := η W - (sm W).extend K _ x

lemma zoom_gen (z : Pt W) : (sm W).mapPts (i x) (zoom x z) = translate z := by
  simp [zoom, translate, gen]

lemma zoom_resid (z : Pt W) : (sm W).mapPts (j x) (zoom x z) = x - z := by
  simp [zoom, resid]

@[simp] lemma translate_zero : translate (0 : Pt W) = η W := by simp [translate]

def tau := t (translate x)
def u := t (zoom x x)

lemma near_zoom : Near (zoom x x) :=
  near_of_residue (j x).toRingHom _ (show Near ((sm W).mapPts (j x) _) by simp [zoom_resid])

lemma ui : i x (u x) = tau x := by
  rw [tau, ← zoom_gen x x]
  exact (near_zoom x).map_t _ _

lemma uj : j x (u x) = 0 := calc
  _ = t ((sm W).mapPts (j x) (zoom x x)) := (near_zoom x).map_t _ _
  _ = 0 := by simp [zoom_resid]

-- t cuts out x as a scheme on this chart, so generates the maximal ideal.
lemma irr : Irreducible (u x) := by
  rw [IsDiscreteValuationRing.irreducible_iff_uniformizer]
  apply le_antisymm
  · let I := Ideal.span {u x}
    let π := Ideal.Quotient.mkₐ K I
    let k := Algebra.ofId K (O x ⧸ I)
    have h : (sm W).mapPts π (zoom x x) = 0 := by
      apply ((near_zoom x).map _ _).t_zero_iff.mp
      rw [← (near_zoom x).map_t]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    rw [zoom,map_sub,GS.mapPts_extend,sub_eq_zero] at h
    have e : π = k.comp (j x) :=
      (sm W).space.localPt_inj' _ (show (sm W).mapPts π (v x) = (sm W).mapPts _ (v x) by
        rw [h, ← GS.mapPts_mapPts, resid]; rfl)
    intro a ha
    exact Ideal.Quotient.eq_zero_iff_mem.mp (show π a = 0 by
      rw [e, AlgHom.comp_apply,(nunit x).mp ha,map_zero])
  · rw [Ideal.span_le,Set.singleton_subset_iff]
    exact (nunit x).mpr (uj x)

lemma tau_ne : tau x ≠ 0 := by
  rw [← ui]
  exact (map_ne_zero_iff _ ((sm W).space.stalkFF_injective _)).mpr (irr x).ne_zero

lemma near_translate : Near (translate x) := by
  rw [← zoom_gen x x]
  exact (near_zoom x).map _ _

lemma aff_translate : Aff (translate x) :=
  aff_iff.mpr fun h => tau_ne x (by simp [tau,h])

/-- τⁿ f regular with value a at x. -/
def Lead (n : ℤ) (f : F W) (a : K) : Prop :=
  ∃ b, i x b = f * tau x ^ n ∧ j x b = a

variable {x} {a b : K} {n m : ℤ} {f g : F W}

lemma lead_zero : Lead x n 0 0 :=
  ⟨0,by simp,map_zero _⟩

lemma Lead.unique (h : Lead x n f a) (k : Lead x n f b) : a = b := by
  obtain ⟨_,ha,rfl⟩ := h
  obtain ⟨_,hb,rfl⟩ := k
  exact congrArg _ ((sm W).space.stalkFF_injective _ (ha.trans hb.symm))

lemma Lead.ne (h : Lead x n f a) (e : a ≠ 0) : f ≠ 0 := by
  rintro rfl; exact e (h.unique lead_zero)

lemma lead_const (x : Pt W) (a : K) : Lead x 0 (algebraMap _ _ a) a :=
  ⟨algebraMap _ _ a, by simp, by simp⟩

lemma Lead.add (h : Lead x n f a) (k : Lead x n g b) : Lead x n (f + g) (a + b) := by
  obtain ⟨s,hs,rfl⟩ := h
  obtain ⟨t,ht,rfl⟩ := k
  exact ⟨s+t,by rw [map_add, hs, ht, add_mul],map_add _ _ _⟩

lemma Lead.neg (h : Lead x n f a) : Lead x n (-f) (-a) := by
  obtain ⟨s,hs,rfl⟩ := h
  exact ⟨-s, by rw [map_neg,hs,neg_mul],map_neg _ _⟩

lemma Lead.sub (h : Lead x n f a) (k : Lead x n g b) : Lead x n (f - g) (a - b) := by
  rw [sub_eq_add_neg,sub_eq_add_neg]
  exact h.add k.neg

lemma Lead.mul (h : Lead x n f a) (k : Lead x m g b) : Lead x (n+m) (f*g) (a*b) := by
  obtain ⟨s,hs,rfl⟩ := h
  obtain ⟨t,ht,rfl⟩ := k
  exact ⟨s*t, by rw [map_mul,hs,ht,zpow_add₀ (tau_ne x),mul_mul_mul_comm],
    map_mul _ _ _⟩

lemma Lead.smul (h : Lead x n f a) (b : K) : Lead x n (b • f) (b*a) := by
  simpa only [zero_add,Algebra.smul_def] using (lead_const _ b).mul h

lemma Lead.inv (h : Lead x n f a) (e : a ≠ 0) : Lead x (-n) f⁻¹ a⁻¹ := by
  obtain ⟨s,hs,rfl⟩ := h
  obtain ⟨u,rfl⟩ := not_not.mp (mt (nunit x).mp e)
  refine ⟨↑(u⁻¹),?_,?_⟩
  · rw [map_units_inv, hs, zpow_neg, mul_inv]
  · rw [map_units_inv]

lemma Lead.div (h : Lead x n f a) (k : Lead x m g b) (e : b ≠ 0) :
    Lead x (n-m) (f/g) (a/b) := by
  rw [sub_eq_add_neg,div_eq_mul_inv,div_eq_mul_inv]
  exact h.mul (k.inv e)

lemma Lead.raise (h : Lead x n f a) (m : ℤ) (lt : n < m) : Lead x m f 0 := by
  obtain ⟨s,hs,rfl⟩ := h
  lift (m - n) to ℕ using (sub_nonneg.mpr lt.le) with k hk
  refine ⟨s * u x ^ k,?_,?_⟩
  · rw [map_mul,map_pow,hs,ui,mul_assoc,← zpow_natCast, ← zpow_add₀ (tau_ne x),
      show n + ↑k = m by omega]
  · rw [map_mul,map_pow,uj,zero_pow (by omega), mul_zero]

open Sch Cartier

lemma lead_coeff {z : (F W)ˣ} :
    (∃ a, Lead x n z a) ↔ 0 ≤ (principal z).coeff x + n := by
  let t := Units.mk0 _ (tau_ne x)
  have ht : Equation.ord (p x) (eqn (p x) t) = 1 :=
    Equation.ord_irreducible _ (irr x) (ui x)
  have e : (∃ a, Lead x n z a) ↔ 0 ≤ eqn (p x) (z * t ^ n) := by
    rw [eqn_nonneg,Units.val_mul,Units.val_zpow_eq_zpow_val]
    exact ⟨fun ⟨_,s,h,_⟩ => ⟨s,h⟩,fun ⟨s,h⟩ => ⟨_,s,h,rfl⟩⟩
  rw [e,← map_le_map_iff (Equation.ord _), map_zero,eqn_mul,eqn_zpow,map_add,map_zsmul,
    ht,zsmul_eq_mul,mul_one,Int.cast_id]
  rfl

lemma Lead.lower (h : Lead x n f 0) : ∃ a, Lead x (n-1) f a := by
  obtain ⟨s,hs,r⟩ := h
  have mem : s ∈ IsLocalRing.maximalIdeal _ := (nunit x).mpr r
  rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer _).mp (irr x),
    Ideal.mem_span_singleton] at mem
  obtain ⟨b,rfl⟩ := mem
  rw [mul_comm,map_mul,ui] at hs
  exact ⟨_,b, by rw [zpow_sub₀ (tau_ne x),zpow_one,← mul_div_assoc,← hs,
    mul_div_cancel_right₀ _ (tau_ne x)],rfl⟩

lemma mem_sections [IsAlgClosed K] {D : (sm W).space.Cartier} :
    f ∈ D.sections ↔ ∀ x : Pt W, ∃ a, Lead x (D.coeff x) f a := by
  by_cases h : f = 0
  · subst f
    exact iff_of_true (Submodule.zero_mem _) (fun _ => ⟨_,lead_zero⟩)
  obtain ⟨z,rfl⟩ := isUnit_iff_ne_zero.mpr h
  rw [val_mem_sections,nonneg_coeff]
  exact forall_congr' fun x => by rw [coeff_add,lead_coeff]

lemma Lead.of_sq (h : Lead x 0 (f^2) a) : ∃ b, Lead x 0 f b := by
  by_cases e : f = 0
  · exact ⟨0,e.symm ▸ lead_zero⟩
  obtain ⟨z,rfl⟩ := isUnit_iff_ne_zero.mpr e
  have : ∃ a, Lead x 0 (z*z : (F W)ˣ) a :=
    ⟨_,by rw [Units.val_mul, ← sq]; exact h⟩
  rw [lead_coeff,principal_mul, coeff_add] at this
  rw [lead_coeff]; omega

/-! ### Expansions -/

abbrev X (W : WeierstrassCurve K) := xc (η W)
abbrev Y (W : WeierstrassCurve K) := yc (η W)

lemma coords_at_translate {z : Pt W} {r s : K} (h : XY (x-z) r s) :
    Lead x 0 (xc (translate z)) r ∧ Lead x 0 (yc (translate z)) s := by
  have hz : Aff (zoom x z) :=
    aff_of_residue (j x).toRingHom _ (show Aff ((sm W).mapPts (j x) _) from
      (zoom_resid x z).symm ▸ h.aff)
  rw [← zoom_gen x z]
  rw [← zoom_resid x z] at h
  refine ⟨⟨xc (zoom x z),?_,(hz.map_x _ _).trans h.x_eq⟩,⟨yc (zoom x z),?_,?_⟩⟩
  · rw [zpow_zero,mul_one]; exact hz.map_x _ _
  · rw [zpow_zero,mul_one]; exact hz.map_y _ _
  · exact (hz.map_y _ _).trans h.y_eq

lemma coords_at {r s : K} (h : XY x r s) :
    Lead x 0 (X W) r ∧ Lead x 0 (Y W) s := by
  simpa using coords_at_translate (show XY (x-0) r s from (sub_zero x).symm ▸ h)

lemma x_top_translate (x : Pt W) : Lead x 2 (xc (translate x)) 1 := by
  refine ⟨factor (zoom x x),?_,?_⟩
  · rw [tau,zpow_ofNat,(near_translate x).overlap (aff_translate x),← zoom_gen x x]
    exact (near_zoom x).map_factor _ _
  · have : j x (factor _) = factor ((sm W).mapPts (j x) _) :=
      (near_zoom x).map_factor _ _
    simpa [zoom_resid] using this

lemma y_top_translate (x : Pt W) : Lead x 3 (yc (translate x)) (-1) := by
  have h : yc (translate x) * tau x = -xc (translate x) := by
    obtain ⟨c,d⟩ := overlap_z (near_translate x) (aff_translate x)
    unfold tau
    linear_combination yc (translate x) * c - xc (translate x) * d
  obtain ⟨s,hs,e⟩ := (x_top_translate x).neg
  exact ⟨s, by rw [hs,zpow_ofNat,zpow_ofNat, pow_succ' _ 2, ← mul_assoc,h],e⟩

lemma x_top (W : WeierstrassCurve K) : Lead 0 2 (X W) 1 := by
  simpa using x_top_translate (0 : Pt W)

lemma y_top (W : WeierstrassCurve K) : Lead 0 3 (Y W) (-1) := by
  simpa using y_top_translate (0 : Pt W)

lemma generic_xy (W : WeierstrassCurve K) : XY (η W) (X W) (Y W) := by
  have h : Aff (η W) := by simpa using aff_translate (0 : Pt W)
  exact h.xy

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Contact.Telescope
