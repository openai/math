module

public import OAI.NumberTheory.Langlands.CFT.Loc
import OAI.NumberTheory.Langlands.CFT.DecompGal
import OAI.NumberTheory.Langlands.GlobalDescent
import OAI.NumberTheory.Langlands.OpenNumberField

/-!
# Coordinates on idèles

Over a Galois extension, an idèle can be specified by one local coordinate
per place of the base for each Galois translate. Characterize realizability:
the local coordinates must transform equivariantly for the local Galois groups,
besides being integral almost everywhere.
-/

open OAI.NumberTheory.Langlands

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.CFT.Global

open Filter

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    {f : K →+* L}

def loc (w : Place L) : Idele L →* w.Compˣ := (Idele.eval w).toMonoidHom

def coord (w : Place L) (g : f.Gal) : Idele L →* w.Compˣ :=
  (loc w).comp (ideleAct f g)

omit [NumberField K] in
theorem coord_act (w : Place L) (g j : f.Gal) (x : Idele L) :
    coord w g (ideleAct f j x) = coord w (g*j) x :=
  congrArg (loc w) (act_mul (ideleAct f) g j x).symm

theorem loc_decomp (hf : f.IsGalois) {v : Place K} {w : Place L}
    (h : w.restrict f = v) (d) (x : Idele L) :
    loc w (ideleAct f (decompGal hf h d) x) = unitAct (Place.map f h) d (loc w x) :=
  ideleLoc_equivariant hf h d x

theorem coord_decomp (hf : f.IsGalois) {v : Place K} {w : Place L}
    (h : w.restrict f = v) (d) (g : f.Gal) (x : Idele L) :
    coord w (decompGal hf h d*g) x = unitAct (Place.map f h) d (coord w g x) := by
  rw [← coord_act]
  exact loc_decomp ..

theorem loc_map {v : Place K} {w : Place L} (h : w.restrict f = v) (x : Idele K) :
    loc w (Idele.map f x) = Units.map (Place.map f h).toMonoidHom (loc v x) :=
  Idele.map_apply f h x

theorem unit_map {v : Place K} {w : Place L} (h : w.restrict f = v) (x : v.Compˣ) :
    Units.map (Place.map f h).toMonoidHom x ∈ w.ringUnits ↔ x ∈ v.ringUnits :=
  and_congr (Place.map_mem_ring f h x.val) (Place.map_mem_ring f h (x⁻¹).val)

section
omit [NumberField K]

variable {w u : Place L}

theorem coord_eq (g : f.Gal) (h : w.restrict g.toRingHom = u) (x y : Idele L) :
    coord w g x = coord w g y ↔ loc u x = loc u y := by
  change loc w (Idele.map g.toRingHom x) = loc w (Idele.map _ y) ↔ _
  rw [loc_map h, loc_map h]
  refine ⟨fun he => Units.ext ?_, congrArg _⟩
  exact (Place.map _ h).injective (congrArg Units.val he)

theorem coord_unit (g : f.Gal) (h : w.restrict g.toRingHom = u) (x : Idele L) :
    coord w g x ∈ w.ringUnits ↔ loc u x ∈ u.ringUnits := by
  change loc w (Idele.map g.toRingHom x) ∈ _ ↔ _
  rw [loc_map h, unit_map]

theorem coord_surjective (w : Place L) (g : f.Gal) : Function.Surjective (coord w g) := by
  intro a
  refine ⟨ideleAct f g⁻¹ (Idele.single w a), ?_⟩
  change loc w (ideleAct f g _) = a
  rw [act_act_inv]
  exact Idele.single_same ..

end

theorem restrict_twice (g : f.Gal) (w : Place L) :
    (w.restrict g.toRingHom).restrict f = w.restrict f := by
  rw [← Place.restrict_comp, show g.toRingHom.comp f = f from RingHom.ext g.fix]

theorem relate (hf : f.IsGalois) {v : Place K} {w : Place L}
    (h : w.restrict f = v) (g g' : f.Gal)
    (e : w.restrict g.toRingHom = w.restrict g'.toRingHom) :
    ∃ d, g = decompGal hf h d * g' := by
  have : w.restrict (g*g'⁻¹).toRingHom = w := by
    rw [show (g*g'⁻¹).toRingHom = g.toRingHom.comp (g'⁻¹).toRingHom from rfl,
      Place.restrict_comp, e, ← Place.restrict_comp]
    change w.restrict (g'*g'⁻¹).toRingHom = w
    rw [mul_inv_cancel]
    exact Place.restrict_id _
  obtain ⟨d,hd⟩ := (mem_range_decompGal hf h _).mpr this
  exact ⟨d, by rw [hd, inv_mul_cancel_right]⟩

variable (hf : f.IsGalois) (w : Place K → Place L) (h : ∀ v, (w v).restrict f = v)

include hf h

theorem coord_ext (x y : Idele L)
    (he : ∀ v (g : f.Gal), coord (w v) g x = coord (w v) g y) : x = y := by
  apply (Idele.equiv L).injective
  ext1 u
  obtain ⟨g,hg⟩ := Place.gal_transitive hf (h (u.restrict f))
  exact (coord_eq g hg _ _).mp (he _ g)

theorem realize (y : ∀ v, f.Gal → (w v).Compˣ)
    (he : ∀ v d g, y v (decompGal hf (h v) d*g) = unitAct (Place.map f (h v)) d (y v g))
    (hu : ∀ᶠ v in cofinite, ∀ g, y v g ∈ (w v).ringUnits) :
    ∃ x, ∀ v g, coord (w v) g x = y v g := by
  choose j hj using fun u : Place L => Place.gal_transitive hf (h (u.restrict f))
  choose z hz using fun u => coord_surjective _ (j u) (y (u.restrict f) (j u))
  have hev : ∀ᶠ u in cofinite, loc u (z u) ∈ u.ringUnits := by
    filter_upwards [(Place.tendsto_restrict f).eventually hu] with u hu
    rw [← coord_unit (j u) (hj u), hz]
    exact hu _
  let x := (Idele.equiv L).symm ⟨fun u => loc u (z u), hev⟩
  have hx (u) : coord (w (u.restrict f)) (j u) x = y _ (j u) := by
    rw [← hz]
    exact (coord_eq (j u) (hj u) ..).mpr (Idele.equiv_symm_apply ..)
  refine ⟨x, fun v g => ?_⟩
  generalize e : (w v).restrict g.toRingHom = u
  have : u.restrict f = v := by rw [← e, restrict_twice, h]
  subst v
  obtain ⟨d,rfl⟩ := relate hf (h _) g (j u) (e.trans (hj u).symm)
  rw [he, coord_decomp, hx]

omit hf in
theorem eventually_unit (x : Idele L) :
    ∀ᶠ v in cofinite, loc (w v) x ∈ (w v).ringUnits := by
  have hi : Function.LeftInverse (fun u => u.restrict f) w := h
  exact hi.injective.tendsto_cofinite.eventually (Idele.eventually x)

end OAI.NumberTheory.Langlands.CFT.Global

end
end

/-!
# Detection of idèle H² by local coordinates

We give a concrete Shapiro argument that is careful about integrality
almost everywhere. If a local primitive exists and cocycle values are
units, primitive values are necessarily units by finiteness.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.CFT.Global

open Function Filter

section

variable {D G B : Type} [Group D] [Group G] [CommGroup B]

/-- Coinduction calculation. `Z` is one coordinate of the cocycle and
`q` a primitive after restriction. Returns `b g j`, the coordinate of
the translate by `g` of the desired primitive at `j`. -/
private theorem coind (f : D →* G) (hf : Injective f)
    {I : Type} (orbit : G → I)
    (rel : ∀ g h, orbit g = orbit h ↔ ∃ d, g = f d * h)
    (ρ : Act D B) (Z : G → G → B)
    (hz : ∀ d g j, Z (f d) g * Z (f d*g) j = ρ d (Z g j) * Z (f d) (g*j))
    (q : D → B) (hq : ∀ d e, q d * ρ d (q e) / q (d*e) = Z (f d) (f e)) :
    ∃ b : G → G → B,
      (∀ d g j, b (f d*g) j = ρ d (b g j)) ∧
      (∀ g j k, b g j * b (g*j) k / b g (j*k) = Z g j * Z (g*j) k / Z g (j*k)) ∧
      ∀ U : Subgroup B, (∀ g j, Z g j ∈ U) → (∀ d, q d ∈ U) → ∀ g j, b g j ∈ U := by
  let r := fun g => invFun orbit (orbit g)
  choose t ht using fun g => (rel g (r g)).mp (invFun_eq ⟨g,rfl⟩).symm
  have hr (d g) : r (f d*g) = r g := congrArg (invFun orbit) ((rel ..).mpr ⟨d,rfl⟩)
  have ht' (d g) : t (f d*g) = d*t g := by
    apply hf
    apply mul_right_cancel (b := r g)
    rw [map_mul, mul_assoc, ← ht, ← hr d g, ← ht]
  let p := fun g => q (t g) / Z (f (t g)) (r g)
  have hp (d g) : p (f d*g) * Z (f d) g = q d * ρ d (p g) := by
    have e := hz d (f (t g)) (r g)
    rw [← ht, ← map_mul, ← hq, div_mul_eq_mul_div, div_eq_iff_eq_mul] at e
    unfold p
    rw [hr, ht', map_div, ← mul_div_assoc, div_mul_eq_mul_div, div_eq_iff_eq_mul,
      div_mul_eq_mul_div, eq_comm, div_eq_iff_eq_mul, e]
    ac_rfl
  refine ⟨fun g j => Z g j * (p (g*j) / p g), ?_, ?_, ?_⟩
  · intro d g j
    dsimp only
    rw [map_mul, map_div, mul_assoc (f d),
      ← mul_div_mul_left_eq_div (ρ d (p (g*j))) (ρ d (p g)) (q d),
      ← hp, ← hp, mul_div_mul_comm, mul_comm (_ / p (f d*g)) (_ / Z _ _),
      ← mul_assoc (ρ d _), ← mul_div_assoc (ρ d _), ← hz, mul_comm (Z (f d) g),
      mul_div_cancel_right]
  · intro g j k
    rw [mul_mul_mul_comm, mul_assoc g, mul_comm (p (g*j) / p g),
      div_mul_div_cancel, mul_div_mul_right_eq_div]
  · intro U hz hq g j
    have hp (g) : p g ∈ U := U.div_mem (hq _) (hz ..)
    exact U.mul_mem (hz ..) (U.div_mem (hp _) (hp _))

end

private theorem trivial_pos {D : Type} [Group D] [Finite D]
    (q : D → ℝ) (hp : ∀ d, 0 < q d)
    (h : ∀ d e, q (d*e) = q d * q e) (d) : q d = 1 := by
  obtain ⟨a,ha⟩ := Finite.exists_max q
  obtain ⟨b,hb⟩ := Finite.exists_min q
  apply le_antisymm
  · apply le_of_mul_le_mul_right _ (hp a)
    rw [← h, one_mul]; exact ha _
  · apply le_of_mul_le_mul_right _ (hp b)
    rw [← h, one_mul]; exact hb _

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    {f : K →+* L}

private theorem primitive_unit (hf : f.IsGalois) {v : Place K} {w : Place L}
    (h : w.restrict f = v) (q : (Place.map f h).Gal → w.Compˣ)
    (hu : ∀ d e, q d * unitAct (Place.map f h) d (q e) / q (d*e) ∈ w.ringUnits)
    (d) : q d ∈ w.ringUnits := by
  rcases w with w | w
  · have unit (x : w.Compˣ) : x ∈ w.toPlace.ringUnits ↔ ‖x.val‖ = 1 := by
      change ‖x.val‖ ≤ 1 ∧ ‖(x⁻¹).val‖ ≤ 1 ↔ _
      rw [Units.val_inv_eq_inv_val, norm_inv, inv_le_one₀ (norm_pos_iff.mpr x.ne_zero),
        le_antisymm_iff]
    have : Finite f.Gal := f.finite_of_numberField.gal
    have : Finite (Place.map f h).Gal := Finite.of_injective _ (decompGal_injective hf h)
    rw [unit]
    refine trivial_pos (fun d => ‖(q d).val‖) (fun d => norm_pos_iff.mpr (q d).ne_zero)
      (fun d e => ?_) d
    have eq := (unit _).mp (hu d e)
    rw [Units.val_div_eq_div_val, Units.val_mul, norm_div, norm_mul,
      div_eq_one_iff_eq (norm_ne_zero_iff.mpr (q (d*e)).ne_zero)] at eq
    rw [← eq]
    change _ * ‖d _‖ = _
    rw [← map_decompGal hf h, Place.norm_map]
  · exact ⟨trivial,trivial⟩

private theorem local_solve (hf : f.IsGalois) {v : Place K} {w : Place L}
    (h : w.restrict f = v)
    (z : Z2 (ideleAct f)) (hz : ideleLoc hf h (H2.mk _ z) = 1) :
    ∃ b : f.Gal → f.Gal → w.Compˣ,
      (∀ d g j, b (decompGal hf h d*g) j = unitAct (Place.map f h) d (b g j)) ∧
      (∀ g j k, b g j * b (g*j) k / b g (j*k) = coord w g (z.val j k)) ∧
      ((∀ g j, loc w (z.val g j) ∈ w.ringUnits) → ∀ g j, b g j ∈ w.ringUnits) := by
  rw [ideleLoc, H2.map_mk, H2.mk_eq_one] at hz
  obtain ⟨q,hq⟩ := hz
  let Z (g j) := loc w (z.val g j)
  have hq' (d e) : q d * unitAct _ d (q e) / q (d*e) =
      Z (decompGal hf h d) (decompGal hf h e) :=
    congrArg (fun t => t.val d e) hq
  have eq (g j k) : Z g j * Z (g*j) k = coord w g (z.val j k) * Z g (j*k) := by
    unfold Z
    rw [← map_mul, z.property, map_mul]
    rfl
  have rel (g j : f.Gal) : w.restrict g.toRingHom = w.restrict j.toRingHom ↔
      ∃ d, g = decompGal hf h d * j := by
    refine ⟨relate hf h g j, ?_⟩
    rintro ⟨d,rfl⟩
    change w.restrict ((decompGal hf h d).toRingHom.comp j.toRingHom) = _
    rw [Place.restrict_comp, restrict_decompGal]
  have hz (d g j) : Z (decompGal hf h d) g * Z (decompGal hf h d*g) j =
      unitAct _ d (Z g j) * Z (decompGal hf h d) (g*j) := by
    rw [eq]
    exact congrArg (· * _) (loc_decomp hf h d _)
  obtain ⟨b,he,hb,hu⟩ := coind _ (decompGal_injective hf h)
    (fun g => w.restrict g.toRingHom) rel _ Z hz q hq'
  refine ⟨b,he,fun g j k => by rw [hb, eq, mul_div_cancel_right], fun ha => ?_⟩
  exact hu _ ha (primitive_unit hf h q (fun d e => by rw [hq']; exact ha ..))

variable (hf : f.IsGalois)
    (w : Place K → Place L) (h : ∀ v, (w v).restrict f = v)

private theorem detect_one (x : H2 (ideleAct f))
    (hx : ∀ v, ideleLoc hf (h v) x = 1) : x = 1 := by
  have : Finite f.Gal := f.finite_of_numberField.gal
  obtain ⟨z,rfl⟩ := H2.mk_surjective _ x
  choose b he hb hu using fun v => local_solve hf (h v) z (hx v)
  have hz : ∀ᶠ v in cofinite, ∀ g j, loc (w v) (z.val g j) ∈ (w v).ringUnits :=
    eventually_all.mpr fun _ => eventually_all.mpr fun _ => eventually_unit w h _
  choose y hy using fun j => realize hf w h (fun v g => b v g j)
    (fun v d g => he v d g j) (hz.mono fun v hv g => hu v hv g j)
  rw [H2.mk_eq_one]
  refine ⟨y, Subtype.ext ?_⟩
  funext j k
  refine coord_ext hf w h _ _ fun v g => ?_
  rw [delta_apply, map_div, map_mul, coord_act, hy, hy, hy, hb]

/-- Joint injectivity. -/
public theorem detect (x y : H2 (ideleAct f))
    (he : ∀ v, ideleLoc hf (h v) x = ideleLoc hf (h v) y) : x = y :=
  div_eq_one.mp (detect_one hf w h (x/y) (fun v => by rw [map_div, div_eq_one, he]))

end OAI.NumberTheory.Langlands.CFT.Global
