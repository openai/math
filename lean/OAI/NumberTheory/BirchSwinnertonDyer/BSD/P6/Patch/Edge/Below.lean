module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Edge.Chart

/-!
# Comparing with the residue constraint space

We prove the plane drop statement by applying dimension comparison to
the test in the chart's residue field.
We show the residue test is surjective in `test_surjective`
and use the chart dimension bound in `chart_drop`.
-/
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Edge

open MvPowerSeries

open Module IsLocalRing Function

variable {k K U ι O B : Type} [Field k] [Field K] [Fintype ι] [CommRing O] [CommRing B]

/-- The residue constraints on muted solutions and scaled variables. -/
private def test (S : Screen k U) (A : Bool → ι → U)
    (b : Bool → ι → k) (c d : Bool → k) :
    (S.space k × (Bool → ι → k)) →ₗ[k] ((Bool → ι → k) × k) where
  toFun p :=
    (fun i => d i • p.2 i - c i • (p.1.val ∘ A i),
     ∑ i, bill (b i) (p.2 i))
  map_add' p q := by
    ext
    · simp [sub_eq_add_neg, mul_add]; abel
    · simp [bill_add, Finset.sum_add_distrib]
  map_smul' a p := by
    ext
    · simp; ring
    · simp [bill_smul, mul_add]

private lemma two_cases (i j : Bool) : j = i ∨ j = (!i) := by
  cases i <;> cases j <;> simp

private lemma test_surjective (S : Screen k U) (A : Bool → ι → U)
    (b : Bool → ι → k) (c d : Bool → k)
    (onto : ∀ i v, ∃ z : U → k, S.Accepts z ∧ z ∘ A i = v)
    (both : ∀ i : Bool, ∃ z : U → k, S.Accepts z ∧
      bill (b i) (z ∘ A i) = 0 ∧ bill (b (!i)) (z ∘ A (!i)) = 1)
    (cross : ∃ i : Bool, d i ≠ 0 ∧ c (!i) ≠ 0) :
    Surjective (test S A b c d) := by
  obtain ⟨i,hd,hc⟩ := cross
  let j := !i
  have hji : j ≠ i := by simp [j]
  change c j ≠ 0 at hc
  let L := test S A b c d
  -- A preimage of (0,cⱼ).
  obtain ⟨p,hp⟩ : ∃ p, L p = (0,c j) := by
    obtain ⟨z,hz,hzi,hzj⟩ := both i
    let r (h) :=
      if h = i then (d i)⁻¹ • c i • d j • (z ∘ A i)
      else c j • (z ∘ A j)
    refine ⟨(⟨d j • z, hz.smul _⟩, r), Prod.ext ?_ ?_⟩
    · funext h
      change d h • r h - c h • d j • (z ∘ A h) = 0
      rcases two_cases i h with e|e
      · rw [e, show r i = _ from _root_.ite_eq_left rfl, smul_inv_smul₀ hd, sub_self]
      · change h = j at e
        rw [e, show r j = _ from _root_.ite_eq_right hji, smul_comm, sub_self]
    · have sum (f : Bool → k) : ∑ h, f h = f i + f j := by
        cases i <;> simp [j, add_comm]
      change ∑ h, bill (b h) (r h) = c j
      change bill (b j) (z ∘ A j) = 1 at hzj
      rw [sum]; simp [r,hji,bill_smul,hzi,hzj]
  rintro ⟨y,a⟩
  -- Hit y ignoring the last row.
  obtain ⟨q,hq⟩ : ∃ q, (L q).1 = y := by
    obtain ⟨z,hz,hzj⟩ := onto j ((c j)⁻¹ • (-y j))
    let r (h) := if h = i then (d i)⁻¹ • (y i + c i • (z ∘ A i)) else 0
    refine ⟨(⟨z,hz⟩, r), ?_⟩
    funext h
    change d h • r h - c h • (z ∘ A h) = _
    rcases two_cases i h with e|e
    · rw [e, show r i = _ from _root_.ite_eq_left rfl, smul_inv_smul₀ hd, add_sub_cancel_right]
    · change h = j at e
      rw [e, show r j = _ from _root_.ite_eq_right hji, hzj, smul_inv_smul₀ hc]; simp
  -- Correct last row.
  change ∃ _, L _ = _
  refine ⟨q + ((a - (L q).2) / c j) • p, ?_⟩
  rw [map_add, map_smul, hp]
  exact Prod.ext (by simp [hq]) (by simp [hc])

private lemma post_bill (f : O →+* B) (v w : ι → O) :
    bill (f ∘ v) (f ∘ w) = f (bill v w) := by
  simp [bill]

/-- Dimension of the constrained space, allowing arbitrary residue extension. -/
private lemma narrow (S : Screen k U) (A : Bool → ι → U)
    (b : Bool → ι → k)
    (onto : ∀ i v, ∃ z : U → k, S.Accepts z ∧ z ∘ A i = v)
    (both : ∀ v : Bool → k, ∃ z : U → k, S.Accepts z ∧
      ∀ i, bill (b i) (z ∘ A i) = v i)
    (e : k →+* K) (c d : Bool → K)
    (cross : ∃ i : Bool, d i ≠ 0 ∧ c (!i) ≠ 0) :
    finrank K (LinearMap.ker (test (S.map e) A (fun i => e ∘ b i) c d)) < S.dim := by
  classical
  let L := test (S.map e) A (fun i => e ∘ b i) c d
  have surj : Surjective L := by
    refine test_surjective _ _ _ _ _ ?_ ?_ cross
    · intro i v
      let f := ((LinearMap.funLeft K K (A i)).domRestrict ((S.map e).space K))
      suffices v ∈ LinearMap.range f by
        obtain ⟨z,hz⟩ := this; exact ⟨z,z.2,hz⟩
      rw [← Finset.univ_sum_single v]
      refine Submodule.sum_mem _ fun j _ => ?_
      obtain ⟨z,hz,h⟩ := onto i (Pi.single j 1)
      refine ⟨⟨v j • (e ∘ z), (hz.map_ring e).smul _⟩, ?_⟩
      change v j • (e ∘ z ∘ A i) = _
      rw [h]
      ext r; by_cases r = j <;> simp [*]
    · intro i
      obtain ⟨z,hz,h⟩ := both (fun j => if j = i then 0 else 1)
      refine ⟨_,hz.map_ring e, ?_, ?_⟩ <;>
        rw [Function.comp_assoc, post_bill, h] <;> simp
  have dim := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr surj, finrank_top, finrank_prod,
    finrank_self, finrank_prod] at dim
  rw [← S.dim_map e]
  change finrank K (LinearMap.ker L) < finrank K ((S.map e).space K)
  omega

private lemma extend_rec (S : Screen k U) (t : Bool → ι → U) (b : Bool → ι → k)
    (h : ∀ z : U → k, S.Accepts z → ∑ i, bill (b i) (z ∘ t i) = 0)
    (e : k →+* O) (z : U → O) (hz : (S.map e).Accepts z) :
    ∑ i, bill (e ∘ b i) (z ∘ t i) = 0 := by
  let := Module.compHom O e
  change S.Accepts z at hz
  change ∑ i, bill (b i) (z ∘ t i) = 0
  refine (Module.forall_dual_apply_eq_zero_iff k _).mp fun f => ?_
  simp_rw [map_sum, map_bill]
  exact h _ (hz.map f)

variable [IsDomain O]

/-- If the two maps from B to O agree modulo u², one through a field
where reciprocity holds, then reciprocity holds modulo u even on the
divided values. -/
private lemma divided_rec (S : Screen B U) (t : Bool → ι → U) (b : Bool → ι → k)
    (π : B →+* k) (e : k →+* O) (φ : B →+* O) (u : O)
    (recip : ∀ z : U → k, (S.map π).Accepts z → ∑ i, bill (b i) (z ∘ t i) = 0)
    (hu : u ≠ 0)
    (agree : ∀ a, u ^ 2 ∣ φ a - e (π a))
    {z : U → O} {r : Bool → ι → O} (hz : (S.map φ).Accepts z)
    (div : ∀ i, u • r i = z ∘ t i) :
    u ∣ ∑ i, bill (e ∘ b i) (r i) := by
  let q := Ideal.Quotient.mk (Ideal.span {u ^ 2})
  have hmap : q.comp φ = (q.comp e).comp π :=
    RingHom.ext fun a => Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr (agree a))
  have hq : q (∑ i, bill (e ∘ b i) (z ∘ t i)) = 0 := by
    have ha := hz.map_ring q
    rw [Screen.map_map, hmap, ← Screen.map_map] at ha
    simp_rw [map_sum, ← post_bill]
    exact extend_rec (S.map π) t b recip (q.comp e) (q ∘ z) ha
  have hd := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hq)
  simp_rw [sq, ← div, bill_smul, ← Finset.smul_sum, smul_eq_mul] at hd
  exact (mul_dvd_mul_iff_left hu).mp hd

section
variable (S : Screen B U) (π : B →+* k) (x f : Bool → B)
    (A t : Bool → ι → U) (b : Bool → ι → k) (ψ : B →+* K)
    (relation : ∀ {F : Type} [Field F] (φ : B →+* F)
      (z : U → F), (S.map φ).Accepts z → ∀ i,
        φ (f i) • (z ∘ t i) = φ (x i) • (z ∘ A i))
    (reciprocity : ∀ z : U → k, (S.map π).Accepts z → ∑ i, b i ⬝ᵥ (z ∘ t i) = 0)
    (onto : ∀ i v, ∃ z : U → k,
      (S.map π).Accepts z ∧ (∀ j, z ∘ t j = 0) ∧ z ∘ A i = v)
    (both : ∀ v : Bool → k, ∃ z : U → k,
      (S.map π).Accepts z ∧ (∀ j, z ∘ t j = 0) ∧ ∀ i, b i ⬝ᵥ (z ∘ A i) = v i)
    (C : Chart π x f (RingHom.ker ψ) O)

include relation in
omit [Fintype ι] in
private lemma divided_rel (z : U → O) (r : Bool → ι → O) (hz : (S.map C.φ).Accepts z)
    (div : ∀ i, C.u • r i = z ∘ t i) (i : Bool) :
    C.d i • r i = C.c i • (z ∘ A i) := by
  have eq : C.φ (f i) • (z ∘ t i) = C.φ (x i) • (z ∘ A i) := by
    let j := algebraMap O (FractionRing O)
    have h := relation (j.comp C.φ) (j ∘ z) (hz.map_ring j) i
    ext m
    apply IsFractionRing.injective O (FractionRing O)
    simp only [Pi.smul_apply, smul_eq_mul, map_mul]
    exact congrFun h m
  rw [C.sq, C.cub, ← div, ← mul_smul, mul_right_comm, ← pow_succ,
    mul_smul, mul_smul] at eq
  exact smul_right_injective _ (pow_ne_zero _ C.nz) eq

private lemma muted_accepts (T : Screen k U) (t : Bool → ι → U) (e : k →+* K) (z : U → K) :
    ((T.mute (uncurry t)).map e).Accepts z ↔
      (T.map e).Accepts z ∧ ∀ i, z ∘ t i = 0 := by
  let := Module.compHom K e
  change (T.mute _).Accepts z ↔ T.Accepts z ∧ _
  rw [Screen.accepts_mute]
  exact and_congr_right fun _ => ⟨fun h i => funext fun a => congrFun h (i,a),
    fun h => funext fun p => congrFun (h p.1) p.2⟩

variable [ValuationRing O]
local notation "ρ" => residue O
local notation "T" => Screen.mute (Screen.map S π) (uncurry t)
local notation "E" => RingHom.comp (residue O) (Chart.ι C)

private lemma muted_reduction {z : U → O} {r : Bool → ι → O} (hz : (S.map C.φ).Accepts z)
    (div : ∀ i, C.u • r i = z ∘ t i) :
    ((T).map E).Accepts (ρ ∘ z) := by
  have hu : ρ C.u = 0 := (residue_eq_zero_iff _).mpr C.small
  have eq : (ρ).comp C.φ = (E).comp π := RingHom.ext fun a => by
    have := map_dvd ρ (C.agree a)
    rw [map_pow, hu, sq, zero_mul, zero_dvd_iff, map_sub, sub_eq_zero] at this
    exact this
  rw [muted_accepts, Screen.map_map, ← eq]
  refine ⟨hz.map_ring ρ, fun i => ?_⟩
  rw [comp_assoc, ← div]
  ext; simp [hu]

include relation reciprocity onto both C in
private lemma chart_drop :
    (S.map ψ).dim < (T).dim := by
  let j := algebraMap O (FractionRing O)
  have hk : RingHom.ker ψ ≤ RingHom.ker (j.comp C.φ) := by
    intro z hz
    rw [RingHom.mem_ker, RingHom.comp_apply, RingHom.mem_ker.mp (C.kill hz), map_zero]
  -- Residue test
  let L := test ((T).map E) A (fun i => E ∘ b i) (ρ ∘ C.c) (ρ ∘ C.d)
  have hdim : finrank (ResidueField O) (LinearMap.ker L) < (T).dim := by
    refine narrow T A b ?_ ?_ E _ _ ?_
    · intro i v
      obtain ⟨z,hz,hdiv,h⟩ := onto i v
      refine ⟨z, ?_, h⟩
      rw [Screen.accepts_mute]
      exact ⟨hz, funext fun p => congrFun (hdiv p.1) p.2⟩
    · intro v
      obtain ⟨z,hz,hdiv,h⟩ := both v
      refine ⟨z, ?_, h⟩
      rw [Screen.accepts_mute]
      exact ⟨hz, funext fun p => congrFun (hdiv p.1) p.2⟩
    · obtain ⟨i,hd,hc⟩ := C.cross
      exact ⟨i,(hd.map ρ).ne_zero,(hc.map ρ).ne_zero⟩
  -- Compare dimension over the fraction field with the residue test
  let obs := (((T).map E).space (ResidueField O)).subtype.comp
      ((LinearMap.fst _ _ _).domRestrict (LinearMap.ker L))
  let aux := (LinearMap.snd _ _ _).domRestrict (LinearMap.ker L)
  refine lt_of_le_of_lt ((S.dim_map_le hk).trans
    (dimension_div (F := FractionRing O) (W := LinearMap.ker L)
      (S.map C.φ) obs aux t C.u C.nz ?_)) hdim
  intro z r hz div
  refine ⟨⟨(⟨ρ ∘ z, muted_reduction S π x f t ψ C hz div⟩, fun i => ρ ∘ r i), ?_⟩,
    rfl, fun _ => rfl⟩
  rw [LinearMap.mem_ker]
  apply Prod.ext
  · funext i
    change ρ (C.d i) • (ρ ∘ r i) - ρ (C.c i) • ((ρ ∘ z) ∘ A i) = 0
    have h := divided_rel S π x f A t ψ relation C z r hz div i
    rw [sub_eq_zero]
    ext m
    simpa using congrArg (ρ) (congrFun h m)
  · have h := map_dvd ρ (divided_rec S t b π C.ι C.φ C.u
      reciprocity C.nz C.agree hz div)
    rw [(residue_eq_zero_iff _).mpr C.small, zero_dvd_iff] at h
    simp_rw [map_sum, ← post_bill] at h
    exact h
end

private lemma weights {V : Type} [AddCommGroup V] [Module k V] (L : Bool → V →ₗ[k] k)
    (h : ∀ z, L false z = 0 ↔ L true z = 0) :
    ∃ a : Bool → k, (∀ i, a i ≠ 0) ∧ ∀ z, ∑ i, a i * L i z = 0 := by
  by_cases hz : ∀ z, L false z = 0
  · exact ⟨fun _ => 1, fun _ => one_ne_zero, fun z => by simp [hz, (h z).mp (hz z)]⟩
  obtain ⟨y,hy⟩ := not_forall.mp hz
  refine ⟨fun i => if i then L false y else -L true y, ?_, ?_⟩
  · rintro (_ | _) <;> simp [hy, ← h]
  intro z
  let w := L false y • z - L false z • y
  have hw : L false w = 0 := by simp [w, mul_comm]
  simpa [w, mul_comm, sub_eq_add_neg] using (h w).mp hw

theorem below {R k K σ U ι : Type} [CommRing R] [Field k] [Field K] [Fintype ι]
    (S : Screen (MvPowerSeries σ R) U) (π : MvPowerSeries σ R →+* k)
    (x y : Bool → σ) (f : Bool → MvPowerSeries σ R) (A t : Bool → ι → U)
    (b : Bool → ι → k)
    (ψ : MvPowerSeries σ R →+* K)
    (distinct : Function.Injective (Sum.elim x y))
    (centerX : ∀ i, π (X (x i)) = 0)
    (centerY : ∀ i, π (X (y i)) = 0)
    (congr : ∀ i, f i - X (y i) ∈ Ideal.span (Set.range (fun j => X (x j))))
    (relation : ∀ {F : Type} [Field F] (φ : MvPowerSeries σ R →+* F)
      (z : U → F), (S.map φ).Accepts z → ∀ i,
        φ (f i) • (z ∘ t i) = φ (X (x i)) • (z ∘ A i))
    (reciprocity : ∀ z : U → k, (S.map π).Accepts z →
    (b false ⬝ᵥ (z ∘ t false) = 0 ↔ b true ⬝ᵥ (z ∘ t true) = 0))
    (onto : ∀ i v, ∃ z : U → k,
      (S.map π).Accepts z ∧ (∀ j, z ∘ t j = 0) ∧ z ∘ A i = v)
    (both : ∀ v : Bool → k, ∃ z : U → k,
      (S.map π).Accepts z ∧ (∀ j, z ∘ t j = 0) ∧ ∀ i, b i ⬝ᵥ (z ∘ A i) = v i)
    (hp : (RingHom.ker ψ).IsPrincipal) (hle : RingHom.ker ψ ≤ RingHom.ker π) :
    (S.map ψ).dim < ((S.map π).mute (Function.uncurry t)).dim := by
  obtain ⟨O,_,_,_,⟨C⟩⟩ :=
    chart π x y f (RingHom.ker ψ) distinct centerX centerY congr hp hle
  -- Same kernels ⇒ after nonzero rescaling, a reciprocity sum.
  let L (i : Bool) : (S.map π).space k →ₗ[k] k :=
    (billL k (b i)).comp ((LinearMap.funLeft k k (t i)).domRestrict _)
  obtain ⟨w,nz,h⟩ := weights L (fun z => reciprocity z z.property)
  refine chart_drop S π (X ∘ x) f A t (fun i => w i • b i) ψ relation ?_ onto ?_ C
  · intro z hz
    change ∑ i, bill (w i • b i) _ = 0
    simp_rw [smul_bill]
    exact h ⟨z,hz⟩
  · intro v
    obtain ⟨z,hz,ht,hv⟩ := both (fun i => (w i)⁻¹ * v i)
    refine ⟨z,hz,ht,fun i => ?_⟩
    change bill (w i • b i) _ = _
    rw [smul_bill, smul_eq_mul, bill_eq, hv, mul_inv_cancel_left₀ (nz _)]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Edge
