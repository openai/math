module

public import OAI.NumberTheory.Vojta.Geometry.Slope.JacobianControl
import OAI.NumberTheory.Vojta.Geometry.Slope.JacobianEnvelope
import OAI.NumberTheory.Vojta.Geometry.LogDifferential.FieldTower
import OAI.NumberTheory.Vojta.Geometry.LogDifferential.Isometry
import OAI.NumberTheory.Transcendence.Arith.Gauge.Exact
import OAI.NumberTheory.Transcendence.Arith.Gauge.Pivot


open Module MeasureTheory KaehlerDifferential
open OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.GloballyValuedField

namespace OAI.NumberTheory.EffectiveVojta.Transfer

namespace Descent

/-! ## Equivalent envelope bound -/

variable {K V k : Type} [Field k] [Field K] [Algebra k K] [MeasurableSpace V]
variable {I : Type} [Fintype I] [DecidableEq I]

/-- Simultaneous envelope bound for both lattices, `lat` with
σ = 0 and with σ = τ. (Testing at all σ ≤ τ is just a convenient
way of packaging those two cases.) -/
def Bound (G : GloballyValuedField K V) (τ : V → ℝ)
    {S : Submodule K Ω[K⁄k]} (b : Basis I K S) : Prop :=
  ∃ g : V → ℝ, Integrable g G.μ ∧ (∫ v, g v ∂G.μ) ≤ 0 ∧
    ∀ᵐ v ∂G.μ, ∀ σ : V → ℝ, σ v ≤ τ v →
      ∀ w : I → S, (∀ i, (w i).val ∈ G.lat k σ v) →
        G.abs v (b.det w) ≤ Real.exp (g v + (τ v - σ v))

variable (k) in
def Envelope (G : GloballyValuedField K V) (τ : V → ℝ) : Prop :=
  ∀ (s : Set K) {I : Type} [Fintype I] [DecidableEq I]
    (b : Basis I K (dSpan k s)), Bound G τ b

variable {G : GloballyValuedField K V} {τ : V → ℝ}

section
variable {S : Submodule K Ω[K⁄k]}

lemma Bound.changeBasis {b : Basis I K S} (hb : Bound G τ b)
    {J : Type} [Fintype J] [DecidableEq J] (a : Basis J K S) : Bound G τ a := by
  obtain ⟨g, gi, gn, h⟩ := hb
  let c := b.reindex (b.indexEquiv a)
  let d := a.det c
  refine ⟨fun v => Real.log (G.abs v d) + g v, (G.integrable d).add gi, ?_, ?_⟩
  · rwa [integral_add (G.integrable d) gi, G.prod_eq, zero_add]
  filter_upwards [h] with v hv σ hσ w hw
  have hd := (G.abs v).pos (a.isUnit_det c).ne_zero
  rw [a.det.eq_smul_basis_det c, AlternatingMap.smul_apply, smul_eq_mul, map_mul]
  rw [add_assoc, Real.exp_add, Real.exp_log hd]
  refine mul_le_mul_of_nonneg_left ?_ hd.le
  rw [Basis.det_reindex]
  exact hv σ hσ _ (fun i => hw _)

open IntermediateField in
lemma exact_bound [Countable K] [CharZero k]
    (hj : G.LogJac k τ) (hs : G.Steps τ)
    (hk : ∀ᵐ v ∂G.μ, ∀ z, G.abs v (algebraMap k K z) ≤ 1)
    {t : I → K} (ht : AlgebraicIndependent k t)
    (b : Basis I K S) (hb : ∀ i, (b i).val = D k K (t i)) :
    Bound G τ b := by
  let F := adjoin k (Set.range t)
  let x (i : I) : F := ⟨t i, subset_adjoin _ _ ⟨i, rfl⟩⟩
  have hx : AlgebraicIndependent k x := .of_comp F.val ht
  have ha : adjoin k (Set.range x) = ⊤ := by
    apply lift_injective F
    rw [lift_top, lift_adjoin, ← Set.range_comp]
    rfl
  have htb : IsTranscendenceBasis k x := tb_iff.mpr ⟨hx, top_unique (ha.ge.trans (le_acl _))⟩
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  let b' := kaehlerBasis htb
  obtain ⟨u, hu, hd⟩ := chart_lift S.subtype b b' (fun i => by
    rw [kaehlerBasis_apply, map_D]; exact hb i)
  obtain ⟨g, hgi, hgn, hg⟩ := hj.envelope_raw hs F x hx ha b'
  refine ⟨g, hgi, hgn, ?_⟩
  filter_upwards [hg, hk, hs.nonneg, hs.discrete] with v hv hk' hτ gap σ hσ w hw
  -- As in LogJac.detBound, eliminate a one-step loss on the subspace,
  -- by the Cramer argument sharpen, since the lattice inclusion from
  -- isometry controls the lattice in terms of field-F generators.
  refine sharpen u _ b
    (lat_comap_le (τ := σ) dlogIsometry hk' S.subtype S.subtype_injective b x hb u hu)
    _ _ gap ?_ ?_ w hw
  · intro y
    rw [hd]
    refine (hv y).trans (Real.exp_le_exp.mpr
      (add_le_add (le_add_of_nonneg_right (sub_nonneg.mpr hσ)) ?_))
    split <;> simp [hτ]
  · intro y hy
    rw [hd]
    by_cases hz : ∃ i, y i = 0
    · obtain ⟨i, hi⟩ := hz
      rw [b'.det.map_coord_zero i (by simp [hi])]
      simpa using Real.exp_nonneg _
    refine (hv y).trans (Real.exp_le_exp.mpr (add_le_add le_rfl ?_))
    by_cases h : σ v = 0
    · rw [h, sub_zero]
      split <;> simp [hτ]
    have hu' (i) : G.abs v (y i : K) = 1 := by
      apply unit_of_lat_mem dlogIsometry hk' h
      · exact_mod_cast not_exists.mp hz i
      rw [← hu]
      exact hy i
    rw [ite_eq_left hu']
    exact sub_nonneg.mpr hσ

end

lemma envelope [Countable K] [CharZero k] [CharZero K]
    (hj : G.LogJac k τ) (hs : G.Steps τ)
    (hk : ∀ᵐ v ∂G.μ, ∀ z, G.abs v (algebraMap k K z) ≤ 1) :
    Envelope k G τ := by
  classical
  intro s J _ _
  obtain ⟨T, hsub, hspan, hli⟩ := exists_linearIndependent K (D k K '' s)
  have eq : dSpan k s = Submodule.span K (Set.range (Subtype.val (p := (· ∈ T)))) := by
    rw [Subtype.range_val]
    exact hspan.symm
  rw [eq]
  intro a
  let b := Basis.span hli
  let : Fintype T := Fintype.ofEquiv J (a.indexEquiv b)
  choose t _ ht using (fun i : T => hsub i.property)
  have hai : AlgebraicIndependent k t := by
    rw [ai_iff_li_differential, show D k K ∘ t = Subtype.val from funext ht]
    exact hli
  have hb (i) : (b i).val = D k K (t i) := by rw [Basis.span_apply, ht]
  exact (exact_bound hj hs hk hai b hb).changeBasis a

/-- The image of a differential basis under field extension. -/
lemma exists_basis_map {E : Type} [Field E] [Algebra k E] [Algebra E K]
    [IsScalarTower k E K] [CharZero K] {J : Type} (a : Basis J E Ω[E⁄k]) :
    ∃ b : Basis J K (dSpan k (Set.range (algebraMap E K))),
      ∀ i, (b i).val = map k k E K (a i) := by
  let m := map k k E K
  have h : D k K ∘ (algebraMap E K) = m ∘ D k E :=
    funext fun x => (map_D k k E K x).symm
  have he : Submodule.span E (Set.range (m ∘ D k E)) =
      Submodule.span E (Set.range (m ∘ a)) := by
    rw [Set.range_comp, Set.range_comp, ← Submodule.map_span, ← Submodule.map_span,
      span_range_derivation, a.span_eq]
  rw [dSpan_range, h, ← Submodule.span_span_of_tower E, he, Submodule.span_span_of_tower]
  exact ⟨Basis.span ((li_map_iff K).mpr a.linearIndependent),
    fun i => by rw [Basis.span_apply]; rfl⟩

lemma Envelope.logJac [CharZero K] (h : Envelope k G τ) (hs : G.Steps τ) :
    G.LogJac k τ := by
  intro E J _ _ _ _ _ a A _ _ y hy hn
  let S := dSpan k (Set.range (algebraMap E K))
  obtain ⟨b, hb⟩ := exists_basis_map (K := K) a
  obtain ⟨u, hu, hd⟩ := chart_lift S.subtype b a hb
  obtain ⟨g, gi, gn, hg⟩ := h _ b
  let f i := G.logJacAt τ a (y i)
  simp_rw [← Finset.sup'_univ_eq_ciSup]
  have hi (i) : Integrable (f i) G.μ :=
    (G.integrable _).sub (hs.integrable_charge _ (fun j => by exact_mod_cast hy i j))
  have hi' : Integrable (fun v => Finset.univ.sup' Finset.univ_nonempty (fun i => f i v)) G.μ := by
    simp_rw [← Finset.sup'_apply]
    exact Finset.sup'_induction _ f (p := fun g => Integrable g G.μ)
      (fun _ h1 _ h2 => h1.sup h2) (fun i _ => hi i)
  refine (integral_mono_ae hi' gi ?_).trans gn
  filter_upwards [hg, hs.nonneg] with v hv hτ
  refine Finset.sup'_le _ _ (fun i _ => ?_)
  unfold f
  rw [logJacAt, sub_le_iff_le_add,
    Real.log_le_iff_le_exp ((G.abs v).pos (by exact_mod_cast hn i)), ← hd]
  split
  · rename_i hunit
    have hw (j) : S.subtype (u (y i j)) ∈ G.lat k τ v := by
      rw [hu]; exact lat_mem (.inr (hunit j))
    simpa using hv τ le_rfl (u ∘ y i) hw
  · have hw (j) : S.subtype (u (y i j)) ∈ G.lat k 0 v := by
      rw [hu]; exact lat_mem (.inl rfl)
    simpa using hv 0 hτ (u ∘ y i) hw

/-! ## Local determinant gluing -/

open OAI.NumberTheory.Transcendence.Arith

variable {U : Type} [AddCommGroup U] [Module K U]

section

variable {S T : Type}
  [AddCommGroup S] [Module K S] [AddCommGroup T] [Module K T]
  {J : Type} [Fintype J] [DecidableEq J] {v : V}

/-- Column shear on the first block leaves determinant unchanged. -/
lemma det_shear (d b : Basis (I ⊕ J) K S) (x : I → S)
    (hx : ∀ i j, b.repr (x j) (.inl i) = if j = i then 1 else 0) :
    d.det (Sum.elim x (b ∘ Sum.inr)) = d.det b := by
  let M : Matrix J I K := .of fun i j => b.repr (x j) (.inr i)
  have h : b.toMatrix (Sum.elim x (b ∘ Sum.inr)) = Matrix.fromBlocks 1 0 M 1 := by
    ext (i|i) (j|j) <;>
      simp [Basis.toMatrix_apply, hx, Matrix.one_apply, eq_comm, Finsupp.single_apply, M]
  conv_lhs => rw [d.det.eq_smul_basis_det b, AlternatingMap.smul_apply]
  rw [Basis.det_apply b, h, Matrix.det_fromBlocks_zero₁₂,
    Matrix.det_one, Matrix.det_one, mul_one, smul_eq_mul, mul_one]

/-- Multiply local determinant bounds for the kernel and quotient.

If the determinant of an integral tuple is nonzero, adapt it to the kernel
by permuting and shearing (so preserving absolute determinant). Indeed,
we can find a kernel basis with small coordinates and some identity minor
in the given tuple. So the kernel vectors are integral and can replace as
many of the original vectors by a shear.

Cf. also log determinant inequalities for gauges in
Transcendence.Arith.Gauge.Exact. Here we need no boundedness assumptions
on the lattice beyond the stated determinant bounds. -/
lemma det_bound {ι : U →ₗ[K] S} {p : S →ₗ[K] T}
    {a : Basis I K U} {b : Basis J K T} {d : Basis (I ⊕ J) K S}
    (h : Gauge.CompatibleDet ι p a b d) (hi : Function.Injective ι)
    (L : Submodule (G.localO v) S) (A B : ℝ)
    (ha : ∀ x : I → U, (∀ i, ι (x i) ∈ L) → G.abs v (a.det x) ≤ A)
    (hb : ∀ y : J → S, (∀ i, y i ∈ L) → G.abs v (b.det (p ∘ y)) ≤ B)
    (w : I ⊕ J → S) (hw : ∀ i, w i ∈ L) :
    G.abs v (d.det w) ≤ A * B := by
  have Ann := ((G.abs v).nonneg _).trans (ha 0 (by simp))
  by_cases hz : d.det w = 0
  · rw [hz, map_zero]
    exact mul_nonneg Ann (((G.abs v).nonneg _).trans (hb 0 (by simp)))
  obtain ⟨w, rfl⟩ := Gauge.exists_basis_det d hz
  let f := w.equivFun.toLinearMap.comp ι
  have hf : Function.Injective f := w.equivFun.injective.comp hi
  obtain ⟨x, piv, small⟩ := Gauge.exists_pivot_small (G.abs v) a hf
  have hx i : ι (x i) ∈ L := by
    rw [← w.sum_repr (ι (x i))]
    exact L.sum_mem fun j _ =>
      L.smul_mem (⟨_, small i j⟩ : G.localO v) (hw j)
  choose m hm using piv
  have minj : Function.Injective m := by
    intro i j hij
    simpa [hm, Finsupp.single_apply] using congrArg (f (x i)) hij
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair _ _ Sum.inl_injective minj
  let c := w.reindex σ.symm
  have hdet : G.abs v (d.det c) = G.abs v (d.det w) := by
    rw [Basis.coe_reindex, Equiv.symm_symm, AlternatingMap.map_perm]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hp | hp <;> simp [hp]
  have hminor (i j) : c.repr (ι (x j)) (.inl i) = if j = i then 1 else 0 := by
    rw [Basis.repr_reindex_apply, Equiv.symm_symm, hσ]
    exact (hm i (x j)).trans (Basis.repr_self_apply ..)
  rw [← hdet, ← det_shear d c (ι ∘ x) hminor, h, map_mul]
  exact mul_le_mul (ha x hx)
    (hb _ (fun i => by rw [Function.comp_apply, Basis.reindex_apply]; exact hw _))
    ((G.abs v).nonneg _) Ann

end

/-! ## Controlling the horizontal (constant) directions -/

variable {k₀ : Type} [Field k₀] [Algebra k₀ k] [Algebra k₀ K] [IsScalarTower k₀ k K]

section

variable [CharZero k₀] [CharZero K]

/-- Integral log forms in the horizontal space have integral coordinates
wrt the basis coming from k. -/
lemma horizontal_coord {J : Type}
    (a : Basis J k Ω[k⁄k₀]) {b : Basis J K (dSpan k₀ (Set.range (algebraMap k K)))}
    (hb : ∀ i, (b i).val = map k₀ k₀ k K (a i))
    (O : ValuationSubring K) (hk : ∀ x, algebraMap k K x ∈ O)
    (w : dSpan k₀ (Set.range (algebraMap k K)))
    (hw : w.val ∈ logLattice k₀ O) (j : J) :
    b.coord j w ∈ O := by
  -- Reduce lattice membership from dlogs over K to dlogs over k.
  have hk₀ x : algebraMap k₀ K x ∈ O := by
    rw [IsScalarTower.algebraMap_apply k₀ k K]
    exact hk _
  have hs := dlogIsometry.restrict k₀ k O hk₀ w.val hw (by
    change _ ∈ Submodule.span K (Set.range (dlog k₀ ∘ algebraMap k K))
    rw [Set.range_comp, span_dlog_eq]
    exact w.property)
  -- Test this membership against a functional extending the coordinate
  -- functional over k; it also computes the requested coordinate.
  classical
  obtain ⟨f, hf⟩ := exists_extend_dual K ((Algebra.linearMap k K).comp (a.coord j))
  have he : b.coord j = f.comp (Submodule.subtype _) := b.ext fun i => by
    rw [LinearMap.comp_apply, Submodule.subtype_apply, hb, hf]
    simp [Finsupp.single_apply]
  rw [he, LinearMap.comp_apply, Submodule.subtype_apply]
  generalize w.val = z at hs ⊢
  induction hs using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨y, rfl⟩ := h
    dsimp only
    rw [← map_dlog, hf]
    exact hk _
  | zero => simp
  | add _ _ _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c _ _ hx =>
    rw [f.map_smul_of_tower]
    exact mul_mem c.property hx

/-- On a subspace of the horizontal space, choose some of those
coordinates to give the determinant bound. -/
lemma horizontal_basis (f : U →ₗ[K] Ω[K⁄k₀]) (hf : Function.Injective f)
    (hhor : ∀ u, map k₀ k K K (f u) = 0) (e : Basis I K U) :
    ∃ c : Basis I K U, ∀ O : ValuationSubring K, (∀ x, algebraMap k K x ∈ O) →
      ∀ w : I → U, (∀ i, f (w i) ∈ logLattice k₀ O) → c.det w ∈ O := by
  let H := dSpan k₀ (Set.range (algebraMap k K))
  let g := f.codRestrict H (by unfold H; rw [← ker_relative]; exact hhor)
  let a := Free.chooseBasis k Ω[k⁄k₀]
  obtain ⟨b, hb⟩ := exists_basis_map (K := K) a
  let t := LinearMap.pi fun j => (b.coord j).comp g
  have ht : Function.Injective t := by
    intro x y h
    have hg : g x = g y := b.ext_elem (fun j => congrFun h j)
    exact hf (congrArg Subtype.val hg)
  obtain ⟨c, piv⟩ := Gauge.exists_pivot e ht
  refine ⟨c, fun O hk w hw => ?_⟩
  have hm i j : c.toMatrix w i j ∈ O := by
    obtain ⟨r, hr⟩ := piv i
    rw [Basis.toMatrix_apply, ← hr]
    exact horizontal_coord a hb O hk (g (w j)) (hw j) r
  let M : Matrix I I O := .of fun i j => ⟨_, hm i j⟩
  change (O.subtype.mapMatrix M).det ∈ O
  rw [← RingHom.map_det]
  exact M.det.property

end

/-! ## Descending to k₀ -/

lemma lat_map {v : V} :
    G.lat k₀ τ v ≤
      (G.lat k τ v).comap ((map k₀ k K K).restrictScalars (G.localO v)) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨x, hx, rfl⟩
  change map k₀ k K K (dlog k₀ x) ∈ G.lat k τ v
  rw [dlog, map_smul, map_D]
  exact lat_mem hx

lemma Envelope.descend [CharZero k₀] [CharZero K]
    (h : Envelope k G τ)
    (hk : ∀ᵐ v ∂G.μ, ∀ z, G.abs v (algebraMap k K z) ≤ 1) :
    Envelope k₀ G τ := by
  intro s J _ _ b₀
  -- Project from S to the relative space T.
  let S := dSpan k₀ s
  let T := dSpan k s
  have he : S.map (map k₀ k K K) = T := by
    -- As Transcendence.Fields.map_dSpan but for an algebraMap.
    unfold S T dSpan
    rw [Submodule.map_span, Set.image_image]
    simp only [map_D, Algebra.algebraMap_self, RingHom.id_apply]
  let p : S →ₗ[K] T := (map k₀ k K K).restrict fun x hx => he.le ⟨x, hx, rfl⟩
  have hp : Function.Surjective p := by
    intro y
    obtain ⟨x, hx, hx'⟩ := he.ge y.property
    exact ⟨⟨x, hx⟩, Subtype.ext hx'⟩
  have : Module.Finite K S := Module.Finite.of_basis b₀
  have := Module.Finite.of_surjective p hp

  -- Choose bases for the resulting short exact sequence.
  let b := finBasis K T
  have hi := (LinearMap.ker p).subtype_injective
  obtain ⟨a, ha⟩ := horizontal_basis (k := k)
    (S.subtype.comp (LinearMap.ker p).subtype) (S.subtype_injective.comp hi)
    (fun u => congrArg Subtype.val (LinearMap.mem_ker.mp u.property))
    (finBasis K _)
  obtain ⟨d, hd⟩ := Gauge.exists_compatibleDet hi hp p.exact_subtype_ker_map a b

  -- Use the same envelope for d as for b.
  obtain ⟨g, gi, gn, hg⟩ := h s b
  refine Bound.changeBasis (b := d) ⟨g, gi, gn, ?_⟩ b₀
  filter_upwards [hk, hg] with v hkv hv σ hσ w hw
  rw [← one_mul (Real.exp _)]
  refine det_bound hd hi ((G.lat k₀ σ v).comap (S.subtype.restrictScalars (G.localO v)))
    _ _ ?_ ?_ w hw
  · have le : G.lat k₀ σ v ≤ logLattice k₀ (G.localO v) :=
      Submodule.span_mono (Set.image_subset_range _ _)
    exact fun x hx => ha _ hkv x (fun i => le (hx i))
  · exact fun y hy => hv σ hσ _ (fun i => lat_map (hy i))

end Descent

/-- Descend the Jacobian estimate through a field of constants. -/
public theorem logJac_rat {K V k : Type} [Field k] [CharZero k] [Field K]
    [Countable K] [CharZero K] [Algebra k K] [MeasurableSpace V]
    (G : GloballyValuedField K V) (τ : V → ℝ)
    (hsmall : ∀ᵐ v ∂G.μ, ∀ x : k, G.abs v (algebraMap k K x) ≤ 1)
    (hs : G.Steps τ) (hj : G.LogJac k τ) : G.LogJac ℚ τ :=
  ((Descent.envelope hj hs hsmall).descend hsmall).logJac hs

end OAI.NumberTheory.EffectiveVojta.Transfer
