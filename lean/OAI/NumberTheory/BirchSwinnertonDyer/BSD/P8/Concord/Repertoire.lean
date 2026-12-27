module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Raw.ClockFace
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.IsKummer
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.WeilComplex
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.HeightPair
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.All
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.HeightAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Law.Post
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Rational
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CompletionIndex

/-!
# Kummer translations give the height pairing from Weil pairings

Two ingredients for this:
* The semisimple argument, with height pairing, complex coefficients,
  assuming the translations separate points.
* Kummer injectivity with complex coefficients.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Concord

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open P5.Raw P6.Higher Common AV CategoryTheory Module
open scoped Dyadic TensorProduct

variable (A : AV ℚ)

abbrev Notes := ℂ ⊗[ℤ] A.pts ℚ

abbrev note (x : A.pts ℚ) : Notes A := 1 ⊗ₜ x

abbrev key {B : AV ℚ} (u : A.Hom B) : Notes A →ₗ[ℂ] Notes B :=
  (u.onPts ℚ).toIntLinearMap.baseChange ℂ

variable (f : A.Hom A.dual)

/-- Height form with polarization. -/
def pitch : Notes A →ₗ[ℂ] Notes A →ₗ[ℂ] ℂ :=
  (A.heightPair (algebraMap ℚ ℚ) ℂ).compl₂ (key A f)

/-- Weil form with polarization. -/
def strum : V A →ₗ[ℂ] V A →ₗ[ℂ] ℂ :=
  LinearMap.llcomp ℂ _ _ _ tateBasis.symm.toLinearMap ∘ₗ A.weilVC little ∘ₗ f.onVpC little

lemma pitch_tmul (a b : ℂ) (x y : A.pts ℚ) :
    pitch A f (a ⊗ₜ x) (b ⊗ₜ y) =
      a * (b * A.height (algebraMap ℚ ℚ) x (f.app (algebraMap ℚ ℚ) y)) :=
  A.heightPair_tmul_tmul _ _ _ _ _ _

lemma pitch_note (x y) :
    pitch A f (note A x) (note A y) =
      A.height (algebraMap ℚ ℚ) x (f.app (algebraMap ℚ ℚ) y) := by
  rw [note, note, pitch_tmul, one_mul, one_mul]

lemma pitch_note_symm (hf : IsPolarization f) (x y) :
    pitch A f (note A x) (note A y) = pitch A f (note A y) (note A x) := by
  rw [pitch_note, pitch_note, IsPolarization.height_symm _ hf]

lemma strum_apply (x y) :
    strum A f x y = tateBasis.symm (A.weilVC little (f.onVpC little x) y) := rfl

lemma strum_skew (hf : IsPolarization f) (x y) :
    strum A f x y = -strum A f y x := by
  rw [strum_apply, strum_apply, hf.weilVC_skew little, map_neg]

private lemma perfect (hf : IsPolarization f) [IsIso f] : (strum A f).Nondegenerate := by
  have left (x) (h : ∀ y, strum A f x y = 0) : x = 0 := by
    have zero : f.onVpC little x = 0 := by
      apply (A.bijective_weilVC little).1
      rw [map_zero]
      refine LinearMap.ext fun y => ?_
      apply tateBasis.symm.injective
      rw [← strum_apply, h, LinearMap.zero_apply, map_zero]
    have hx := congrArg (fun v => (inv f).onVpC little v) zero
    rw [← LinearMap.comp_apply, ← GS.onVpC_comp, IsIso.hom_inv_id, GS.onVpC_id,
      LinearMap.id_apply, map_zero] at hx
    exact hx
  exact ⟨left, fun y h => left y (fun x => by rw [strum_skew _ _ hf, h, neg_zero])⟩

private lemma strum_adj (hf : IsPolarization f) (u v : A.Hom A)
    (e : v ≫ f = f ≫ dualHom u) (x y) :
    strum A f (u.onVpC little x) y = strum A f x (v.onVpC little y) := by
  rw [strum_skew A f hf, strum_skew A f hf x, strum_apply, strum_apply,
    A.weilVC_adj little u, ← LinearMap.comp_apply _ _ y, ← GS.onVpC_comp, ← e,
    GS.onVpC_comp, LinearMap.comp_apply]

lemma key_tmul {B : AV ℚ} (u : A.Hom B) (a : ℂ) (x) :
    key A u (a ⊗ₜ x) = a ⊗ₜ u.app (algebraMap ℚ ℚ) x := rfl

private lemma pitch_adj (u v : A.Hom A)
    (e : v ≫ f = f ≫ dualHom u) (x y) :
    pitch A f (key A u x) y = pitch A f x (key A v y) := by
  induction x using _root_.TensorProduct.inductionOn with
  | add _ _ h k => simp only [map_add, LinearMap.add_apply, h, k]
  | tmul =>
    induction y using _root_.TensorProduct.inductionOn with
    | add _ _ h k => simp only [map_add, h, k]
    | tmul b y =>
      have eq : f.app (algebraMap ℚ ℚ) (v.app _ y) = (dualHom u).app _ (f.app _ y) :=
        congr($(e).app _ y)
      rw [key_tmul, key_tmul, pitch_tmul, pitch_tmul, height_adj, eq]

attribute [local instance] AV.fg

lemma repertoire (hf : IsPolarization f) [IsIso f]
    (T : Submodule ℂ (Notes A →ₗ[ℂ] V A))
    (stable : ∀ g t, t ∈ T → ρV A g ∘ₗ t ∈ T)
    (sep : ∀ x, (∀ t ∈ T, t x = 0) → x = 0)
    (naturality : ∀ (u : A.Hom A), ∀ t ∈ T, ∀ x, t (key A u x) = u.onVpC little (t x)) :
    ∃ (n : ℕ) (s t : Fin n → T), ∀ x y,
      pitch A f x y = ∑ i, strum A f ((s i).val x) ((t i).val y) := by
  refine Law.post_pair (ρV A) T (A.ρVC_isSemisimple little) stable sep _ _
    (perfect A f hf) ?_
  intro d hd
  obtain ⟨w, hw⟩ := (A.vpcHom_bijective A.toGS little).2 (.ofLinearMap d hd)
  have eq : d = (A.vpcHom A.toGS little w).toLinearMap := by rw [hw]; rfl
  rw [eq]
  clear eq hw hd d
  induction w using _root_.TensorProduct.inductionOn with
  | add _ _ ih jh =>
    obtain ⟨d, D, d', h, h₁, h₂, h₃, h₄⟩ := ih
    obtain ⟨e, E, e', k, k₁, k₂, k₃, k₄⟩ := jh
    rw [map_add]
    refine ⟨d+e, D+E, d'+e', ?_, ?_, ?_, ?_, ?_⟩
    · simp [h, k]
    · intro t ht x
      rw [LinearMap.add_apply, map_add, h₁ t ht, k₁ t ht]
      rfl
    · intro t ht x
      rw [LinearMap.add_apply, map_add, h₂ t ht, k₂ t ht]
      rfl
    · intro x y
      rw [LinearMap.add_apply, map_add, ← h₃, ← k₃, ← LinearMap.add_apply,
        ← map_add (strum A f)]
      rfl
    · simp [h₄, k₄]
  | tmul a u =>
    let v : A.Hom A := f ≫ dualHom u ≫ inv f
    have e : v ≫ f = f ≫ dualHom u := by simp [v]
    rw [GS.vpcHom_tmul]
    refine ⟨a • key A u, a • v.onVpC little, a • key A v, ?_, ?_, ?_, ?_, ?_⟩
    · intro g x
      rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul, ρV, GS.onVpC_intertwines]
    · intro t ht x
      rw [LinearMap.smul_apply, map_smul, naturality u t ht, LinearMap.smul_apply]
    · intro t ht x
      rw [LinearMap.smul_apply, map_smul, naturality v t ht, LinearMap.smul_apply]
    · simp [strum_adj A f hf u v e]
    · simp [pitch_adj A f u v e]

section blocks
open scoped MonoidAlgebra

variable {ι : Type} [Finite ι]
local notation "D" => ℂ[GalAbs ℚ]

-- Projectors in the group algebra onto disjoint families of Tate constituents
private lemma no_off (B : AV ℚ) (h : Subsingleton (A.Hom B))
    (e : (ρV A).asModule →ₗ[D] (ρV B).asModule) : e = 0 := by
  have he (g x) :
      e.restrictScalars ℂ (ρV A g x) = ρV B g (e.restrictScalars ℂ x) := by
    rw [← (ρV A).asAlgebraHom_of, ← (ρV B).asAlgebraHom_of]
    exact e.map_smul (MonoidAlgebra.of ℂ _ g) x
  obtain ⟨w, hw⟩ := (A.vpcHom_bijective B.toGS little).2 (.ofLinearMap _ he)
  rw [Subsingleton.elim w 0, map_zero] at hw
  exact LinearMap.ext fun x => DFunLike.congr_fun hw.symm x

private lemma selector (X : ι → AV ℚ)
    (h : Pairwise fun i j => Subsingleton ((X i).Hom (X j)))
    (c : ι → ℂ) :
    ∃ a : D, ∀ i x, (ρV (X i)).asAlgebraHom a x = c i • x := by
  classical
  let := Fintype.ofFinite ι
  let Y i := (ρV (X i)).asModule
  let Z := ∀ i, Y i
  let d : Module.End ℂ Z := .pi fun i => c i • LinearMap.proj i
  have comm (e : Module.End D Z) (z : Z) : d (e z) = e (d z) := by
    funext i
    change c i • e z i = e (d z) i
    have diag (x : Z) : e x i = e (Pi.single i (x i)) i := by
      conv => lhs; rw [← Finset.univ_sum_single x, map_sum, Finset.sum_apply]
      refine Finset.sum_eq_single_of_mem _ (Finset.mem_univ i) fun j _ hj => ?_
      exact DFunLike.congr_fun (no_off _ _ (h hj)
        (LinearMap.proj i ∘ₗ e ∘ₗ LinearMap.single D Y j)) (x j)
    rw [diag z, diag (d z)]
    change _ = e (Pi.single i (c i • z i)) i
    rw [Pi.single_smul, e.map_smul_of_tower]
    rfl
  have : ∀ i, IsSemisimpleModule D (Y i) := fun i =>
    ((ρV (X i)).isSemisimpleRepresentation_iff_isSemisimpleModule_asModule).mp
      ((X i).ρVC_isSemisimple little)
  have : Module.Finite (Module.End D Z) Z := .of_restrictScalars_finite ℂ _ _
  obtain ⟨a, ha⟩ := Module.Finite.toModuleEnd_moduleEnd_surjective
    (show Module.End (Module.End D Z) Z from { d with map_smul' := comm })
  refine ⟨a, fun i x => ?_⟩
  let z : Z := Pi.single i x
  have hz : (ρV (X i)).asAlgebraHom a (z i) = c i • z i :=
    congrFun (DFunLike.congr_fun ha z) i
  rwa [show z i = x from Pi.single_eq_same ..] at hz

lemma isolate (X : ι → AV ℚ)
    (h : Pairwise fun i j => Subsingleton ((X i).Hom (X j)))
    {L : Type*} [AddCommMonoid L] [Module ℂ L]
    (r : ∀ i, L →ₗ[ℂ] Notes (X i) →ₗ[ℂ] V (X i))
    (hr : ∀ g t, ∃ s, ∀ i x, r i s x = ρV (X i) g (r i t x))
    (i : ι) (u : Notes (X i) →ₗ[ℂ] V (X i)) (hu : u ∈ (r i).range) :
    ∃ t, r i t = u ∧ ∀ j, j ≠ i → r j t = 0 := by
  classical
  obtain ⟨t, rfl⟩ := hu
  have orbit (a : D) : ∃ s, ∀ j x, r j s x = (ρV (X j)).asAlgebraHom a (r j t x) := by
    induction a using MonoidAlgebra.induction_on with
    | of g => simp only [Representation.asAlgebraHom_of]; exact hr g t
    | add _ _ ih jh =>
      obtain ⟨s, hs⟩ := ih; obtain ⟨z, hz⟩ := jh
      exact ⟨s + z, by simp [hs, hz]⟩
    | smul c _ ih =>
      obtain ⟨s, hs⟩ := ih
      exact ⟨c • s, by simp [hs]⟩
  obtain ⟨a, ha⟩ := selector X h (fun j => if j = i then 1 else 0)
  obtain ⟨s, hs⟩ := orbit a
  exact ⟨s, LinearMap.ext fun x => by simp [hs, ha],
    fun j hj => LinearMap.ext fun x => by simp [hs, ha, hj]⟩

end blocks

/-! ### Kummer injection -/

def pack : A.Tp little →+ V A :=
  (TensorProduct.mk ℚ_[little] ℂ (A.Vp little) 1).toAddMonoidHom.comp
    (TensorProduct.mk ℤ_[little] ℚ_[little] _ 1).toAddMonoidHom

lemma pack_rho (g y) : pack A (A.ρT little g y) = ρV A g (pack A y) := rfl

variable {ι : Type} [Fintype ι]
  {P : ι → A.pts ℚ} {z : ι → GalAbs ℚ → A.Tp little}

open CRep
local notation "O" => ℤ_[little]
local notation "D" => ℚ_[little]

private lemma level_inj (hb : IsMWBasis P) (a : ι → O)
    (h : ∑ i, a i • A.kummer little (P i) = 0) (j : ι) : a j = 0 := by
  have h' : ∑ i, a i • PadicCompletion.of little (P i) = 0 := by
    apply A.kummerCompletion_injective little
    simpa only [map_sum, map_smul, GS.kummerCompletion_of, map_zero] using h
  classical
  let proj : A.pts ℚ →+ (ι → ℤ) :=
    (hb.basis.equivFun.toAddEquiv.toAddMonoidHom).comp (Submodule.torsion ℤ _).mkQ.toAddMonoidHom
  have proj_eq (i) : proj (P i) = Pi.single i 1 := by
    change hb.basis.equivFun ((Submodule.torsion ℤ _).mkQ (P i)) = _
    rw [← hb.basis_apply]
    ext; simp [Basis.equivFun_self, Pi.single_apply, eq_comm]
  replace h' := congrArg (PadicCompletion.map little proj) h'
  simp only [map_sum, map_smul, PadicCompletion.map_of, proj_eq,
    ← PadicCompletion.piIntEquiv_single, map_zero] at h'
  simp only [← map_smul, ← map_sum, EmbeddingLike.map_eq_zero_iff] at h'
  simpa [Finset.sum_apply, Pi.single_apply] using congrFun h' j

private lemma integral_inj (hb : IsMWBasis P)
    (hz : ∀ i, A.IsKummer little (P i) (z i)) (a : ι → O)
    (h : ∃ v, ∀ g, ∑ i, a i • ((1 : D) ⊗ₜ[O] z i g) = A.ρV little g v - v)
    (j : ι) : a j = 0 := by
  choose c hc hp using fun i => (A.isKummer_iff ..).mp (hz i)
  have q := ((A.TpRep little).rational_coboundary_iff (∑ i, a i • c i)).mp
  obtain ⟨n, hn⟩ := q (h.imp fun v hv g => by
    refine Eq.trans ?_ (hv g)
    -- evaluate cocycle
    let e : (A.TpRep little).Z1 →ₗ[O] A.TpRep little :=
      ⟨⟨fun z => z g, fun _ _ => rfl⟩, fun _ _ => rfl⟩
    change (A.TpRep little).intoQp (e _) = _
    simp only [map_sum, map_smul, ← hc]
    rfl)
  simp only [map_sum, map_smul, ← hp, Finset.smul_sum, ← smul_assoc] at hn
  have eq := level_inj A hb _ hn j
  exact (smul_eq_zero.mp eq).resolve_left (pow_ne_zero _ little.prop.ne_zero)

private lemma rational_inj (hb : IsMWBasis P)
    (hz : ∀ i, A.IsKummer little (P i) (z i)) (a : ι → D)
    (h : ∃ v, ∀ g, ∑ i, a i • ((1 : D) ⊗ₜ[O] z i g) = A.ρV little g v - v)
    (j : ι) : a j = 0 := by
  obtain ⟨v, hv⟩ := h
  obtain ⟨b, h⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors O) a
  choose c hc using h
  simp only [Algebra.smul_def] at hc
  have cj : c j = 0 := by
    refine integral_inj A hb hz c ⟨algebraMap O D b • v, fun g => ?_⟩ j
    rw [map_smul, ← smul_sub, ← hv, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_smul, ← hc, IsScalarTower.algebraMap_smul]
  apply (smul_eq_zero.mp _).resolve_left (nonZeroDivisors.ne_zero b.property)
  rw [Algebra.smul_def, ← hc, cj, map_zero]

/-- Kummer injectivity: the complex cocycles on a MW basis are independent modulo
coboundaries. -/
theorem record (hb : IsMWBasis P)
    (hz : ∀ i, A.IsKummer little (P i) (z i)) (a : ι → ℂ)
    (h : ∃ v, ∀ g, ∑ i, a i • pack A (z i g) = ρV A g v - v)
    (j : ι) : a j = 0 := by
  obtain ⟨v, hv⟩ := h
  suffices s : ∀ d : Module.Dual D ℂ, d (a j) = 0 by
    let b := Module.Free.chooseBasis D ℂ
    exact b.repr.injective (by ext i; rw [map_zero]; exact s (b.coord i))
  intro d
  let e := (TensorProduct.lid D (A.Vp little)).toLinearMap ∘ₗ d.rTensor (A.Vp little)
  have et (x y) : e (x ⊗ₜ y) = d x • y := rfl
  refine rational_inj A hb hz (fun i => d (a i)) ⟨e v, fun g => ?_⟩ j
  have comm (w : V A) : e (ρV A g w) = A.ρV little g (e w) := by
    induction w using _root_.TensorProduct.inductionOn with
    | add _ _ h k => simp only [map_add, h, k]
    | tmul x y =>
      rw [ρV, GS.ρVC_tmul, et, et, map_smul]
  rw [← comm, ← map_sub, ← hv, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change _ = e (a i • ((1 : ℂ) ⊗ₜ _))
  symm
  rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, et]
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Concord
