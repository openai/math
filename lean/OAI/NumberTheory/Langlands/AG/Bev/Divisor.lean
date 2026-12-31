module

public import OAI.NumberTheory.Langlands.AG.Bev.Geometry
public import OAI.NumberTheory.Langlands.AG.Chern
public import OAI.NumberTheory.Langlands.AG.QPCycle
public import OAI.NumberTheory.Langlands.AG.QPPush
public import OAI.NumberTheory.Langlands.AG.LineCycle
import OAI.NumberTheory.Langlands.AG.QC.Abelian
import OAI.NumberTheory.Langlands.AG.QC.LocalTest
import OAI.NumberTheory.Langlands.AG.QC.QCLocus
import OAI.NumberTheory.Langlands.AG.QC.Line.Eval
import OAI.NumberTheory.Langlands.AG.UniversallyClosed
import OAI.NumberTheory.Langlands.AG.Spectral
import OAI.NumberTheory.Langlands.AG.QIdeal.Defines.DefinedRange
import OAI.NumberTheory.Langlands.AG.ExactAPI
import OAI.RingTheory.Langlands.IsRegularLocalRing.Local

/-! Smooth divisor formula for Chow groups.
The equality of coefficients uses lengths of structure sheaves. -/

namespace OAI.NumberTheory.Langlands.AG.Bev

open RingTheory.Langlands

open _root_.CategoryTheory CategoryTheory.Limits Space QC

variable {k : Type} [Field k] {B E : Space k} [QP B] [QP E]
  {L : Line B} {χ : L.sheaf ⟶ unit B} {j : E ⟶ B} {d : ℕ}

private lemma mono_stalk {M N : QC B} {g : M ⟶ N}
    (h : ∀ x, Function.Injective (g.app (stalkPoint x))) : Mono g := by
  constructor
  intro P a b w
  apply hom_ext_local
  intro A _ s v
  let x := point s (IsLocalRing.closedPoint A)
  have le (p) : point s p ≤ x :=
    ((PrimeSpectrum.le_iff_specializes ..).mp
      (show p ≤ IsLocalRing.closedPoint A from IsLocalRing.le_maximalIdeal p.isPrime.ne_top)).map
      (continuous_point s)
  induction v using (P.isBC _ (map_stalkLift x s le)).inductionOn with
  | mem u =>
    rw [QC.mapL_apply, a.naturality, b.naturality]
    exact congrArg _ (h x (congrArg (fun f => f.app (stalkPoint x) u) w))
  | add _ _ h₁ h₂ => rw [a.app_add, b.app_add, h₁, h₂]
  | smul _ _ ih => rw [a.app_smul, b.app_smul, ih]

private lemma divisor_mono (h : (imageIdeal χ).Defines j)
    (hb : Clean B (d+1)) (he : Clean E d) : Mono χ := by
  apply mono_stalk
  intro x
  have := hb.smooth.regular x
  have := IsRegularLocalRing.isDomain (stalk x)
  let s := stalkPoint x
  obtain ⟨e⟩ := Line.Frame.nonempty L s
  let f : L.sheaf.obj s →ₗ[stalk x] stalk x := χ.appL s
  have ne : f e.vec ≠ 0 := by
    intro h0
    have := pt_quasiSober B
    obtain ⟨y,hy,le⟩ := pt_exists_isMin x
    apply not_in_range he (by omega) j (hb.pure y hy)
    obtain ⟨p,rfl⟩ := (range_ptMap_ofStalk x).symm.subset le
    rw [ptMap_ofStalk, h.pt_range, QIdeal.mem_vanishing]
    rintro _ ⟨v,rfl⟩
    change f v ∈ _
    rw [← e.coeff_smul_vec v, map_smul, h0, smul_zero]
    exact zero_mem _
  intro v w hv
  change f v = f w at hv
  rw [← e.coeff_smul_vec v, ← e.coeff_smul_vec w, map_smul, map_smul] at hv
  exact e.coeff_injective (mul_right_cancel₀ ne hv)

private lemma length_quo (χ : L.sheaf ⟶ unit B) (x : B.Pt) :
    (cokernel χ).stalkLength x =
      Module.length (stalk x) ((stalk x) ⧸ (imageIdeal χ).val (stalkPoint x)) := by
  have h : Function.Exact (χ.appL (stalkPoint x)) ((cokernel.π χ).appL (stalkPoint x)) :=
    exact_cokernel_app χ (stalkPoint x)
  exact (h.linearEquivOfSurjective (surjective_cokernel_app χ (stalkPoint x))).symm.length_eq

private lemma length_alg {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (hf : Function.Surjective f) :
    Module.length R (R ⧸ RingHom.ker f) = Module.length S S := by
  let := f.toAlgebra
  let g : R →ₗ[R] S := Algebra.linearMap R S
  exact (g.quotKerEquivOfSurjective hf).length_eq.trans (Module.length_eq_of_surjective hf)

private lemma length_in (h : (imageIdeal χ).Defines j) (y : E.Pt) :
    (cokernel χ).stalkLength (ptMap j y) = (unit E).stalkLength y := by
  rw [length_quo, h.val_ker _ (stalk_pb h.closedImm y)]
  exact length_alg _ (stalk_surj h.closedImm y)

omit [QP E] in
private lemma length_out (h : (imageIdeal χ).Defines j)
    {x : B.Pt} (hx : x ∉ Set.range (ptMap j)) :
    (cokernel χ).stalkLength x = 0 := by
  have e : (imageIdeal χ).val (stalkPoint x) = ⊤ := by
    by_contra hn
    apply hx
    rw [h.pt_range, ← point_stalkPoint_closed x]
    exact IsLocalRing.le_maximalIdeal hn
  rw [length_quo, e]
  exact Module.length_eq_zero

private lemma ses (χ : L.sheaf ⟶ unit B) [Mono χ] :
    ∃ (s : L.dual.sheaf.Sec) (p : _ ⟶ cokernel χ), SEPair (s.right L.sheaf) p := by
  let s : (homObj L.bund (unit B)).Sec :=
    ⟨fun x ↦ χ.appL x, by
      intro A D x y φ h
      apply happ_ext
      intro v
      induction v using (L.bund.obj.isBC φ h).inductionOn with
      | mem m =>
        rw [QC.mapL_apply, happ_map]
        exact (χ.naturality φ h m).symm
      | add _ _ h₁ h₂ => rw [happ_add, happ_add, h₁, h₂]
      | smul _ _ ih => rw [happ_smul, happ_smul, ih]⟩
  let e : L.sheaf.tensor L.dual.sheaf ≅ unit B := tensorComm _ _ ≪≫ L.evalIso
  refine ⟨s, e.hom ≫ cokernel.π χ,
    (SEPair.cokernel χ).of_iso (.refl _) e.symm (.refl _) ?_ ?_⟩
  · exact (Iso.eq_comp_inv e).mpr (by ext; rfl)
  · exact e.inv_hom_id_assoc _

omit [QP B] in
private lemma cycle_line (L : Line B) (n : ℤ) :
    L.sheaf.cycle n = (unit B).cycle n := by
  have hl x : L.sheaf.stalkLength x = (unit B).stalkLength x :=
    (Line.Frame.nonempty L (stalkPoint x)).some.coeffL.length_eq
  have hc : L.sheaf.coeff n = (unit B).coeff n := by
    funext x
    rw [coeff, coeff, qLength, qLength, hl]
  rw [QC.cycle, QC.cycle]
  rw [hc]

public lemma Clean.ile (h : Clean B d) (x : B.Pt) : iDim x ≤ d := by
  rw [iDim, Int.ofNat_le]
  exact_mod_cast le_trans (ENat.natCast_toNat_le_self _) (h.le x)

variable [ChowBM k] [ChowModelAPI k] [QPPushAPI k]

private lemma cycle_push (h : (imageIdeal χ).Defines j) (n : ℤ) :
    Cy.push j ((unit E).cycle n) = (cokernel χ).cycle n := by
  have := h.mono
  have hj := h.closedImm.pt.injective
  have hin y : (cokernel χ).coeff n (ptMap j y) = (unit E).coeff n y := by
    rw [coeff, coeff, iDim_eq_of_dimCl (dim_mono j y), qLength, qLength, length_in h]
  have hout {x} (hx : x ∉ Set.range (ptMap j)) : (cokernel χ).coeff n x = 0 := by
    simp [coeff, qLength, length_out h hx]
  have supp : Function.support ((cokernel χ).coeff n) =
      ptMap j '' Function.support ((unit E).coeff n) := by
    ext x
    constructor
    · intro hx
      obtain ⟨y,rfl⟩ := not_not.mp (fun hn ↦ hx (hout hn))
      exact ⟨y, fun hz ↦ hx ((hin y).trans hz), rfl⟩
    · rintro ⟨y,hy,rfl⟩
      rw [Function.mem_support, hin]
      exact hy
  by_cases fe : (Function.support ((unit E).coeff n)).Finite
  · ext x
    rw [cycle_apply_of_finite (supp.symm ▸ fe.image _)]
    by_cases hr : x ∈ Set.range (ptMap j)
    · obtain ⟨y,rfl⟩ := hr
      rw [hin, Cy.push_apply hj, pushWeight_mono_qp h.closedImm.bproper,
        one_mul, cycle_apply_of_finite fe]
    rw [hout hr]
    have hs : Cy.push j ((unit E).cycle n) ∈ Cy.supported (Set.range (ptMap j)) :=
      Cy.push_supported (fun y _ ↦ ⟨y,rfl⟩) (Cy.mem_supported.mpr (Set.subset_univ _))
    by_contra hx
    exact hr (Cy.mem_supported.mp hs (Finsupp.mem_support_iff.mpr hx))
  · have fb : ¬ (Function.support ((cokernel χ).coeff n)).Finite :=
      fun h ↦ fe ((supp ▸ h).of_finite_image hj.injOn)
    rw [QC.cycle, dite_eq_right fe, map_zero, QC.cycle, dite_eq_right fb]

variable [Biv (Space k)] [Orientation k] [FlatAPI k] [ChernAPI k]
  [LineCycleAPI k] [QPFlatAPI k] [QPCycleAPI k] [FlatCyclesAPI k] [EulerAPI k]

public lemma divisor (h : (imageIdeal χ).Defines j)
    (hb : Clean B (d+1)) (he : Clean E d) :
    push j (fundamental E) = Op.eval (-c1 L) (fundamental B) := by
  have hneg : -c1 L = chern L.dual.sheaf 1 := by
    change -c1 L = c1 L.dual
    let T := Line.one B
    have e : c1 T = 0 :=
      (add_eq_right.mp ((c1_mul T T).symm.trans (c1_iso (tensorLid _))))
    exact (eq_neg_of_add_eq_zero_left
      ((c1_mul _ _).symm.trans ((c1_iso L.evalIso).trans e))).symm
  have := divisor_mono h hb he
  obtain ⟨s,p,hp⟩ := ses χ
  have hc : L.sheaf.CohOn (dimLE B ↑(d+1 : ℕ)) :=
    ⟨L.isLine.isBundle.isFinite, fun x _ ↦ hb.ile x⟩
  rw [fundamental_unit he.pure.bflat, fundamental_unit hb.pure.bflat,
    ← Cy.classMap_push h.closedImm.bproper, cycle_push h, hneg,
    ← cycle_line L, ← Cy.classMap_eCut L.dual.isLine s,
    eCut_cycle L.dual.isLine s hc hp, Nat.cast_add_one, add_sub_cancel_right]

end OAI.NumberTheory.Langlands.AG.Bev

namespace OAI.NumberTheory.Langlands.AG.Bev
open _root_.CategoryTheory Space QC

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [Orientation k]
  [ChowModelAPI k] [FlatCyclesAPI k] [QPFlatAPI k] [QPCycleAPI k]

public lemma modification {B Z C U : Space k} [QP B] [QP Z] [QP C] {c d : ℕ}
    {π : B ⟶ Z} {i : C ⟶ Z} {u : U ⟶ Z} {v : U ⟶ B}
    (hb : Clean B d) (hz : Clean Z d) (hc : Clean C c) (lt : c < d)
    (hp : BProper π) (hi : ClosedImm i) (ho : OpenImm u)
    (e : Set.range (ptMap u) = (Set.range (ptMap i))ᶜ)
    (sq : IsPullback v (𝟙 U) π u) :
    push π (fundamental B) = fundamental Z := by
  have b := hb.pure.bflat
  have z := hz.pure.bflat
  have f := ho.bsmooth.flat
  have := f.qp
  rw [fundamental_unit b, fundamental_unit z, ← Cy.classMap_push hp]
  congr 1
  let w := Cy.push π ((unit B).cycle d) - (unit Z).cycle d
  have supp : w ∈ Cy.supported (Set.range (ptMap i)) := by
    rw [← compl_compl (Set.range (ptMap i)), ← e, ← Cy.ker_pull f]
    unfold w
    rw [map_sub, Cy.pull_push sq.flip hp f, Cy.push_id,
      ← QPCycleAPI.pull_pt b, ← QPCycleAPI.pull_pt z,
      ← Cy.pull_comp b (f.base sq.flip), ← Cy.pull_comp z f]
    exact sub_self _
  have deg : w ∈ Cy.graded Z d :=
    sub_mem (Cy.push_graded hp (cycle_graded ..)) (cycle_graded ..)
  suffices w = 0 from sub_eq_zero.mp this
  ext x
  by_contra h0
  have hx : x ∈ w.support := Finsupp.mem_support_iff.mpr h0
  obtain ⟨y,rfl⟩ := Cy.mem_supported.mp supp hx
  have := hi.mono
  have h := Cy.mem_graded.mp deg _ hx
  rw [iDim_eq_of_dimCl (dim_mono i y)] at h
  exact lt.not_ge (by exact_mod_cast (h.ge.trans (hc.ile y)))

end OAI.NumberTheory.Langlands.AG.Bev
