module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GraphGeometry
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Hodge.Shift
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Hodge.Deligne
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Whole.Low
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Whole.Tone
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Single

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GeoTensor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Hodge.Project
import Mathlib.Analysis.Complex.Basic

/-!
# Semisimplicity via polarizations

The determinant pairing on elliptic H₁ polarizes it. On tensors the
pairing forces orthogonal splitting for any subobject. The resulting
semisimplicity extends to sums of images.
`Splits`: all stable subspaces have stable complements. Semisimplicity
in precisely this sense will suffice.
`Glints`: existence of an equivariant pairing with a positive
diagonal test, a sufficient polarization hypothesis, not itself
used to posit any extra structure. `Radiant Glints`: sums of images
of such objects.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public noncomputable section

namespace BSD.Plate.Cord

open ExtQ Function Module
open scoped TensorProduct ComplexConjugate

section
variable {G : Mesh} {X Y : Cord G}

/-- Semisimplicity: any stable submodule has an equivariant complement. -/
def Splits (X : Cord G) :=
  ∀ s, X.Stable s → ∃ t, X.Stable t ∧ ∀ v, IsCompl (s v) (t v)

/-- Sums of images. -/
def Radiant (P : Cord G → Prop) (X : Cord G) :=
  ∀ v (s : Submodule ℚ (X v)),
    (∀ Y, P Y → ∀ f, Y.Hom X f → ∀ y, f v y ∈ s) → ∀ x, x ∈ s

namespace Radiant
variable {P : Cord G → Prop}

theorem of (hx : P X) : Radiant P X :=
  fun _ _ k x => k X hx _ (hom_id X) x

theorem image (hx : Radiant P X) {f} (hf : X.Hom Y f)
    (surj : ∀ v, Surjective (f v)) : Radiant P Y := by
  intro v s k y
  obtain ⟨x, rfl⟩ := surj v y
  exact hx v (s.comap (f v)) (fun A p _ hg z => k A p _ (hf.comp hg) z) x

theorem pi {I : Type} [Finite I] {W : I → Cord G} (hw : ∀ i, Radiant P (W i)) :
    Radiant P (pi W) := by
  classical
  let := Fintype.ofFinite I
  intro v s k x
  change ∀ i, W i v at x
  rw [← Finset.univ_sum_single x]
  refine s.sum_mem fun i _ =>
    hw i v (s.comap (LinearMap.single ℚ (fun j => W j v) i))
      (fun A p _ hg z => k A p _ ((hom_single W i).comp hg) z) (x i)

theorem tensor (hx : Radiant P X) (hy : Radiant P Y)
    (t : ∀ A B, P A → P B → P (A.tensor B)) :
    Radiant P (X.tensor Y) := by
  intro v s k z
  change X v ⊗[ℚ] Y v at z
  induction z with
  | add _ _ h j => exact s.add_mem h j
  | tmul x y =>
    refine hx v (s.comap ((TensorProduct.mk ℚ _ _).flip y)) (fun A p f hf a => ?_) x
    refine hy v (s.comap (TensorProduct.mk ℚ _ _ (f v a))) (fun B q g hg b => ?_) y
    change f v a ⊗ₜ[ℚ] g v b ∈ s
    rw [← TensorProduct.map_tmul]
    exact k _ (t A B p q) _ (hf.tensor hg) (a ⊗ₜ b)

private theorem maximal (s : ∀ v, Submodule ℚ (X v)) :
    ∃ m, Maximal (fun m => X.Stable m ∧ ∀ v, Disjoint (s v) (m v)) m := by
  refine Exists.imp (fun m => And.right) (zorn_le_nonempty₀
    {m | X.Stable m ∧ ∀ v, Disjoint (s v) (m v)} ?_ _ ⟨stable_bot _, fun _ => disjoint_bot_right⟩)
  intro c sub chain d hd
  have : Nonempty c := ⟨⟨d, hd⟩⟩
  refine ⟨_, ⟨stable_iSup (fun i : c => (sub i.2).1), ?_⟩,
    fun a ha v => le_iSup (fun i : c => i.val v) (⟨a, ha⟩ : c)⟩
  intro v
  refine Submodule.disjoint_def.mpr fun x hx k => ?_
  have dir : Directed (· ≤ ·) (fun i : c => i.val v) := by
    intro i j
    obtain ⟨u, hu, e, g⟩ := chain.directedOn _ i.2 _ j.2
    exact ⟨⟨u, hu⟩, e v, g v⟩
  obtain ⟨i, hi⟩ := (Submodule.mem_iSup_of_directed _ dir).mp k
  exact Submodule.disjoint_def.mp ((sub i.2).2 v) x hx hi

theorem splits (hx : Radiant P X) (k : ∀ Y, P Y → Y.Splits) : X.Splits := by
  intro s hs
  obtain ⟨m, ⟨hm, dis⟩, mx⟩ := maximal s
  refine ⟨m, hm, fun v => ⟨dis v, codisjoint_iff_le_sup.mpr fun x _ => hx v _ ?_ x⟩⟩
  intro Y hy f hf y
  -- absorb this image by maximality
  obtain ⟨u, hu, e⟩ := k Y hy _ ((hs.sup hm).comap hf)
  have a w : Disjoint (s w) (m w ⊔ (u w).map (f w)) := by
    apply (dis w).disjoint_sup_right_of_disjoint_sup_left
    rw [Submodule.disjoint_def]
    rintro _ hx ⟨b, hb, rfl⟩
    rw [Submodule.disjoint_def.mp (e w).disjoint b hx hb, map_zero]
  have b := sup_le_iff.mp (mx ⟨hm.sup (hu.map hf), a⟩ (fun _ => le_sup_left) v)
  obtain ⟨z, hz, r, hr, rfl⟩ :=
    Submodule.mem_sup.mp ((e v).codisjoint.top_le (show y ∈ (⊤ : Submodule ℚ _) from trivial))
  rw [map_add]
  exact Submodule.add_mem _ hz (Submodule.mem_sup_right (b.2 ⟨r, hr, rfl⟩))

end Radiant

theorem Splits.section_of_surj (hx : X.Splits) {f} (hf : X.Hom Y f)
    (surj : ∀ v, Surjective (f v)) :
    ∃ g, Y.Hom X g ∧ ∀ v y, f v (g v y) = y := by
  obtain ⟨t, h, e⟩ := hx _ hf.ker
  have b v : Bijective (f v ∘ₗ (t v).subtype) := by
    refine ⟨(injective_iff_map_eq_zero _).mpr (fun x k => Subtype.ext
      (Submodule.disjoint_def.mp (e v).disjoint x k x.2)), ?_⟩
    intro y
    obtain ⟨x, rfl⟩ := surj v y
    obtain ⟨z, hz, r, hr, rfl⟩ :=
      Submodule.mem_sup.mp ((e v).codisjoint.top_le (show x ∈ (⊤ : Submodule ℚ _) from trivial))
    rw [map_add, LinearMap.mem_ker.mp hz, zero_add]
    exact ⟨⟨r, hr⟩, rfl⟩
  let u v := LinearEquiv.ofBijective _ (b v)
  have : (X.sub _ h).Over Y u := hf.comp h.subtype
  exact ⟨_, h.subtype.comp this.symm, fun v y => (u v).apply_symm_apply y⟩

end

section
variable {A D : Type} [AddCommGroup A] [Module ℚ A]
  [AddCommGroup D] [Module ℚ D]

/-- Deligne sign on the F splitting. -/
def dazzle (H : Hodge (ℂ ⊗[ℚ] A)) :=
  H.op (fun _ p => (-1)^p)

def Shiny (H : Hodge (ℂ ⊗[ℚ] A)) (f : A →ₗ[ℚ] A →ₗ[ℚ] D) :=
  ∃ (t : ℂ ⊗[ℚ] D), t ≠ 0 ∧ ∃ (I : Type) (_ : Fintype I)
    (_ : DecidableEq I) (b : Basis I ℂ (ℂ ⊗[ℚ] A)),
      ∀ i j, ext₂ ℂ f (b i) (dazzle H (changeV conj (b j))) = if i=j then t else 0

private theorem Shiny.detector {H : Hodge (ℂ ⊗[ℚ] A)} {f : A →ₗ[ℚ] A →ₗ[ℚ] D}
    (h : Shiny H f) (x) (z : ext₂ ℂ f x (dazzle H (changeV conj x)) = 0) :
    x = 0 := by
  obtain ⟨t, ht, I, _, _, b, r⟩ := h
  have e i : ext₂ ℂ f (b i) (dazzle H (changeV conj x)) = conj (b.repr x i) • t := by
    conv_lhs => rw [← b.sum_repr x]
    rw [map_sum]
    simp [r, smul_ite]
  conv_lhs at z => lhs; rw [← b.sum_repr x]
  rw [map_sum, LinearMap.sum_apply] at z
  simp only [map_smul, LinearMap.smul_apply, e, smul_smul, Complex.mul_conj,
    ← Finset.sum_smul, ← Complex.ofReal_sum] at z
  rw [smul_eq_zero, or_iff_left ht, Complex.ofReal_eq_zero,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Complex.normSq_nonneg _)] at z
  exact b.repr.injective (by ext i; simpa using z i (Finset.mem_univ _))

end

variable {R V : Type} [CommRing R] {b : V → R →+* Qbar} {X Y : Cord (Mesh.geo b)}

/-- Polarization witness. -/
def Glints (X : Cord (Mesh.geo b)) :=
  ∃ D f, X.Pair X D f ∧ ∀ v, finrank ℚ (D v) = 1 ∧ ∃ H, X.MH v H ∧ Shiny H (f v)

theorem Glints.splits (h : X.Glints) : X.Splits := by
  obtain ⟨D, f, hf, k⟩ := h
  intro s hs
  refine ⟨_, (hf.compl₂ hs.subtype).curry.ker, fun v => ?_⟩
  obtain ⟨dim, H, m, p⟩ := k v
  let g := (f v).compl₂ (s v).subtype
  have dis (x : X v) (hx : x ∈ s v) (gz : g x = 0) : x = 0 := by
    apply emb_injective ℂ
    rw [map_zero]
    apply p.detector
    have zero : s v ≤ (f v x).ker :=
      fun y hy => (show g x ⟨y, hy⟩ = 0 by rw [gz]; rfl)
    have zero' := Submodule.baseChange_mono ℂ zero
    rw [BC.bc_ker] at zero'
    rw [changeV_emb, ← arrows_bc, baseChange_emb, arrows_emb]
    apply zero'
    apply (hs.mh m).op
    exact (emb_mem ℂ).mpr hx
  have surj : Surjective (g ∘ₗ (s v).subtype) := by
    rw [← LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [finrank_linearMap, dim, mul_one])]
    exact (injective_iff_map_eq_zero _).mpr fun x gz => Subtype.ext (dis x x.2 gz)
  refine ⟨Submodule.disjoint_def.mpr dis, codisjoint_iff_le_sup.mpr fun x _ => ?_⟩
  obtain ⟨y, (hy : g y.val = _)⟩ := surj (g x)
  exact Submodule.mem_sup.mpr ⟨_, y.2, x-y, show g (x-y) = 0 by rw [map_sub, hy, sub_self],
    add_sub_cancel _ _⟩

section
variable {A B D E : Type} [AddCommGroup A] [Module ℚ A] [AddCommGroup B] [Module ℚ B]
  [AddCommGroup D] [Module ℚ D] [AddCommGroup E] [Module ℚ E]

private theorem pair_ne {x : ℂ ⊗[ℚ] D} {y : ℂ ⊗[ℚ] E}
    (hx : x ≠ 0) (hy : y ≠ 0) : pair ℂ x y ≠ 0 := by
  rw [← cross_tmul, ne_eq, EmbeddingLike.map_eq_zero_iff]
  obtain ⟨f, h⟩ := Projective.exists_dual_eq_one ℂ hx
  intro k
  exact hy (by
    simpa [h] using congrArg ((TensorProduct.lid ℂ _).toLinearMap ∘ₗ f.rTensor _) k)

variable (f : A →ₗ[ℚ] A →ₗ[ℚ] D) (g : B →ₗ[ℚ] B →ₗ[ℚ] E)

private def spin :=
  TensorProduct.curry
    (TensorProduct.map (TensorProduct.lift f) (TensorProduct.lift g) ∘ₗ
      (TensorProduct.tensorTensorTensorComm ℚ A B A B).toLinearMap)

private theorem spin_pair (x y z w) :
    ext₂ ℂ (spin f g) (pair ℂ x y) (pair ℂ z w) =
      pair ℂ (ext₂ ℂ f x z) (ext₂ ℂ g y w) := by
  induction x using induction_emb with
  | add | smul => simp [*]
  | emb =>
    induction y using induction_emb with
    | add | smul => simp [*]
    | emb =>
      rw [pair_emb]
      induction z using induction_emb with
      | add | smul => simp [*]
      | emb =>
        induction w using induction_emb with
        | add | smul => simp [*]
        | emb => simp [spin]

variable {f g} {H : Hodge (ℂ ⊗[ℚ] A)} {K : Hodge (ℂ ⊗[ℚ] B)}

private theorem Shiny.spin (sf : Shiny H f) (sg : Shiny K g)
    (h : H.Good) (k : K.Good) :
    Shiny (H.box K) (spin f g) := by
  obtain ⟨t, ht, I, _, _, a, p⟩ := sf
  obtain ⟨u, hu, J, _, _, c, q⟩ := sg
  refine ⟨_, pair_ne ht hu, I × J, inferInstance, inferInstance,
    (a.tensorProduct c).map (cross ℂ A B), ?_⟩
  have dz x y : dazzle (H.box K) (pair ℂ x y) =
      pair ℂ (dazzle H x) (dazzle K y) :=
    (H.pair_box K).op h k (h.box k) (fun _ _ _ _ => zpow_add₀ (by simp) ..) x y
  rintro ⟨i, j⟩ ⟨l, m⟩
  simp only [Basis.map_apply, Basis.tensorProduct_apply, cross_tmul,
    changeV_pair, dz, spin_pair, p, q, Prod.mk.injEq]
  by_cases i = l <;> by_cases j = m <;> simp [*]

end

theorem Glints.tensor (h : X.Glints) (k : Y.Glints) : (X.tensor Y).Glints := by
  obtain ⟨D, f, hf, s⟩ := h
  obtain ⟨E, g, hg, t⟩ := k
  refine ⟨D.tensor E, fun v => spin (f v) (g v),
    ((hf.lift.tensor hg.lift).comp (over_interchange ..)).curry, fun v => ?_⟩
  obtain ⟨d, _, m, p⟩ := s v
  obtain ⟨e, _, n, q⟩ := t v
  refine ⟨?_, _, m.tensor n, p.spin q m.good n.good⟩
  change finrank ℚ (D v ⊗[ℚ] E v) = 1
  rw [finrank_tensorProduct, d, e, mul_one]

end BSD.Plate.Cord

end

noncomputable section

namespace BSD.Plate.Cord

open ExtQ Function Module
open scoped TensorProduct ComplexConjugate

section
variable {A : Type} [AddCommGroup A] [Module ℚ A] [Module.Finite ℚ A]
  {H : Hodge (ℂ ⊗[ℚ] A)}

private theorem twins (dim : finrank ℚ A = 2)
    (h : H.Good) (c : H.Into H.swap (changeV conj)) {n : ℤ}
    (hn : Odd n) (pur : H.IsPure n) :
    ∃ (b : Basis (Fin 2) ℂ (ℂ ⊗[ℚ] A)) (z : ℂ), z ≠ 0 ∧
      dazzle H (changeV conj (b 0)) = z • b 1 ∧
      dazzle H (changeV conj (b 1)) = (-z) • b 0 := by
  have d : finrank ℂ (ℂ ⊗[ℚ] A) = 2 := finrank_baseChange.trans dim
  have live : ∃ p x, x ∈ H.I n p ∧ x ≠ 0 := by
    by_contra! dead
    have zero : ∀ x : ℂ ⊗[ℚ] A, x = 0 := by
      refine h.induction ?_ (by rintro _ _ rfl rfl; simp)
      intro m p x hx
      by_cases e : m = n
      · subst m; exact dead _ _ hx
      rwa [pur.off h e, Submodule.mem_bot] at hx
    have := (finrank_pos_iff (R:=ℂ) (M:=ℂ ⊗[ℚ] A)).mp (by omega)
    obtain ⟨x, hx⟩ := exists_ne (0 : ℂ ⊗[ℚ] A)
    exact hx (zero x)
  obtain ⟨p, x, hx, nx⟩ := live
  let y := changeV conj x
  have hy : y ∈ H.I n (n-p) := by
    rw [pur.piece h.toRegular] at hx ⊢
    rw [sub_sub_cancel]
    exact ⟨c.g _ hx.2, c.f _ hx.1⟩
  have yx : changeV conj y = x := by
    suffices ∀ w : ℂ ⊗[ℚ] A, changeV conj (changeV conj w) = w from this x
    intro w
    induction w with
    | add | tmul => simp [*]
  let z : ℂ := (-1)^(n-p)
  have nz : z ≠ 0 := zpow_ne_zero _ (by simp)
  have dy : dazzle H y = z • y := h.on_piece (fun _ p => (-1)^p) hy
  have dx : dazzle H x = (-z) • x := by
    rw [dazzle, h.on_piece _ hx]
    have : (-1 : ℂ)^p = -z := by
      rw [show p = n-(n-p) by omega, zpow_sub₀ (by simp), hn.neg_one_zpow]
      simp [z, div_eq_mul_inv, ← inv_zpow]
    rw [this]
  have li : LinearIndependent ℂ ![x, y] := by
    rw [linearIndependent_fin2]
    refine ⟨fun (e : y = 0) => nx (by rw [← yx, e, map_zero]), ?_⟩
    intro a (e : a • y = x)
    have : dazzle H x = z • x := by rw [← e, map_smul, dy, smul_comm]
    exact nz (neg_eq_self.mp (smul_left_injective ℂ nx (dx.symm.trans this)))
  refine ⟨Basis.mk li (li.span_eq_top_of_card_eq_finrank (by simp [d])).ge, z, nz, ?_, ?_⟩
  · simpa using dy
  · simpa [yx] using dx

variable {D : Type} [AddCommGroup D] [Module ℚ D]

private theorem shines (dim : finrank ℚ A = 2)
    (h : H.Good) (c : H.Into H.swap (changeV conj)) {n : ℤ}
    (hn : Odd n) (pur : H.IsPure n)
    (p : A ⊗[ℚ] A →ₗ[ℚ] D) (s : Surjective p)
    (g : D →ₗ[ℚ] (A ⊗[ℚ] A)) (i : Injective g)
    (eq : g ∘ₗ p = LinearMap.id - (TensorProduct.comm ℚ A A).toLinearMap) :
    finrank ℚ D = 1 ∧ Shiny H (TensorProduct.curry p) := by
  obtain ⟨b, z, nz, a, k⟩ := twins dim h c hn pur
  let w := ext₂ ℂ (TensorProduct.curry p)
  have we x y : p.baseChange ℂ (pair ℂ x y) = w x y := by
    have t : TensorProduct.lift (TensorProduct.curry p) = p := by ext; simp
    simpa only [t] using lift_pair (TensorProduct.curry p) x y
  have calcw x y :
      g.baseChange ℂ (w x y) = pair ℂ x y - pair ℂ y x := by
    rw [← we, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp, eq,
      LinearMap.baseChange_sub, LinearMap.baseChange_id, LinearMap.sub_apply,
      LinearMap.id_apply, comm_pair]
  let u := w (b 0) (b 1)
  have vu : w (b 1) (b 0) = -u := (BC.injective_bc ℂ).mpr i (by
    rw [calcw, map_neg, calcw, neg_sub])
  have zz x : w x x = 0 := (BC.injective_bc ℂ).mpr i (by rw [calcw, sub_self, map_zero])
  let bb := (b.tensorProduct b).map (cross ℂ A A)
  have nu : u ≠ 0 := by
    intro hu
    have ew : pair ℂ (b 0) (b 1) = pair ℂ (b 1) (b 0) := by
      rw [← sub_eq_zero, ← calcw]
      rw [show w _ _ = 0 from hu, map_zero]
    exact bb.injective.ne (show (0, 1) ≠ (1, 0) by decide) (by simpa [bb])
  constructor
  · suffices finrank ℂ (ℂ ⊗[ℚ] D) = 1 by rwa [finrank_baseChange] at this
    apply (finrank_eq_one_iff_of_nonzero u nu).mpr
    apply top_unique
    intro r _
    obtain ⟨v, rfl⟩ := (BC.surjective_bc ℂ).mpr s r
    rw [← bb.sum_repr v, map_sum]
    refine Submodule.sum_mem _ ?_
    rintro ⟨l, m⟩ -
    rw [map_smul]
    apply Submodule.smul_mem
    rw [Basis.map_apply, Basis.tensorProduct_apply, cross_tmul, we]
    have self : w (b 0) (b 1) ∈ ℂ ∙ u := Submodule.mem_span_singleton_self _
    fin_cases l <;> fin_cases m <;> simp [zz, vu, self]
  · refine ⟨z • u, smul_ne_zero nz nu, _, inferInstance, inferInstance, b, ?_⟩
    intro l m
    change w _ _ = _
    fin_cases l <;> fin_cases m <;> simp [a, k, zz, vu, u]

end

/-- The determinant argument for any odd rank two pure type(s). -/
public theorem glints_of_twins {R V : Type} [CommRing R] {b : V → R →+* Qbar}
    (X : Cord (Mesh.geo b))
    (dim : ∀ v, finrank ℚ (X v) = 2)
    (pure : ∀ v, ∃ H, X.MH v H ∧ H.Into H.swap (changeV conj) ∧ ∃ n, Odd n ∧ H.IsPure n) :
    X.Glints := by
  have minus := (hom_id (X.tensor X)).sub (over_comm X X)
  refine ⟨_, _, minus.rangeRestrict.curry, fun v => ?_⟩
  obtain ⟨H, m, c, n, h, k⟩ := pure v
  let f := LinearMap.id - (TensorProduct.comm ℚ (X v) (X v)).toLinearMap
  obtain ⟨d, p⟩ := shines (dim v) m.good c h k
    f.rangeRestrict f.surjective_rangeRestrict
    f.range.subtype f.range.subtype_injective rfl
  exact ⟨d, _, m, p⟩

open Common P6.PathMark

variable (E : EC ℚ)

public theorem elliptic_glints (m : ℕ) :
    Glints ((E.qp.cordOne.twist m).algRes) := by
  refine glints_of_twins _ (fun _ => Whole.dim E m) fun _ =>
    ⟨_, (Whole.honest E m).mh.restrict .., (Whole.honest E m).bar, _,
      ⟨-m, by omega⟩, Whole.pureH E m⟩

variable (a : ℚ →+* Qbar)
local notation "X" => E.qp.cordOne
local notation "Y" => QP.cordN (E.qp.bc a) placeAlg 1

private theorem bridge : ∃ e, (X).algRes.Over Y e :=
  ⟨_, E.qp.cordN_toQ a placeAlg 1⟩

public theorem radiant_cohandle : Radiant Glints Y := by
  obtain ⟨e, h⟩ := bridge E a
  exact (Radiant.of (elliptic_glints E 0)).image
    (h.comp ((over_twist_zero X).restrict _)) (fun v => (e v).surjective)

public theorem radiant_handle : Radiant Glints (Y).dual := by
  obtain ⟨e, h⟩ := bridge E a
  obtain ⟨f, hf, b⟩ := Whole.cancel E.qp E.qp_proj E.qp_dim
  let g := LinearEquiv.ofBijective f b
  have k : (X).algRes.dual.Over (((X).twist 1).algRes) (fun _ => g) :=
    hf.restrict (Mesh.toQ placeAlg)
  exact (Radiant.of (elliptic_glints E 1)).image
    (h.symm.dualMap.comp k.symm) (fun v =>
      (LinearMap.dualMap_surjective_of_injective (e v).symm.injective).comp g.symm.surjective)

end BSD.Plate.Cord

end
end OAI.NumberTheory.BirchSwinnertonDyer
