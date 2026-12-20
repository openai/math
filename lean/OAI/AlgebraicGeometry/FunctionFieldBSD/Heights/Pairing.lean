module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.Heights.Witness
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Heights.Section
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Heights.Extension
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Heights.AbsDegree
public import OAI.AlgebraicGeometry.FunctionFieldBSD.NeronModels.Generic
import Mathlib.Algebra.Category.Grp.Injective

/-! Construction and uniqueness of the height pairing. -/

public section

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.PeriodRelations.ModularPeriods Function

namespace OAI.AlgebraicGeometry.FunctionFieldBSD

section Algebra

variable {X Y V W : Type*} [AddCommGroup X] [AddCommGroup Y]
  [AddCommGroup V] [AddCommGroup W]

private lemma baer (M : Type*) [AddCommGroup M] [Module ℚ M] : Module.Baer ℤ M := by
  let : DivisibleBy M ℤ :=
    { div := fun a n => (n : ℚ)⁻¹ • a
      div_zero := by simp
      div_cancel := by
        intro n a hn
        rw [← Int.cast_smul_eq_zsmul ℚ, smul_smul, mul_inv_cancel₀ (Int.cast_ne_zero.mpr hn), one_smul] }
  exact Module.Baer.of_divisible M

lemma extend_pairing_rat (i : X →+ V) (j : Y →+ W) (hi : Injective i) (hj : Injective j)
    (b : X →+ Y →+ ℚ) : ∃ h : V →+ W →+ ℚ, ∀ x y, h (i x) (j y) = b x y := by
  obtain ⟨g,rfl⟩ := (baer _).extension_property_addMonoidHom i hi b
  obtain ⟨h,he⟩ := (baer _).extension_property_addMonoidHom j hj g.flip
  exact ⟨h.flip, fun x y => DFunLike.congr_fun (DFunLike.congr_fun he y) (i x)⟩

end Algebra

lemma Base.noetherian (B : Base) : AlgebraicGeometry.IsNoetherian B.X := {}
attribute [local instance] Base.noetherian

variable {B : Base} {A D : AGp (Sp B.K)} {P : A.Bi D}
  {N : NeronModel B.η.hom A} {M : NeronModel B.η.hom D}
  {h : A.ratPt →+ D.ratPt →+ ℚ}

lemma HeightWitness.unique (w : HeightWitness B A D P) {h' : A.ratPt →+ D.ratPt →+ ℚ}
    (H : IsHeight B A D P h) (H' : IsHeight B A D P h') : h = h' := by
  obtain ⟨G,J,hg,hj,a,d,L,hb,hz,hw⟩ := w
  apply AddMonoidHom.ext
  intro x
  apply AddMonoidHom.ext
  intro y
  obtain ⟨m,n,hm,hn,z,e,b⟩ := hw x y
  have eq := (H G J hg hj a d L hb hz _ _ z e b).trans (H' _ _ hg hj a d L hb hz _ _ z e b).symm
  simp only [map_nsmul, AddMonoidHom.nsmul_apply] at eq
  exact nsmul_right_injective hm.ne' (nsmul_right_injective hn.ne' eq)

lemma IsHeight.sections (H : IsHeight B A D P h) {G J : AGp B.X}
    (hg : G.Good) (hj : J.Good) (a : AGp.Cart B.η.hom A G) (d : AGp.Cart B.η.hom D J)
    (L : G.Bi J) (hb : L.base a d = P) (hz : (G.prod J).origin L = 0)
    (s : Sec G (𝟙 _)) (t : Sec J (𝟙 _)) :
    h (secEval a s) (secEval d t) = B.degQ (L.eval s t) :=
  (isHeight_iff_sections h).mp H hg hj a d L hb hz s t

lemma IsHeight.swap (H : IsHeight B A D P h) : IsHeight B D A P.swap h.flip := by
  rw [isHeight_iff_sections]
  intro J G hj hg d a L hb hz y x
  have b : L.swap.base a d = P := by rw [← AGp.Bi.swap_base,hb,AGp.Bi.swap_swap]
  have z : (G.prod J).origin L.swap = 0 := (L.origin_swap).trans hz
  rw [AddMonoidHom.flip_apply, H.sections hg hj a d L.swap b z x y, AGp.Bi.eval_swap]
  rfl

namespace IdentityModel

variable (G : IdentityModel B N) (J : IdentityModel B M)

lemma multiples : ∃ n : ℕ, 0 < n ∧ ∀ x : A.ratPt, ∃ s, secEval G.cart s = n • x := by
  have := G.cokFinite
  exact ⟨(secEval G.cart).range.index,Nat.card_pos,(secEval G.cart).range.nsmul_index_mem⟩

lemma exists_extension (bi : A.IsBi D P) :
    ∃ L : G.G.Bi J.G, L.base G.cart J.cart = P ∧ G.G.IsBi J.G L := by
  obtain ⟨L,rfl,hz⟩ := P.originExtension B.π.isRegularLocalRing G.cart J.cart
    G.good.1 J.good.1 bi.origin
  exact ⟨L,rfl,bi.vertical B.π.isRegularLocalRing G.cart J.cart G.good J.good L hz⟩

include G J

lemma heightWitness (bi : A.IsBi D P) : HeightWitness B A D P := by
  obtain ⟨L,b,l⟩ := G.exists_extension J bi
  refine ⟨_,_,G.good,J.good,G.cart,J.cart,L,b,l.origin,fun x y => ?_⟩
  obtain ⟨m,hm,em⟩ := G.multiples
  obtain ⟨n,hn,en⟩ := J.multiples
  obtain ⟨s,hs⟩ := em x
  obtain ⟨t,ht⟩ := en y
  refine ⟨m,n,hm,hn,_,(s.tup t).over, (secEval_eq ..).mp ?_⟩
  rw [secEval_tup,hs,ht]

lemma isHeight_of_sections (L : G.G.Bi J.G) (b : L.base G.cart J.cart = P)
    (z : (G.G.prod J.G).origin L = 0)
    (eval : ∀ s t, h (secEval G.cart s) (secEval J.cart t) = B.degQ (L.eval s t)) :
    IsHeight B A D P h := by
  rw [isHeight_iff_sections]
  intro G' J' hg hj a d L' b' z' s t
  obtain ⟨f,hf⟩ := (G.extendHom a hg (𝟙 A)).exists
  obtain ⟨g,hg'⟩ := (J.extendHom d hj (𝟙 D)).exists
  have det := (a.prod d).detects_vertical B.π.isRegularLocalRing (hg.prod hj)
  have e : L' = L.pull f g := det.bi
    (by rw [L.pull_base hf hg', b, b', AGp.Bi.pull_id])
    (by rw [L.origin_pull, z]; exact z')
  rw [e, L.eval_pull, Base.absDeg_rat, ← eval, secEval_map hf, secEval_map hg',
    AGp.id_pt, AGp.id_pt]
  rfl

lemma height (bi : A.IsBi D P) : ∃! h, IsHeight B A D P h := by
  obtain ⟨L,b,l⟩ := G.exists_extension J bi
  let e : Sec G.G (𝟙 _) →+ Sec J.G (𝟙 _) →+ ℚ :=
    .mk' (fun s => B.degQ.comp (l.rightHom s)) (fun s s' => AddMonoidHom.ext fun t =>
      (congrArg B.degQ (l.add_left s s' t)).trans (map_add _ _ _))
  obtain ⟨h,ev⟩ := extend_pairing_rat _ _ G.injective J.injective e
  have H := G.isHeight_of_sections J L b l.origin ev
  exact ⟨h,H,fun _ h' => (G.heightWitness J bi).unique h' H⟩

end IdentityModel

lemma identityModel [Neron] [NeronIdentity] (a : A.AbVar) :
    ∃ N : NeronModel B.η.hom A, Nonempty (IdentityModel B N) := by
  obtain ⟨N⟩ := Neron.exists_model _ _ a
  exact ⟨N,NeronIdentity.nonempty _ a N⟩

end OAI.AlgebraicGeometry.FunctionFieldBSD
