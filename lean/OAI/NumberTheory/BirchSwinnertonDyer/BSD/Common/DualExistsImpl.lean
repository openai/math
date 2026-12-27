module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.DualViaQuotient
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.WeilScheme
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Cartier

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open CategoryTheory AlgebraicGeometry GS

/-!
## Biduality

Let P be our complete biextension on A,B, with symmetric isogeny
u from A to B. By faithfulness and the Weil character formula we
have an injection from B[n] to characters of A[n]. Thus (by comparing
orders via the isogeny) the Weil pairing is perfect on all torsion.

Now let v from A to the dual of B classify P.flip. By symmetry,
its kernel is killed by u. But perfection and adjointness of Weil
pairings force v injective on all torsion. So v has trivial kernel;
by dimension an isomorphism.
-/

variable {K F : Type} [Field K] [Field F] {S : Type} [CommRing S]
variable {A B C : AV K}
variable {P : Biext A.toGS B.toGS}
variable {u : A.Hom B} {n : ℕ}

namespace AV

lemma finOrder_tors_isogenous (i : u.IsFiniteIsogeny) (hn : 0 < n) :
    (A.tors n).finOrder = (B.tors n).finOrder := by
  have := A.integral_space
  have := B.integral_space
  have := i.finiteFree
  apply Nat.eq_of_mul_eq_mul_right (finOrder_pos (ker u))
  rw [mul_comm (B.tors n).finOrder]
  rw [tors,tors,← (A.times_finite _ hn).finOrder_comp i,← i.finOrder_comp (B.times_finite _ hn)]
  simp

lemma dim_eq_isogenous (i : u.IsFiniteIsogeny) : A.dim = B.dim :=
  have := A.integral_space
  have := B.integral_space
  i.dim_eq

lemma isIso_of_mono_dim_le [Mono u] (h : B.dim ≤ A.dim) : IsIso u := by
  have := closedImmersion_of_mono u
  have i : u.IsFiniteIsogeny := .of_finite inferInstance h
  exact GS.FpqcEpi.isIso_of_mono u i.exact.fpqcEpi

lemma finite_tors_aux (A : AV K) (hn : 0 < n) : (A.tors n).FiniteFree :=
  (A.times_finite n hn).finiteFree

end AV

namespace Biext

lemma Faithful.weil_injective (h : P.Faithful) (hn : 0 < n) (f : K →+* S) :
    Function.Injective ((P.weilPair n).flip.char f) := by
  have ex : FpqcExact ((A.toGS.bc f).torsι n) (n • 𝟙 _) :=
    ((A.times_finite n hn).bc f).exact
  intro x y e
  apply Subtype.ext
  exact h.inj f ((P.weil_class x ex).symm.trans
    ((congrArg ex.charClass e).trans (P.weil_class y ex)))

lemma Faithful.weil_perfect (h : P.Faithful) (i : u.IsFiniteIsogeny) (hn : 0 < n) :
    (P.weilPair n).Perfect := by
  have := A.finite_tors_aux hn
  have := B.finite_tors_aux hn
  exact Bichar.Perfect.flip
    (Bichar.perfect_of_injective (h.weil_injective hn) (AV.finOrder_tors_isogenous i hn).le)

lemma mono_of_symmetric
    (h : P.Faithful) (i : u.IsFiniteIsogeny)
    (symm : P.IsAdjoint P.flip u u)
    {Q : Biext B.toGS C.toGS} {v : A.Hom C}
    (adj : Q.IsAdjoint P.flip (𝟙 _) v) : Mono v := by
  have := i.finiteFree
  rw [mono_iff_app]
  intro S _ f
  apply (injective_iff_map_eq_zero _).mpr
  intro x e
  have kernel : u.app f x = 0 := by
    apply h.inj f
    rw [map_zero,symm.clPt,← adj.clPt_id,e,map_zero,map_zero]
  let n := (ker u).finOrder
  have hn : 0 < n := finOrder_pos _
  let z : (A.tors n).pt f := ⟨x,congrArg Subtype.val ((ker u).point_order f ⟨x,kernel⟩)⟩
  have hz : (torsMap n v).app f z = 0 := Subtype.ext e
  have k := Bichar.related_iff_char.mp (adj.flip.related n) f z
  rw [hz,map_zero,torsMap_id] at k
  have := A.finite_tors_aux hn
  have := B.finite_tors_aux hn
  have : z = 0 := ((h.weil_perfect i hn).represents f).injective
    (k.trans (map_zero _).symm)
  exact congrArg Subtype.val this

theorem Complete.flip_of_symmetric (h : P.Complete) (i : u.IsFiniteIsogeny)
    (symm : P.IsAdjoint P.flip u u) : P.flip.Complete := by
  obtain ⟨C,Q,w,hQ,j,_⟩ := B.exists_complete
  obtain ⟨v,adj,-⟩ := hQ.lift P.flip (𝟙 _)
  have := mono_of_symmetric h.faithful i symm adj
  have : IsIso v := AV.isIso_of_mono_dim_le
    ((AV.dim_eq_isogenous i).trans (AV.dim_eq_isogenous j)).ge
  exact hQ.of_iso adj

lemma Universal.complete (h : P.Universal) : P.Complete :=
  let ⟨_,_,_,q,_⟩ := A.exists_complete
  q.of_universal h

lemma Universal.exists_isogeny (h : P.Universal) : ∃ u : A.Hom B, u.IsFiniteIsogeny :=
  let ⟨_,_,_,q,i,_⟩ := A.exists_complete
  ⟨_,i.comp (.of_iso (Universal.compare q.universal h).hom)⟩

end Biext

namespace AV

theorem exists_dual_impl (A : AV K) :
    ∃ (B : AV K) (P : Biext A.toGS B.toGS), P.IsDuality :=
  let ⟨_,_,_,h,i,s⟩ := A.exists_complete
  ⟨_,_,h.universal,(h.flip_of_symmetric i s).universal⟩

theorem poincare_universal (A : AV K) : A.poincare.Universal := by
  obtain ⟨B,P,h⟩ := A.exists_dual_impl
  have e : ∃ p : Σ B : AV K, Biext A.toGS B.toGS, p.2.IsDuality := ⟨⟨B,P⟩,h⟩
  change (chosenDual A).2.Universal
  rw [chosenDual,_root_.dite_eq_left e]
  exact e.choose_spec.1

open Biext

theorem poincare_complete (A : AV K) : A.poincare.Complete :=
  Universal.complete A.poincare_universal

theorem dim_dual (A : AV K) : A.dual.dim = A.dim :=
  let ⟨_,i⟩ := Universal.exists_isogeny A.poincare_universal
  (dim_eq_isogenous i).symm

theorem weilPair_perfect (A : AV K) (hn : 0 < n) : (A.poincare.weilPair n).Perfect :=
  let ⟨_,i⟩ := Universal.exists_isogeny A.poincare_universal
  A.poincare_complete.faithful.weil_perfect i hn

/-! ## Polarizations -/

theorem exists_phi_polarization_impl (A : AV K)
    (L : LineBundle A.space)
    (h : (L * L.pull (-𝟙 A.toGS).space).IsAmpleClosed) :
    ∃ f : A.Hom A.dual, IsPolarization f ∧
      Nonempty ((A.poincare.diagonal f).Iso (L * L.pull (-𝟙 A.toGS).space)) ∧
      ∀ {F : Type} [Field F] (a : K →+* F) (y : A.pt a), f.app a y = 0 →
        Nonempty ((L.bc a).Iso ((L.bc a).pull ((A.bc a).translate y))) := by
  obtain ⟨Q,hQ⟩ := exists_cross L
  obtain ⟨f,t,-⟩ := A.poincare_complete.lift Q (𝟙 _)
  have eq := t.diagonal.trans hQ.diagonal
  refine ⟨f,⟨t.trans (hQ.symmetric.trans t.flip),h.of_cl_eq eq.symm⟩,LineBundle.cl_eq.mp eq,?_⟩
  intro F _ a y e
  have k := t.clPt_id y
  rw [e,map_zero] at k
  exact LineBundle.cl_eq.mp (sub_eq_zero.mp (((hQ.bc a).pointClass y).symm.trans k.symm)).symm

theorem exists_isPolarization_impl (A : AV K) :
    ∃ f : A.Hom A.dual, IsPolarization f :=
  let ⟨L,h⟩ := A.exists_veryAmple
  let ⟨f,hf,_⟩ := A.exists_phi_polarization_impl L (ample_symmetrization h.isAmpleClosed)
  ⟨f,hf⟩

lemma IsPolarization.finiteIsogeny {f : A.Hom A.dual} (h : IsPolarization f) :
    f.IsFiniteIsogeny :=
  .of_finite (A.poincare.finite_of_ample h.ample) A.dim_dual.le

theorem polarization_isIsogeny_impl {f : A.Hom A.dual} (h : IsPolarization f) :
    f.IsIsogeny := h.finiteIsogeny.isIsogeny

end AV

/-! ## Weil pairing on geometric points -/

namespace GS

open IsLocalRing

lemma char_eq_zero_of_points [IsAlgClosed K] {G : GS K} [G.FiniteFree]
    {χ : G ⟶ Gm K} (h : ∀ x, χ.app (.id K) x = 0)
    (hn : (n : K) ≠ 0) (kill : n • 𝟙 G = 0) : χ = 0 := by
  apply hom_ext_local
  intro T _ _ i x
  let r := residue T
  have k : (Gm K).map (g := r.comp i) r rfl (χ.app i x) = 0 := by
    obtain ⟨y,e⟩ := (G.map_bijective_ac (a := .id K) (r.comp i) rfl).surjective (G.map r rfl x)
    rw [← χ.naturality, ← e]
    refine (χ.naturality (f := .id K) (g := r.comp i) (r.comp i) rfl y).trans ?_
    rw [h, map_zero]
  let t : T := (Additive.toMul (χ.app i x) : Tˣ)
  have kt : residue T t = 1 := congrArg (fun z => (Additive.toMul z : (ResidueField T)ˣ).val) k
  have ht : t ^ n = 1 := by
    have hx : n • x = 0 := congrArg (fun f => f.app i x) kill
    have g : n • χ.app i x = 0 := by rw [← map_nsmul,hx,map_zero]
    exact congrArg (fun z => (Additive.toMul z : Tˣ).val) g
  have u : IsUnit (∑ j ∈ Finset.range n, t ^ j) := by
    rw [← residue_ne_zero_iff_isUnit,map_sum]
    simp only [map_pow,kt,one_pow,Finset.sum_const,Finset.card_range,nsmul_one]
    rw [← map_natCast (r.comp i)]
    exact (map_ne_zero _).mpr hn
  exact Additive.toMul.injective (Units.ext (show t = 1 from sub_eq_zero.mp
    (u.mul_right_eq_zero.mp (by rw [geom_sum_mul,ht,sub_self]))))

end GS

theorem AV.weil_nondeg_right_impl [IsAlgClosed F] (A : AV K)
    {f : K →+* F} (hn : (n : F) ≠ 0)
    {y : A.dual.pt f} (hy : n • y = 0)
    (e : ∀ x, n • x = 0 → A.weil f n x y = 1) : y = 0 := by
  have hp : 0 < n := Nat.pos_of_ne_zero (fun h => hn (by rw [h,Nat.cast_zero]))
  let z : (A.dual.tors n).pt f := ⟨y,hy⟩
  suffices z = 0 from congrArg Subtype.val this
  apply A.poincare_complete.faithful.weil_injective hp f
  rw [map_zero]
  have := (A.bc f).finite_tors_aux hp
  refine char_eq_zero_of_points (G := (A.bc f).tors n) ?_ hn (tors_killed _ _)
  intro x
  exact (Bichar.char_onBase _ _ _ _).trans
    ((A.poincare.weilVal_local (f := f) x z).trans (congrArg Additive.ofMul (e x.1 x.2)))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
