module

public import OAI.NumberTheory.BSD.RADCOM.EC.AG.Localization
public import OAI.NumberTheory.BSD.RADCOM.EC.AG.Biprod
public import OAI.NumberTheory.BSD.RADCOM.EC.AG.Exact
import Mathlib.Algebra.Algebra.Shrink
import Mathlib.RingTheory.LocalRing.RingHom.Basic

/-! # Bundles on affine spaces

Vector bundles on affines are direct summands of finite free bundles;
split monos and epis split on the nose by bundle maps. Both follow from
localization at maximal ideals, where there is a universal point.
 -/

@[expose] public section
set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.AG

open CategoryTheory

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
variable {X Y Z : Space A}

open Space

variable {m n p : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
  [Fintype p] [DecidableEq p]

namespace Bundle

section invert

variable (M : Submonoid X.Reg)

private def denominators [Small.{0} M] : Denoms X (Shrink.{0} M) where
  L _ := 0
  s := X.Reg.val.toMonoidHom.comp (M.subtype.comp Shrink.mulEquiv.toMonoidHom)
  mul _ _ := (add_zero _).symm
  mem d := Line.mem_zero.mpr (Shrink.mulEquiv d).val.property

private lemma denominators_defines [Small.{0} M] :
    (denominators M).Defines (invert M) := by
  intro S x
  constructor
  · exact fun h d => h (Shrink.mulEquiv d).val (Shrink.mulEquiv d).property
  · intro h s hs
    obtain ⟨d,e⟩ := Shrink.mulEquiv.{0}.surjective (⟨s,hs⟩ : M)
    exact congrArg (fun a : M => IsUnit (evalReg x a.val)) e ▸ h d

lemma clear_invert (b : X.Bounded) (V : Bundle X m) (W : Bundle X n)
    {f : Matrix n m (invert M).space.Fn}
    (hf : f ∈ (V.pull (invert M).ι).hom (W.pull (invert M).ι)) :
    ∃ d ∈ M, ∃ g ∈ V.hom W,
      g.map (invert M).ι.comap = (invert M).ι.comap d.val • f := by
  have := b.small
  obtain ⟨d,g,hg,k⟩ := (denominators M).clear b (denominators_defines M) V W hf
  exact ⟨_,(Shrink.mulEquiv d).property,g,by rw [← W.twist_zero]; exact hg,k⟩

lemma equal_invert (b : X.Bounded) {V : Bundle X m} {W : Bundle X n}
    {f g : Matrix n m X.Fn} (hf : f ∈ V.hom W) (hg : g ∈ V.hom W)
    (k : f.map (invert M).ι.comap = g.map (invert M).ι.comap) :
    ∃ d ∈ M, d.val • f = d.val • g := by
  have := b.small
  obtain ⟨d,e⟩ := (denominators M).annihilate (Submodule.sub_mem _ hf hg)
    (fun x h => Matrix.ext fun i j => sub_eq_zero.mpr
      (congrArg (Fn.eval (X := (invert M).space)
        ⟨x,(denominators_defines M x).mpr h⟩) (Matrix.ext_iff.mpr k i j)))
  rw [smul_sub, sub_eq_zero] at e
  exact ⟨_,(Shrink.mulEquiv d).property,e⟩

end invert

end Bundle

namespace Space

lemma Universal.iso {R : LR A} {x : X R} (h : Universal x) (e : X ≅ Y) :
    Universal (e.hom x) := by
  intro S
  have eq : (fun g : R →ₐ[A] S => Y.mapOne g (e.hom x)) =
      (e.hom (R := S)) ∘ (fun g => X.mapOne g x) :=
    funext fun g => (e.hom.natural (.one g) (fun _ => x)).symm
  rw [eq]
  exact (bijective_hom e S).comp (h S)

lemma IsAffine.universal (h : X.IsAffine) [IsLocalRing X.Reg] :
    ∃ R, ∃ x : X R, Universal x := by
  obtain ⟨B,_,_,⟨e⟩⟩ := h
  have := (coordinates e).symm.toRingEquiv.isLocalRing
  exact ⟨_, _, (Universal.spec (.of A B)).iso e.symm⟩

lemma IsAffine.universal_at (h : X.IsAffine) (P : Ideal X.Reg) [P.IsPrime] :
    ∃ R, ∃ x : (Space.invert P.primeCompl).space R, Universal x := by
  let := (Space.invert P.primeCompl).ι.reg.toRingHom.toAlgebra
  have : IsLocalization P.primeCompl (Space.invert P.primeCompl).space.Reg :=
    h.isLocalization _
  have := IsLocalization.AtPrime.isLocalRing (Space.invert P.primeCompl).space.Reg P
  exact (h.invert _).universal

end Space

namespace Bundle

section universal

variable (V : Bundle X m) (W : Bundle X n) {R : LR A} {x : X R} (h : Universal x)

include h

lemma hom_eval_bijective :
    Function.Bijective (fun f : V.hom W => f.val.map (Fn.eval x)) := by
  constructor
  · intro f g k
    refine Subtype.ext (Mat.fn_ext ?_)
    intro S y
    obtain ⟨u,rfl⟩ := (h S).2 y
    dsimp only at k
    apply Mat.cancel_right (V.unit (.one u x))
    rw [mapOne_hom f.property, mapOne_hom g.property, k]
  · intro M
    obtain ⟨e,he⟩ := h.ff V
    obtain ⟨s,k⟩ := (W.free_eval_bijective h).2 (M * e.map (Fn.eval x))
    dsimp only at k
    refine ⟨⟨_,mul_mem s.property he.inv_mem⟩, ?_⟩
    change (s.val * e⁻¹).map _ = _
    rw [Matrix.map_mul, k, Matrix.mul_assoc, ← Matrix.map_mul, he.mul_inv,
      Mat.map_one, Matrix.mul_one]

variable {V W}

lemma universal_right_inverse {f : Matrix n m X.Fn} (hf : f ∈ V.hom W)
    (e : Mat.SplitEpi f) : ∃ g ∈ W.hom V, f*g=1 := by
  obtain ⟨s,hs⟩ := e.map (Fn.eval x)
  obtain ⟨g,rfl⟩ := (W.hom_eval_bijective V h).2 s
  have k : (⟨_,mul_mem hf g.property⟩ : W.hom W) = ⟨1,W.one_mem⟩ := by
    apply (W.hom_eval_bijective W h).1
    change (f*g.val).map _ = (1 : Matrix n n _).map _
    rw [Matrix.map_mul, hs, Mat.map_one]
  exact ⟨_,g.property,congrArg Subtype.val k⟩

end universal

lemma reg_smul_mem {V : Bundle X m} {W : Bundle X n}
    (r : X.Reg) {f : Matrix n m X.Fn} (hf : f ∈ V.hom W) :
    r.val • f ∈ V.hom W := Submodule.smul_mem _ r hf

variable {V : Bundle X m} {W : Bundle X n} {f : Matrix n m X.Fn}

/-- If `f` has a right inverse locally at a prime, clearing denominators
gives a global right inverse up to a factor outside that prime. -/
private lemma clear_right (b : X.Bounded) (hf : f ∈ V.hom W)
    (M : Submonoid X.Reg)
    {t : Matrix m n (invert M).space.Fn}
    (ht : t ∈ (W.pull (invert M).ι).hom (V.pull (invert M).ι))
    (h : f.map (invert M).ι.comap * t = 1) :
    ∃ d ∈ M, ∃ g ∈ W.hom V, f*g=d.val • (1 : Matrix n n X.Fn) := by
  obtain ⟨d,hd,g,hg,k⟩ := clear_invert M b W V ht
  obtain ⟨a,ha,e⟩ := equal_invert M b (mul_mem hf hg) (reg_smul_mem d W.one_mem) (by
    rw [Matrix.map_mul, k, Matrix.mul_smul, h, Mat.map_smul, Mat.map_one])
  exact ⟨a*d,M.mul_mem ha hd,_,reg_smul_mem a hg, by rw [Matrix.mul_smul,e,smul_smul]; rfl⟩

lemma exists_right_inverse (a : X.IsAffine) (hf : f ∈ V.hom W)
    (e : Mat.SplitEpi f) : ∃ g ∈ W.hom V, f*g=1 := by
  let P (d : X.Reg) := ∃ g ∈ W.hom V, f*g=d.val • (1 : Matrix n n X.Fn)
  suffices P 1 by simpa [P]
  apply clear_to_one
  · exact ⟨0,(W.hom V).zero_mem,by simp⟩
  · rintro x y ⟨g,hg,eg⟩ ⟨k,hk,ek⟩
    exact ⟨g+k,(W.hom V).add_mem hg hk, by rw [Matrix.mul_add, eg, ek, ← add_smul]; rfl⟩
  · rintro x y ⟨g,hg,eg⟩
    exact ⟨_,reg_smul_mem x hg, by rw [Matrix.mul_smul, eg, smul_smul]; rfl⟩
  · intro p hp
    obtain ⟨R,z,hz⟩ := a.universal_at p
    obtain ⟨t,ht,h⟩ := universal_right_inverse hz (comap_mem (invert p.primeCompl).ι hf) (e.map _)
    obtain ⟨d,hd,k⟩ := clear_right a.bounded hf p.primeCompl ht h
    exact ⟨⟨_,hd⟩,k⟩

lemma exists_left_inverse (a : X.IsAffine) (hf : f ∈ V.hom W)
    (m' : Mat.SplitMono f) : ∃ g ∈ W.hom V, g*f=1 := by
  obtain ⟨g,hg,k⟩ := exists_right_inverse a (dual_mem hf) m'.transpose
  exact ⟨_,mem_dual.mp hg, by simpa using congrArg Matrix.transpose k⟩

lemma Γmap_surjective (a : X.IsAffine) (hf : f ∈ V.hom W) (e : Mat.SplitEpi f) :
    Function.Surjective (Γmap hf) := by
  obtain ⟨g,hg,k⟩ := exists_right_inverse a hf e
  exact fun t => ⟨Γmap hg t, Subtype.ext (by
    rw [Γmap_val, Γmap_val, ← Matrix.mul_assoc, k, Matrix.one_mul])⟩

lemma exists_split (a : X.IsAffine) (hf : f ∈ V.hom W)
    {P : Bundle X p} {g : Matrix p n X.Fn} (hg : g ∈ W.hom P)
    (h : Mat.Split f g) :
    ∃ r ∈ W.hom V, ∃ s ∈ P.hom W, r*f=1 ∧ g*s=1 ∧ f*r+s*g=1 := by
  obtain ⟨s,hs,k⟩ := exists_right_inverse a hg h.epi
  obtain ⟨r,hr,e⟩ := lift hf h ((W.hom W).sub_mem W.one_mem (mul_mem hs hg))
    (by rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, k, Matrix.one_mul, sub_self])
  refine ⟨r,hr,s,hs,h.mono.cancel ?_,k,by rw [e, sub_add_cancel]⟩
  rw [← Matrix.mul_assoc, e, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc,
    h.zero, Matrix.mul_zero, sub_zero, Matrix.mul_one]

variable (V)

/-- For every prime ideal, a pair of maps from and to the free bundle
of matching rank with composite a scalar not in the prime. -/
lemma pair_at (a : X.IsAffine) (P : Ideal X.Reg) [P.IsPrime] :
    ∃ d ∈ P.primeCompl,
      ∃ f ∈ (free X m).hom V, ∃ g ∈ V.hom (free X m),
        f*g=d.val • (1 : Matrix m m X.Fn) := by
  obtain ⟨R,z,hz⟩ := a.universal_at P
  obtain ⟨t,ht⟩ := hz.ff (V.pull (invert P.primeCompl).ι)
  obtain ⟨d,hd,f,hf,k⟩ := clear_invert P.primeCompl a.bounded (free X m) V ht.mem
  have hr : IsUnit ((invert P.primeCompl).ι.comap d.val) :=
    (Fn.isUnit_iff _).mpr (fun x => x.2 d hd)
  have h : (V.pull (invert P.primeCompl).ι).Frame
      (f.map (invert P.primeCompl).ι.comap) :=
    ⟨(comap_mem _ hf : _), by
      rw [k, Algebra.smul_def]; exact (hr.map _).mul ht.unit⟩
  obtain ⟨b,hb,g,hg,e⟩ := clear_right a.bounded hf P.primeCompl h.inv_mem h.mul_inv
  exact ⟨b,hb,_,hf,_,hg,e⟩

lemma retract (a : X.IsAffine) :
    ∃ n : ℕ, ∃ f ∈ (free X (Fin n)).hom V, ∃ g ∈ V.hom (free X (Fin n)), f*g=1 := by
  let P (d : X.Reg) := ∃ (i : Type) (_ : Fintype i) (_ : DecidableEq i),
    ∃ f ∈ (free X i).hom V, ∃ g ∈ V.hom (free X i), f*g=d.val • (1 : Matrix m m X.Fn)
  suffices P 1 by
    obtain ⟨i,_,_,f,hf,g,hg,k⟩ := this
    let e := Fintype.equivFin i
    refine ⟨_, f * Mat.perm X.Fn e.symm, ?_, Mat.perm X.Fn e * g, ?_, ?_⟩
    · simpa only [reindex_free] using mul_mem hf (perm_symm_mem _ e)
    · simpa only [reindex_free] using mul_mem (perm_mem _ e) hg
    · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (Mat.perm _ e.symm), Mat.perm_symm_mul,
        Matrix.one_mul, k]; exact one_smul _ _
  apply clear_to_one
  · exact ⟨m,inferInstance,inferInstance,0,Submodule.zero_mem _,0,Submodule.zero_mem _,by simp⟩
  · rintro x y ⟨i,_,_,f,hf,g,hg,k⟩ ⟨j,_,_,f',hf',g',hg',k'⟩
    refine ⟨i ⊕ j,inferInstance,inferInstance,f.fromCols f',?_,g.fromRows g',?_,?_⟩
    · simpa only [biprod_free] using fromCols_mem hf hf'
    · simpa only [biprod_free] using fromRows_mem hg hg'
    · rw [Matrix.fromCols_mul_fromRows,k,k',← add_smul]; rfl
  · rintro x y ⟨i,_,_,f,hf,g,hg,k⟩
    exact ⟨i,inferInstance,inferInstance,_,reg_smul_mem x hf,_,hg,by rw [Matrix.smul_mul,k,smul_smul]; rfl⟩
  · intro p hp
    obtain ⟨d,hd,k⟩ := V.pair_at a p
    exact ⟨⟨d,hd⟩,m,inferInstance,inferInstance,k⟩

lemma dual_family (a : X.IsAffine) :
    ∃ (n : ℕ) (s : Fin n → Matrix m Unit X.Fn) (t : Fin n → Matrix Unit m X.Fn),
      (∀ i, s i ∈ V.sects) ∧ (∀ i, t i ∈ V.hom (free X Unit)) ∧ ∑ i, s i * t i = 1 := by
  obtain ⟨n,f,hf,g,hg,k⟩ := V.retract a
  exact ⟨_,_,_,mem_from_free_iff_col.mp hf, mem_to_free_iff_row.mp hg,
    (Mat.sum_col_mul_row f g).trans k⟩

end Bundle

lemma Space.IsAffine.dual_line (h : X.IsAffine) (L : Line X) :
    ∃ (n : ℕ) (s : Fin n → X.Fn) (t : Fin n → X.Fn),
      (∀ i, s i ∈ L.sects) ∧ (∀ i, t i ∈ (-L).sects) ∧ ∑ i, s i * t i = 1 := by
  obtain ⟨n,s,t,hs,ht,k⟩ := L.bundle.dual_family h
  refine ⟨n,fun i => s i () (), fun i => t i () (), fun i => L.mem_bundle_sects.mp (hs i),
    fun i => ?_, ?_⟩
  · simpa only [zero_sub] using (L.mem_bundle_hom 0).mp (ht i)
  · simpa [Matrix.sum_apply, Matrix.mul_apply] using Matrix.ext_iff.mpr k () ()

end OAI.NumberTheory.BSD.RADCOM.AG
