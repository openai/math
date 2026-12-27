module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Cross
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.RealizationWeilTate
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GalDescent
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SmoothExact

/-!
# Characters of Bloch torsion

A character on the n-torsion first restricts to a character on the split
torus n-torsion, yielding an integer covector modulo n. Fixing a lift m,
every division by n of the corresponding linear combination of the
classifying points gives such a character by the cross ratio.
The perfectness of the Weil pairing then shows this is bijective.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open GS

variable {ι : Type} [Fintype ι] {n : ℕ}

/-- Lift a covector to ℤ. -/
def torusWeights (m : ι → ZMod n) : ι → ℤ := fun i => (m i).val

section Character

/-! First we classify the possible restrictions. -/

variable {K L : Type} [Field K] [Field L]
variable (f : K →+* L)

lemma GS.Gm.exists_zmodEquiv [IsAlgClosed L] [NeZero (n : K)] :
    Nonempty (ZMod n ≃+ ntors ((Gm K).pt f) n) := by
  let := f.toAlgebra
  have := NeZero.of_faithfulSMul K L n
  have : NeZero n := NeZero.of_neZero_natCast K
  obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot L n
  have h : IsPrimitiveRoot (hz.isUnit (NeZero.ne n)).unit n :=
    IsPrimitiveRoot.of_map_of_injective (f := Units.coeHom _) hz Units.val_injective
  exact ⟨h.zmodEquivZPowers.trans
    (MulEquiv.toAdditive (MulEquiv.subgroupCongr h.zpowers_eq))⟩

def torusCharacter (m : ι → ZMod n) :
    ntors (ι → (Gm K).pt f) n →+ (Gm K).pt f :=
  AddMonoidHom.mk' (fun t => ∑ i, torusWeights m i • t.val i)
    (fun x y => by simp [smul_add, Finset.sum_add_distrib])

private def piNTors {X : Type} [AddCommGroup X] :
    ntors (ι → X) n ≃ (ι → ntors X n) where
  toFun x i := ⟨x.val i, congrFun (ntors.smul_val x) i⟩
  invFun x := ⟨fun i => (x i).val, ntors.mem_iff.mpr (funext fun i => ntors.smul_val (x i))⟩
  left_inv _ := rfl
  right_inv _ := rfl

lemma bijective_torusCharacter [IsAlgClosed L] [NeZero (n : K)] :
    Function.Bijective (torusCharacter (ι := ι) (n := n) f) := by
  classical
  have : NeZero n := NeZero.of_neZero_natCast K
  obtain ⟨e⟩ := Gm.exists_zmodEquiv (n := n) f
  have hi : Function.Injective (torusCharacter (ι := ι) (n := n) f) := by
    intro m m' hm
    funext i
    apply e.injective
    let t : ntors (ι → (Gm K).pt f) n :=
      ⟨Pi.single i (e 1).val, ntors.mem_iff.mpr (by rw [← Pi.single_smul, ntors.smul_val]; simp)⟩
    have hs (m : ι → ZMod n) :
        (e (m i)).val = torusCharacter f m t := by
      have : e (m i) = torusWeights m i • e 1 := by rw [← map_zsmul]; simp [torusWeights]
      simp [this, torusCharacter, t, Pi.single_apply]
    exact Subtype.ext (by rw [hs, hs, hm])
  let X := ntors (ι → (Gm K).pt f) n
  let e1 : X ≃ (ι → ZMod n) :=
    piNTors.trans (Equiv.piCongrRight (fun _ => e.symm.toEquiv))
  have : Finite X := Finite.of_equiv _ e1.symm
  obtain ⟨e2⟩ := Gm.nonempty_char_equiv (X := X) f n ntors.smul
  exact ⟨hi, (Finite.injective_iff_surjective_of_equiv (e2.trans e1).symm).mp hi⟩

end Character

variable {K L : Type} [Field K] [Field L] (f : K →+* L)
variable {G H : GS K} (P : Biext G H) (q : ι → H.pts K)

/-- Index set for Bloch characters. -/
abbrev GS.DivisionIndex (q : ι → H.pts K) (f : K →+* L) (n : ℕ) :=
  {d : (ι → ZMod n) × H.pt f // DividesPoints q n (torusWeights d.1) d.2}

namespace Biext

/-- Map to characters. -/
def blochChars (q : ι → H.pts K) (f : K →+* L) (n : ℕ) (d : DivisionIndex q f n) :
    ntors ((P.bloch q).pt f) n →+ (Gm K).pt f :=
  P.blochChar q d.property

lemma blochChars_apply (d : DivisionIndex q f n) (x) :
    P.blochChars q f n d x =
      P.blochPair q n x (torusWeights d.val.1) d.val.2 := rfl

lemma blochChars_torus (d : DivisionIndex q f n) :
    (P.blochChars q f n d).comp (ntors.map n ((P.blochIncl q).app f)) =
      torusCharacter f d.val.1 :=
  AddMonoidHom.ext fun t => P.blochPair_torus q t.val d.property

variable {f} in
lemma blochPair_translate {x : (P.bloch q).pt f} {m y z}
    (hx : n • x = 0) (hy : DividesPoints q n m y) (hz : n • z = 0) :
    P.blochPair q n x m (y + z) = P.blochPair q n x m y +
      Gm.unit.symm (P.weil f n x.base z) := by
  rw [← P.blochPair_weil q hx hz, Equiv.symm_apply_apply,
      ← P.blochPair_add_right q hx hy ((dividesPoints_zero ..).mpr hz), add_zero]

lemma exact_bloch_pt :
    Function.Exact ((P.blochIncl q).app f) ((P.blochProj q).app f) :=
  fun y => ⟨fun e => P.bloch_exists_incl q y e, by rintro ⟨x, rfl⟩; rfl⟩

lemma exact_bloch_ntors :
    Function.Exact (ntors.map n ((P.blochIncl q).app f))
        (ntors.map n ((P.blochProj q).app f)) :=
  ntors.map_exact_of_injective n _ _ (P.blochIncl_injective q f) (P.exact_bloch_pt f q)

lemma surjective_bloch_ntors [IsAlgClosed L] (n : ℕ) [NeZero n] :
    Function.Surjective (ntors.map n ((P.blochProj q).app f)) := by
  apply ntors.map_surjective_of_divisible n _ _ (P.exact_bloch_pt f q)
    (P.blochProj_surjective q f)
  intro t
  choose x hx using fun i => Gm.smul_surjective f n (t i)
  exact ⟨x, funext hx⟩

lemma injective_blochChars [IsAlgClosed L] (n : ℕ) [NeZero (n : K)]
    (h : ∀ {y : H.pt f}, n • y = 0 → (∀ x, n • x = 0 → P.weil f n x y = 1) → y = 0) :
    Function.Injective (P.blochChars q f n) := by
  have : NeZero n := NeZero.of_neZero_natCast K
  intro d d' e
  have e1 : d.val.1 = d'.val.1 := by
    apply (bijective_torusCharacter f).1
    rw [← P.blochChars_torus, ← P.blochChars_torus, e]
  refine Subtype.ext (Prod.ext e1 ?_)
  have hz : n • (d'.val.2 - d.val.2) = 0 := by
    rw [smul_sub, d.property, d'.property, e1, sub_self]
  symm
  apply sub_eq_zero.mp
  refine h hz ?_
  rintro a ha
  obtain ⟨x, hx⟩ := P.surjective_bloch_ntors f q n ⟨a, ha⟩
  replace hx : x.val.base = a := congrArg Subtype.val hx
  subst a
  have ez := P.blochPair_translate q (ntors.smul_val x) d.property hz
  rw [add_sub_cancel, ← P.blochChars_apply, e1, ← P.blochChars_apply, e,
      left_eq_add] at ez
  exact Gm.unit.symm.injective ez

end Biext

private lemma factor_char {S T U V : Type*}
    [AddCommGroup S] [AddCommGroup T] [AddCommGroup U] [AddCommGroup V]
    {u : S →+ T} {v : T →+ U} (hex : Function.Exact u v) (hs : Function.Surjective v)
    {χ χ' : T →+ V} (he : χ.comp u = χ'.comp u) :
    ∃ b : U →+ V, ∀ x, χ x = χ' x + b (v x) := by
  have h : v.ker ≤ (χ - χ').ker := by
    intro x hx
    obtain ⟨y, rfl⟩ := (hex x).mp hx
    exact sub_eq_zero.mpr (DFunLike.congr_fun he y)
  obtain ⟨r, hr⟩ := hs.hasRightInverse
  refine ⟨v.liftOfRightInverse r hr ⟨_, h⟩, fun x => ?_⟩
  rw [AddMonoidHom.liftOfRightInverse_comp_apply]
  exact (add_sub_cancel _ _).symm

namespace AV

variable (A : AV K) (q : ι → A.dual.pts K)

lemma bijective_blochChars [IsAlgClosed L] (n : ℕ) [NeZero (n : K)] :
    Function.Bijective (A.poincare.blochChars q f n) := by
  let := f.toAlgebra
  have := NeZero.of_faithfulSMul K L n
  have : NeZero n := NeZero.of_neZero_natCast K
  constructor
  · exact A.poincare.injective_blochChars f q n (A.weil_nondeg_right (NeZero.ne _))
  intro χ
  obtain ⟨m, hm⟩ := (bijective_torusCharacter f).2
    (χ.comp (ntors.map n ((A.blochIncl q).app f)))
  obtain ⟨y, hy⟩ : ∃ y : A.dual.pt f, DividesPoints q n (torusWeights m) y :=
    A.dual.surjective_nsmul f n _
  let d : DivisionIndex q f n := ⟨(m, y), hy⟩
  obtain ⟨b, hb⟩ := factor_char
    (A.poincare.exact_bloch_ntors f q) (A.poincare.surjective_bloch_ntors f q n)
    ((A.poincare.blochChars_torus f q d).trans hm).symm
  obtain ⟨z, rfl⟩ := (A.bijective_weilChar f n).2 b
  have hy' : DividesPoints q n (torusWeights m) (y + z.val) := by
    rw [DividesPoints, smul_add, ntors.smul_val, add_zero]
    exact hy
  refine ⟨⟨(m, y + z.val), hy'⟩, AddMonoidHom.ext fun x => ?_⟩
  rw [hb]
  exact A.poincare.blochPair_translate q (ntors.smul_val x) hy (ntors.smul_val z)

end AV

variable [Algebra K L]

namespace GS.DivisionIndex

def gal (d : DivisionIndex q (algebraMap K L) n) (σ : L ≃ₐ[K] L) :
    DivisionIndex q (algebraMap K L) n :=
  ⟨(d.val.1, σ • d.val.2),
    d.property.map σ.toAlgHom.toRingHom σ.toAlgHom.comp_algebraMap⟩

def IsFixed (d : DivisionIndex q (algebraMap K L) n) : Prop :=
  ∀ σ, gal q d σ = d

lemma base_iff (m : ι → ZMod n) (y : H.pts K) :
    DividesPoints q n (torusWeights m) (H.extend K L y) ↔
      n • y = ∑ i, (m i).val • q i := by
  rw [dividesPoints_iff, ← map_nsmul]
  change H.extend K L _ = H.extend K L _ ↔ _
  rw [(H.extend_injective K L).eq_iff]
  simp [torusWeights]

variable (L)

def fixedEquiv [IsGalois K L] :
    {d : (ι → ZMod n) × H.pts K // n • d.2 = ∑ i, (d.1 i).val • q i} ≃
    {d : DivisionIndex q (algebraMap K L) n // IsFixed q d} :=
  Equiv.ofBijective
    (fun d => ⟨⟨(d.val.1, H.extend K L d.val.2), (base_iff ..).mpr d.property⟩,
      fun σ => Subtype.ext (Prod.ext rfl (H.smul_extend σ _))⟩)
    (by
      constructor
      · intro a b e
        replace e := congrArg Subtype.val (congrArg Subtype.val e)
        have e₁ := congrArg Prod.fst e
        exact Subtype.ext (Prod.ext e₁
          (H.extend_injective K L (congrArg Prod.snd e)))
      · rintro ⟨⟨⟨m, y⟩, hy⟩, h⟩
        obtain ⟨x, rfl⟩ := H.gal_descend y
          (fun σ => congrArg Prod.snd (congrArg Subtype.val (h σ)))
        exact ⟨⟨(m, x), (base_iff ..).mp hy⟩, rfl⟩)

end GS.DivisionIndex

namespace Biext

lemma blochPair_gal (σ : L ≃ₐ[K] L) {x : (P.bloch q).pts L} {m} {y : H.pts L}
    (hx : n • x = 0) (hy : DividesPoints q n m y) :
    P.blochPair q n (σ • x) m (σ • y) = σ • P.blochPair q n x m y :=
  P.blochPair_map q σ.toAlgHom.toRingHom σ.toAlgHom.comp_algebraMap hx hy

lemma blochChars_gal (d : DivisionIndex q (algebraMap K L) n) (σ : L ≃ₐ[K] L)
    {x x' : ntors ((P.bloch q).pts L) n} (hx : σ • x.val = x'.val) :
    σ • P.blochChars q _ n d x = P.blochChars q _ n (DivisionIndex.gal q d σ) x' := by
  rw [blochChars_apply, blochChars_apply, ← hx]
  exact (P.blochPair_gal q σ (ntors.smul_val x) d.property).symm

end Biext

namespace AV

variable (A : AV K) (q : ι → A.dual.pts K)

lemma blochChars_fixed_iff [IsAlgClosed L] [NeZero (n : K)]
    (d : DivisionIndex q (algebraMap K L) n) :
    DivisionIndex.IsFixed q d ↔
      ∀ (σ : L ≃ₐ[K] L) x y, σ • x.val = y.val →
        σ • A.poincare.blochChars q _ n d x = A.poincare.blochChars q _ n d y := by
  constructor
  · intro h σ x y e
    rw [A.poincare.blochChars_gal q d σ e, h]
  · intro h σ
    apply (A.bijective_blochChars (algebraMap K L) q n).1
    refine AddMonoidHom.ext fun y => ?_
    let x : ntors ((A.bloch q).pts L) n :=
      ⟨σ⁻¹ • y.val, ntors.mem_iff.mpr (by rw [smul_comm, ntors.smul_val, smul_zero])⟩
    have e : σ • x.val = y.val := smul_inv_smul _ _
    rw [← A.poincare.blochChars_gal q d σ e, h σ x y e]

/-- Equivariant characters correspond to divisions defined over the base. -/
def blochCharFixedEquiv [IsAlgClosed L] [IsGalois K L] (n : ℕ) [NeZero (n : K)] :
    {χ : ntors ((A.bloch q).pts L) n →+ (Gm K).pts L //
      ∀ (σ : L ≃ₐ[K] L) x y, σ • x.val = y.val → σ • χ x = χ y} ≃
    {d : (ι → ZMod n) × A.dual.pts K // n • d.2 = ∑ i, (d.1 i).val • q i} :=
  let e := Equiv.ofBijective _ (A.bijective_blochChars (algebraMap K L) q n)
  ((DivisionIndex.fixedEquiv L q).trans
    (e.subtypeEquiv (A.blochChars_fixed_iff q))).symm

end AV

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
