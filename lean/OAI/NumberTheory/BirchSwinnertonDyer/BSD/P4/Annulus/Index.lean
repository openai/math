module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Annulus.Laurent
import Mathlib.Algebra.Homology.ShortComplex.SnakeLemma


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Annulus

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

/-!
## An index condition

Abstract snake-lemma calculation for the specialization index.
-/

section Index

open SharedCat
open scoped ENNReal

variable {C : Type*} [Category* C] [Abelian C] [LengthInf C]
  {X Y Z : C}
  (s t : 𝟭 C ⟶ 𝟭 C)

/-- Length of specialization kernel. -/
def minus (x : X ⟶ X) : ℝ≥0∞ := elen (kernel (x - (show X ⟶ X from s.app X)))

/-- Length of specialization cokernel. -/
def plus (x : X ⟶ X) : ℝ≥0∞ := elen (cokernel (x - (show X ⟶ X from s.app X)))

def indexAt (x : X ⟶ X) : ℝ :=
  (plus s x).toReal - (minus s x).toReal

def FiniteAt (x : X ⟶ X) : Prop :=
  minus s x ≠ ∞ ∧ plus s x ≠ ∞

/-- Specialization gives finite-length kernel and cokernel, with index
independent of specialization scalar. -/
structure FlatIndex (U : Set (𝟭 C ⟶ 𝟭 C)) (x : X ⟶ X) : Prop where
  finite (s : U) : FiniteAt s.val x
  constant (s t : U) : indexAt s.val x = indexAt t.val x

variable {U : Set (𝟭 C ⟶ 𝟭 C)}

lemma FlatIndex.cross (s t : U) {x : X ⟶ X} (h : FlatIndex U x) :
    plus s.val x + minus t.val x = plus t.val x + minus s.val x := by
  obtain ⟨a,b⟩ := h.finite s
  obtain ⟨c,d⟩ := h.finite t
  have e := h.constant s t
  rw [indexAt, indexAt, sub_eq_sub_iff_add_eq_add] at e
  rw [← ENNReal.toReal_eq_toReal_iff', ENNReal.toReal_add b c, ENNReal.toReal_add d a]
  exact e
  exact ENNReal.add_ne_top.mpr ⟨b,c⟩
  exact ENNReal.add_ne_top.mpr ⟨d,a⟩

private lemma snake (S : ShortComplex.SnakeInput C)
    [Mono S.L₁.f] [Epi S.L₂.g] :
    ∃ a b c d e : ℝ≥0∞,
      elen (kernel S.v₁₂.τ₁) = a ∧
      elen (kernel S.v₁₂.τ₂) = a + b ∧
      elen (kernel S.v₁₂.τ₃) = b + c ∧
      elen (cokernel S.v₁₂.τ₁) = c + d ∧
      elen (cokernel S.v₁₂.τ₂) = d + e ∧
      elen (cokernel S.v₁₂.τ₃) = e := by
  refine ⟨erk S.L₀.f, erk S.L₀.g, erk S.δ, erk S.L₃.f, erk S.L₃.g, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine Eq.trans ?_ (erk_of_mono S.L₀.f).symm
    exact elen_iso ((kernelIsKernel _).conePointUniqueUpToIso S.h₀τ₁)
  · refine Eq.trans ?_ (erk_add_erk S.L₀_exact).symm
    exact elen_iso ((kernelIsKernel _).conePointUniqueUpToIso S.h₀τ₂)
  · refine Eq.trans ?_ (erk_add_erk S.L₁'_exact).symm
    exact elen_iso ((kernelIsKernel _).conePointUniqueUpToIso S.h₀τ₃)
  · refine Eq.trans ?_ (erk_add_erk S.L₂'_exact).symm
    exact elen_iso ((cokernelIsCokernel _).coconePointUniqueUpToIso S.h₃τ₁)
  · refine Eq.trans ?_ (erk_add_erk S.L₃_exact).symm
    exact elen_iso ((cokernelIsCokernel _).coconePointUniqueUpToIso S.h₃τ₂)
  · refine Eq.trans ?_ (erk_of_epi S.L₃.g).symm
    exact elen_iso ((cokernelIsCokernel _).coconePointUniqueUpToIso S.h₃τ₃)

variable {x : X ⟶ X} {y : Y ⟶ Y} {z : Z ⟶ Z}
  {f : X ⟶ Y} {g : Y ⟶ Z}
  (ses : IsSES f g)
  (hf : x ≫ f = f ≫ y) (hg : y ≫ g = g ≫ z)
include ses hf hg

private lemma pieces :
    ∃ a b c d e : ℝ≥0∞,
      minus s x = a ∧ minus s y = a+b ∧ minus s z = b+c ∧
      plus s x = c+d ∧ plus s y = d+e ∧ plus s z = e := by
  have lift (X Y : C) (x : X ⟶ X) (y : Y ⟶ Y) (f : X ⟶ Y)
      (h : x ≫ f = f ≫ y) :
      (x - (show X ⟶ X from s.app X)) ≫ f = f ≫ (y - (show Y ⟶ Y from s.app Y)) := by
    rw [Preadditive.sub_comp, Preadditive.comp_sub, h]
    exact congrArg (_ - ·) (s.naturality f).symm
  let v := ses.toExactPair.hom ses.toExactPair _ _ _
    (lift _ _ x y f hf) (lift _ _ y z g hg)
  let S : ShortComplex.SnakeInput C :=
    ⟨_, _, _, _, _, v, _, kernel.condition v, cokernel.condition v,
      kernelIsKernel v, cokernelIsCokernel v, ses.exact, ses.epi, ses.exact, ses.mono⟩
  have : Mono S.L₁.f := ses.mono
  have : Epi S.L₂.g := ses.epi
  exact snake S

lemma finiteAt_ses :
    (FiniteAt s x → FiniteAt s y → FiniteAt s z) ∧
    (FiniteAt s x → FiniteAt s z → FiniteAt s y) ∧
    (FiniteAt s y → FiniteAt s z → FiniteAt s x) := by
  obtain ⟨a,b,c,d,e,t₁,t₂,t₃,t₄,t₅,t₆⟩ := pieces s ses hf hg
  simp only [FiniteAt, t₁,t₂,t₃,t₄,t₅,t₆, ENNReal.add_ne_top]
  exact ⟨fun h k => ⟨⟨k.1.2, h.2.1⟩, k.2.2⟩, fun h k => ⟨⟨h.1, k.1.1⟩, h.2.2, k.2⟩,
    fun h k => ⟨h.1.1, k.1.2, h.2.1⟩⟩

lemma indexAt_ses (hx : FiniteAt s x) (hz : FiniteAt s z) :
    indexAt s y = indexAt s x + indexAt s z := by
  obtain ⟨a,b,c,d,e,t₁,t₂,t₃,t₄,t₅,t₆⟩ := pieces s ses hf hg
  simp only [FiniteAt, t₁,t₃,t₄,t₆, ENNReal.add_ne_top] at hx hz
  obtain ⟨ha,hc,hd⟩ := hx
  obtain ⟨⟨hb,_⟩,he⟩ := hz
  simp only [indexAt, t₁,t₂,t₃,t₄,t₅,t₆, ENNReal.toReal_add ha hb, ENNReal.toReal_add hb hc,
    ENNReal.toReal_add hc hd, ENNReal.toReal_add hd he]
  abel

lemma flatIndex_right (hx : FlatIndex U x) (hy : FlatIndex U y) : FlatIndex U z := by
  have hz (s : U) := (finiteAt_ses s ses hf hg).1 (hx.finite s) (hy.finite s)
  refine ⟨hz, fun s t => ?_⟩
  have h := hy.constant s t
  rw [indexAt_ses s ses hf hg (hx.finite s) (hz s),
    indexAt_ses t ses hf hg (hx.finite t) (hz t), hx.constant s t] at h
  exact add_left_cancel h

lemma flatIndex_middle (hx : FlatIndex U x) (hz : FlatIndex U z) : FlatIndex U y := by
  refine ⟨fun s => (finiteAt_ses s ses hf hg).2.1 (hx.finite s) (hz.finite s), fun s t => ?_⟩
  rw [indexAt_ses s ses hf hg (hx.finite s) (hz.finite s),
    indexAt_ses t ses hf hg (hx.finite t) (hz.finite t), hx.constant s t, hz.constant s t]

lemma flatIndex_left (hy : FlatIndex U y) (hz : FlatIndex U z) : FlatIndex U x := by
  have hx (s : U) := (finiteAt_ses s ses hf hg).2.2 (hy.finite s) (hz.finite s)
  refine ⟨hx, fun s t => ?_⟩
  have h := hy.constant s t
  rw [indexAt_ses s ses hf hg (hx s) (hz.finite s),
    indexAt_ses t ses hf hg (hx t) (hz.finite t), hz.constant s t] at h
  exact add_right_cancel h

end Index

/-! ## The index calculation -/

namespace Pols

open SharedCat
open scoped ENNReal

variable {C : Type*} [Category* C] [Abelian C] [HasCoproductsOfShape ℤ C]
  {X N : C}

open Subobject
variable [LengthInf C]

/-! ### Interval calculation -/

omit [HasCoproductsOfShape ℤ C] in
/-- Kernel free, and the cokernel counted one finite interval at a time. -/
lemma interval_count (r : N ⟶ N) [Mono r] (S T : Subobject N)
    (h : S ≤ T) (hs : esize S ≠ ∞) (hr : T.pull r = S) :
    esize (T.push (cokernel.π r)) = edefect T S := by
  refine (ENNReal.add_right_inj hs).mp ?_
  rw [esize_add_edefect, sup_eq_left.mpr h]
  have im : imageSubobject r = kernelSubobject (cokernel.π r) :=
    (ShortComplex.exact_iff_image_eq_kernel _).mp (ExactPair.cokernel r).exact
  calc
    _ = esize (T ⊓ kernelSubobject (cokernel.π r)) + esize (T.push (cokernel.π r)) := by
      rw [← im, inf_comm, ← push_pull, hr, esize_push_of_mono r]
    _ = _ := esize_inf_add_esize_push _ _

variable [SubobjectComplete C] [LengthInf.Continuous C]

omit [HasCoproductsOfShape ℤ C] in
lemma exhaust (r : N ⟶ N) (S : ℕ → Subobject N) (m : Monotone S)
    (h : ⨆ n, S n = ⊤) :
    elen (cokernel r) = ⨆ n, esize ((S n).push (cokernel.π r)) := by
  have h' : Monotone fun n => (S n).push (cokernel.π r) :=
    fun _ _ hn => push_mono _ (m hn)
  rw [← LengthInf.Continuous.esize_mono h', ← push_iSup, h, push_top,
    image_eq_top_iff.mpr inferInstance, esize_top]

variable [HasColimitsOfShape ℕ C] [HasExactColimitsOfShape ℕ C]

variable {U : Set (𝟭 C ⟶ 𝟭 C)} (hu : ∀ s : U, IsIso (s.val.app X))
include hu

theorem flatIndex_of_embed
    (hf : elen X ≠ ∞) (i : N ⟶ Pols.obj X) [Mono i] (z : N ⟶ N)
    (h : z ≫ i = i ≫ Pols.z.app X) :
    FlatIndex U z := by
  let S (n : ℕ) := (slim X (-n) (n-1)).pull i
  let T (n : ℕ) := (slim X (-n) n).pull i
  have st (n) : S n ≤ T n := pull_mono i (slim_mono le_rfl (by omega))
  have m' : Monotone (fun n : ℕ => slim X (-n) n) :=
    fun _ _ hn => slim_mono (by omega) (by omega)
  have m : Monotone T := fun _ _ h => pull_mono _ (m' h)
  have all : ⨆ n, T n = ⊤ := by
    unfold T
    rw [← pull_iSup_of_monotone m', slim_union, pull_top]
  have step (n) : edefect (T n) (S n) ≤ elen X :=
    (edefect_pull_le i _ _).trans (step_slim X _ _)
  have fin (n) : esize (S n) ≠ ∞ := by
    unfold S
    rw [← esize_push_of_mono i, push_pull]
    exact ne_top_of_le_ne_top (slim_finite hf _ _) (esize_mono inf_le_right)
  have count (s : U) :
      minus s z = 0 ∧ plus s z = ⨆ n, edefect (T n) (S n) := by
    have := hu s
    let r := z - (show N ⟶ N from s.val.app N)
    have eq : r ≫ i = i ≫ Pols.r s X := by
      rw [Pols.r]
      rw [Preadditive.comp_sub, scalar_comm]
      unfold r
      rw [Preadditive.sub_comp, h]
    have : Mono r := mono_of_mono_fac eq
    constructor
    · change elen (kernel r) = 0
      rw [← esize_kernelSubobject, kernel_eq_bot_iff.mpr inferInstance, esize_bot]
    · change elen (cokernel r) = _
      rw [exhaust r _ m all]
      refine iSup_congr fun n => interval_count _ _ _ (st n) (fin n) ?_
      unfold S T
      rw [← pull_comp, eq, pull_comp, expand _ (by omega) (by omega)]
  constructor
  · intro s
    rw [FiniteAt, (count s).1, (count s).2]
    exact ⟨by simp, ne_top_of_le_ne_top hf (iSup_le step)⟩
  · intro s t
    rw [indexAt, indexAt, (count s).1, (count t).1, (count s).2, (count t).2]

/-- A z-equivariant subquotient of Laurent polynomials with finite-length coefficients
has constant index under specialization. Also covers finite filtrations via
`flatIndex_middle`. -/
theorem flatIndex_of_subquotient {Y : C}
    (hf : elen X ≠ ∞) (i : N ⟶ Pols.obj X) [Mono i]
    (q : N ⟶ Y) [Epi q]
    (z : N ⟶ N) {y : Y ⟶ Y}
    (h : z ≫ i = i ≫ Pols.z.app X) (k : z ≫ q = q ≫ y) :
    FlatIndex U y := by
  let ses := IsSES.kernel q
  let x := ses.lift (kernel.ι q ≫ z) (by
    rw [Category.assoc, k, ses.zero_assoc, zero_comp])
  have hx : x ≫ kernel.ι q = kernel.ι q ≫ z := ses.lift_f _ _
  refine flatIndex_right ses hx k ?_ (flatIndex_of_embed hu hf i z h)
  refine flatIndex_of_embed hu hf (kernel.ι q ≫ i) x ?_
  rw [← Category.assoc, hx, Category.assoc, h, Category.assoc]

end Pols
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Annulus
