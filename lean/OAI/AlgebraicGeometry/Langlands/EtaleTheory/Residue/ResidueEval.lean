module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Residue
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Spatial
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Zero
import OAI.NumberTheory.Langlands.AG.Noetherian
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.ClosedPoint

/-!
# Detecting H⁰
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Residue

set_option autoImplicit false

open CategoryTheory NumberTheory.Langlands.AG Space Site Sh

variable {X Y : Spc} {S : Site} {n : ℕ}

def readBack (x : alg S n X 0) : (residue S X n).gammaObj :=
  (AddEquiv.ofBijective _ (residue S X n).enter_bijective).symm x

lemma back (x : alg S n X 0) : (residue S X n).enter (readBack x) = x :=
  (AddEquiv.ofBijective _ (residue S X n).enter_bijective).apply_symm_apply x

def eval (p : S.Pt X) : alg S n X 0 →ₗ[ZMod n] ZMod n :=
  AddMonoidHom.toZModLinearMap n <|
    (show (residue S X n).gammaObj →+ ZMod n from
      ⟨⟨fun s => (s.val p).down,rfl⟩,fun _ _ => rfl⟩).comp
      (AddEquiv.ofBijective _ (residue S X n).enter_bijective).symm.toAddMonoidHom

lemma eval_back (p : S.Pt X) (x : alg S n X 0) :
    eval p x = ((readBack x).val p).down := rfl

lemma eval_enter (p : S.Pt X) (s : (residue S X n).gammaObj) :
    eval p ((residue S X n).enter s) = (s.val p).down := by
  erw [eval_back,(residue S X n).enter_bijective.1 (back _)]

lemma eval_one (p : S.Pt X) :
    eval p (alg S n X).one = 1 :=
  eval_enter p (residueUnit S X n)

set_option backward.isDefEq.respectTransparency.types false in
lemma eval_pull (u : Y ⟶ X) (p : S.Pt Y) (x : alg S n X 0) :
    eval p (pull S n u 0 x) = eval (p.map u) x := by
  rw [← back x,pull_apply,(residue S X n).pullH_enter,eval_enter]
  exact eval_enter p ((residue S X n).gammaPull u _)

lemma eval_mul (p : S.Pt X) (x y : alg S n X 0) :
    eval p ((alg S n X).cup rfl x y) = eval p x * eval p y := by
  erw [← back x, ← back y, cup,(residueMul S X n).cup_enter,eval_enter,eval_enter,eval_enter]
  rfl

lemma ext {x y : alg S n X 0} (h : ∀ p, eval p x = eval p y) : x = y := by
  rw [← back x, ← back y]
  exact congrArg _ (Subtype.ext <| funext fun p => ULift.ext _ _ (h p))

lemma eval_near (p : S.Pt X) (x : alg S n X 0) :
    ∀ᶠ q in nhds p, eval q x = eval p x :=
  Filter.Eventually.mono
    (Pt.eventually_iff.mpr ((const_mem_iff ..).mp (readBack x).property p))
    fun _ h => congrArg ULift.down h

variable [S.Spatial]

lemma eval_smul [PreconnectedSpace X.Pt] (p : S.Pt X) (x : alg S n X 0) :
    x = eval p x • (alg S n X).one := by
  have h : IsLocallyConstant (fun p => eval p x) := fun s =>
    isOpen_iff_mem_nhds.mpr fun q h => (eval_near q x).mono fun r e =>
      show eval r x ∈ s by rw [e]; exact h
  apply ext
  intro q
  rw [map_smul,eval_one,smul_eq_mul,mul_one]
  exact h.apply_eq_of_preconnectedSpace q p

lemma connected [ConnectedSpace X.Pt] :
    (alg S n X).Connected := by
  let p : S.Pt X := Classical.ofNonempty
  refine ⟨fun x y h => ?_, fun x => ⟨_, (eval_smul p x).symm⟩⟩
  simpa only [map_smul,eval_one,smul_eq_mul,mul_one] using congrArg (eval p) h

lemma rational {K : Type} [Field K] [IsAlgClosed K] [IsScheme X] {f : X ⟶ spec K}
    (hf : LocallyFiniteType f) (q : S.Pt (spec K)) (x : alg S n X 0)
    (h : ∀ s, s ≫ f = 𝟙 _ → eval (q.map s) x = 0) : x = 0 := by
  apply ext
  intro p
  obtain ⟨c,⟨t,_⟩,k⟩ := p.affine_near (eval_near p x)
  obtain ⟨s,e⟩ := has_rational ((show LocallyFiniteType c.ι from c.openImm.locally _).comp hf)
    ⟨(ptSpec _).symm t⟩
  rw [map_zero, ← k (q.map s)]
  exact h (s ≫ c.ι) e

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Residue
