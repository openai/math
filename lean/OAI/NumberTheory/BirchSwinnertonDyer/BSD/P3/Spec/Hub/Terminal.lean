module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec.Hub.Expansion
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec.SiteAlphabet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec.Survey
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Laurent.Terminal
import OAI.NumberTheory.BirchSwinnertonDyer.CochainComplex.mappingFiber.Classes
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.NightAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.FormalRangeSurge

/-!
# Laurent bridge: sharp ranges

In particular, track simultaneous large quotients through the change
of frame in the Laurent node.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec.Hub

open _root_.CategoryTheory CategoryTheory Limits _root_.HomologicalComplex HomologicalComplex
open SharedCat BSDSpec.Laurent

section
open _root_.CochainComplex CochainComplex mappingFiber Impact
variable {C : Type 1} [LargeCategory C] [Abelian C]
    {V : Type} {X T : Cpx C} {Y : V → Cpx C}

private lemma connects_gather (φ : X ⟶ T) (p : Parts Y T) (loc : ∀ v, X ⟶ Y v)
    (hφ : ∀ v, φ ≫ p.π v = loc v) (v) (i : ℤ) :
    Connects (gather φ p loc hφ) v i (homologyMap (p.ι v) i ≫ δ φ i) := by
  unfold Connects
  dsimp only [gather]
  rw [← clsHom_iCycles (Y v) i, clsHom_homologyMap_assoc, clsHom_δ, clsHom]
  refine ⟨_, rfl, ?_, ?_, ?_⟩
  · simp
  · rw [liftCycles_i_assoc, Category.assoc, inr_snd_assoc,
      Category.assoc, ← comp_f, p.ι_π, id_f, Category.comp_id]
  · intro w h
    rw [liftCycles_i_assoc, Category.assoc, inr_snd_assoc,
      Category.assoc, ← comp_f, p.ι_π_ne h.symm, zero_f, comp_zero]

private abbrev slot (φ : X ⟶ T) (p : Parts Y T) (i : ℤ) (v) :=
  homologyMap (p.ι v) i ≫ δ φ i

private lemma slots_change [Fintype V]
    (φ : X ⟶ T) (p : Parts Y T) (loc : ∀ v, X ⟶ Y v)
    {Z : V → Cpx C} (e : ∀ v, Y v ≅ Z v)
    (hφ : ∀ v, φ ≫ (changeParts p e).π v = loc v ≫ (e v).hom)
    (i : ℤ) {Q : C} (q : (mappingFiber φ).homology (i+1) ⟶ Q)
    (epi : ∀ v, Epi (slot φ p i v ≫ q))
    (joint : SumsExactly (fun v => homologyMap (loc v) i ≫ slot φ p i v ≫ q)) :
    ∃ d : ∀ v, (Z v).homology i ⟶ (mappingFiber φ).homology (i+1),
      (∀ v, Connects (gather φ (changeParts p e) _ hφ) v i (d v) ∧ Epi (d v ≫ q)) ∧
      SumsExactly (fun v => homologyMap (loc v ≫ (e v).hom) i ≫ d v ≫ q) := by
  refine ⟨fun v => homologyMap (e v).inv i ≫ slot φ p i v, ?_, ?_⟩
  · intro v
    constructor
    · dsimp only [slot]
      rw [← homologyMap_comp_assoc]
      exact connects_gather ..
    · rw [Category.assoc]
      have := epi v
      infer_instance
  · convert joint using 1
    funext v
    rw [Category.assoc, ← homologyMap_comp_assoc, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]

end

open Raw Common Impact BSDSpec

variable {K : Type} [Field K] [NumberField K] [Places K] {S : Finset Nat.Primes}
    {C : P4.Context} {J : Finset ℝ}

section
variable (A : Atlas K S) (D : Sheet C)

private lemma caps (hf : FCubed A D J)
    (v : FPlace K) (M : Coeff (GalAbs (Place.finite v).Completion))
    (hc : Nat.Coprime (Nat.card M.B) v.p) :
    Attains ((J.card : ℤ)-1) (alpha (wire D).W ((laur D A J (.finite v)).eval M)) := by
  rw [funext (local_alpha D A J (.finite v) M)]
  exact Attains.comp (.of_isIso (fun _ _ => inferInstance)) (hf v (rep M) hc)

private lemma larger (Q : Curr C) (R : ℝ)
    (f : elen Q ≠ ⊤) (l : R < (elen Q).toReal) :
    Larger (alphabet C) Q R := by
  have ent : (alphabet C).S.entropy ((alphabet C).F.obj Q) = elen Q :=
    site_entropy C.R.B.up Q
  exact ⟨ent ▸ f, ent ▸ l⟩

private lemma overflows (p : A.Partitions)
    (live : ↑J ⊆ C.model.axes) (ne : J.Nonempty) :
    Overflowing (alphabet C) (diagram D A J) J.card := by
  intro F M hM n i hi R
  let N := rep M
  obtain ⟨Q, f, l, q, eq, z, ind, joint⟩ := p.fsurge D live ne N hM n i hi R
  refine ⟨Q, larger Q R f l, q, eq, ?_, ?_⟩
  · rw [comparison, Category.assoc]
    exact (congrArg (_ ≫ ·) z).trans comp_zero
  · exact slots_change (A.locC .f D J N) (A.placesPartsC .f D J N)
      (fun v => A.locAtC .f D J N v.val) (fun v => A.toAnyC .f D J N v.val)
      (expand_π D A J N) i q (fun v => (ind v).1) joint

end

public theorem summit (j : SAC.Qbar →ₐ[ℚ] AlgebraicClosure K)
    (h : FieldUnram ℚ K S) (r : Ref K)
    (two : ⟨2,Nat.prime_two⟩ ∈ S) (D : Sheet C)
    (live : ↑J ⊆ C.model.axes) (ne : J.Nonempty) :
    Summit (alphabet C) (nation j h r) (diagram D (geographic j h r) J) J.card where
  overflow := overflows _ D (geographic_partitions j h r) live ne
  away := by
    rintro ⟨(v|v),_⟩ p M hv hc
    · have e : (v.p : ℕ) = p := (SAC.at_finite v).unique hv
      have u := caps _ D (fcubed_geographic j h r two D live ne) v M (e ▸ hc)
      exact ⟨u.iso, u.mono _ le_rfl⟩
    · exact (hv.not_arch (SAC.at_infinite v)).elim
  surplus v M i hi n R := by
    let B := geographic j h r
    obtain ⟨Q, f, l, q, eq, z⟩ := B.fvast_any D live ne v.val (rep M) n i hi R
    refine ⟨Q, larger Q R f l, q, eq, ?_⟩
    change alpha (wire D).W ((laur D B J v.val).eval M) i ≫ q = 0
    rw [local_alpha, Category.assoc]
    exact (congrArg (_ ≫ ·) z).trans comp_zero

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec.Hub
