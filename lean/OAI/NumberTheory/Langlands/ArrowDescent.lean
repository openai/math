module

public import OAI.NumberTheory.Langlands.WireSys.Attained
public import OAI.NumberTheory.Langlands.WireSys.OfCategory
public import OAI.CategoryTheory.Langlands.SwapRight
import OAI.NumberTheory.Langlands.SimpleUnit

/-!
# Descending invariant arrows by attainment
-/

public section

namespace OAI.NumberTheory.Langlands

open scoped Ac


variable {C : Ac} [Abel C] {X Y : C}

open Mor

theorem AF.descend_section {D : Ac} [Abel D] (F : AF C D)
    (hf : F.Faithful) (he : F.LeftExact) (π : Mor Y X) (i : Mor (F X) (F Y))
    (hi : i ≫ₐ F.map π = aid _) (U : Sb Y) (hu : F.sub U = i.range) :
    ∃ j, F.map j = i := by
  let v := F.map U.incl
  change v.range = _ at hu
  have e : v ≫ₐ F.map π ≫ₐ i = v ≫ₐ aid _ := by
    rw [← sub_eq_zero, ← seq_sub, ← range_le_ker_iff, hu, range_le_ker_iff,
      seq_sub, ← Mor.seq_assoc, hi, aid_seq, seq_aid, sub_self]
  rw [seq_aid] at e
  have hv : v.Monic := he.map_monic U.incl_monic
  have iso : (U.incl ≫ₐ π).IsIso := by
    apply hf.of_map_isIso
    rw [F.map_seq]
    change (v ≫ₐ _).IsIso
    refine ⟨hv.lift i hu.ge, hv.cancel.mp ?_, ?_⟩
    · rw [Mor.seq_assoc, hv.lift_seq, Mor.seq_assoc, e, aid_seq]
    · rw [← Mor.seq_assoc, hv.lift_seq, hi]
  obtain ⟨k, -, hk⟩ := iso
  refine ⟨k ≫ₐ U.incl, ?_⟩
  rw [F.map_seq]
  change F.map k ≫ₐ v = i
  conv => lhs; rhs; rw [← e]
  rw [← Mor.seq_assoc v, ← Mor.seq_assoc]
  unfold v
  rw [← F.map_seq, ← F.map_seq, hk, F.map_aid, aid_seq]

namespace WireSys

open CategoryTheory.Langlands

variable [Tensor C] [Measured C] [TensorMeasured C] {W : C} [(ofCategory C).Attained]

theorem descend_cut (hw : 0 < len C W) (u : Sb (X ⊗ₒ W))
    (hu : (tSwapRight X W W).hom.push ((tRight W).sub u) = (tRight W).sub u) :
    ∃ v, (tRight W).sub v = u := by
  refine (ofCategory C).descend_eq (by rwa [mass_ofCategory]) ?_
  change (tAssoc X W W).hom.push ((tRight W).sub u) =
    (aid X ⊗ₐ (tBraid W W).hom).push ((tAssoc X W W).hom.push ((tRight W).sub u))
  rw [← seq_push, ← tSwapRight_assoc, seq_push, hu]

/-- An arrow descends uniquely if compatible across independent copies of the
auxiliary factor. -/
theorem descend_arrow (hw : 0 < len C W) (f : Mor (X ⊗ₒ W) (Y ⊗ₒ W))
    (hf : f ⊗ₐ aid W ≫ₐ (tSwapRight Y W W).hom =
      (tSwapRight X W W).hom ≫ₐ f ⊗ₐ aid W) :
    ∃! g, g ⊗ₐ aid W = f := by
  let F := tRight W
  change Mor (F X) (F Y) at f
  have hf' : F.Faithful := faithful_tRight (fun h => hw.ne' ((len C).isZero h))
  have he : F.Exact := tRight_exact _
  change F.map f ≫ₐ _ = _ ≫ₐ F.map f at hf
  let i : Mor (F X) (F (bip X Y)) := F.map bip.inl + f ≫ₐ F.map bip.inr
  have hi : i ≫ₐ F.map bip.fst = aid _ := by
    simp [i, add_seq, ← F.map_seq]
  have hi' : i ≫ₐ F.map bip.snd = f := by
    simp [i, add_seq, ← F.map_seq]
  have hn {X Y : C} (g : Mor X Y) :
      F.map (F.map g) ≫ₐ (tSwapRight Y W W).hom =
      (tSwapRight X W W).hom ≫ₐ F.map (F.map g) := tSwapRight_nat g _ _
  have h : F.map i ≫ₐ (tSwapRight (bip X Y) W W).hom =
      (tSwapRight X W W).hom ≫ₐ F.map i := by
    unfold i
    rw [F.map_add, add_seq, seq_add, hn, F.map_seq, Mor.seq_assoc, hn,
      ← Mor.seq_assoc (F.map f), hf, Mor.seq_assoc]
  obtain ⟨U, hu⟩ := descend_cut hw i.range (by
    rw [he.sub_range, ← range_seq, h, (IsoA.hom_epic _).range_seq])
  obtain ⟨j, hj⟩ := F.descend_section hf' he.leftExact bip.fst i hi U hu
  have h : F.map (j ≫ₐ bip.snd) = f := by rw [F.map_seq, hj, hi']
  exact ⟨_, h, fun _ e => hf' (Eq.trans e h.symm)⟩

end WireSys

end OAI.NumberTheory.Langlands
