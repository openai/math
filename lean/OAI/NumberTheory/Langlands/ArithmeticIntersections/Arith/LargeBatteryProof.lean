module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LargeBatteryAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DiagRetAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DiagonalAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExistAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Diagonal.DiagonalNeutral
import OAI.NumberTheory.Langlands.EMeasuredRetract.EBattery
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RetractNeutral

/-!
# Cardinal completeness of the battery filter over EC neutrals
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac


open Filter

variable {I : Type} {U : UFrame I} {R S : Arith}
  [NeutralTensor R] [NeutralTensor S]

local notation "P" => NSeq U (fun _ => R)

variable (p : Passage U (fun _ => R) S)

private lemma equiv (X Y : P)
    (h : ∀ᶠ i in U.f, Nonempty (IsoA (X.1 i) (Y.1 i))) :
    Nonempty (IsoA (p.neutralT X) (p.neutralT Y)) := by
  have eqm (Z : P) (f : ∀ i, Mor (Z.1 i) (Z.1 i)) (hf : ∀ᶠ i in U.f, f i = aid _) :
      p.neutralT.map (U.seqMor Z Z f) = aid _ := by
    rw [← p.neutralT.map_aid Z]
    apply S.faithful_nObj
    change S.nObj.map (p.neutralAF.map _) = S.nObj.map (p.neutralAF.map _)
    rw [← Passage.mor_neutral, ← Passage.mor_neutral]
    exact Bridge.mor_congr _ _ hf
  have aux (i) (hi : Nonempty (IsoA (X.1 i) (Y.1 i))) :
      ∃ (f : Mor (X.1 i) (Y.1 i)) (g : Mor (Y.1 i) (X.1 i)), f ≫ₐ g = aid _ ∧ g ≫ₐ f = aid _ := by
    obtain ⟨e⟩ := hi
    exact ⟨_,_,e.hom_inv,e.inv_hom⟩
  choose! f g a b using aux
  refine ⟨⟨p.neutralT.map (U.seqMor X Y f), p.neutralT.map (U.seqMor Y X g), ?_, ?_⟩⟩
  · rw [← AF.map_seq]
    exact eqm X (fun i => f i ≫ₐ g i) (h.mono a)
  · rw [← AF.map_seq]
    exact eqm Y (fun i => g i ≫ₐ f i) (h.mono b)

private lemma diagonal_battery {m : Map R S} (d : Diagonal p m)
    (v : I → R.N) (hv : Tendsto v U.f (batteryFilter (len R.N))) :
    ∃ Y : S.N, len S.N Y = 1 ∧ ∀ W : R.N, len R.N W = 1 → FitsIn (d.strong.neutral W) Y := by
  have hm := hv.eventually (batteryFilter.mass _)
  let X : P := ⟨v,1,hm.mono fun _ e => e.le⟩
  refine ⟨p.neutralT X, ?_, fun W hw => ?_⟩
  · exact tendsto_nhds_unique (p.tendsto_len_neutral X) (tendsto_const_nhds.congr'
      (hm.mono fun _ e => e.symm))
  obtain ⟨Z,hZ⟩ := U.eventually_exists.mp (hv.eventually (batteryFilter.fits hw))
  let z : P := ⟨Z,1, by
    filter_upwards [hm,hZ] with i hi he
    obtain ⟨e⟩ := he
    have := ((len R.N).iso e).trans hi
    rw [len_tObj,hw,one_mul] at this
    exact this.le⟩
  obtain ⟨e⟩ := equiv p (U.diagT R.N W ⊗ₒ z) X hZ
  exact ⟨p.neutralT z, ⟨((d.neutralTI.app W).symm.tensor (.refl _)).trans
    ((p.neutralT.mul _ _).trans e)⟩⟩

theorem largeBatteryAPI_of_limits [LimitsAPI] [DiagonalAPI] [ECRetAPI] : LargeBatteryAPI where
  cardinal {R} _ _ h := by
    have := batteryFilter.neBot (len_tUnit R.N) len_tObj
    let V : UFrame R.N := ⟨Ultrafilter.of (batteryFilter (len R.N))⟩
    let U := UFrame.omega.prod V
    have hv : Tendsto Prod.snd U.f (batteryFilter (len R.N)) :=
      (UFrame.omega.prodSnd V).tendsto.mono_right (Ultrafilter.of_le _)
    have := h.full
    have := h.trimmed
    obtain ⟨S,L,s,l,_,_,_⟩ := LimitsAPI.trim U (fun _ => R)
    obtain ⟨m,⟨d⟩⟩ := DiagonalAPI.diag l.pass
    obtain ⟨Y,hy,hf⟩ := diagonal_battery l.pass d _ hv
    obtain ⟨J,k,_,_,⟨r⟩⟩ := ECRetAPI.large h m d.strong
    obtain ⟨r'⟩ := r.neutral d.strong
    exact r'.large Y hy hf

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
