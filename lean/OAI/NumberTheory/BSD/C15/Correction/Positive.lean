module
public import OAI.NumberTheory.BSD.AG.Marks.Defs
public import OAI.NumberTheory.BSD.C06.Lex.Width
public import OAI.NumberTheory.BSD.Cat.Joint
import OAI.NumberTheory.BSD.AG.Widths.Restrict
import OAI.NumberTheory.BSD.AG.Widths.Scale
import OAI.NumberTheory.BSD.AG.FMat.Order

/-!
# Section comparison along PSD increments

`LexPSD.witness`: Given widths `U ≤ V`, there are finitely many markers
of width `V−U` acting jointly monic on any Lex module, and jointly epic
on those modules that are good at a predecessor `W` of `U` with `U-W` PD
(family allowed to depend on W). On a divided scope.

Variants `LexPSD.witnessPD` (PD U, modules good on PD), `LexPSD.monoWitness`
(no PD assumption; mono conclusion only). For one module see
`LexMod.Good.witness`, `LexMod.GoodPD.witness`.
-/

public section
namespace OAI.NumberTheory.BSD
open RankCircuits.EC (Geo)
open ShaFiniteness ShaFiniteness.Stage AG
open scoped ComplexOrder

class LexPSD : Prop where
  witness (E : Geo) {J : Scope} (hJ : AllDiv J) {W U V : Width}
      (hw : GoodWidthIn J W) (hu : GoodWidthIn J U) (hv : GoodWidthIn J V)
      (hpd : (U - W).PD J) (hle : U ≤ V) :
    ∃ (ι : Type) (_ : Finite ι) (_ : Nonempty ι) (s : ι → MarkVal),
      (∀ i, s i ∈ marks E (V - U)) ∧
      ∀ (C : Stage) (F : LexMod (widthChart E J) C),
        JointMono (fun i => F.act U V (s i)) ∧
        (F.Good W → JointEpi (fun i => F.act U V (s i)))

variable [LexPSD] (E : Geo) {J : Scope} {W U V : Width}

theorem LexPSD.witnessPD (hJ : AllDiv J)
    (hu : GoodWidthIn J U) (hv : GoodWidthIn J V) (hpd : U.PD J) (hle : U ≤ V) :
    ∃ (ι : Type) (_ : Finite ι) (_ : Nonempty ι) (s : ι → MarkVal),
      (∀ i, s i ∈ marks E (V - U)) ∧
      ∀ (C : Stage) (F : LexMod (widthChart E J) C),
        JointMono (fun i => F.act U V (s i)) ∧
        (F.GoodPD → JointEpi (fun i => F.act U V (s i))) := by
  let W := (1/2 : ℚ) • U
  have hw := hu.qsmul hJ (1/2)
  have hwp : W.PD J := by
    unfold W
    rw [← Rat.cast_smul_eq_qsmul ℝ]
    exact hpd.smul (by norm_num)
  have hsub : U - W = W := by
    rw [sub_eq_iff_eq_add]
    norm_num [W, ← add_smul]
  obtain ⟨ι, hf, hn, s, hs, H⟩ := LexPSD.witness E hJ hw hu hv (hsub.symm ▸ hwp) hle
  exact ⟨ι, hf, hn, s, hs, fun C F => ⟨(H C F).1, fun h => (H C F).2 (h _ hw hwp)⟩⟩

theorem LexPSD.monoWitness (hJ : AllDiv J)
    (hu : GoodWidthIn J U) (hv : GoodWidthIn J V) (hle : U ≤ V) :
    ∃ (ι : Type) (_ : Finite ι) (_ : Nonempty ι) (s : ι → MarkVal),
      (∀ i, s i ∈ marks E (V - U)) ∧
      ∀ (C : Stage) (F : LexMod (widthChart E J) C),
        JointMono (fun i => F.act U V (s i)) := by
  obtain ⟨ι, hf, hn, s, hs, H⟩ :=
    LexPSD.witness E hJ (hu.sub (.proj hJ)) hu hv (by rw [sub_sub_cancel]; exact .proj) hle
  exact ⟨ι, hf, hn, s, hs, fun C F => (H C F).1⟩

variable {E} {C : Stage} {F : LexMod (widthChart E J) C}

theorem LexMod.Good.witness (h : F.Good W) (hJ : AllDiv J)
    (hu : GoodWidthIn J U) (hv : GoodWidthIn J V) (hpd : (U - W).PD J) (hle : U ≤ V) :
    ∃ (ι : Type) (_ : Finite ι) (_ : Nonempty ι) (s : ι → MarkVal),
      (∀ i, s i ∈ marks E (V - U)) ∧
      JointMono (fun i => F.act U V (s i)) ∧ JointEpi (fun i => F.act U V (s i)) := by
  obtain ⟨ι, hf, hn, s, hs, H⟩ := LexPSD.witness E hJ h.1 hu hv hpd hle
  exact ⟨ι, hf, hn, s, hs, (H C F).1, (H C F).2 h⟩

theorem LexMod.GoodPD.witness (h : F.GoodPD) (hJ : AllDiv J)
    (hu : GoodWidthIn J U) (hv : GoodWidthIn J V) (hpd : U.PD J) (hle : U ≤ V) :
    ∃ (ι : Type) (_ : Finite ι) (_ : Nonempty ι) (s : ι → MarkVal),
      (∀ i, s i ∈ marks E (V - U)) ∧
      JointMono (fun i => F.act U V (s i)) ∧ JointEpi (fun i => F.act U V (s i)) := by
  obtain ⟨ι, hf, hn, s, hs, H⟩ := LexPSD.witnessPD E hJ hu hv hpd hle
  exact ⟨ι, hf, hn, s, hs, (H C F).1, (H C F).2 h⟩

end OAI.NumberTheory.BSD
