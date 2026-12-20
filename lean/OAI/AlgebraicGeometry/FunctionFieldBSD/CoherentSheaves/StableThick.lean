module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Bound
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Cut
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.CMPure
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.CutScheme
public import OAI.NumberTheory.Transcendence.Geo.Proj.Ample
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Negative

/-! # Eventual stability for positive thickenings -/

@[expose] public section

open _root_.AlgebraicGeometry CategoryTheory Filter OAI.NumberTheory.Transcendence

namespace OAI.NumberTheory.Transcendence.ModSh

variable {X Y : Scheme.{0}}

/-- Restriction is bijective on H in given degree, uniformly over a bounded class. -/
def Stable (L : X.Line) (b : ℤ) (f : Y ⟶ X) (i : ℤ) : Prop :=
  ∀ ⦃M : X.Mod⦄, M.HasBound L b →
    ∀ ⦃N : Y.Mod⦄ ⦃u : Map f.map𝒪 M N⦄, u.IsBC → Function.Bijective (u.H i)

lemma Stable.sections {L : X.Line} {b : ℤ} {f : Y ⟶ X} (h : Stable L b f 0)
    {M : X.Mod} (hm : M.HasBound L b)
    {N : Y.Mod} {u : Map f.map𝒪 M N} (hu : u.IsBC) :
    Function.Bijective u.sections :=
  ⟨u.injective_sections_of_H (h hm hu).1, u.surjective_sections_of_H (h hm hu).2⟩

end OAI.NumberTheory.Transcendence.ModSh

namespace AlgebraicGeometry.Scheme.CMPure

variable {X : Scheme.{0}} {L : X.Line} {s : X.Raw} {d : ℕ}
    {k : Type} [Field k]

lemma stable_thick (h : X.CMPure d) (f : X ⟶ Sp k) [IsProper f] (ha : L.IsAmple)
    (hs : L.Reg s) (hn : ∀ x, IsRegular (s x))
    (b : ℤ) {i : ℤ} (hi : i+1 < d) :
    ∀ᶠ m : ℕ in atTop, ModSh.Stable L b (X.thickι s m) i := by
  obtain ⟨C,hC,v⟩ := h.negative_bound f ha
  filter_upwards [eventually_ge_atTop (b+C).toNat] with m hm M hM N u hu
  have seq := (hs.thick m).shortExact_cut_vb (hs.pow m)
    (fun x => isRegular_iff_mem_nonZeroDivisors.mp ((hn x).pow _)) hM.vb hu
  have van := v hM (n := -(m : ℤ)) (by omega)
  rw [zpow_neg, zpow_natCast] at van
  exact ⟨seq.injective_closed_H i (van i (by omega)), seq.surjective_closed_H i (van _ hi)⟩

end AlgebraicGeometry.Scheme.CMPure
