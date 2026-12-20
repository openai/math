module

public import OAI.NumberTheory.BSD.C15.Mixed.Packet
public import OAI.NumberTheory.BSD.C06.LexCut.Width
public import OAI.NumberTheory.BSD.C06.Lex.Cogen
public import OAI.NumberTheory.BSD.AG.Pos.Setup
import OAI.NumberTheory.BSD.C06.Lex.WidthChange
import OAI.NumberTheory.BSD.C06.Lex.WidthGrid
public import OAI.NumberTheory.BSD.C07.Horiz.Wall
public import OAI.NumberTheory.BSD.C14.Dual.TensorDefs
import OAI.NumberTheory.BSD.C14.Dual.Tensor
import OAI.NumberTheory.BSD.C14.Tape.DMap

/-!
# Attaching packets to the mixed module

* pureSplit of packet, at nonnegative rational depth.
* Compatible Lex cuts through the whole width domain,
  for each wall, label and depth (real depths too).
-/

public section

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section

open OAI.NumberTheory.ShaFiniteness Function OrderDual
open OAI.NumberTheory.ShaFiniteness.Stage.Obj

namespace OAI.NumberTheory.BSD.Mixed.Bank

open Horiz FMat

variable {X : Case} {S : ArithSys} (F : Bank X S)

/-! ## Compatibility -/

section

variable [AG.EncodeAPI] [AG.stage.GradeAPI] [AG.stage.SetupAPI] [LexCogenAPI]

/-- An injective multiplier (from shifted width into the current width),
    natural with respect to section actions everywhere, carves out
    a compatible Lex cut. -/
private lemma lex_of_action
    {E : RankCircuits.EC.Geo} {Z : Scope} {C : Stage}
    (G : LexMod (widthChart E Z) C) {d : Width} (hd : GoodWidthIn Z d)
    (p : ∀ W, G.eval (W + d) ⟶ₒ G.eval W)
    (inj : ∀ W, GoodWidthIn Z W → Injective (p W))
    (nat : ∀ U, GoodWidthIn Z U → ∀ V, GoodWidthIn Z V → ∀ x ∈ marks E (V-U),
      p V ∘ₒ G.act (U+d) (V+d) x = G.act U V x ∘ₒ p U) :
    ∃ K : G.Cut, ∀ W, GoodWidthIn Z W → K.eval W = (p W).range := by
  let q : ∀ W, GoodWidthIn Z W → ((G.shift hd).eval W ⟶ₒ G.eval W) :=
    fun W _ => p W
  have square U hu V hv (x) (hx : x ∈ marks E (V-U)) :
      q V hv ∘ₒ (G.shift hd).act U V x = G.act U V x ∘ₒ q U hu := by
    rw [LexMod.shift_act]
    exact nat U hu V hv x hx
  let f := LexMod.Hom.ofValid q square
  have ev W (h : GoodWidthIn Z W) : f.eval W = p W :=
    LexMod.Hom.ofValid_eval q square h
  have mono : ∀ V, Injective (f.app V) := by
    refine f.injective_of_cogen _ ((IsGrid.all Z).cogen E) ?_
    intro i
    change Injective (f.eval i.val)
    rw [ev _ i.property]
    exact inj _ i.property
  refine ⟨f.range mono, fun W hw => ?_⟩
  rw [LexMod.Hom.range_eval, ev W hw]

variable [ShortAPI] [MulAPI] [TorsAPI] {z u : Scope} {v : MarkRow}

/-- Rational packets in the mixed module give Lex cuts. -/
lemma lex_j (fr : Frame z u) (hv : WallRow z .E v) (P : Dyad) (h : ℚ) :
    ∃ K : (F.moduleOn z u).gen.Cut, ∀ W, GoodWidthIn (z ∪ u) W →
      K.eval W = ofDual (F.j ⟨z, u, W⟩ v P h) := by
  rcases lt_or_ge h 0 with hh | hh
  · refine ⟨⊤, fun W _ => ?_⟩
    rw [F.j_neg hh]
    rfl
  let d := h • outer v
  have hd : GoodWidthIn z d := hv.smul fr.unif_z.2 h
  have hd' : GoodWidthIn (z ∪ u) (-d) := hd.neg.mono Finset.subset_union_left
  have m W (hw : GoodWidthIn (z ∪ u) W) :
      Shape.Step ⟨z, u, W + -d⟩ ⟨z, u, W⟩ d := by
    rw [← sub_eq_add_neg]
    exact Shape.Step.dec (s := ⟨z, u, W⟩) ⟨fr, hw⟩ hd
  let p W := F.short ⟨z, u, W + -d⟩ ⟨z, u, W⟩ v P h
  have mono W (hw : GoodWidthIn (z ∪ u) W) : Injective (p W) :=
    F.short_injective (m W hw) hv P hh
  have square U (hu : GoodWidthIn (z ∪ u) U) V (hv' : GoodWidthIn (z ∪ u) V)
      (x) (hx : x ∈ marks X.E (V-U)) :
      p V ∘ₒ (F.moduleOn z u).gen.act (U + -d) (V + -d) x =
        (F.moduleOn z u).gen.act U V x ∘ₒ p U := by
    have hf := ok_tors X.E hv.row P.isOfFinAddOrder hh
    have e := F.mulLaw.act (m U hu) (m V hv') ((Shape.Diff.make fr hu hv').shift hd') hf hx
    rw [F.act_mk, F.act_mk] at e
    exact e.symm
  obtain ⟨K, hK⟩ := lex_of_action (F.moduleOn z u).gen hd' p mono square
  refine ⟨K, fun W hw => ?_⟩
  rw [hK W hw, ← F.dker_short (P := P) (v := v) (m W hw) hh]
  rfl

/-- Real packets in the mixed module give Lex cuts. -/
lemma lex_J (fr : Frame z u) (hv : WallRow z .E v) (P : Dyad) (r : ℝ) :
    ∃ K : (F.moduleOn z u).gen.Cut, ∀ W, GoodWidthIn (z ∪ u) W →
      K.eval W = ofDual (F.J ⟨z, u, W⟩ v P r) := by
  choose K hK using F.lex_j fr hv P
  refine ⟨⨅ h : ℚ, ⨅ (_ : (h : ℝ) < r), K h, fun W hw => ?_⟩
  simp only [LexMod.Cut.iInf_eval, F.J_def, ofDual_iSup, fun h => hK h W hw]

end

/-! ## Transport through the pure splitting -/

variable [PureAPI] [MulAPI] [TorsAPI]
variable {s : Shape} {m n : Width} {v : MarkRow}

lemma pureSplit_j (hs : s.Pure m n) (hv : WallRow s.z .E v)
    (P : Dyad) {h : ℚ} (hh : 0 ≤ h) :
    (F.pureSplit s m n).fiber.dmap
      (wall S.coord X.E s.z m .E v P h ⊗ᵈ ⊤) = F.j s v P h := by
  have hr := hs.dec_z (hv.smul hs.unif_z.2 h)
  have hf := ok_tors X.E hv.row P.isOfFinAddOrder hh
  nth_rewrite 1 [← sub_sub_cancel m (h • outer v)] at hf
  have e := Hom.dmap_dcomap_eq_horiz (F.mulLaw.pure hr hs hf)
    (F.pureIso hs).fiber.surjective_dapply (F.pureIso hr).fiber.injective_dapply ⊥
  rw [Hom.dmap_bot] at e
  rw [wall, ← Hom.dker_tens_id, F.j_eq hh]
  exact e

end OAI.NumberTheory.BSD.Mixed.Bank
