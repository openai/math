module

public import OAI.NumberTheory.Langlands.BlochKato.Weave.Glass
public import OAI.NumberTheory.Langlands.CellFrame.Blend
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MobilePP.NomEmb
import OAI.NumberTheory.Langlands.BlochKato.World.Bare
import OAI.NumberTheory.Langlands.IndepPair.ScoreTensor
import OAI.NumberTheory.Langlands.RankPP.Emb.RankEmbHom

/-!
# Resolution converts flare flags to finite cells

Work with joins of rectangles using a marker per test and the
horizontal slot at depth affine in (negative) cost. Only the
inclusive cumulative marker at each cost matters.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato
namespace Weave

open ArithmeticGeometry.Langlands

open Set ArithmeticIntersections Packet OrderDual

variable {ι : Type}

private lemma release {L : Type} [CompleteLattice L] [Fintype ι]
    (A : CellFrame Lᵒᵈ ι) (f : ι → ℝ) (u : ℝ) :
    (⨆ i : {i // f i ≤ u}, ofDual (A.other i.val)) =
      ofDual (A {i | u < f i}) := by
  classical
  let B : CellFrame L ι :=
    { toFun := fun s => ofDual (A sᶜ)
      map_sup' := by intro s t; rw [compl_sup, map_inf]; rfl
      map_inf' := by intro s t; rw [compl_inf, map_sup]; rfl
      map_top' := by rw [compl_top, map_bot]; rfl
      map_bot' := by rw [compl_bot, map_top]; rfl }
  let s := {i | f i ≤ u}
  have h : (⨆ i : s, B.cell i.val) = B s := by
    simpa [Finset.sup_eq_iSup, iSup_subtype] using B.sup_cell s.toFinset
  refine h.trans ?_
  change ofDual (A sᶜ) = _
  have : sᶜ = {i | u < f i} := by ext; simp [s]
  rw [this]

variable {S T : Space}

private lemma bare : BareProduct (T.pred Mat.one) where
  supported := T.exists_local
  one := by rw [T.rk_eq, T.len_one]
  rk_inf {x y} d := by
    have h := (World.space_bare T).rk_inf (x := toDual x) (y := toDual y) d
    rw [World.rk_dual, World.rk_dual, World.rk_dual, ofDual_inf,
      ofDual_toDual, ofDual_toDual] at h
    have m := rk_sup_add_rk_inf x y
    simp only [T.rk_eq] at m ⊢
    linarith

variable (e : S.NomEmb T) {a b : Set Wire} (ha : Local a) (hb : Local b)
    (d : Disjoint a b) {U : ℝ → T.pred Mat.one} (anti : Antitone U)
    (hU : ∀ t, Supports a (U t))

include ha hb d anti hU

private lemma tiles (f : ι → ℝ) (p : ι → S.pred Mat.one)
    (hp : ∀ i, Supports b (p i)) :
    (⨆ i, U (f i) ⊓ e (p i)) = ⨆ u, U u ⊓ e (⨆ i : {i // f i ≤ u}, p i.val) := by
  refine le_antisymm (iSup_le fun i => le_iSup_of_le (f i)
    (inf_le_inf le_rfl (e.app_le_app.mpr (le_iSup_of_le ⟨i,le_rfl⟩ le_rfl)))) ?_
  obtain ⟨F,hL,hR⟩ := (bare (T := T)).fork ha hb d
  apply iSup_le
  intro u
  let g (i : {i // f i ≤ u}) := e (p i.val)
  have eSup : e (⨆ i : {i // f i ≤ u}, p i.val) = ⨆ i, g i := by
    let emb : S.Emb T := { e with }
    exact (emb.hom _).map_iSup _
  have each i : F.right (g i) = g i := hR _ (e.supports_app.mpr (hp i.val))
  have all : F.right (⨆ i, g i) = ⨆ i, g i :=
    (F.rightHom.map_iSup _).trans (iSup_congr each)
  have eq : F.rect (U u) (⨆ i, g i) = U u ⊓ ⨆ i, g i := by
    rw [IndepPair.rect, all, hL _ (hU u)]
  rw [eSup, ← eq, F.rect_iSup]
  apply iSup_le
  intro i
  rw [IndepPair.rect, each, hL _ (hU u)]
  exact le_iSup_of_le i.val (inf_le_inf (anti i.property) le_rfl)

lemma shade [Fintype ι] {A : CellFrame (S.pred Mat.one)ᵒᵈ ι} {f : ι → ℝ}
    {φ : ℝ → ℝ} {x} (h : Resolves A f φ x) (hA : ∀ s, Supports b (A s))
    (hx : ∀ t, Supports b (x.gt t)) :
    (⨆ i, U (f i) ⊓ e (ofDual (A.other i))) =
      ⨆ t, U (φ t) ⊓ e (ofDual (x.gt t)) := by
  rw [tiles e ha hb d anti hU f (fun i => ofDual (A.other i)) (fun _ => hA _),
      tiles e ha hb d anti hU φ (fun t => ofDual (x.gt t)) (fun t => hx t)]
  apply iSup_congr
  intro u
  rw [release, h, ofDual_iInf]

end Weave

end OAI.NumberTheory.Langlands.BlochKato
