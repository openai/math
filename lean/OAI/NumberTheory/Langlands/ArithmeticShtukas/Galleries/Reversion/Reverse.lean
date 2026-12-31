module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galleries.Reset
public import OAI.NumberTheory.Langlands.Low.Opposite
public import OAI.NumberTheory.Langlands.WireSys.OpBasic
import OAI.CategoryTheory.Langlands.SaturatedDown
import OAI.CategoryTheory.Langlands.GenRedGap

/-!
# Opposite fiber prescription

Opposing formal bundles opposes also the saturation condition
(the two required equations switch places). Thus generic cuts on
a realization going opposite correspond in exactly the same way.
This compares the rank systems in opposite orientation by actually
using the fiber construction on the opposite window model.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Galleries

open CategoryTheory.Langlands
open Low WireSys
open scoped Ac WindowOp

variable [GenericKit.{0}] {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C]
  [LengthComplete C] [LocalCore C] [SemTensor C] [TailTensor C]
  [StarTensor C] [WindowTensor C] [Abel C.op]
  {N : Ac.{0}} [Tensor N] (F : TFun N (FB C))


namespace Reversion

variable (A : FB C)
local notation "A'" => FB.flip A.op

def rows :
    {s : ∀ d, Sb (win d A) // Saturated s}ᵒᵈ ≃o
      {s : ∀ d, Sb (win d A') // Saturated s} where
  toFun s := ⟨fun d => (s.ofDual.1 d).op, {
    pull_up := fun h => by
      change (up (FB.onOp A.op) _).pull _ = _
      rw [up_onOp]
      exact (Sb.op_push _ _).symm.trans (congrArg Sb.op (s.ofDual.2.push_down h))
    push_down := fun h => (Sb.op_pull _ _).symm.trans (congrArg Sb.op (s.ofDual.2.pull_up h))
  }⟩
  invFun s := OrderDual.toDual ⟨fun d => (s.1 d).unop, {
    pull_up := fun h => (Sb.unop_push _ _).symm.trans (congrArg Sb.unop (s.2.push_down h))
    push_down := fun h => by
      have e := (Sb.unop_pull _ _).symm.trans (congrArg Sb.unop (s.2.pull_up h))
      erw [up_onOp] at e
      exact e
  }⟩
  left_inv s := congrArg OrderDual.toDual (Subtype.ext (funext fun _ => Sb.unop_op _))
  right_inv s := Subtype.ext (funext fun _ => Sb.op_unop _)
  map_rel_iff' := forall_congr' fun _ => Sb.op_le_op


def turn :
    (Sb (gen C A))ᵒᵈ ≃o Sb (gen C.op A') :=
  ((genRedIso A).dual.trans (rows A)).trans (genRedIso _).symm

theorem red (s : Sb (gen C A)) (d : ℝ) :
    genRed d (turn A s) = (genRed d s).op := by
  unfold turn
  erw [← genRedIso_apply, OrderIso.trans_apply, OrderIso.apply_symm_apply]
  rfl

theorem rk_turn (s : Sb (gen C A)) :
    rk (turn A s) = len (FG C) (gen C A) - rk s := by
  have r := rk_genRed 1 (turn A s)
  rw [red, max_eq_left zero_le_one, one_mul] at r
  rw [← r]
  have e : rk (genRed 1 s) = rk s := by rw [rk_genRed, max_eq_left zero_le_one, one_mul]
  rw [len_gen, ← e]
  exact len_sb_op _

theorem sends {B : FB C} (f : Mor A B) (s : Sb (gen C A)) (t : Sb (gen C B)) :
    ((gen C.op).map (FB.flip.map f.op)).Sends (turn B t) (turn A s) ↔
      ((gen C).map f).Sends s t := by
  rw [gen_sends_iff, gen_sends_iff]
  refine forall_congr' fun d => ?_
  erw [red, red, Mor.sends_iff_push, Mor.sends_iff_pull]
  change ((win d).map f).op.push _ ≤ _ ↔ _
  rw [← Sb.op_pull]
  exact Sb.op_le_op


variable [Subsingleton (Eval C)]

local notation "F'" => Low.flip F

omit [StarTensor C] [WindowTensor C] [Abel C.op] in
private theorem rate {X : N} (s : Sb (gen C (F X))) (Y : N) {d : ℝ} (hd : 0 < d) :
    genRed (B := F (X ⊗ₒ Y)) d ((place F).ten.cyl Y s) =
      (port F hd).cyl Y (genRed d s) :=
  (width F hd).sp_cyl Y (X := X) s

theorem cylinder {X : N} (s : Sb (gen C (F X))) (Y : N) :
    (turn (F (X ⊗ₒ Y))) ((place F).ten.cyl Y s) =
      (place F').ten.cyl Y.op (X := X.op) ((turn (F X)) s) := by
  apply (genRedIso _).injective
  refine Subtype.ext (funext fun d => ?_)
  erw [genRedIso_apply, genRedIso_apply, red]
  rcases le_or_gt d 0 with hd|hd
  · exact sb_win_nonpos (A := F' (X ⊗ₒ Y).op) hd _ _
  erw [rate F s Y hd, rate F' _ _ hd, red]
  exact (flip_cyl F hd _ Y).symm

section
variable {S T : WireSys N}

private def byOrder (e : ∀ X, S.pred X ≃o T.pred X)
    (maps : ∀ {X Y} (f : Mor X Y) x y, T.map f (e X x) ≤ e Y y ↔ S.map f x ≤ y)
    (cyl : ∀ (Y : N) {X} x, e _ (S.ten.cyl Y x) = T.ten.cyl Y (e X x))
    (ranks : ∀ {X} x, rk (e X x) = rk x) : S.Emb T where
  app := e _
  app_top := (e _).map_top
  app_bot := (e _).map_bot
  app_sup := (e _).map_sup
  app_inf := (e _).map_inf
  app_map {X Y} f x := le_antisymm (by
    let y := (e Y).symm (T.map f (e X x))
    suffices e Y (S.map f x) ≤ e Y y by simpa [y]
    exact (e Y).monotone ((maps f x y).mp (by simp [y]))) ((maps _ _ _).mpr le_rfl)
  app_pre {X Y} f y := by
    apply eq_of_forall_le_iff
    intro a
    obtain ⟨x, rfl⟩ := (e X).surjective a
    rw [(e X).le_iff_le, ← S.map_le_iff, ← T.map_le_iff, maps]
  app_cyl := cyl
  rk_app := ranks

end

private theorem exists_emb :
    ∃ e : (place F).op.Emb (place F'),
      ∀ X s, e (X := X) s = turn (F X.unop) s := by
  refine ⟨byOrder (fun X => turn (F X.unop)) ?_ ?_ ?_, fun _ _ => rfl⟩
  · intro X Y f s t
    have h := sends (F Y.unop) (F.map f.unop) t s
    erw [Mor.sends_iff_push, Mor.sends_iff_pull] at h
    exact h
  · exact fun Y X s => cylinder F (X := X.unop) s Y.unop
  · intro X s
    refine (rk_turn (F X.unop) s).trans ?_
    rw [← Sb.rk_top]
    rfl

/-- Equivalence of the generic cut systems by actual window quotient
reversal, covering all the cuts. -/
theorem systems :
    ∃ e : (place F).op.Emb (place F'), e.Surjective ∧
    ∀ (X : N) s (d : ℝ), genRed (B := F' X.op) d (e (X := X.op) s) =
      (genRed (B := F X) d s).op := by
  obtain ⟨e, eq⟩ := exists_emb F
  refine ⟨e, fun X t => ?_, fun X s d => ?_⟩
  · obtain ⟨s, h⟩ := (turn (F X.unop)).surjective t
    exact ⟨s, (eq _ s).trans h⟩
  · rw [eq]
    exact red (F X) s d

end Reversion

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Galleries
