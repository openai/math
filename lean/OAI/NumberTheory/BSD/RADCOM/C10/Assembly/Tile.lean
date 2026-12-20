module
public import OAI.NumberTheory.BSD.RADCOM.C10.Assembly.Token
public import OAI.NumberTheory.BSD.RADCOM.C10.Assembly.Gallery
public import OAI.NumberTheory.BSD.RADCOM.C10.Assembly.Fold
public import OAI.NumberTheory.BSD.RADCOM.C10.Letter.Bloat
import OAI.NumberTheory.BSD.RADCOM.C10.Assembly.Eval

/-!
# Tiles

Interpret bags of tokens as endpoint pairs on slots with unit
coefficient. They respect slot reindexing and binary split.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10
open Sheet

namespace Ends

variable {L : Type*} [SemilatticeInf L] [OrderBot L]

def layer (a : L) (e : Ends L) (k : Fin 3) : Ends L :=
  if k = 0 then ⟨⊥, e.lo⟩ else if k = 1 then e else ⟨e.hi, a⟩

theorem Valid.layer {a : L} {e : Ends L} (h : e.Valid a) (k : Fin 3) :
    (layer a e k).Valid a := by
  unfold Ends.layer
  split
  · exact ⟨bot_le, h.lo⟩
  split
  · exact h
  · exact ⟨h.hi, le_rfl⟩

theorem layer_one (a : L) (e : Ends L) : layer a e 1 = e := rfl

end Ends

namespace Gallery
open Ob Arr Cut Ends

variable {s : Kit} {G : Sheet} {Φ : s.N.Map G}
  [G.Tensor] [G.Rectangle] [G.Length] [Φ.Sym] [Φ.PP]
variable (g : Gallery Φ)

abbrev base (C : Type) [Fintype C] := g.S.M.letter C 1

theorem base_mul (C : Type) [Fintype C] (Z : G.Ob) :
    g.base C * Z = g.S.M.letter C Z := by simp [base, letter]

def step (k : Fin 3) : Ends G.Cut :=
  layer (g.base Bool).full g.pair k

variable {C D J : Type} [Fintype C] [Fintype D] [Fintype J]

def token : Token C → Ends G.Cut
  | .empty => ⟨⊥, ⊥⟩
  | .layer i k => (g.step k).map (g.S.M.bloat i 1)

def tile (b : Bag C) : Ends G.Cut := fold (g.base C).full b g.token

theorem valid_step (k : Fin 3) : (g.step k).Valid (g.base Bool).full :=
  g.valid_pair.layer k

theorem valid_token (t : Token C) : (g.token t).Valid (g.base C).full := by
  cases t with
  | empty => exact ⟨le_rfl, bot_le⟩
  | layer i k => exact (g.valid_step k).map (bloat_mono ..) (bloat_le_full ..)

theorem valid_tile (b : Bag C) : (g.tile b).Valid (g.base C).full :=
  valid_fold ..

theorem tile_of_empty {b : Bag C} (h : Token.empty ∈ b) :
    g.tile b = ⟨⊥, ⊥⟩ := by
  have hh : (g.tile b).hi ≤ (g.token Token.empty).hi :=
    (le_fold_hi.mp le_rfl).2 _ h
  exact Ends.ext (((g.valid_tile b).le.trans hh).antisymm bot_le) (hh.antisymm bot_le)

theorem token_lift (i : C ↪ J) (t : Token C) :
    g.token (Token.lift i t) = (g.token t).map (g.S.M.bloat i 1) := by
  cases t with
  | empty => apply Ends.ext <;> exact (bloat_bot ..).symm
  | layer p k =>
    exact Ends.ext (bloat_trans p i (g.valid_step k).lo)
      (bloat_trans p i (g.valid_step k).hi)

variable [G.PureRects]
open scoped Classical

theorem tile_lift (i : C ↪ J) (b : Bag C) :
    g.tile (Bag.lift i b) = (g.tile b).map (g.S.M.bloat i 1) := by
  rw [tile, tile, Bag.lift, fold_image, map_fold (fun t _ => g.valid_token t) _
    (bloat_bot ..) (bloat_sup _ _ _) (fun _ _ hx hy => bloat_inf i hx hy)]
  rw [base, base, bloat_full]
  exact fold_congr (fun t _ => g.token_lift i t)

theorem tile_rename (i : C ≃ J) (b : Bag C) :
    g.tile (Bag.lift i.toEmbedding b) = (g.tile b).rename g.S.M i 1 := by
  rw [tile_lift]; exact Ends.ext (bloat_equiv ..) (bloat_equiv ..)

theorem tile_join (e : C ⊕ D ≃ J) (b : Bag C) (c : Bag D) :
    g.tile (Bag.join e b c) = (g.tile b).peel (g.tile c) g.S.M e 1 1 := by
  let X := g.base C
  let Y := g.base D
  let f := g.S.M.peel e 1 1
  let w : Token C ⊕ Token D → Ends G.Cut :=
    Sum.elim (fun t => (g.token t).map (· * Y.full)) (fun t => (g.token t).map (X.full * ·))
  have hw (z) : (w z).Valid (X * Y).full := by
    cases z with
    | inl t => exact (g.valid_token t).map (fun _ _ h => mul_le_mul_left h _) (full_mul ..).ge
    | inr t => exact (g.valid_token t).map (fun _ _ h => mul_le_mul_right h _) (full_mul ..).ge
  have iso : f.Iso := iso_peel ..
  have hh := map_fold (s := b.disjSum c) (fun z _ => hw z) f.comap
    ((comap_bot f).trans iso.mono)
    (fun _ _ => iso.epi.comap_sup ..) (fun _ _ _ _ => comap_inf ..)
  have hfull : f.comap (X * Y).full = (g.base J).full := by
    rw [← show f.tgt = X * Y from tgt_peel .., comap_full]
    simp [f, base]
    rfl
  rw [hfull] at hh
  unfold tile
  rw [Ends.peel, fold_mul (fun t _ => g.valid_token t) (fun t _ => g.valid_token t), hh,
    Bag.join, Bag.lift, Bag.lift, fold_union_image]
  refine fold_congr ?_
  rintro (t|t) -
  · rw [Sum.elim_inl, Function.comp_apply, token_lift]
    symm
    apply Ends.ext
    · simpa only [full_one, mul_one] using! comap_peel_left e (g.valid_token t).lo 1
    · simpa only [full_one, mul_one] using! comap_peel_left e (g.valid_token t).hi 1
  · rw [Sum.elim_inr, Function.comp_apply, token_lift]
    symm
    exact Ends.ext (comap_peel_right_one e (g.valid_token t).lo)
      (comap_peel_right_one e (g.valid_token t).hi)

end Gallery

end OAI.NumberTheory.BSD.RADCOM.C10
