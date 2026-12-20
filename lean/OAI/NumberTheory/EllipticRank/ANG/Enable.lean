module

public import OAI.NumberTheory.EllipticRank.ANG.Pads
public import OAI.NumberTheory.EllipticRank.ANG.Typed
public import OAI.NumberTheory.EllipticRank.ANG.Raw.Pivot
public import OAI.NumberTheory.EllipticRank.ANG.Vertical
public import OAI.NumberTheory.EllipticRank.LEX.Split

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG

open Wind
variable {ι : Type} [Fintype ι] {E : Studio ι}
variable {A B D : Type}

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test Ctx)
open LEX.Env Filter
open scoped NumberField

variable {k : Sector ι} {f : Face ι} {m : ℕ} [NeZero m]

lemma rangeLog_zmod {α : Type} [Nonempty α] (x : α → ZMod m) :
    Config.rangeLog x ≤ Real.log m := by
  apply Real.log_le_log (by exact_mod_cast (Nat.card_pos (α := Set.range x)))
  have h := Nat.card_le_card_of_injective (α := Set.range x) _ Subtype.val_injective
  rw [Nat.card_eq_fintype_card (α := ZMod m),ZMod.card] at h
  exact_mod_cast h

omit [NeZero m] in
private lemma recover {S : Scene} {K : Type} [Field K] [NumberField K]
    {C : Config.Costs S K} {kit : Kit C} (c : Ctx kit.flow)
    (a : Wind.Chart S ι) (s : Split k f)
    (x : c.Ω → ZMod m) (y : c.Ω → ZMod m × ZMod m)
    (L : Hue a (rigSt c) s.l (Prod.fst ∘ y))
    (R : Hue a (rigSt c) s.r (Prod.snd ∘ y))
    (v : Option (FinPlace K)) (u d : ℝ) (T : Test (ports S v) c.Ω) :
    let z := x - Prod.fst ∘ y - Prod.snd ∘ y
    c.Q v (fun _ => u) (T + .exact d x + .exact d z + .exact d y)
      ≤ c.Q v (fun _ => u) (T + .exact d x + .exact d z) := by
  intro z
  rw [add_assoc T, add_comm T, add_right_comm _ T,
      ← widen_exact d x, ← widen_exact d z, ← widen_exact d y, ← map_add, ← map_add]
  apply vertical c a
  intro b be h hold r mr
  replace be : b.x = rigSt c := be
  rw [← be] at L R
  simp at mr
  subst r
  let p := (d-u) • coord (ι := ι) none
  change ANG.Knows b h a y p
  have hx : ANG.Knows b h a x p := hold (.exact d x) (by simp)
  have hz : ANG.Knows b h a z p := hold (.exact d z) (by simp)
  have sum : ANG.Knows b h a (Prod.fst ∘ y + Prod.snd ∘ y) p := by
    rw [show Prod.fst ∘ y + Prod.snd ∘ y = x - z by unfold z; abel]
    exact (hx.fetch₂ hz fun _ _ => congrArg₂ (·-·)).weaken (by simp)
  have low := Offer.pivot L R f s.ne (fun _ t => s.low t)
    (fun z m => (mem_side_neg z).mp (s.high m)) sum
  refine (low.fetch₂ sum ?_).weaken (by simp)
  intro i j e t
  apply Prod.ext e
  exact add_left_cancel ((congrArg (· + (y i).2) e.symm).trans t)

namespace Split
variable (s : Split k f) {x : E.Ω → ZMod m}

/-- This split is enabled in LEX. -/
lemma enabled (t : Typed k x) : Enabled (E := E.lex) (s.kind m : E.lex.Kind) x := by
  refine ⟨t.on_, ?_⟩
  intro n name h
  let a := Key.mk (E := E.lex) n (s.kind m : E.lex.Kind) name
  let y : E.Ω → ZMod m × ZMod m := a.pad
  have ht : Typed k (a.arg : E.Ω → ZMod m) := h.2.1.symm ▸ t
  have left (c : E.lex.Chart) (mem : Spot.key a ∈ c) :
      Hue E.a (gallery c) s.l (Prod.fst ∘ (y ∘ c.emb)) :=
    (hue_spot (k := s.l) (F := E.lex) (p := .key a) E.a mem
      (Prod.fst (α := ZMod m) (β := ZMod m))).mpr (pad_l E (s.kind m))
  have right (c : E.lex.Chart) (mem : Spot.key a ∈ c) :
      Hue E.a (gallery c) s.r (Prod.snd ∘ (y ∘ c.emb)) :=
    (hue_spot (k := s.r) (F := E.lex) (p := .key a) E.a mem
      (Prod.snd (α := ZMod m) (β := ZMod m))).mpr (pad_r E (s.kind m))
  refine ⟨?_,pad_ht E (s.kind m),?_,fun c _ mem =>
    recover c.ctx E.a s (a.arg ∘ c.emb) (y ∘ c.emb)
      (left c mem) (right c mem)⟩
  · rw [h.2.1]; exact h.1
  intro c use mem
  let z : c.ctx.Ω → ZMod m := a.res ∘ c.emb
  have g : Hue E.a (gallery c) k z :=
    ((ht.every use).sub ((left c mem).mono s.l_le)).sub ((right c mem).mono s.r_le)
  apply le_trans _ (s.budget E m)
  change c.ctx.ent z ≤ _
  rw [Kit.ent_eq]
  exact g.capacity.trans (mul_le_mul_of_nonneg_left (rangeLog_zmod z) MeasureTheory.measureReal_nonneg)
end Split

end OAI.NumberTheory.EllipticRank.ANG
