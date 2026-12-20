module

public import OAI.NumberTheory.BSD.C13.Change.Motion
public import OAI.NumberTheory.BSD.C06.LexCut.RedWidth
public import OAI.NumberTheory.BSD.C06.Lex.Length
public import OAI.NumberTheory.BSD.AG.Marks.API
public import OAI.NumberTheory.BSD.AG.Marks.Bridge
public import OAI.NumberTheory.BSD.AG.Grade.API
import OAI.NumberTheory.BSD.C13.Frame.Good
import OAI.NumberTheory.BSD.C13.Light.Call
import OAI.NumberTheory.BSD.C13.Light.Blind
import OAI.NumberTheory.BSD.C06.Lex.WidthAct
import OAI.NumberTheory.BSD.C06.Lex.SquareChain
import OAI.NumberTheory.BSD.Cat.Zero

/-!
# Frames from pencil rows

Proof of Motion on Weighed modules, using LexMod and Light.

Take the burst configuration of widths (`B`) at natural number n.
In particular the step U − X is of square type; U − Y is n+1 times
that step. We take sections (jointly basepoint-free) of those increments.
This gives a jointly injective row [s,t] whenever the boundary at
Z = X+Y−U vanishes (`Works`).

To check a frame at any Point, first pass from specialization
to the reduced LexMod there; over X,Y,U (which are in the good
region) it recovers specialization exactly.
The boundary in this reduced LexMod vanishes: compare Z
with a perturbed width where length is O(size of perturbation).
Thus [s,t] injective, bijective by lengths. Now the remaining
requirements of a frame are straightforward (for compatible
cuts we use the monotonicity lemma on quotient length).
The remaining fields of Motion are the rank and mass hypotheses.
-/

noncomputable section
open OAI.NumberTheory.ShaFiniteness Stage Obj Function OAI.NumberTheory.HeckeWeil.AR
open OAI.NumberTheory.RankCircuits.EC (Geo)

namespace OAI.NumberTheory.BSD.C13

open Track

variable {E : Geo} {J : Scope} {S : Split J} {A : AC}

/-- Injectivity test in every LexMod, provided the boundary vanishes. -/
private def Works (E : Geo) (B : Burst S) (n : ℕ) (s t : MarkVal) : Prop :=
  ∀ {C : Stage} [C.Full] (F : LexMod (widthChart E J) C),
    (F.eval (B.Z n)).vol = 0 →
    Injective (Hom.desc (F.act (B.X n) B.U s) (F.act (B.Y n) B.U t))

private theorem exact_zero {C : Stage} [C.Strict] {X Y Z : C.Obj}
    {f : X ⟶ₒ Y} {g : Y ⟶ₒ Z} (h : f.LExact g) (hx : X.vol = 0) :
    Injective g := by
  rw [← Hom.ker_eq_bot, ← h.exact.range]
  have : f = 0 := by
    ext x
    rw [(vol_eq_zero.mp hx).allEq x 0, map_zero, map_zero]
  rw [this]
  simp

private theorem sections [MarkAPI] [AG.EncodeAPI] [AG.stage.GradeAPI]
    (E : Geo) (B : Burst S) (n : ℕ) :
    ∃ s t, Works E B n s t := by
  have x := (B.increments n).1
  have y := B.posU.good.sub (B.posY n).good
  obtain ⟨s, hs, t, ht, h⟩ := x.toSquareStep.pencil E
  let k := n + 1
  have hk : s ^ k ∈ marks E (B.U - B.Y n) := by
    rw [(B.increments n).2]
    exact pow_mem_sections hs k
  refine ⟨-t, s ^ k, ?_⟩
  intro C _ F hz
  have e := F.lExact_pencil (B.Z n) y x.good hk ht (h.pow_left k)
  rw [show B.Z n + (B.U - B.Y n) = B.X n by unfold Burst.Z; abel,
    add_sub_cancel, show B.Z n + (B.U - B.X n) = B.Y n by unfold Burst.Z; abel] at e
  exact exact_zero e hz

variable [LexLength]

private theorem rank_of_mm (d : Dancer E S A) {a W}
    (hw : S.pos W) (ha : S.Positive a) (he : S.mm W = S.diag a) :
    (d.F.eval W).rank = (d.F.eval (S.diag 1)).rank * S.vol a :=
  (d.F.gen.blind_of_good S (fun _ hp => (d.w.good hp).gen)
    hw.good (S.good_diag a) (he.trans (S.mm_diag a).symm)).trans (d.w.rank_diag ha)

variable (B : Burst S) (n : ℕ) (d : Dancer E S A)

private theorem rank_sum :
    (d.F.eval (B.X n)).rank + (d.F.eval (B.Y n)).rank = (d.F.eval B.U).rank := by
  rw [rank_of_mm d (B.posX n) (B.T.positive (B.subpos n)) (B.mmX n),
    rank_of_mm d (B.posY n) (B.T.positive (B.bpos n)) (B.mmY n),
    rank_of_mm d B.posU (B.T.positive B.ha) B.mmU,
    Track.vol, Track.vol, Track.vol, ← mul_add, ← mul_add, ← Rat.cast_add, sub_add_cancel]

variable [A.Tensor] [LexRedAPI]

private theorem boundary (P : A.Point) :
    ((d.F.red P).eval (B.Z n)).vol = 0 := by
  apply le_antisymm _ (Obj.vol_nonneg _)
  apply secular_le (c := (d.F.eval (S.diag 1)).rank * B.T.baseVol)
  intro m hm
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have i : (0 : ℚ) < (m : ℚ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hm)
  obtain ⟨L, hL, hp, he⟩ := B.opening n i
  rw [sub_zero, ← le_inv_mul_iff₀ hm']
  apply ((d.F.red P).wideMono_vol (B.goodZ n) hL).trans_eq
  apply (d.F.vol_red_eval P (d.w.good hp)).trans
  apply (rank_of_mm d hp (B.T.positive i) he).trans
  rw [Track.vol, Rat.cast_inv, Rat.cast_natCast, ← mul_assoc, mul_comm]

variable {B n}

private def deck {s t} (h : Works E B n s t) :
    Deck (d.F.eval (B.X n)) (d.F.eval (B.Y n)) (d.F.eval B.U) where
  s := d.F.act (B.X n) B.U s
  t := d.F.act (B.Y n) B.U t
  basis P := by
    refine (show ∀ f : P.obj (d.F.eval (B.X n)) ×ₒ P.obj (d.F.eval (B.Y n)) ⟶ₒ P.obj (d.F.eval B.U),
        Injective f → Bijective f from
      fun f hf => ⟨hf, Hom.surjective_of_injective hf
        (by simp only [vol_prod, AC.Point.vol_obj, rank_sum])⟩) _ ?_
    refine desc_inj
      (x := d.F.compareIso P (d.w.good (B.posX n)))
      (y := d.F.compareIso P (d.w.good (B.posY n)))
      (u := d.F.compareIso P (d.w.good B.posU))
      ⟨?_⟩ ⟨?_⟩ (h (d.F.red P) (boundary _ _ d P))
    · exact d.F.compare_map P _ _ _
    · exact d.F.compare_map P _ _ _

private def frame {s t} (h : Works E B n s t) :
    (dance E S A).Frame (B.X n) (B.Y n) B.U where
  deck d := deck d h
  sq hf := ⟨hf (B.posX n) B.posU s, hf (B.posY n) B.posU t⟩
  cut := by
    rintro d _ ⟨X, rfl⟩
    refine ⟨X.act_map_le _ _ s, ?_⟩
    have k := X.wideMono_qlen (B.posX n).good (B.increments n).1
    rw [add_sub_cancel] at k
    exact k

public theorem movement [MarkAPI] [AG.EncodeAPI] [AG.stage.GradeAPI] : Motion where
  ready E _ S A _ :=
    { frame := fun B n => by
        obtain ⟨_, _, h⟩ := sections E B n
        exact ⟨frame h⟩
      rank := fun d _ _ _ ha hp hR =>
        rank_of_mm d ((ha.pos_center hp).add_u hR) ha (by
          rw [map_add, hp.mm, S.mm_of_u hR.2, add_zero])
      mass := fun d => d.w.mass_diag
      aff := fun d _ _ hu hl => (d.w.good hu).mass_affine hl.toSquareStep }

end OAI.NumberTheory.BSD.C13
