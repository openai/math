module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Bath
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mist.Nozzle
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mist
import OAI.NumberTheory.Langlands.RankedScoreGrid
import OAI.NumberTheory.Langlands.RankPP.Transport

/-!
# Exact finite pools

A pool has a flag per rational binary wire, and is tested for
Gaussianity and independent addition on particular nozzles. If
all tests hold we get a bath.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mist

open scoped Ac NNRat
open Elim Arith MeasureTheory

variable {I : Type} {c : Clock I} {O : Arith}
variable {F : Frame c O.B} (h : F.Ground) (k : Hub O)

public abbrev bottle (F : Frame c O.B) (k : Hub O) (t : ℚ≥0) : k.R.Bundle :=
  k.m.bundle (F (c.binary t))

public abbrev spout (q : Nozzle c) :=
  ((F.field k).mul (c.binary q.a) (c.binary q.b)).trans (k.F.iso (q.iso h.toLaw).toIsoA)

public abbrev Pool (F : Frame c O.B) (k : Hub O) (H : k.R.Spectator) :=
  (t : ℚ≥0) → BFlag (H.obj.tensor (bottle F k t))

variable {k} {H : k.R.Spectator} {z : Pool F k H}

public abbrev variance (c : Clock I) (t : ℚ≥0) := (c.binary t).duration.toNNReal

@[expose] public def Passes (z : Pool F k H) (q : Nozzle c) : Prop :=
  Bead (z q.a) (z q.b) (z (q.a+q.b)) (variance c q.a) (variance c q.b)
    (variance c (q.a+q.b)) (spout h k q)

section

variable (H) {A B : O.B}

local notation "W" => Screen.W (Screen.mk k H)

private abbrev bottleMul (A B : O.B) :=
  (IsoA.refl H.obj.gen).tensor (k.F.mul A B)

private theorem cyl (x : BFlag (H.obj.tensor (k.m.bundle A))) :
    (W).fstF B x =
      k.R.wireSys.slide (bottleMul H A B) (lhs x (k.m.bundle B)) := rfl

private theorem lcyl (y : BFlag (H.obj.tensor (k.m.bundle B))) :
    (W).sndF A y =
      k.R.wireSys.slide (bottleMul H A B) (rhs (k.m.bundle A) y) :=
  Score2.ext (funext fun _ => (k.R.wireSys.spectate _ H.mass).pull_lcyl k.F A _)

end

variable {h}
local notation "W" => Screen.W (Screen.mk k H)

private theorem disc {q : Nozzle c} (p : Passes h z q) (u v : ℝ) :
    (W).discrepancy (X := F (c.binary q.a)) (Y := F (c.binary q.b))
      ((z q.a).ge u) ((z q.b).ge v) = 0 := by
  rw [WireSys.discrepancy_eq_zero_iff]
  change rk (((W).fstF (X := F (c.binary q.a)) _ (z q.a)).ge u ⊓
    ((W).sndF (Y := F (c.binary q.b)) _ (z q.b)).ge v) = _

  rw [cyl, lcyl, WireSys.slide_ge, WireSys.slide_ge,
    ← k.R.wireSys.map_hom_inf, k.R.wireSys.rk_map_hom,
    ← Score.pairLaw_real_Ici_prod_Ici, p.pair]
  rw [← p.px.law, ← p.py.law, measureReal_def, Measure.prod_prod, ENNReal.toReal_mul]
  exact congrArg₂ (· * ·) (Score.law_real_Ici _ u) (Score.law_real_Ici _ v)

private abbrev stack (z : Pool F k H) (a b : ℚ≥0) :=
  F.near (W) (c.binary a) (c.binary b) (z a) +
    F.far (W) (c.binary a) (c.binary b) (z b)

private theorem stack_q {q : Nozzle c} (p : Passes h z q) :
    (W).slide (q.iso h.toLaw).toIsoA (stack z q.a q.b) = z (q.a+q.b) := by
  refine Eq.trans ?_ p.add
  rw [stack, Frame.near, Frame.far, ← WireSys.slide_add, cyl, lcyl, ← WireSys.slide_add]
  apply Score2.ext
  funext t
  rw [WireSys.slide_ge, WireSys.slide_ge, WireSys.slide_ge, direct, WireSys.slide_ge]
  rw [IsoA.tensor_hom, IsoA.tensor_hom, IsoA.refl_hom, spout, IsoA.trans_hom,
    F.field_mul, wl_seq, wl_seq, k.R.wireSys.map_seq, k.R.wireSys.map_seq]
  rfl

private theorem splitAdd {K : Ac} [Tensor K] (T : WireSys K) [T.Complete]
    {A B : K} (i j e : IsoA A B) (sum : e.hom = i.hom + j.hom)
    {x : T.Silk A} {y : T.Silk B} (hi : T.slide i x = y) (hj : T.slide j x = y) :
    T.slide e x = y := by
  subst y
  refine Score2.ext (funext fun t => ?_)
  rw [WireSys.slide_ge, WireSys.slide_ge]
  refine eq_of_le_of_rk_ge ?_ (by rw [T.rk_map_hom, T.rk_map_hom])
  rw [sum]
  exact (T.map_add_le ..).trans (sup_le le_rfl (show (T.slide j x).ge t ≤ _ by rw [hj]; rfl))

private theorem allStack (p : ∀ q, Passes h z q) (a b : ℚ≥0)
    (e : F.Iso (source c a b) (c.binary (a+b))) :
    (W).slide e.toIsoA (stack z a b) = z (a+b) := by
  obtain ⟨v⟩ := tip_exists c a b
  obtain ⟨i,j,sum⟩ := v.span h.toLaw (c.same_binary_add a b).matches' e.has_hom
  exact splitAdd (W) (i.iso h.toLaw (c.same_binary_add a b).matches').toIsoA
    (j.iso h.toLaw (c.same_binary_add a b).matches').toIsoA e.toIsoA sum
    (stack_q (q := ⟨a,b,i⟩) (p _)) (stack_q (q := ⟨a,b,j⟩) (p _))

public theorem pooled (p : ∀ q, Passes h z q) : Nonempty (Bath F (Screen.mk k H)) := by
  have pure (a : ℚ≥0) : Pure (z a) (variance c a) := by
    obtain ⟨i⟩ := tip_exists c a a
    exact (p ⟨a,a,i⟩).px
  exact ⟨{
    z := z
    law t := (pure t).law
    add := by rintro a b _ rfl; exact allStack p a b
    independent a b u v := by
      obtain ⟨i⟩ := tip_exists c a b
      exact disc (q := ⟨a,b,i⟩) (p _) u v
    lit t := (pure t).lit }⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mist
