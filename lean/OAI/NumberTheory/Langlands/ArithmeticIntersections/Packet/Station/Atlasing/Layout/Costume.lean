module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Station.Atlasing.Layout.Booth
public import OAI.NumberTheory.Langlands.ArrayCost
public import OAI.NumberTheory.Langlands.RankPP.Window.Compat
public import OAI.NumberTheory.Langlands.RawPP.Height.HeightBasic
public import OAI.NumberTheory.Langlands.RawPP.Height.HeightRescale
public import OAI.NumberTheory.Langlands.RawPP.Height.HeightComp

import OAI.NumberTheory.Langlands.PP.CutsBasic

/-!
# Reblocking measurements
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Station.Atlasing

open Set
open scoped Ac

namespace Layout

def pullHeight {C D : Ac} (F : AF C D) {S : PP D} (h : S.Height) : (S.pull F).Height where
  val p := h p
  bot := h.bot
  top := h.top
  submod := h.submod
  graph {X Y} f := by
    change h (S.map (F.map (bip.lift _ f)) ⊤) = 0
    exact bot_unique ((h.map_le _ _).trans_eq h.top)
  add {X Y} p q := by
    change h (S.pre (F.map bip.fst) p ⊓ S.pre (F.map bip.snd) q) = _
    rw [← h.add, ← h.pre_hom (F.bipIso X Y) (S.prod p q)]
    rw [RawPP.prod, S.pre_inf, ← S.pre_seq, ← S.pre_seq,
      F.bipIso_hom_fst, F.bipIso_hom_snd]

variable {X Y : Word} {a : Mat} (L : Layout) {S : RankPP Mat} {U V : S.Closed}

open scoped ENNReal

def full (S : RankPP Mat) (X) := L.booth S X ⊤

theorem cost_extend (h : S.Height) (f : X.Ar Y) (p : S.pred (L.block X a)) :
    h (L.extend S.toPP f p) = Fintype.card (L.Copy f) * h p :=
  (h.block_sum (L.split f a) (fun _ => p)).trans (by simp [nsmul_eq_mul])

theorem sp_extend (W : S.Window) (f : X.Ar Y) (p : S.pred (L.block X a)) :
    W.sp (L.extend S.toPP f p) = L.extend W.dst.toPP f (W.sp p) :=
  W.sp_block (L.split f a) (fun _ => p)

theorem factor_ne_zero (X : Word) : ENNReal.ofReal (L.size X) ≠ 0 :=
  (ENNReal.ofReal_pos.mpr (L.pos X)).ne'

theorem cancel (X : Word) {x y : ℝ≥0∞} (h : ENNReal.ofReal (L.size X) * x ≤
    ENNReal.ofReal (L.size X) * y) : x ≤ y :=
  (ENNReal.mul_le_mul_iff_right (L.factor_ne_zero _) ENNReal.ofReal_ne_top).mp h

namespace Booth

variable {L} (B : L.Booth S X U)

def height (h : S.Height) : B.store.Height :=
  ((pullHeight (L.block X) h).comp B.view.toHom).rescale (L.size X)⁻¹

theorem cost (h : S.Height) (p : B.store.pred a) :
    h (B.view p) = ENNReal.ofReal (L.size X) * B.height h p := by
  change _ = ENNReal.ofReal (L.size X) * (ENNReal.ofReal ((L.size X)⁻¹) * h (B.view p))
  rw [← mul_assoc, ← ENNReal.ofReal_mul (L.pos X).le, mul_inv_cancel₀ (L.pos X).ne',
    ENNReal.ofReal_one, one_mul]

def specialize (W : S.Window) (p : B.store.pred a) :=
  (L.full W.dst X).wrap (W.sp (B.view p)) trivial

theorem specialize_eq (W : S.Window) (p : B.store.pred a) :
    (L.full W.dst X).view (B.specialize W p) = W.sp (B.view p) := view_wrap ..

@[implicit_reducible] def window (W : S.Window) : B.store.Window where
  dst := (L.full W.dst X).store
  scale := W.scale
  nonneg := W.nonneg
  sp := B.specialize W
  sp_top := (L.full W.dst X).inj (by simp [specialize_eq])
  sp_bot := (L.full W.dst X).inj (by simp [specialize_eq])
  inc f p q h := by
    rw [← (L.full W.dst X).le_iff, RawPP.Over.app_map, specialize_eq, specialize_eq]
    exact W.inc _ (by rwa [← RawPP.Over.app_map, B.le_iff])
  len p := by
    apply mul_left_cancel₀ (L.pos X).ne'
    rw [← len, specialize_eq, W.len, B.len, mul_left_comm]

theorem sp (W : S.Window) (p : B.store.pred a) :
    (L.full W.dst X).view ((B.window W).sp p) = W.sp (B.view p) :=
  B.specialize_eq W p

theorem sp_le (W : S.Window) (p q : B.store.pred a) :
    (B.window W).sp p ≤ (B.window W).sp q ↔ W.sp (B.view p) ≤ W.sp (B.view q) := by
  rw [← B.sp, ← B.sp, le_iff]

theorem gap (W : S.Window) (p q : B.store.pred a) :
    W.gap (B.view p) (B.view q) = L.size X * (B.window W).gap p q := by
  rw [RankPP.Window.gap, ← B.sp, ← B.sp, gap_view]; rfl

theorem depth {I J W : S.Window} (h : I.Depth J W) :
    (B.window I).Depth (B.window J) (B.window W) := by
  intro a p q r
  rw [← mul_le_mul_iff_right₀ (L.pos X), mul_add, ← B.gap, ← B.gap, ← B.gap,
      RawPP.Over.app_sup, RawPP.Over.app_sup]
  exact h ..

theorem bonus (W : S.Window) (p q : B.store.pred a) :
    W.bonus (B.view p) (B.view q) = L.size X * (B.window W).bonus p q := by
  rw [RankPP.Window.bonus, ← B.sp, ← B.sp,
    ← RawPP.Over.app_inf, len, ← RawPP.Over.app_inf, ← B.sp, len, ← mul_sub]
  rfl

theorem pays {h : S.Height} {ι : Type*} [Fintype ι] {w : ι → ℝ} {W : ι → S.Window}
    (hh : h.Pays w W) :
    (B.height h).Pays w (fun i => B.window (W i)) := by
  intro a p q
  apply L.cancel X
  rw [mul_add, mul_add, ← B.cost, ← B.cost, mul_add, ← B.cost, ← B.cost,
    RawPP.Over.app_sup, RawPP.Over.app_inf, ← ENNReal.ofReal_mul (L.pos X).le]
  simpa only [B.bonus, mul_left_comm _ (L.size X), ← Finset.mul_sum]
    using hh (B.view p) (B.view q)

variable {B} {C : L.Booth S Y V}
variable {f : X.Ar Y} {g : S.Hom S}

theorem Passage.cost (P : B.Passage C f g) {h : S.Height}
    (hg : ∀ {a} (x : S.pred a), h (g x) = h x) (p : B.store.pred a) :
    C.height h (P.hom p) = B.height h p := by
  rw [← ENNReal.mul_right_inj (L.factor_ne_zero Y) ENNReal.ofReal_ne_top,
    ← C.cost, P.view, L.cost_extend, hg, B.cost, L.size_target f,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, mul_assoc]

/-- Pass between full stores. -/
def shift (f : X.Ar Y) (g : S.Hom S) :
    (L.full S X).Passage (L.full S Y) f g :=
  pass _ _ f g (fun _ => trivial)

theorem Passage.nat (P : B.Passage C f g) {W : S.Window} {g' : W.dst.Hom W.dst}
    (hg : ∀ {a} (x : S.pred a), g' (W.sp x) = W.sp (g x)) (p : B.store.pred a) :
    (shift (L := L) f g').hom ((B.window W).sp p) = (C.window W).sp (P.hom p) := by
  apply (L.full W.dst Y).inj
  rw [Passage.view, sp, hg, sp, P.view, L.sp_extend]

theorem Passage.compat (P : B.Passage C f g) {W : S.Window} (hg : W.Compat W g) :
    (B.window W).Compat (C.window W) P.hom := by
  obtain ⟨g', len, n⟩ := hg
  exact ⟨(shift f g').hom, (shift f g').len _ _ len, P.nat n⟩

end Booth
end Layout
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Station.Atlasing
