module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Station.Atlasing.Realm

/-!
# Gauges and windows on reblocked kits
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Station.Atlasing

open Set
open scoped Ac

namespace Realm

open Layout
open scoped Pointwise ENNReal

variable (R : Realm) {X Y Z : Word} {a b : Mat}

theorem view_cost (h : R.S.Height) (p : (R.sys X).pred a) :
    h (R.view p) = ENNReal.ofReal (R.L.size X) * (R.desk X).height h p :=
  (R.desk X).cost ..

theorem move_cost (h : R.S.Gauge) (f : X.Ar Y) (p : (R.sys X).pred a) :
    h (R.move f p) = ENNReal.ofReal (R.L.size X) * (R.desk X).height h p :=
  (h.val_smul _ _).trans (R.view_cost ..)

/-- Physical upper bound in normalized units. -/
theorem normalize_bound {A B C : ℝ≥0∞} {x y : ℝ}
    (h : ENNReal.ofReal (R.L.size (X.pair Y)) * A ≤
      ENNReal.ofReal (R.L.size X * x) * (ENNReal.ofReal (R.L.size Y) * B) +
      ENNReal.ofReal (R.L.size Y * y) * (ENNReal.ofReal (R.L.size X) * C)) :
    A ≤ ENNReal.ofReal x * B + ENNReal.ofReal y * C := by
  apply R.L.cancel (X.pair Y)
  refine h.trans_eq ?_
  rw [R.L.size_pair, ENNReal.ofReal_mul (R.L.pos X).le, ENNReal.ofReal_mul (R.L.pos Y).le,
    ENNReal.ofReal_mul (R.L.pos X).le, mul_add]
  ac_rfl

theorem rect_bound (h : R.S.Gauge)
    (p : (R.sys X).pred a) (q : (R.sys Y).pred b) :
    (R.desk (X.pair Y)).height h
      ((R.sys (X.pair Y)).rect (R.cyl (X.inl Y) p) (R.cyl (X.inr Y) q)) ≤
      ENNReal.ofReal ((R.sys X).len p) * (R.desk Y).height h q +
      ENNReal.ofReal ((R.sys Y).len q) * (R.desk X).height h p := by
  apply R.normalize_bound (X := X) (Y := Y)
  rw [← view_cost, view_rect, h.pre_hom]
  exact (h.rect_le _ _ (R.move_apart ..)).trans_eq (by
    rw [move_cost, move_cost, len_move, len_move])

theorem corect_bound (h : R.S.Gauge)
    (p : (R.sys X).pred a) (q : (R.sys Y).pred b) :
    (R.desk (X.pair Y)).height h
      ((R.sys (X.pair Y)).corect (R.cyl (X.inl Y) p) (R.cyl (X.inr Y) q)) ≤
      ENNReal.ofReal ((R.sys X).len (⊤ : (R.sys X).pred a) - (R.sys X).len p) *
        (R.desk Y).height h q +
      ENNReal.ofReal ((R.sys Y).len (⊤ : (R.sys Y).pred b) - (R.sys Y).len q) *
        (R.desk X).height h p := by
  apply R.normalize_bound (X := X) (Y := Y)
  rw [← view_cost, view_corect, h.pre_hom]
  exact (h.corect_le _ _ (R.move_apart ..)).trans_eq (by
    rw [move_cost, move_cost, codim_move, codim_move])

def height (h : R.S.Gauge) : R.kit.Height where
  atWord X := (R.desk X).height h
  cyl_le f _ p := ((R.passage f).cost (h := h.toHeight) (h.val_smul _) p).le
  rect_le := R.rect_bound h
  corect_le := R.corect_bound h

def Coherent (W : R.S.Window) : Prop :=
  ∀ {X Y} (f : Word.Ar X Y), W.Compat W (R.S.rename (R.perm f))

def window {W : R.S.Window} (g : R.Coherent W) : R.kit.Window where
  atWord X := (R.desk X).window W
  scale := W.scale
  scale_eq _ := rfl
  compat f := (R.passage f).compat (g f)

theorem window_rect {W : R.S.Window} (g : R.Coherent W) (h : W.Rect) :
    (R.window g).Rect :=
  fun p q => Booth.sp_rect (R.view_cyl ..) (R.view_cyl ..) W (h _ _ (R.move_apart p q))

theorem window_depth {I J W : R.S.Window} (h : I.Depth J W)
    (g : R.Coherent I) (g' : R.Coherent J) (g'' : R.Coherent W) :
    (R.window g).Depth (R.window g') (R.window g'') :=
  fun X => (R.desk X).depth h

theorem pays (h : R.S.Gauge) {ι : Type*} [Fintype ι] {w : ι → ℝ} {W : ι → R.S.Window}
    (hh : h.Pays w W) (g : ∀ i, R.Coherent (W i)) :
    (R.height h).Pays w (fun i => R.window (g i)) :=
  fun X => (R.desk X).pays hh

end Realm
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Station.Atlasing
