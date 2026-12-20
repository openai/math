module
public import OAI.NumberTheory.BSD.RADCOM.C14.Drum.Early

/-!
# Adjoining an external register

Rectangle construction for stable strips and stitched threads; low cost
preserved on adjoining free cuts; cylinders of coherent flags remain
coherent.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C14.Drum
open Sheet Coh OAI.NumberTheory.HeckeWeil.AR Filter Topology

variable {W : Coh}

def rect (U : Thread W) (X : W.G.Back.Cut) : Thread W :=
  fun B w => U B w * X

def cyl (F : ℝ → Thread W) (A : W.C.Ob) : ℝ → Thread W :=
  fun s => rect (F s) (W.H A).full

variable {D : Drum W} {B : Box} {U : Thread W} {X : W.G.Back.Cut}
variable {A : W.C.Ob} {r : ℝ} {F : ℝ → Thread W}

theorem rect_apply (U : Thread W) (X B w) : rect U X B w = U B w * X := rfl

theorem cyl_apply (F : ℝ → Thread W) (A s B w) :
    cyl F A s B w = F s B w * (W.H A).full := rfl

variable [W.Here] [BackAPI] (h : D.Good)

theorem rect_full (D : Drum W) (A) :
    rect D.full (W.H A).full = (D.extend A).full := by
  funext B w
  rw [rect_apply, full_apply, full_apply, S_extend, W.H_mul, Ob.full_mul]

theorem cyl_full {s} (hs : F s = D.full) (A) :
    cyl F A s = (D.extend A).full := by
  rw [cyl, hs, rect_full]

omit [W.Here] [BackAPI] in
@[simp] theorem rect_bot (X : W.G.Back.Cut) : rect ⊥ X = ⊥ := by
  funext B w
  simp [rect_apply]

omit [W.Here] [BackAPI] in
theorem cyl_ceil {M} (hi : Ceil F M) (A) : Ceil (cyl F A) M := by
  intro t ht
  rw [cyl, hi ht, rect_bot]

theorem ladder_cyl (l : Ladder D.full F) (A) :
    Ladder (D.extend A).full (cyl F A) :=
  l.map (fun U => rect U _) (fun _ _ h _ _ _ => mul_le_mul' (h _ _) le_rfl)
    (rect_full ..) (rect_bot _)

include h

theorem Stable.rectangle {V} (v : D.Stable B V) (x : W.Regular A X) :
    (D.extend A).Stable B (fun w => V w * X) where
  regular w := (v.regular w).mul x
  q l := by rwₒ [q_extend, del_extend, Arr.map_mul_id, v.q l]
  p l := by rwₒ [p_extend, del_extend, Arr.map_mul_id, v.p l]

theorem Splits.rectangle (u : D.Splits B U) (x : W.Regular A X) :
    (D.extend A).Splits B (rect U X) where
  stable l := (u.stable l).rectangle h x
  split s w := by
    rw [rect_apply, ← u.split s, Cut.finset_sup_mul]
    apply Finset.sup_congr rfl
    intro i _
    have := u.part s i
    rwₒ [rect_apply, up_extend, Arr.map_mul_id]

theorem Stitched.rectangle (u : D.Stitched U r)
    (a : W.Register A) (x : W.Regular A X) :
    (D.extend A).Stitched (rect U X) (r * (OAI.NumberTheory.HeckeWeil.AR.len X / W.r A)) where
  stable B := (u.stable B).rectangle h x
  up l w := by
    rwₒ [rect_apply, rect_apply, up_extend, Arr.map_mul_id]
    exact mul_le_mul' (u.up l w) le_rfl
  len B w := by
    rw [rect_apply, Cut.len_mul ((u.stable B).regular w).le x.le, u.len, S_extend, W.r_mul,
      mul_mul_mul_comm _ (W.r A) _ _, mul_div_cancel₀ _ a.pos.ne']

theorem Stitched.cylinder (u : D.Stitched U r) (a : W.Register A) :
    (D.extend A).Stitched (rect U (W.H A).full) r := by
  have l : OAI.NumberTheory.HeckeWeil.AR.len (W.H A).full = W.r A := W.rk_H _
  simpa only [l, div_self a.pos.ne', mul_one] using
    u.rectangle h a a.bundle.regular_full

omit h in
theorem Stable.cost_rectangle {V} (v : D.Stable B V) (x : W.Free A X) (w) :
    (D.extend A).cost B (fun u => V u * X) w = D.cost B V w * len X := by
  rw [cost, cost, S_extend, (v.regular w).cost_mul x.toRegular, x.cost, mul_zero, zero_add]

theorem Calm.rectangle (u : D.Calm U) (x : W.Free A X) :
    (D.extend A).Calm (rect U X) where
  stable B := (u.stable B).rectangle h x.toRegular
  low B := by
    unfold rect
    simp only [(u.stable _).cost_rectangle x]
    simpa using (u.low B).mul_const (len X)

variable [DrumAPI]

theorem Chord.cylinder (f : D.Chord F) (a : W.Register A) :
    (D.extend A).Chord (cyl F A) :=
  ⟨ladder_cyl f.toLadder _, fun _ => ((f.stitched _).cylinder h a).canon (h.extend a)⟩

theorem Chord.mean_cyl (f : D.Chord F) (a : W.Register A) :
    (D.extend A).mean (cyl F A) = D.mean F :=
  pay_congr fun _ => ((f.stitched _).cylinder h a).frac (h.extend a)

variable [BackLocal] {p : Nat.Primes} {d w : ℝ}

omit h [BackAPI] [DrumAPI] in
theorem bar_extend (hd : 0 ≤ d) (p) {Z}
    (z : W.BHost (D.S B w) Z) (x : W.BHost A X) :
    (D.extend A).bar p d B w (Z * X) =
      D.bar p d B w Z ⊛ (W.place p).bar d A X :=
  (W.extended p).bar_mul hd z x

omit h [BackAPI] [BackLocal] [DrumAPI] [W.Here] in
theorem Down.of_extend {C}
    (c : (D.extend A).Down p d B C) : D.Down p d B C :=
  ⟨c.mem, c.nonneg, c.align, c.eq⟩

theorem Good.cross_product {C} (c : D.Down p d B C)
    (a : W.Register A) {Z}
    (z : W.BHost (D.S B w) Z) (x : W.BHost A X) :
    ((D.extend A).cross p d B C w).map ((D.extend A).bar p d B w (Z * X)) ≤
      (D.cross p d B C w).map (D.bar p d B w Z) ⊛ (W.place p).bar d A X := by
  rw [bar_extend c.nonneg _ z x, h.cross_extend a c.mem c.nonneg c.align.cross]
  refine (Arr.map_rmul_le (by wt) (by wt)).trans_eq ?_
  rw [Ob.map_id, inf_eq_left.mpr (by wt)]

theorem Coherent.cylinder (u : D.Coherent U r) (a : W.Register A) :
    (D.extend A).Coherent (rect U (W.H A).full) r where
  toStitched := u.toStitched.cylinder h a
  low := (u.calm.rectangle h a.neutral.free_full).low
  crossing := by
    have x := a.neutral.free_full.toBHost
    refine u.crossing.mono fun p hp d B C c w => ?_
    have c' := c.of_extend
    refine (h.cross_product c' a ((u.stable _).regular _).toBHost x).trans ?_
    rw [rect_apply, bar_extend c.nonneg _ ((u.stable _).regular _).toBHost x]
    exact Cut.rmul_mono (hp c' w) le_rfl

theorem Song.cylinder (f : D.Song F) (a : W.Register A) :
    (D.extend A).Song (cyl F A) :=
  ⟨f.toChord.cylinder h a, fun _ => ((f.coherent _).cylinder h a).canon (h.extend a)⟩

theorem Bright.cylinder (f : D.Bright F) (a : W.Register A) :
    (D.extend A).Bright (cyl F A) :=
  ⟨f.toSong.cylinder h a, cyl_full f.nn _⟩

end OAI.NumberTheory.BSD.RADCOM.C14.Drum
