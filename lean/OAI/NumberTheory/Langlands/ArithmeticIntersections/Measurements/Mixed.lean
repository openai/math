module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Kite
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Frame.StageFrame
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Splice
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PureWire.Duration
import OAI.NumberTheory.Langlands.RankedMoments

/-!
# Two embeddings to a common spectator screen

Here we assume the embeddings have the **interchange property**
for flags on kite wings. We deduce the crucial quietness of mixed
flags. For this we replicate them; thanks to interchange, and the
fact that within each single side we are working in a genuine
category (no common spectator), we retain precisely this format.
Thus the squared norm has only linear growth.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

open Elim
open scoped Ac

variable {I : Type} {c : Clock I}

namespace Kite

open Relabel

variable (p : Kite c)

abbrev dup : Kite c where
  C := p.C.tensor p.C
  X := p.X.tensor p.X
  Y := p.Y.tensor p.Y
  g := p.g.tensor p.g
  h := p.h.tensor p.h
  cm := by simp [p.cm]
  xm := by simp [p.xm]
  ym := by simp [p.ym]

def zip : Relabel (p.wire.tensor p.wire) p.dup.wire :=
  (shuffle p.C (p.X.tensor p.Y) p.C (p.X.tensor p.Y)).trans
    ((refl _).ten (shuffle p.X p.Y p.X p.Y))

variable {K : Ac} [Tensor K] [Abel K] [Measured K] [LengthComplete K] [TensorMeasured K]
  {F : Frame c K} (v : F.Valid)

def join (x y : F.Flag p.wire) := p.zip.act v (F.pack _ _ x y)

theorem join_split (x y : F.Flag p.wire) :
    p.join v x 0 + p.join v 0 y = p.join v x y := by
  rw [join, join, join, ← act_add, Frame.pack_zero, Frame.zero_pack, ← Frame.pack_split]

theorem dup_norm (x : F.Flag p.wire) (hx : x.mean = 0) :
    (p.join v x x).pair (p.join v x x) = 2 * x.pair x := by
  rw [join, pair_act, v.pair_pack, p.mass, hx]
  ring

private theorem dup_gate (x y : F.Flag p.wire) :
    p.dup.gate.act v (p.join v x y) =
      p.join v (p.gate.act v x) (p.gate.act v y) := by
  have e : p.zip.trans p.dup.gate = (p.gate.ten p.gate).trans p.zip :=
    Relabel.ext fun _ _ => rfl
  rw [join, ← trans_act, e, trans_act, ten_pack]
  rfl

private theorem join_ray (x x' y y' : F.Flag p.wire) (a) :
    ray (p.join v x y) (p.join v x' y') a =
      p.join v (ray x x' a) (ray y y' a) := by
  simp only [ray, join, Frame.pack_add, Frame.pack_scale, act_add, act_scale]

theorem dup_left (x x' : F.Flag p.X) (a) :
    p.dup.left v (F.pack _ _ x x') a =
      p.join v (p.left v x a) (p.left v x' a) := by
  have e : p.join v (p.port x) (p.port x') = p.dup.port (F.pack _ _ x x') := by
    simp only [join, zip, port, trans_act, shuffle_pack, ten_pack, refl_act,
      Frame.pack_zero_zero]
  rw [left, ← e, dup_gate, join_ray]
  rfl

theorem dup_right (y y' : F.Flag p.Y) (b) :
    p.dup.right v (F.pack _ _ y y') b =
      p.join v (p.right v y b) (p.right v y' b) := by
  have e : p.join v (p.starboard y) (p.starboard y') =
      p.dup.starboard (F.pack _ _ y y') := by
    simp only [join, zip, starboard, trans_act, shuffle_pack, ten_pack, refl_act,
      Frame.pack_zero_zero]
  rw [right, ← e, dup_gate, join_ray]
  rfl

end Kite

variable {O : Arith} {F : Frame c O.B} (h : F.Ground)
  {k : Hub O} {s : Screen O}

include h in
public theorem Frame.Ground.field (k : Hub O) : (F.field k).Valid :=
  (h.stage k).valid

public theorem Relabel.onField {X Y} (r : Relabel X Y) (x : (F.field k).Flag X) :
    r.act (h.field k) x = k.wire.slide (r.iso h.toLaw) x := by
  rfl

open Kite

variable (i j : k.wire.Emb s.W)

/-- Interchange identity. -/
@[expose] public def Interchange : Prop :=
  ∀ (p : Kite c) (x x' : (F.field k).Flag p.X) (y y' : (F.field k).Flag p.Y)
    (a a' b b' : Weights),
    let v := h.field k
    let L := i.pushF (p.left v x a)
    let L' := i.pushF (p.left v x' a')
    let R := j.pushF (p.right v y b)
    let R' := j.pushF (p.right v y' b')
    (L + R) + (L' + R') = (L + L') + (R + R')

namespace Interchange

variable (p : Kite c)

private def iso : IsoA (F p.wire ⊗ₒ F p.wire) (F p.dup.wire) :=
  (F.mul _ _).trans (p.zip.iso h.toLaw)

local notation "G" => F.field k
local notation "v" => h.field k

private theorem fst (z : (G).Flag p.wire) :
    s.W.slide (iso h p) (s.W.fstF (F p.wire) (i.pushF z)) =
      i.pushF (p.join v z 0) := by
  rw [← i.pushF_fstF, ← i.pushF_slide, join, Relabel.onField h, Frame.pack_zero,
    Frame.field_left, iso, k.wire.slide_trans]
  rfl

private theorem snd (z : (G).Flag p.wire) :
    s.W.slide (iso h p) (s.W.sndF (F p.wire) (i.pushF z)) =
      i.pushF (p.join v 0 z) := by
  rw [← i.pushF_sndF, ← i.pushF_slide, join, Relabel.onField h, Frame.zero_pack,
    Frame.field_right, iso, k.wire.slide_trans]
  rfl

private def mix (x : (G).Flag p.X) (y : (G).Flag p.Y) (a b) :=
  i.pushF (p.left v x a) + j.pushF (p.right v y b)

private theorem twice (x : (G).Flag p.X) (y : (G).Flag p.Y) (a b)
    (e : Interchange h i j) :
    s.W.slide (iso h p) (s.W.blend (mix h i j p x y a b) (mix h i j p x y a b)) =
      mix h i j p.dup ((G).pack _ _ x x) ((G).pack _ _ y y) a b := by
  simp only [mix, WireSys.blend, s.W.fstF_add, s.W.sndF_add, s.W.slide_add,
    fst, snd, dup_left, dup_right]
  have d := e p.dup ((G).pack _ _ x 0) ((G).pack _ _ 0 x)
    ((G).pack _ _ y 0) ((G).pack _ _ 0 y) a a b b
  simp only [dup_left, dup_right, left_zero, right_zero, ← i.pushF_add, ← j.pushF_add] at d
  exact d.trans (congrArg₂ (· + ·) (congrArg i.pushF (join_split ..))
    (congrArg j.pushF (join_split ..)))

private def cost (x : (G).Flag p.X) (y : (G).Flag p.Y) (a b : Weights) : ℝ :=
  2 * ((p.left v x a).pair (p.left v x a) + (p.right v y b).pair (p.right v y b))

private inductive Budget : ∀ {A}, s.W.Silk A → ℝ → Prop
  | mk (p : Kite c) (x : (G).Flag p.X) (y : (G).Flag p.Y) (a b)
      (hx : x.mean = 0) (hy : y.mean = 0) :
      Budget (mix h i j p x y a b) (cost h p x y a b)

variable {h i j}

public theorem quiet (e : Interchange h i j)
    (x : (G).Flag p.X) (y : (G).Flag p.Y) (hx : x.mean = 0) (hy : y.mean = 0) (a b) :
    s.W.Quiet (i.pushF (p.left v x a) + j.pushF (p.right v y b)) := by
  have m (p : Kite c) : s.W.mass (F p.wire) = 1 :=
    (s.mass _).trans ((h.rank _).trans p.mass)
  refine s.W.quiet_repeat (Budget h i j) ?_ _ _ (.mk p x y a b hx hy)
    (by rw [m]; exact zero_lt_one) ?_
  · rintro _ _ _ ⟨q,x',y',a',b',_,_⟩
    have d := sq_nonneg (dist (i.pushF (q.left v x' a')) (j.pushF (q.right v y' b')))
    rw [Score2.dist_sq_pair, i.pair_pushF, j.pair_pushF] at d
    rw [mix, Score2.toScore_add, Score.add_pair_self (Score2.l2 _) (Score2.l2 _),
      i.pair_pushF, j.pair_pushF, cost]
    linarith
  · rintro _ _ _ ⟨q,x',y',a',b',hx',hy'⟩
    refine .inl ⟨_, iso h q, ?_⟩
    have d : cost h q.dup ((G).pack _ _ x' x') ((G).pack _ _ y' y') a' b' =
        2 * cost h q x' y' a' b' := by
      rw [cost, dup_left, dup_right, dup_norm _ _ _ (q.left_mean _ _ hx' _),
        dup_norm _ _ _ (q.right_mean _ _ hy' _), ← mul_add]
      rfl
    rw [twice h i j q x' y' a' b' e, m, one_mul, ← two_mul, ← d]
    exact .mk _ _ _ _ _ (by simp [(v).mean_pack, hx']) (by simp [(v).mean_pack, hy'])

end Interchange
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements
