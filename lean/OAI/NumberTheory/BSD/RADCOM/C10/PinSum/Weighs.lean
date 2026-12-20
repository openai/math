module

public import OAI.NumberTheory.BSD.RADCOM.C10.PinSum.Defs

/-!
# Weighing disjoint unions

Pin sums transport legality of covariances; sums of contexts transport
context weights. These are block matrix calculations independent of kit.

We also construct pin sums and sums of contexts.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10

variable {I J K : Type} [Finite I] [Finite J]
variable {I' J' K' : Type} [Finite I'] [Finite J']

namespace Split

variable {i : I ↪ K} {j : J ↪ K} (s : Split i j)
variable {i' : I' ↪ K'} {j' : J' ↪ K'} (t : Split i' j')
variable (A : QMat I I') (B : QMat J J')

theorem symm_qblock : s.symm.qblock t.symm B A = s.qblock t A B :=
  add_comm ..

theorem qblock_adj : (s.qblock t A B).adj = t.qblock s A.adj B.adj := by
  simp [qblock, QMat.mul_assoc]

theorem qblock_zero : s.qblock t 0 0 = 0 := by simp [qblock]

theorem qblock_sub (A' : QMat I I') (B' : QMat J J') :
    s.qblock t (A - A') (B - B') = s.qblock t A B - s.qblock t A' B' := by
  simp only [qblock, QMat.mul_sub, QMat.sub_mul]
  rw [sub_add_sub_comm]

theorem qblock_one [Finite K] : s.qblock s 1 1 = 1 := by
  rw [qblock, QMat.mul_one, QMat.mul_one, s.resolution]

theorem left_qblock :
    QMat.select i * s.qblock t A B = A * QMat.select i' := by
  simp [qblock, QMat.mul_add, ← QMat.mul_assoc, QMat.select_mul_adj i.injective, s.orthogonal]

theorem right_qblock :
    QMat.select j * s.qblock t A B = B * QMat.select j' := by
  rw [← s.symm_qblock, left_qblock]

theorem qblock_left :
    s.qblock t A B * (QMat.select i').adj = (QMat.select i).adj * A := by
  simp [qblock, QMat.add_mul, QMat.mul_assoc, QMat.select_mul_adj i'.injective, t.symm.orthogonal]

theorem qblock_right :
    s.qblock t A B * (QMat.select j').adj = (QMat.select j).adj * B := by
  rw [← s.symm_qblock, qblock_left]

include s in
theorem row_ext {L : Type} {M N : QMat K L}
    (hl : QMat.select i * M = QMat.select i * N)
    (hr : QMat.select j * M = QMat.select j * N) : M = N := by
  apply QMat.ext
  intro k l
  induction k using s.eliminate with
  | left a =>
    simpa only [QMat.select_mul_apply] using congrArg (fun m : QMat I L => m a l) hl
  | right a =>
    simpa only [QMat.select_mul_apply] using congrArg (fun m : QMat J L => m a l) hr

include s in
theorem col_ext {L : Type} {M N : QMat L K}
    (hl : M * (QMat.select i).adj = N * (QMat.select i).adj)
    (hr : M * (QMat.select j).adj = N * (QMat.select j).adj) : M = N := by
  apply QMat.ext
  intro l k
  induction k using s.eliminate with
  | left a =>
    simpa only [QMat.mul_adj_select_apply] using congrArg (fun m : QMat L I => m l a) hl
  | right a =>
    simpa only [QMat.mul_adj_select_apply] using congrArg (fun m : QMat L J => m l a) hr

theorem qblock_mul {I'' J'' K'' : Type} [Finite I''] [Finite J'']
    {i'' : I'' ↪ K''} {j'' : J'' ↪ K''} (u : Split i'' j'')
    (A' : QMat I' I'') (B' : QMat J' J'') :
    s.qblock t A B * t.qblock u A' B' = s.qblock u (A * A') (B * B') := by
  apply s.row_ext
  · rw [← QMat.mul_assoc, left_qblock, QMat.mul_assoc, left_qblock, left_qblock, QMat.mul_assoc]
  · rw [← QMat.mul_assoc, right_qblock, QMat.mul_assoc, right_qblock, right_qblock, QMat.mul_assoc]

theorem qblock_select [Finite K] {l : I ↪ I'} {r : J ↪ J'} {e : K ↪ K'}
    (hl : l.trans i' = i.trans e) (hr : r.trans j' = j.trans e) :
    QMat.select e = s.qblock t (QMat.select l) (QMat.select r) := by
  apply s.row_ext
  · rw [left_qblock, QMat.select_mul, QMat.select_mul]
    exact congrArg (fun u : I ↪ K' => QMat.select u) hl.symm
  · rw [right_qblock, QMat.select_mul, QMat.select_mul]
    exact congrArg (fun u : J ↪ K' => QMat.select u) hr.symm

variable (X : HMat I) (Y : HMat J)

theorem mat_block : (s.block X Y).mat = s.qblock s X.mat Y.mat := rfl

theorem symm_block : s.symm.block Y X = s.block X Y := add_comm ..

theorem select_left : (s.block X Y).select i = X := by
  apply HMat.ext
  rw [HMat.mat_select, mat_block, left_qblock, QMat.mul_assoc,
    QMat.select_mul_adj i.injective, QMat.mul_one]

theorem select_right : (s.block X Y).select j = Y := by
  rw [← s.symm_block, select_left]

theorem block_sub (X' : HMat I) (Y' : HMat J) :
    s.block (X - X') (Y - Y') = s.block X Y - s.block X' Y' :=
  HMat.ext (s.qblock_sub s ..)

theorem block_one [Finite K] : s.block 1 1 = 1 :=
  HMat.ext s.qblock_one

theorem block_select [Finite K] {l : I ↪ I'} {r : J ↪ J'} {e : K ↪ K'}
    (hl : l.trans i' = i.trans e) (hr : r.trans j' = j.trans e)
    (X' : HMat I') (Y' : HMat J') :
    (t.block X' Y').select e = s.block (X'.select l) (Y'.select r) := by
  apply HMat.ext
  rw [HMat.mat_select, mat_block, s.qblock_select t hl hr, qblock_mul, qblock_adj, qblock_mul]
  rfl

theorem block_quad (x : QCol K) :
    (s.block X Y).quad x =
    X.quad (QMat.select i * x) + Y.quad (QMat.select j * x) := by
  rw [block, HMat.add_quad]
  simp only [HMat.quad, HMat.mat_pull, QMat.adj_mul, QMat.mul_assoc]

theorem block_posDef {X : HMat I} {Y : HMat J} (hx : X.PosDef) (hy : Y.PosDef) :
    (s.block X Y).PosDef := by
  intro x h
  rw [block_quad]
  by_cases hl : QMat.select i * x = 0
  · have hr : QMat.select j * x ≠ 0 := by
      intro he
      exact h <| s.row_ext (by rw [hl, QMat.mul_zero]) (by rw [he, QMat.mul_zero])
    rw [hl, HMat.quad_zero, zero_add]
    exact hy hr
  · exact add_pos_of_pos_of_nonneg (hx hl) (HMat.quad_nonneg hy.nonneg _)

end Split

variable {P : Pins I} {Q : Pins J} {R : Pins K}
variable {e : PinEmb P R} {f : PinEmb Q R}

namespace PinSum

variable (s : PinSum e f)

theorem mat : R.mat = s.anc.qblock s.pin P.mat Q.mat := by
  apply s.pin.col_ext
  · rw [e.compat, Split.qblock_left]
  · rw [f.compat, Split.qblock_right]

theorem cov : R.mat.cov = s.anc.block P.mat.cov Q.mat.cov := by
  apply HMat.ext
  rw [HMat.mat_cov, s.mat, Split.qblock_adj, Split.qblock_mul]
  rfl

variable [Finite K]

theorem base : R.base = s.anc.block P.base Q.base := by
  unfold Pins.base
  rw [s.cov, Split.block_sub, Split.block_one]

include s in
theorem base_posDef (hp : P.base.PosDef) (hq : Q.base.PosDef) : R.base.PosDef := by
  rw [s.base]
  exact s.anc.block_posDef hp hq

theorem base_inv {X : HMat I} {Y : HMat J} (hx : P.base.mat * X.mat = 1)
    (hy : Q.base.mat * Y.mat = 1) :
    R.base.mat * (s.anc.block X Y).mat = 1 := by
  rw [s.base, Split.mat_block, Split.mat_block, Split.qblock_mul, hx, hy, Split.qblock_one]

theorem legal {X : HMat I} {Y : HMat J} (hx : P.Legal X) (hy : Q.Legal Y) :
    R.Legal (s.anc.block X Y) := by
  obtain ⟨A, ha, ha'⟩ := hx.above
  obtain ⟨B, hb, hb'⟩ := hy.above
  refine ⟨s.base_posDef hx.base_pos hy.base_pos, _, s.base_inv ha hb, ?_⟩
  rw [← Split.block_sub]
  exact s.anc.block_posDef ha' hb'

include s in
/-- A sum of free embeddings is free. -/
theorem free
    {P' : Pins I'} {Q' : Pins J'} {R' : Pins K'}
    {e' : PinEmb P' R'} {f' : PinEmb Q' R'} (t : PinSum e' f')
    {a : PinEmb P P'} {b : PinEmb Q Q'} {c : PinEmb R R'}
    (hl : a.trans e' = e.trans c) (hr : b.trans f' = f.trans c)
    (ha : a.Free) (hb : b.Free) : c.Free := by
  obtain ⟨A, ha, ha'⟩ := ha
  obtain ⟨B, hb, hb'⟩ := hb
  have hi := s.anc.qblock_select t.anc (l := a.anc) (r := b.anc) (e := c.anc)
    (congrArg PinEmb.anc hl) (congrArg PinEmb.anc hr)
  have hj := s.pin.qblock_select t.pin (l := a.pin) (r := b.pin) (e := c.pin)
    (congrArg PinEmb.pin hl) (congrArg PinEmb.pin hr)
  refine ⟨t.pin.qblock t.anc A B, ?_, ?_⟩
  · rw [hi, Split.qblock_adj, Split.qblock_mul, ha, hb, Split.qblock_zero]
  · rw [t.mat, Split.qblock_mul, ha', hb', Split.qblock_sub, Split.qblock_one, hj,
      Split.qblock_adj, Split.qblock_mul]

end PinSum

variable [Finite K]

/-- Compatible sums preserve context weights. -/
theorem Ctx.Sum.weighs {a : Ctx P} {b : Ctx Q} {c : Ctx R}
    (u : Ctx.Sum e f a b c) (s : PinSum e f)
    {X : HMat I} {Y : HMat J} (ha : a.Weighs X) (hb : b.Weighs Y) :
    c.Weighs (s.anc.block X Y) := by
  have t := u.toSum.pinSum
  constructor
  · exact t.base_posDef ha.pos hb.pos
  · exact s.free t u.left_comm u.right_comm ha.free hb.free
  · obtain ⟨A, ha₁, ha₂⟩ := ha.covariance
    obtain ⟨B, hb₁, hb₂⟩ := hb.covariance
    refine ⟨_, t.base_inv ha₁ hb₁, ?_⟩
    rw [ha₂, hb₂]
    exact (s.anc.block_select t.anc
      (l := a.incl.anc) (r := b.incl.anc) (e := c.incl.anc)
      (congrArg PinEmb.anc u.left_comm) (congrArg PinEmb.anc u.right_comm) A B).symm

end OAI.NumberTheory.BSD.RADCOM.C10

namespace OAI.NumberTheory.BSD.RADCOM.C10

variable {I J K : Type} [Finite I] [Finite J] [Finite K]

namespace Pins

variable (P : Pins I) (Q : Pins J)

/-- Disjoint union with literal sum types. -/
@[instance_reducible]
def disjoint : Pins (I ⊕ J) where
  J := P.J ⊕ Q.J
  mat := (Split.inl_inr ..).qblock (Split.inl_inr ..) P.mat Q.mat

def disjointLeft : PinEmb P (P.disjoint Q) :=
  ⟨.inl, .inl, (Split.inl_inr ..).qblock_left (Split.inl_inr ..) _ _⟩

def disjointRight : PinEmb Q (P.disjoint Q) :=
  ⟨.inr, .inr, (Split.inl_inr ..).qblock_right (Split.inl_inr ..) _ _⟩

theorem pinSum_disjoint :
    PinSum (P.disjointLeft Q) (P.disjointRight Q) :=
  ⟨Split.inl_inr .., Split.inl_inr ..⟩

end Pins

variable {P : Pins I} {Q : Pins J} {R : Pins K}
variable {L : Type} {S : Pins L}

/-- Check embedding compatibility on columns coming from a smaller system. -/
theorem PinEmb.compat_cols (e : PinEmb P R) (u : PinEmb P S)
    {a : K ↪ L} {p : R.J ↪ S.J} (ha : e.anc.trans a = u.anc) (hp : e.pin.trans p = u.pin) :
    S.mat * (QMat.select p).adj * (QMat.select e.pin).adj =
      (QMat.select a).adj * R.mat * (QMat.select e.pin).adj := by
  rw [QMat.mul_assoc, ← QMat.adj_mul, QMat.select_mul, QMat.mul_assoc _ R.mat, e.compat,
    ← QMat.mul_assoc (QMat.select a).adj, ← QMat.adj_mul, QMat.select_mul]
  rw [show p ∘ e.pin = u.pin from congrArg DFunLike.coe hp,
      show a ∘ e.anc = u.anc from congrArg DFunLike.coe ha]
  exact u.compat

namespace PinSum

variable {e : PinEmb P R} {f : PinEmb Q R} (s : PinSum e f)

section

variable (u : PinEmb P S) (v : PinEmb Q S)
  (ha : Sep u.anc v.anc) (hp : Sep u.pin v.pin)

/-- Glue embeddings whose anchor images and pin images are disjoint. -/
def glue (s : PinSum e f) (u : PinEmb P S) (v : PinEmb Q S)
    (ha : Sep u.anc v.anc) (hp : Sep u.pin v.pin) : PinEmb R S where
  anc := s.anc.glue u.anc v.anc ha
  pin := s.pin.glue u.pin v.pin hp
  compat := by
    apply s.pin.col_ext
    · exact e.compat_cols u
        (Function.Embedding.ext (s.anc.glue_left u.anc v.anc ha))
        (Function.Embedding.ext (s.pin.glue_left u.pin v.pin hp))
    · exact f.compat_cols v
        (Function.Embedding.ext (s.anc.glue_right u.anc v.anc ha))
        (Function.Embedding.ext (s.pin.glue_right u.pin v.pin hp))

theorem left_glue : e.trans (s.glue u v ha hp) = u :=
  PinEmb.ext
    (Function.Embedding.ext (s.anc.glue_left u.anc v.anc ha))
    (Function.Embedding.ext (s.pin.glue_left u.pin v.pin hp))

theorem right_glue : f.trans (s.glue u v ha hp) = v :=
  PinEmb.ext
    (Function.Embedding.ext (s.anc.glue_right u.anc v.anc ha))
    (Function.Embedding.ext (s.pin.glue_right u.pin v.pin hp))

end

include s in
theorem emb_ext {u v : PinEmb R S} (hl : e.trans u = e.trans v) (hr : f.trans u = f.trans v) :
    u = v := by
  apply PinEmb.ext
  · ext k
    exact s.anc.eliminate k
      (fun i => congrArg (fun m => m.anc i) hl)
      (fun j => congrArg (fun m => m.anc j) hr)
  · ext k
    exact s.pin.eliminate k
      (fun i => congrArg (fun m => m.pin i) hl)
      (fun j => congrArg (fun m => m.pin j) hr)

section

variable {I' J' : Type} [Finite I'] [Finite J'] {P' : Pins I'} {Q' : Pins J'}
  {e' : PinEmb P' S} {f' : PinEmb Q' S} (t : PinSum e' f')
  (u : PinEmb P P') (v : PinEmb Q Q')

/-- Map sums to sums. -/
def map (s : PinSum e f) (t : PinSum e' f') (u : PinEmb P P') (v : PinEmb Q Q') : PinEmb R S :=
  s.glue (u.trans e') (v.trans f')
    (fun _ _ => t.anc.disj _ _) (fun _ _ => t.pin.disj _ _)

theorem left_map : e.trans (s.map t u v) = u.trans e' :=
  s.left_glue ..

theorem right_map : f.trans (s.map t u v) = v.trans f' :=
  s.right_glue ..

end

include s in
/-- Enlarge just the left side. -/
theorem extend {I' : Type} [Finite I'] {P' : Pins I'} (g : PinEmb P P') :
    ∃ (R' : Pins (I' ⊕ J)) (g' : PinEmb R R') (e' : PinEmb P' R'),
      PinSum e' (f.trans g') ∧ g.trans e' = e.trans g' := by
  have t := P'.pinSum_disjoint Q
  refine ⟨_, s.map t g (.refl Q), _, ?_, (s.left_map t g _).symm⟩
  rw [s.right_map]
  exact t

end PinSum

theorem Desk.exists_sum (a b : Desk) (h : Sep a.shade b.shade) (k : Sep a.paint b.paint) :
    ∃ d, Nonempty (Desk.Sum a b d) := by
  have t := a.P.pinSum_disjoint b.P
  let d : Desk := {
    I := a.I ⊕ b.I
    P := a.P.disjoint b.P
    shade := stitch _ _ h
    paint := stitch _ _ k
  }
  exact ⟨d, ⟨{
    left := ⟨a.P.disjointLeft b.P, fun _ => rfl, fun _ => rfl⟩
    right := ⟨a.P.disjointRight b.P, fun _ => rfl, fun _ => rfl⟩
    anc := t.anc
    pin := t.pin
  }⟩⟩

namespace PinSum

variable {e : PinEmb P R} {f : PinEmb Q R}
variable (s : PinSum e f)
include s

theorem exists_sum_sep (a : Ctx P) (b : Ctx Q) (h : Sep a.shade b.shade) (k : Sep a.paint b.paint) :
    ∃ c, Nonempty (Ctx.Sum e f a b c) := by
  obtain ⟨d, ⟨t⟩⟩ := Desk.exists_sum a.toDesk b.toDesk h k
  exact ⟨⟨d, s.map t.pinSum a.incl b.incl⟩, ⟨t,
    (s.left_map t.pinSum ..).symm, (s.right_map t.pinSum ..).symm⟩⟩

theorem exists_sum_left (a : Ctx P) {Y} (hb : ∃ b : Ctx Q, b.Weighs Y) :
    ∃ (b : Ctx Q) (c : Ctx R), b.Weighs Y ∧ Nonempty (Ctx.Sum e f a b c) := by
  obtain ⟨b, hb⟩ := hb
  obtain ⟨i, hi⟩ := exists_sep (κ := b.I) a.shade
  obtain ⟨j, hj⟩ := exists_sep (κ := b.P.J) a.paint
  let b' : Ctx Q := { b with shade := i, paint := j }
  obtain ⟨c, hc⟩ := s.exists_sum_sep a b' hi hj
  exact ⟨b', c, ⟨hb.pos, hb.free, hb.covariance⟩, hc⟩

/-- Produce contexts of given weights forming a disjoint union.
Combine with `Ctx.Sum.weighs` to obtain the weight of the union. -/
theorem exists_sum {X Y} (ha : ∃ a : Ctx P, a.Weighs X) (hb : ∃ b : Ctx Q, b.Weighs Y) :
    ∃ (a : Ctx P) (b : Ctx Q) (c : Ctx R), a.Weighs X ∧ b.Weighs Y ∧ Nonempty (Ctx.Sum e f a b c) := by
  obtain ⟨a, ha⟩ := ha
  obtain ⟨b, c, hb', h⟩ := s.exists_sum_left a hb
  exact ⟨a, b, c, ha, hb', h⟩

end PinSum
end OAI.NumberTheory.BSD.RADCOM.C10
