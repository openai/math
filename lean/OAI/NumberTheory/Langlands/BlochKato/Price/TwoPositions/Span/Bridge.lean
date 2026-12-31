module

public import OAI.NumberTheory.Langlands.BlochKato.Price.PairMap

/-! # The bridge category -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.Price.TwoPositions

open scoped Ac
variable {O K I : Type} [CommRing O] [CommRing K] [Algebra O K]
  {s : Set I} {P : Pre O K s}

structure Span (P : Pre O K s) where
  i : s
  j : s
  ne : i ≠ j
  both : {i.val, j.val} = s

namespace Span

variable {i : s}

def fire {x y : P.venue i} (a : Mor x y) : Module.End K P.V :=
  P.act i (stamp a)

section
variable {x y z : P.venue i}

lemma fire_add (a b : Mor x y) (v) :
    fire (a+b) v = fire a v + fire b v := by rw [fire, stamp_add, map_add]; rfl

lemma fire_zero (v) : fire (0 : Mor x y) v = 0 := by rw [fire, stamp_zero, map_zero]; rfl

lemma fire_fire (b : Mor y z) (a : Mor x y) (v) :
    fire b (fire a v) = fire (a ≫ₐ b) v := by
  unfold fire
  rw [stamp_seq, P.law, Module.End.mul_apply]

lemma fire_comm {j : s} (d : i ≠ j)
    (a : Mor x y) {u w : P.venue j} (b : Mor u w) (v) :
    fire a (fire b v) = fire b (fire a v) :=
  DFunLike.congr_fun (P.commute d (stamp a) (stamp b)).eq v

lemma fire_t (a : Mor x y) {u w : P.venue i} (b : Mor u w) (v v') :
    fire (a ⊗ₐ b) (P.t v v') = P.t (fire a v) (fire b v') := P.valid.nat ..

lemma fire_scale (r) (a : Mor x y) (v) :
    fire ((P.venue i).scale r a) v = algebraMap O K r • fire a v := by
  rw [fire, stamp_scale, LinearMap.map_smulₛₗ]; rfl

lemma fire_aid (a : Mor x y) (v) : fire (aid y) (fire a v) = fire a v := by
  rw [fire_fire, Mor.seq_aid]

end

structure Ob (S : Span P) where
  src : P.venue S.i
  dst : P.venue S.j
  v : P.V
  use_src : fire (aid src) v = v
  use_dst : fire (aid dst) v = v

variable {S : Span P} {x y z : S.Ob}

def square (x y : S.Ob) : AddSubgroup (Mor x.dst y.dst × Mor y.src x.src) where
  carrier := {p | fire p.1 x.v = fire p.2 y.v}
  zero_mem' := (fire_zero _).trans (fire_zero _).symm
  add_mem' h g :=
    (fire_add ..).trans ((congrArg₂ (·+·) h g).trans (fire_add ..).symm)
  neg_mem' {a} h := by
    change fire (-a.1) _ = fire (-a.2) _
    apply add_right_cancel (b := fire a.1 x.v)
    rw [← fire_add]
    change fire a.1 x.v = _ at h
    rw [h, ← fire_add, neg_add_cancel, neg_add_cancel, fire_zero, fire_zero]

def sqId (x : S.Ob) : square x x :=
  ⟨(aid _, aid _), x.use_dst.trans x.use_src.symm⟩

theorem match_sq (a : square x y) : fire a.val.1 x.v = fire a.val.2 y.v := a.property

def comp (a : square x y) (b : square y z) : square x z :=
  ⟨(a.val.1 ≫ₐ b.val.1, b.val.2 ≫ₐ a.val.2), by
    change fire (_ ≫ₐ _) _ = fire (_ ≫ₐ _) _
    rw [← fire_fire, match_sq, fire_comm S.ne.symm, match_sq, fire_fire]⟩

def nul (S : Span P) : S.Ob := ⟨0, 0, 0, map_zero _, map_zero _⟩

/-- Biproduced coupon: simultaneously include on source and target. -/
def pair (x y : S.Ob) : S.Ob where
  src := bip x.src y.src
  dst := bip x.dst y.dst
  v :=
    fire (bip.inl : Mor x.src (bip x.src y.src))
        (fire (bip.inl : Mor x.dst (bip x.dst y.dst)) x.v) +
    fire (bip.inr : Mor y.src (bip x.src y.src))
        (fire (bip.inr : Mor y.dst (bip x.dst y.dst)) y.v)
  use_src := by rw [map_add, fire_aid, fire_aid]
  use_dst := by
    rw [map_add, fire_comm S.ne.symm, fire_aid,
      fire_comm S.ne.symm (aid _), fire_aid]

theorem ext_sq {a b : square x y} (p : a.val.1 = b.val.1) (q : a.val.2 = b.val.2) :
    a = b := Subtype.ext (Prod.ext p q)

def cat (S : Span P) : Ac where
  Carrier := S.Ob
  Hom x y := square x y
  id := sqId
  seq := comp
  id_seq a := ext_sq (Mor.aid_seq a.val.1)
    (Mor.seq_aid a.val.2)
  seq_id a := ext_sq (Mor.seq_aid a.val.1)
    (Mor.aid_seq a.val.2)
  seq_assoc a b c := ext_sq (Mor.seq_assoc a.val.1 b.val.1 c.val.1)
    (Mor.seq_assoc c.val.2 b.val.2 a.val.2).symm
  add_seq a b c := ext_sq (Mor.add_seq a.val.1 b.val.1 c.val.1)
    (Mor.seq_add c.val.2 a.val.2 b.val.2)
  seq_add a b c := ext_sq (Mor.seq_add a.val.1 b.val.1 c.val.1)
    (Mor.add_seq b.val.2 c.val.2 a.val.2)
  zero := nul S
  id_zero := ext_sq (Mor.aid_zero (P.venue S.j)) (Mor.aid_zero (P.venue S.i))
  plus := pair
  inl {x y} := ⟨(bip.inl, bip.fst), by
    change fire (bip.inl : Mor x.dst (bip x.dst y.dst)) x.v =
      fire (bip.fst : Mor (bip x.src y.src) x.src) (pair x y).v
    dsimp only [pair]
    simp only [map_add, fire_fire, bip.inl_fst, bip.inr_fst, fire_zero, add_zero]
    rw [fire_comm S.ne, x.use_src]⟩
  inr {x y} := ⟨(bip.inr, bip.snd), by
    change fire (bip.inr : Mor y.dst (bip x.dst y.dst)) y.v =
      fire (bip.snd : Mor (bip x.src y.src) y.src) (pair x y).v
    dsimp only [pair]
    simp only [map_add, fire_fire, bip.inl_snd, bip.inr_snd, fire_zero, zero_add]
    rw [fire_comm S.ne, y.use_src]⟩
  fst {x y} := ⟨(bip.fst, bip.inl), by
    change fire (bip.fst : Mor (bip x.dst y.dst) x.dst) (pair x y).v =
      fire (bip.inl : Mor x.src (bip x.src y.src)) x.v
    dsimp only [pair]
    rw [map_add, fire_comm S.ne.symm, fire_comm S.ne.symm (bip.fst) (bip.inr)]
    simp only [fire_fire, bip.inl_fst, bip.inr_fst, fire_zero, map_zero, add_zero, x.use_dst]⟩
  snd {x y} := ⟨(bip.snd, bip.inr), by
    change fire (bip.snd : Mor (bip x.dst y.dst) y.dst) (pair x y).v =
      fire (bip.inr : Mor y.src (bip x.src y.src)) y.v
    dsimp only [pair]
    rw [map_add, fire_comm S.ne.symm, fire_comm S.ne.symm (bip.snd) (bip.inr)]
    simp only [fire_fire, bip.inl_snd, bip.inr_snd, fire_zero, map_zero, zero_add, y.use_dst]⟩
  inl_fst x y := ext_sq (bip.inl_fst x.dst y.dst) (bip.inl_fst x.src y.src)
  inl_snd x y := ext_sq (bip.inl_snd x.dst y.dst) (bip.inr_fst x.src y.src)
  inr_fst x y := ext_sq (bip.inr_fst x.dst y.dst) (bip.inl_snd x.src y.src)
  inr_snd x y := ext_sq (bip.inr_snd x.dst y.dst) (bip.inr_snd x.src y.src)
  total x y := ext_sq (bip.total x.dst y.dst) (bip.total x.src y.src)

section
variable {x y : S.cat}

def fuse (e : IsoA x.src y.src) (g : IsoA x.dst y.dst)
    (h : fire e.hom (fire g.hom x.v) = y.v) :
    IsoA x y where
  hom := ⟨(g.hom, e.inv), by
    change fire g.hom x.v = fire e.inv y.v
    rw [← h, fire_fire, e.hom_inv, fire_comm S.ne, x.use_src]⟩
  inv := ⟨(g.inv, e.hom), by
    change fire g.inv y.v = fire e.hom x.v
    rw [← h, fire_comm S.ne.symm, fire_fire, g.hom_inv, x.use_dst]⟩
  hom_inv := ext_sq g.hom_inv e.hom_inv
  inv_hom := ext_sq g.inv_hom e.inv_hom

end

def prod (x y : S.cat) : S.cat where
  src := x.src ⊗ₒ y.src
  dst := x.dst ⊗ₒ y.dst
  v := P.t x.v y.v
  use_src := by rw [← tMap_aid, fire_t, x.use_src, y.use_src]
  use_dst := by rw [← tMap_aid, fire_t, x.use_dst, y.use_dst]

def one (S : Span P) : S.cat :=
  ⟨tUnit _, tUnit _, P.u, P.valid.eu _, P.valid.eu _⟩

section
variable {x y z w : S.cat}

def out (f : Mor x y) : Mor x.dst y.dst := f.val.1
def src (f : Mor x y) : Mor x.src.op y.src.op := f.val.2.op

lemma component {f g : Mor x y} (a : out f = out g) (b : src f = src g) :
    f = g := ext_sq a b

def times (f : Mor x y) (g : Mor z w) :
    Mor (prod x z) (prod y w) :=
  ⟨(f.val.1 ⊗ₐ g.val.1, f.val.2 ⊗ₐ g.val.2), by
    change fire (f.val.1 ⊗ₐ g.val.1) (P.t x.v z.v) =
      fire (f.val.2 ⊗ₐ g.val.2) (P.t y.v w.v)
    rw [fire_t, fire_t, match_sq f, match_sq g]⟩

def scale (r : O) (f : Mor x y) : Mor x y :=
  ⟨((P.venue S.j).scale r f.val.1, (P.venue S.i).scale r f.val.2), by
    change fire ((P.venue S.j).scale r f.val.1) x.v =
      fire ((P.venue S.i).scale r f.val.2) y.v
    rw [fire_scale, fire_scale, match_sq f]⟩

end

lemma local_all (S : Span P) (v) : P.Local S.i S.j v := by
  change P.Lives {_, _} _
  rw [S.both]
  exact fun i h => (h i.property).elim

section
open scoped Classical

lemma has_colors (x : S.cat) :
    ∃ a : P.toBase.Maps, a S.i = spot x.src ∧ a S.j = spot x.dst ∧
      P.toBase.op {S.i, S.j} a x.v = x.v := by
  obtain ⟨a, i, j⟩ := P.two S.ne (spot x.src) (spot x.dst)
  refine ⟨a, i, j, ?_⟩
  rw [P.op_gate S.ne, i, j]
  change fire (aid _) (fire (aid _) _) = _
  rw [x.use_dst, x.use_src]

lemma on (S : Span P) (v) :
    P.toBase.On ↑({S.i, S.j} : Finset s) v :=
  P.local_on (local_all S v)

def associator (x y z : S.cat) :
    IsoA (prod (prod x y) z) (prod x (prod y z)) :=
  fuse (tAssoc x.src y.src z.src) (tAssoc x.dst y.dst z.dst) (by
    obtain ⟨a, ai, aj, ax⟩ := has_colors x
    obtain ⟨b, bi, bj, by'⟩ := has_colors y
    obtain ⟨c, ci, cj, cz⟩ := has_colors z
    have h := P.valid.assoc _ a b c (S.on x.v) (S.on y.v) (S.on z.v)
    rw [ax, by', cz, P.op_gate S.ne] at h
    rw [ai, aj, bi, bj, ci, cj] at h
    exact h)

def braid (x y : S.cat) : IsoA (prod x y) (prod y x) :=
  fuse (tBraid x.src y.src) (tBraid x.dst y.dst) (by
    obtain ⟨a, ai, aj, ax⟩ := has_colors x
    obtain ⟨b, bi, bj, by'⟩ := has_colors y
    have h := P.valid.braid _ a b (S.on x.v) (S.on y.v)
    rw [ax, by', P.op_gate S.ne, ai, aj, bi, bj] at h
    exact h)

def left (x : S.cat) : IsoA (prod S.one x) x :=
  fuse (tLUnit x.src) (tLUnit x.dst) (by
    obtain ⟨a, ai, aj, ax⟩ := has_colors x
    have h := P.valid.left _ a (S.on x.v)
    rw [ax, P.op_gate S.ne, ai, aj] at h
    exact h)

def right (x : S.cat) : IsoA (prod x S.one) x :=
  fuse (tRUnit x.src) (tRUnit x.dst) (by
    obtain ⟨a, ai, aj, ax⟩ := has_colors x
    have h := P.valid.right _ a (S.on x.v)
    rw [ax, P.op_gate S.ne, ai, aj] at h
    exact h)

end

@[instance_reducible]
def tensor (S : Span P) : Tensor S.cat where
  tObj := prod
  tMap := times
  tAssoc := associator
  tBraid := braid
  tUnit := S.one
  tLUnit := left
  tRUnit := right
  tMap_aid x y := component
    (tMap_aid x.dst y.dst)
    (tMap_aid x.src.op y.src.op)
  tMap_seq a b c d := component
    (tMap_seq (out a) (out b) (out c) (out d))
    (tMap_seq (src a) (src b) (src c) (src d))
  add_tMap a b c := component
    (add_tMap (out a) (out b) (out c))
    (add_tMap (src a) (src b) (src c))
  tMap_add a b c := component
    (tMap_add (out a) (out b) (out c))
    (tMap_add (src a) (src b) (src c))
  tAssoc_nat a b c := component
    (tAssoc_nat (out a) (out b) (out c))
    (tAssoc_nat (src a) (src b) (src c))
  tPentagon w x y z := component
    (tPentagon w.dst x.dst y.dst z.dst)
    (tPentagon w.src.op x.src.op y.src.op z.src.op)
  tBraid_nat a b := component
    (tBraid_nat (out a) (out b))
    (tBraid_nat (src a) (src b))
  tSymmetry x y := component
    (tSymmetry x.dst y.dst)
    (tSymmetry x.src.op y.src.op)
  tHexagon x y z := component
    (tHexagon x.dst y.dst z.dst)
    (tHexagon x.src.op y.src.op z.src.op)
  tLUnit_nat a := component
    (tLUnit_nat (out a))
    (tLUnit_nat (src a))
  tRUnit_nat a := component
    (tRUnit_nat (out a))
    (tRUnit_nat (src a))
  tTriangle x y := component
    (tTriangle x.dst y.dst)
    (tTriangle x.src.op y.src.op)

def venue (S : Span P) : Venue O where
  ac := S.cat
  tensor := S.tensor
  scale := scale
  scale_add r a b := component
    ((P.venue S.j).scale_add r (out a) (out b))
    ((P.venue S.i).op.scale_add r (src a) (src b))
  add_scale r s a := component
    ((P.venue S.j).add_scale r s (out a))
    ((P.venue S.i).op.add_scale r s (src a))
  mul_scale r s a := component
    ((P.venue S.j).mul_scale r s (out a))
    ((P.venue S.i).op.mul_scale r s (src a))
  one_scale a := component
    ((P.venue S.j).one_scale (out a))
    ((P.venue S.i).op.one_scale (src a))
  scale_seq r a b := component
    ((P.venue S.j).scale_seq r (out a) (out b))
    ((P.venue S.i).op.scale_seq r (src a) (src b))
  seq_scale r a b := component
    ((P.venue S.j).seq_scale r (out a) (out b))
    ((P.venue S.i).op.seq_scale r (src a) (src b))
  scale_tMap r a b := component
    ((P.venue S.j).scale_tMap r (out a) (out b))
    ((P.venue S.i).op.scale_tMap r (src a) (src b))
  tMap_scale r a b := component
    ((P.venue S.j).tMap_scale r (out a) (out b))
    ((P.venue S.i).op.tMap_scale r (src a) (src b))

end Span
end OAI.NumberTheory.Langlands.BlochKato.Price.TwoPositions
