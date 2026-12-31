module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Slip

/-! The translated tape with slots. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open ArithmeticIntersections Arith Toric Shutter
open scoped Ac

variable {B : Base} {L : ℝ} {G : Type} {Y : Yard B L} [Full B.R]
variable [Fintype G] {s : Shirt Y G} {ι : Type} [Fintype ι]

namespace Yard

abbrev peg (Y : Yard B L) (I : Box L) : Radii B :=
  ⟨Y.bolt.S I,fun p => Y.bolt.radS p I⟩

omit [Full B.R] in
lemma square (Y : Yard B L) (I σ) : (Y.peg I).Square σ where
  refl _ _ := by
    unfold Radii.gen peg
    dsimp
    rw [(Y.valid 1).radS_self,Bundle.map_aid]
  trans _ _ a b := by
    unfold Radii.gen peg
    dsimp
    rw [←Bundle.map_seq,(Y.valid 1).radS_trans _ _ a b]
  comm _ _ _ a b e := by
    unfold Radii.gen peg
    dsimp
    rw [←Bundle.map_seq,←Bundle.map_seq,(Y.valid 1).radS_comm _ _ _ a b e]

end Yard
namespace Bobbin

variable (b : Bobbin s ι) (d : s.Valid) (t : Shirt.Spool Y b.base)

/-- Translated slots, without reindexing. -/
abbrev plank (I : Box L) : Radii B where
  obj := b.fabric d I
  rad p u w := enact _ _ (s.erase p I u w)

abbrev stave : Reed B L where
  g := s.g
  c := 1
  split := s.split
  wire := t.toRadii
  slot I := {(b.plank d I).shift b.base with obj := fun w => b.fabric d I (b.base+w)}
  emit I w := enact _ _ (shout t I w)
  res I K w := enact _ _ (s.inc I K (b.base+w))
  cross p I K w x y := b.cross d p x y I K (b.base+w)

end Bobbin
namespace Bobbin.Good
variable [depth : ETape.DepthAPI]
variable {b : Bobbin s ι} (h : b.Good) (d : s.Valid)
include h d


lemma plank_gen (p I) {u w} (l : u ≤ w) :
    (b.plank d I).gen p u w = s.erase p I u w :=
  enacted ((d.damped p I h l).travels (quiet ..))

lemma square (I σ) : (b.plank d I).Square σ := by
  have tr : (b.plank d I).Tracks (Y.peg I) σ (fun w => (s.active I w).incl) := by
    intro p u w _ _ l
    rw [h.plank_gen d p I l]
    exact pinch_incl (d.radial p I l)
  exact tr.sub (fun _ _ => Sb.incl_monic _) (Y.square I σ)

variable (t : Shirt.Spool Y b.base)

lemma stave_rad (p I) {u w} (l : u ≤ w) :
    ((b.stave d t).slot I).gen p u w = s.erase p I (b.base+u) (b.base+w) :=
  h.plank_gen d p I (add_le_add le_rfl l)

lemma damped (p I) {u w} (l : u ≤ w) :
    Damped ((b.stave d t).S I w) ((b.stave d t).S I u)
      (((b.stave d t).slot I).gen p u w) p
      (I.lowerDepth p (w-u)) (I.upperDepth p (w-u)) := by
  rw [h.stave_rad d t p I l, ←add_sub_add_left_eq_sub w u b.base]
  exact d.damped p I h (add_le_add le_rfl l)

omit [ETape.DepthAPI]

lemma stave_res {I K} (w) (k : K ≤ I) :
    (b.stave d t).resG I K w = s.inc I K (b.base+w) :=
  enacted (d.inc _ h k)

variable [∀ i, (s.ray.v i).canSpec.Good]
variable {t} (tq : s.Spun b.core t)
include tq

lemma stave_emit (I) {w} (n : 0 ≤ w) :
    (b.stave d t).emitG I w = shout t I w :=
  enacted (shouts d h tq I n)


lemma res_emit {I K w} (k : K ≤ I) (n : 0 ≤ w) :
    (b.stave d t).resG I K w ≫ₐ (b.stave d t).emitG I w =
      (b.stave d t).emitG K w := by
  have e : Y.bolt.resG I K (b.base+w) ≫ₐ Y.bolt.evG I (b.base+w) =
      Y.bolt.evG K (b.base+w) := by
    rw [ETape.resG,ETape.evG,←Bundle.map_seq,(Y.valid 1).res_ev k (add_nonneg h.nn n)]
  rw [h.stave_res d t _ k,h.stave_emit d tq I n,h.stave_emit d tq K n,shout,
    ←Mor.seq_assoc, Shirt.inc,pinch_incl (d.res _ k),
    Mor.seq_assoc,←Mor.seq_assoc (Y.bolt.resG ..),e]

lemma slip_emit {p} (a : p ∈ s.split) (x y I) {w} (n : 0 ≤ w) :
    (B.P.reduce p x y).map ((b.stave d t).emit I w) =
      b.slip d p x y I (b.base+w) ≫ₐ (B.P.reduce p x y).map (Y.bolt.ev I (b.base+w)) ≫ₐ
        (B.P.reduce p x y).map (t.q w) := by
  rw [←AF.map_seq]
  refine Eq.symm ((h.printable d a I _).print_square _ _ _ ?_)
  rw [Bundle.map_seq _ (Y.bolt.T _)]
  exact (h.stave_emit d tq I n).symm


lemma cross_emit {p j I K x y w} (a : p ∈ s.split) (c : Cross p j I K x y) (n : 0 ≤ w) :
    (b.stave d t).cross p I K w x y ≫ₐ
      (B.P.reduce p x y).map ((b.stave d t).emit I w) =
    (B.P.reduce p x y).map ((b.stave d t).emit K w) := by
  rw [h.slip_emit d tq a _ _ _ n,h.slip_emit d tq a _ _ _ n]
  change b.cross _ _ _ _ _ _ _ ≫ₐ _ = _
  rw [←Mor.seq_assoc,h.crossing d a c,Mor.seq_assoc,
    ←Mor.seq_assoc (Y.bolt.cross ..),(Y.valid 1).cross_ev c (add_nonneg h.nn n)]

lemma together {u : Finset (Box L)} {w} (p : Shirt.Apart u)
    (m : ∑ I ∈ u, s.mass I ≤ w) :
    rk (u.sup fun I => ((b.stave d t).emitG I w).range) = ∑ I ∈ u, s.mass I := by
  have n : 0 ≤ w := le_trans (Finset.sum_nonneg fun _ _ =>
    div_nonneg (Box.mass_pos _).le (Nat.cast_nonneg _)) m
  have e I : ((b.stave d t).emitG I w).range = (t.Q w).push (s.output I (b.base+w)) := by
    rw [h.stave_emit d tq I n,shout,Mor.range_seq,Sb.range_incl,Mor.seq_push]
  obtain ⟨a,r,_⟩ := h.joint (le_add_of_nonneg_right n) p (add_le_add le_rfl m)

  let X := s.pile u (b.base+w)
  have j : u.sup (fun I => ((b.stave d t).emitG I w).range) = (t.Q w).push X := by
    apply eq_of_forall_ge_iff
    intro c
    simp only [e,X,Shirt.pile,Finset.sup_le_iff,Mor.push_le_iff]
  have z : rk ((t.Q w).push X) + rk (X ⊓ (t.Q w).ker) = rk X := (len _).sb_push_add ..
  rw [tq.ker n,a.symm.eq_bot,Sb.rk_bot,add_zero] at z
  rw [j,z,r]

include depth

lemma emit_rad {p} (I) {u w} (a : p ∈ s.split) (n : 0 ≤ u) (l : u ≤ w) :
    (b.stave d t).emitG I w ≫ₐ t.gen p u w =
      ((b.stave d t).slot I).gen p u w ≫ₐ (b.stave d t).emitG I u := by
  have le := add_le_add (le_refl b.base) l
  have e := (Y.valid 1).ev_radT p I (add_nonneg h.nn n) le
  have g : Y.bolt.evG I (b.base+w) ≫ₐ Y.bolt.radTG p (b.base+u) (b.base+w) =
      Y.bolt.radSG p I (b.base+u) (b.base+w) ≫ₐ Y.bolt.evG I (b.base+u) := by
    rw [ETape.evG,ETape.radTG,←Bundle.map_seq,e,Bundle.map_seq _ (Y.bolt.S I _)]
  have q : Y.bolt.radTG _ _ _ ≫ₐ t.Q u = t.Q w ≫ₐ t.gen p u w := tq.track a n l
  rw [h.stave_emit d tq I (n.trans l),h.stave_rad d t p I l,h.stave_emit d tq I n]
  unfold shout
  rw [←Mor.seq_assoc (s.erase ..),Shirt.erase,pinch_incl (d.radial _ _ le)]
  simp only [Mor.seq_assoc]
  rw [←q, ←Mor.seq_assoc (Y.bolt.evG ..),g,Mor.seq_assoc]


lemma reed [Nonempty G] (pulse : Pulse s.split s.g)
    (price : ∀ ℓ, ∃ C, ∀ (I : Box L) w, I.band.len = ℓ → 0 ≤ w →
      -(b.fabric d I (b.base+w)).deg ≤
        s.mass I * I.band.upper * (w + C * I.age)) :
    (b.stave d t).Laws where
  spine := tq.toSpine
  square I := (h.square d I s.split).shift h.nn
  pos := (Y.valid 1).pos
  g_pos := Nat.cast_pos.mpr Nat.card_pos
  c_pos := zero_lt_one
  pulse := pulse
  rank I {w} _ := (d.rank I (b.base+w)).trans (one_mul _).symm
  emit_rad := h.emit_rad d tq
  res_emit := h.res_emit d tq
  cross_emit := h.cross_emit d tq
  together p m := (h.together d tq p m).trans (one_mul _).symm
  damped I _ _ _ _ := h.damped d t _ I
  price ℓ := (price ℓ).imp (fun _ c I w l n => by
    change _ ≤ 1 * s.mass I * _ * _
    rw [one_mul]
    exact c I w l n)

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Bobbin.Good
