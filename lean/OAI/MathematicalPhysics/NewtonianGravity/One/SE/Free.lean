module

public import OAI.MathematicalPhysics.NewtonianGravity.One.SE.Sail

/-!
# Free flight, diagonal encounters and virial

Part of SE of Paper I. Package up the a priori bounds available within
the time horizon as a `Window` (available in both directions). Convert
between forks and sites. Here we also import a variation estimate for
segments on which all four sites stay well separated.

This file contains the direct applications of SD.
For any splitting `P` of the core, we have several ways to try the
free-flight hypotheses:

* with outer cells as siblings, at an opening or a late aligned cut;
* swapping the outer and core clusters;
* with an outer-core diagonal pair as siblings.

In particular we obtain the `Stable` conclusion via free flight in the
first two cases. In the third case we'll also need the virial
arguments at the end of this file.
-/

@[expose] public section

noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.One.SE

open Set Ul
open scoped Gauge

variable [World] {ι : Type} [Fintype ι] {m : Mass ι} {d : ℕ}
  {T : UArc m d} {c : Context}
  {a b t u : Ul ℝ} {S : Finset ι} {i j : ι}
  {O : Outer ι} {P : Fork O.core} {k l : Bool}

/-! ## Reversal -/

section
variable (T : UArc m d) (t : Ul ℝ)

lemma neg_mem : -t ∈ T.reverse.I ↔ t ∈ T.I := by rw [T.mem_reverse, neg_neg]

lemma q_rev : T.reverse.q (-t) = T.q t := by rw [T.reverse_q, neg_neg]
lemma v_rev : T.reverse.v (-t) = -T.v t := by rw [T.reverse_v, neg_neg]
lemma R_rev : T.reverse.R (-t) = T.R t := by rw [T.reverse_R, neg_neg]

lemma loc_rev (S) : loc T.reverse S (-t) = loc T S t := by
  unfold loc; rw [q_rev]

lemma vel_rev (S) : vel T.reverse S (-t) = -vel T S t := by
  unfold vel; rw [v_rev, m.uc_neg]

lemma diam_rev (S) : diam T.reverse S (-t) = diam T S t := by
  unfold diam; rw [q_rev]

lemma pd_rev (i j) : pd T.reverse i j (-t) = pd T i j t := by
  unfold pd pos; rw [q_rev]

private lemma arc_ext (U : UArc m d) (hl : T.lo = U.lo) (hr : T.hi = U.hi)
    (hz : T.z = U.z) (he : T.energy = U.energy) : T = U := by
  cases T; cases U
  cases hl; cases hr; cases hz; cases he
  rfl

lemma rev_rev : T.reverse.reverse = T := by
  refine arc_ext _ _ (neg_neg _) (neg_neg _) ?_ rfl
  have : ∀ u, T.reverse.reverse.z u = T.z u := fun u => by
    rw [UArc.reverse_z, UArc.reverse_z, neg_neg, urev_urev]
  transfer [this]
  exact funext

namespace Fork
variable (F : Fork S)

-- F last; field notation gives F.x_rev T t k.

lemma x_rev (k) : F.x T.reverse k (-t) = F.x T k t := loc_rev ..
lemma v_rev (k) : F.v T.reverse k (-t) = -F.v T k t := vel_rev ..
lemma width_rev (k) : F.width T.reverse k (-t) = F.width T k t := diam_rev ..

lemma y_rev : F.y T.reverse (-t) = F.y T t := by
  unfold y; rw [F.x_rev, F.x_rev]
lemma z_rev : F.z T.reverse (-t) = -F.z T t := by
  unfold z; rw [F.v_rev, F.v_rev, neg_sub_neg, neg_sub]
lemma gap_rev : F.gap T.reverse (-t) = F.gap T t := by
  unfold gap; rw [F.y_rev]
lemma speed_rev : F.speed T.reverse (-t) = F.speed T t := by
  unfold speed; rw [F.z_rev, un_neg]

end Fork
end

/-! ## Windows -/

lemma Stage.rev (h : Stage c T) : Stage c T.reverse where
  centered := h.centered.reverse
  energy := h.energy
  cap := by
    intro t ht S hs
    rw [T.reverse_q] at hs
    rw [T.reverse_v, m.uc_neg, un_neg]
    exact h.cap (T.mem_reverse.mp ht) hs
  modes := by
    intro t ht hr
    rw [T.reverse_R] at hr
    rw [T.reverse_q]
    exact h.modes (T.mem_reverse.mp ht) hr
  flight := h.flight_rev
  flight_rev := by rw [rev_rev]; exact h.flight

/-- Point in range of the cap and mode hypotheses (plus radius bound). -/
structure Point (c : Context) (T : UArc m d) (a : Ul ℝ) : Prop extends Stage c T where
  mem : a ∈ T.I
  radius : T.R a ≼⟦c.f⟧ c.L

lemma Point.rev (h : Point c T a) : Point c T.reverse (-a) :=
  ⟨h.toStage.rev, (neg_mem ..).mpr h.mem, by rw [R_rev]; exact h.radius⟩

lemma Point.modes_here (h : Point c T a) : TwoModes m Bool c.g (T.q a) :=
  h.modes h.mem h.radius

/-- Interval through which the a priori bounds are available. -/
structure Window (c : Context) (T : UArc m d) (a b : Ul ℝ) : Prop
    extends Point c T a, Seg T a b where
  duration : b - a ≼⟦c.f⟧ c.L

namespace Window
variable (w : Window c T a b)
include w

lemma pre (ht : t ∈ Icc a b) : Window c T a t :=
  ⟨w.toPoint, w.toSeg.pre ht, by utrop [ht, w.duration]⟩

lemma move (i) : un (pos T i b - pos T i a) ≼₀ c.X + (b - a) * c.B := by
  obtain ⟨t, ht, S, hs, he⟩ := particle_move w.toSeg (show 0 < 2 * (c.X / c.B) by utrop)
    (Finset.mem_univ i) 0
  have hv : un (vel T S t) ≼₀ c.B :=
    w.cap (w.sub ht)
      ⟨hs.1, fun p hp q => hs.2.2 p hp q (Finset.mem_univ q)⟩
  utrop [w.nn, he, hv]

lemma diam_move (S) :
    diam T S b ≼₀ diam T S a + c.X + (b - a) * c.B := by
  rcases S.eq_empty_or_nonempty with rfl | hs
  · have : diam T ∅ b = 0 := by
      transfer; rw [cDiam, Finset.coe_empty, image_empty, Metric.diam_empty]
    utrop [this]
  obtain ⟨i, hi, j, hj, he⟩ := diam_witness T b hs
  vtrop [w.move i, w.move j, w.nn, pd_le T a hi hj, he]

lemma last : Point c T b :=
  ⟨w.toStage, w.right, by
    utrop [w.diam_move Finset.univ, w.duration, w.radius,
      R_size w.centered w.left, R_size w.centered w.right]⟩

lemma point (ht : t ∈ Icc a b) : Point c T t := (w.pre ht).last

lemma post (ht : t ∈ Icc a b) : Window c T t b :=
  ⟨w.point ht, w.toSeg.post ht, by utrop [ht, w.duration]⟩

lemma rev : Window c T.reverse (-b) (-a) :=
  ⟨w.last.rev, ⟨w.last.rev.mem, w.toPoint.rev.mem, neg_le_neg w.le⟩,
    by rw [neg_sub_neg]; exact w.duration⟩

end Window

/-! ## Converting to and from sites

`O.sites P hm` fills in a `Sites` for outer and core forks,
with the expected cells by definition.
-/

section
omit [World]

omit [Fintype ι] in
private lemma Fork.has_double (F : Fork S) (hs : S.card = 3) :
    ∃ k, (F.cell k).card = 2 ∧ ∀ l, l ≠ k → (F.cell l).card = 1 := by
  have := F.size true
  have := F.size false
  have := F.card_add
  by_cases h : (F.cell true).card = 2
  · refine ⟨true, h, ?_⟩
    rintro (_ | _) hne
    · omega
    · exact (hne rfl).elim
  · refine ⟨false, by omega, ?_⟩
    rintro (_ | _) hne
    · exact (hne rfl).elim
    · omega

namespace Outer
variable (O : Outer ι) (P : Fork O.core)

def parts : Site Bool → Finset ι
  | .inl k => O.f.cell k
  | .inr k => P.cell k

private lemma parts_double :
    ∃ d, (O.parts P d).card = 2 ∧ ∀ e, e ≠ d → (O.parts P e).card = 1 := by
  rcases O.alt with ⟨h, h'⟩ | ⟨h, h'⟩
  · obtain ⟨k, hk, hu⟩ := P.has_double h'
    refine ⟨.inr k, hk, ?_⟩
    rintro (l | l) hn
    · exact O.f.single h l
    · exact hu l (fun he => hn (congrArg Sum.inr he))
  · obtain ⟨k, hk, hu⟩ := O.f.has_double h
    refine ⟨.inl k, hk, ?_⟩
    rintro (l | l) hn
    · exact hu l (fun he => hn (congrArg Sum.inl he))
    · exact P.single h' l

lemma double_data :
    ∃ v : Site Bool × ι × ι,
      (∀ e, e ≠ v.1 → (O.parts P e).card = 1) ∧
      v.2.1 ≠ v.2.2 ∧
      ∀ i, i ∈ O.parts P v.1 ↔ i = v.2.1 ∨ i = v.2.2 := by
  classical
  obtain ⟨d, hd, hu⟩ := O.parts_double P
  obtain ⟨p, q, hne, he⟩ := Finset.card_eq_two.mp hd
  refine ⟨(d, p, q), hu, hne, fun i => ?_⟩
  simp only [he, Finset.mem_insert, Finset.mem_singleton]

lemma parts_cover (i : ι) : ∃ k, i ∈ O.parts P k := by
  rcases O.root.union.mp (Finset.mem_univ i) with hi | hi
  · obtain ⟨k, hk⟩ := O.f.cover hi
    exact ⟨.inl k, hk⟩
  · obtain ⟨k, hk⟩ := P.cover hi
    exact ⟨.inr k, hk⟩

lemma parts_disj : Pairwise fun i j => Disjoint (O.parts P i) (O.parts P j) := by
  have hb {S} (F : Fork (ι := ι) S) {k l} (h : k ≠ l) :
      Disjoint (F.cell k) (F.cell l) := by
    cases k <;> cases l
    · exact (h rfl).elim
    · exact F.disj
    · exact F.disj.symm
    · exact (h rfl).elim
  rintro (k | k) (l | l) hne
  · exact hb O.f (fun he => hne (congrArg Sum.inl he))
  · exact O.root.disj.mono (O.f.sub k) (P.sub l)
  · exact O.root.disj.symm.mono (P.sub k) (O.f.sub l)
  · exact hb P (fun he => hne (congrArg Sum.inr he))

def sites (hm : m.Pos) : Sites m Bool where
  part := O.parts P
  bin := (O.double_data P).choose.1
  fst := (O.double_data P).choose.2.1
  snd := (O.double_data P).choose.2.2
  hm := hm
  disj := O.parts_disj P
  cover := O.parts_cover P
  card_one := (O.double_data P).choose_spec.1 _
  mem_bin := (O.double_data P).choose_spec.2.2 _
  ne := (O.double_data P).choose_spec.2.1

end Outer

/-- There are forks giving the parts of given sites. -/
lemma exists_layout (s : Sites m Bool) :
    ∃ (O : Outer ι) (P : Fork O.core), s.part = O.parts P := by
  classical
  let L k := s.part (.inl k)
  let R k := s.part (.inr k)
  let left := L false ∪ L true
  let right := R false ∪ R true
  let FL : Fork left :=
    ⟨L, fun _ => s.nonempty _, s.disj (by intro h; cases h), Finset.mem_union⟩
  let FR : Fork right :=
    ⟨R, fun _ => s.nonempty _, s.disj (by intro h; cases h), Finset.mem_union⟩
  have hd : Disjoint left right := Finset.disjoint_left.mpr fun i hi hj => by
    obtain ⟨k, hk⟩ := FL.cover hi
    obtain ⟨l, hl⟩ := FR.cover hj
    cases s.eq_of_mem hk hl
  have hu (i) : i ∈ left ∨ i ∈ right := by
    obtain ⟨k | k, hi⟩ := s.cover i
    · exact .inl (FL.sub k hi)
    · exact .inr (FR.sub k hi)
  let root : Fork (Finset.univ : Finset ι) := {
    cell := fun k => if k then right else left
    ne := by rintro (_ | _); exact FL.nonempty; exact FR.nonempty
    disj := hd
    union := iff_of_true (Finset.mem_univ _) (hu _)
  }
  let O : Outer ι := ⟨root, FL, s.card.trans (by simp), FR.card⟩
  exact ⟨O, FR, funext (by rintro (_ | _) <;> rfl)⟩

end

lemma bin_eq (T : UArc m d) (s : Sites m Bool) (t) :
    diam T (s.part s.bin) t = un (s.ux (T.q t)) := by
  classical
  rw [s.part_bin, diam_pair, pd_comm]
  rfl

lemma le_bin (T : UArc m d) (s : Sites m Bool) (t r) :
    diam T (s.part r) t ≤ un (s.ux (T.q t)) := by
  transfer; exact s.part_diam _ r

namespace Outer
variable (O : Outer ι) (P : Fork O.core)

/-- Cross-site edge and velocity. -/
def edge (T : UArc m d) (k l t) := P.x T l t - O.f.x T k t
def rel (T : UArc m d) (k l t) := P.v T l t - O.f.v T k t

end Outer

/-! ## Four sites -/

open Site

/-- Coarse-scale separation across groups. -/
def Away (c : Context) (T : UArc m d) (O : Outer ι) (t : Ul ℝ) : Prop :=
  ∀ z : Edge O.core, 1 ≺⟦c.g⟧ pd T z.i z.j t

lemma Away.swap (h : Away c T O t) (P : Fork O.core) : Away c T (O.swap P) t := by
  intro z
  rw [pd_comm]
  exact h ⟨z.j, z.i, (O.swap P).out z.hj, O.not_core z.hi⟩

/-- All cell widths small (in the fine gauge). -/
structure Picture (c : Context) (T : UArc m d) (O : Outer ι) (P : Fork O.core)
    (t : Ul ℝ) : Prop extends Point c T t where
  outer : O.f.Thin T t c.f
  core : P.Thin T t c.f

/-- Well spread out, though some distances may be small on the coarse scale. -/
structure Spread (c : Context) (T : UArc m d) (O : Outer ι) (P : Fork O.core)
    (t : Ul ℝ) : Prop extends Picture c T O P t where
  gap_outer : c.X ≼₀ O.f.gap T t
  gap_core : c.X ≼₀ P.gap T t
  across (z : Edge O.core) : c.X ≼₀ pd T z.i z.j t

lemma Point.picture (p : Point c T t) (s : Sites m Bool) (e : s.part = O.parts P)
    (h : un (s.ux (T.q t)) ≼⟦c.f⟧ 1) :
    Picture c T O P t := by
  have hd r : diam T (O.parts P r) t ≼⟦c.f⟧ 1 := by
    rw [← e]; utrop [le_bin T s t r, h]
  exact ⟨p, fun k => hd (.inl k), fun k => hd (.inr k)⟩

namespace Picture
variable (h : Picture c T O P t)
include h

lemma swap : Picture c T (O.swap P) O.f t := ⟨h.toPoint, h.core, h.outer⟩

lemma bin : un ((O.sites P T.pos).ux (T.q t)) ≼⟦c.f⟧ 1 := by
  rw [← bin_eq]
  cases (O.sites P T.pos).bin with
  | inl k => exact h.outer k
  | inr k => exact h.core k

lemma close_edge (hi : i ∈ O.f.cell k) (hj : j ∈ P.cell l) :
    un (pos T j t - pos T i t - O.edge P T k l t) ≼⟦c.f⟧ 1 := by
  vtrop <Outer.edge> [loc_le T t hi, loc_le T t hj, h.outer k, h.core l]

lemma remote_of_far
    (hf : ∀ i j : Site Bool, i.root ≠ j.root →
      1 ≺⟦c.g⟧ un ((O.sites P T.pos).uedge i j (T.q t))) :
    Away c T O t ∧ 1 ≺⟦c.g⟧ P.gap T t := by
  refine ⟨fun z => ?_, hf C D nofun⟩
  obtain ⟨l, hl⟩ := P.cover z.hi
  obtain ⟨k, hk⟩ := O.f.cover (O.out z.hj)
  have : 1 ≺⟦c.g⟧ un (O.edge P T k l t) := hf (.inl k) (.inr l) nofun
  utrop [h.close_edge hk hl, this]

/-- When one fork has a small gap (at coarse scale), the mode allowance
is exhausted; all other gaps are large, even at coarse scale. -/
lemma remote (hg : O.f.gap T t ≼⟦c.g⟧ 1) :
    Away c T O t ∧ 1 ≺⟦c.g⟧ P.gap T t :=
  h.remote_of_far fun _ _ hn => h.modes_here (O.sites P T.pos) (by utrop [h.bin]) hg hn

/-- With a close approach from an outer cell, the core sites are well separated. -/
lemma core_far (z : Edge O.core)
    (hclose : pd T z.i z.j t ≼⟦c.g⟧ 1) :
    1 ≺⟦c.g⟧ P.gap T t := by
  by_contra hn
  rcases h.swap.remote (show P.gap T t ≼⟦c.g⟧ 1 by utrop [hn]) with ⟨ha, _⟩
  have ha' : Away c T O t := ha.swap O.f
  utrop [ha' z, hclose]

lemma spread_of_remote (hf : Away c T O t ∧ 1 ≺⟦c.g⟧ P.gap T t)
    (hl : c.X ≼₀ O.f.gap T t) : Spread c T O P t :=
  ⟨h, hl, by utrop [hf.2], fun z => by utrop [hf.1 z]⟩

lemma spread (hg : O.f.gap T t ≼⟦c.g⟧ 1)
    (hl : c.X ≼₀ O.f.gap T t) : Spread c T O P t :=
  h.spread_of_remote (h.remote hg) hl

end Picture

namespace Spread
variable (h : Spread c T O P t)
include h

lemma swap : Spread c T (O.swap P) O.f t := by
  refine ⟨h.toPicture.swap, h.gap_core, h.gap_outer, fun z => ?_⟩
  rw [pd_comm]
  exact h.across ⟨z.j, z.i, (O.swap P).out z.hj, O.not_core z.hi⟩

lemma rev : Spread c T.reverse O P (-t) where
  toPoint := h.toPoint.rev
  outer k := by rw [O.f.width_rev]; exact h.outer k
  core k := by rw [P.width_rev]; exact h.core k
  gap_outer := by rw [O.f.gap_rev]; exact h.gap_outer
  gap_core := by rw [P.gap_rev]; exact h.gap_core
  across z := by rw [pd_rev]; exact h.across z

lemma edge (k l) : c.X ≼₀ un (O.edge P T k l t) := by
  obtain ⟨i, hi⟩ := O.f.ne k
  obtain ⟨j, hj⟩ := P.ne l
  utrop [h.close_edge hi hj, h.across ⟨j, i, P.sub l hj, O.not_core (O.f.sub k hi)⟩]

private lemma dist : ∀ i j, i ≠ j → c.X ≼₀ un ((O.sites P T.pos).uedge i j (T.q t)) := by
  refine SD.pairs _ ?_ h.gap_outer h.gap_core (fun n => h.edge n.1 n.2)
  intro i j h
  rwa [Sites.uedge_swap, un_neg]

private lemma margin : (O.sites P T.pos).Margin (sqrt c.X) (T.q t) (· ≤ ·) :=
  ⟨by utrop [h.bin], fun i j hn => by utrop [h.dist i j hn]⟩

private lemma vel (i) : un ((O.sites P T.pos).upos i (T.v t)) ≼₀ c.B := by
  let s := O.sites P T.pos
  refine h.cap h.mem ⟨s.nonempty i, fun p hp r hr => ?_⟩
  obtain ⟨j, hj⟩ := s.cover r
  have hn : i ≠ j := by rintro rfl; contradiction
  utrop [h.dist i j hn, (h.margin.clear T h.mem).lower hp hj hn]

lemma vel_outer (k) : un (O.f.v T k t) ≼₀ c.B := h.vel (.inl k)
lemma vel_core (k) : un (P.v T k t) ≼₀ c.B := h.vel (.inr k)

lemma speed_core : P.speed T t ≼⟦c.f⟧ 1 := by
  utrop <Fork.z> [h.vel_core true, h.vel_core false]

lemma rel_le (k l) : un (O.rel P T k l t) ≼₀ c.B := by
  utrop <Outer.rel> [h.vel_outer k, h.vel_core l]

lemma cool : Cool c T O t ↔ (O.core.card = 2 → P.speed T t ≺₀ 1) := by
  unfold Cool
  apply forall_congr'
  intro hs
  utrop [h.gap_core, en_eq T O.core t, pot_pair T t hs, P.speed_pair T t hs,
    P.gap_le T t]

lemma kick (hv : O.f.speed T t ≍⟦c.f⟧ 1) (hr : 0 ≤ O.f.dot T t)
    (hp : O.core.card = 2 → P.speed T t ≺₀ 1) :
    Kick c T O t :=
  ⟨h.centered, h.energy, hv, h.gap_outer, hr, h.outer, h.cool.mpr hp⟩

end Spread

/-! ## Spread throughout -/

/-- Spread on an interval. -/
structure Through (c : Context) (T : UArc m d) (O : Outer ι) (P : Fork O.core)
    (a b : Ul ℝ) : Prop extends Seg T a b where
  spread {t : Ul ℝ} : t ∈ Icc a b → Spread c T O P t

namespace Through
variable (h : Through c T O P a b)
include h

lemma swap : Through c T (O.swap P) O.f a b :=
  ⟨h.toSeg, fun ht => (h.spread ht).swap⟩

lemma pre (ht : t ∈ Icc a b) : Through c T O P a t :=
  ⟨h.toSeg.pre ht, fun hu => h.spread ⟨hu.1, hu.2.trans ht.2⟩⟩

private lemma drift (k) : O.f.drift T k a b ≺⟦c.f⟧ 1 := by
  have : O.f.drift T k a b ≼₀ 1 / sqrt (sqrt c.X) := by
    refine (O.sites P T.pos).variation T h.left h.right (by utrop) ?_ (.inl k)
    rw [uIcc_of_le h.le]
    exact fun _ ht => (h.spread ht).margin
  utrop [this]

lemma rel : un (P.z T b - P.z T a) ≺⟦c.f⟧ 1 := by
  have hv k : P.drift T k a b ≺⟦c.f⟧ 1 := h.swap.drift k
  vtrop <Fork.z> [hv false, hv true]

lemma slow (hv : P.speed T a ≺₀ 1) : P.speed T b ≺₀ 1 := by utrop [hv, h.rel]

lemma line (hd : b - a ≼⟦c.f⟧ c.L) :
    un (P.y T b - P.y T a - (b - a) • P.z T b) ≺⟦c.f⟧ c.L := by
  obtain ⟨t, ht, he⟩ := P.secant h.toSeg (P.z T b)
  vtrop [he, hd, (h.pre ht).rel, h.rel]

lemma stable (hc : Cool c T O a) : Stable c T O a b :=
  ⟨h.drift, (h.spread h.finish).outer, (h.spread h.finish).cool.mpr fun hs =>
    h.slow ((h.spread h.start).cool.mp hc hs)⟩

lemma calm (hv : P.speed T a ≺₀ 1) : Calm c T O b :=
  fun _ => ⟨P, (h.spread h.finish).core, h.slow hv⟩

end Through

/-! ## Free flight giving spread -/

/-- Free lines of this pair of sites stay macroscopically separated. -/
def Fork.Miss (F : Fork S) (c : Context) (T : UArc m d) (a b : Ul ℝ) : Prop :=
  SD.Miss c.f c.L (F.y T a) (F.z T a) (b - a)

lemma Fork.miss_of_radial (F : Fork S) (hd : b - a ≼⟦c.f⟧ c.L)
    (hg : F.gap T a ≍⟦c.f⟧ c.L) (hv : F.speed T a ≼⟦c.f⟧ 1) (hp : 0 ≤ F.dot T a) :
    F.Miss c T a b :=
  fun _ ht => by utrop [recede hp ht.1, ht.1, ht.2, hd, hg, hv]

private lemma Spread.of_safe (h : Spread c T O P a) (p : Point c T b)
    (hv : O.f.speed T a ≍⟦c.f⟧ 1)
    (hs : SD.Safe c.g (O.sites P T.pos) (T.q a) (T.v a) (T.q b)) :
    Spread c T O P b := by
  have hbin : un ((O.sites P T.pos).ux (T.q b)) ≼₀ 1 / O.f.speed T a ^ 2 := hs.bin
  have pic : Picture c T O P b := p.picture (O.sites P T.pos) rfl (by utrop [hv, hbin])
  exact pic.spread_of_remote (pic.remote_of_far hs.far) (h.gap_outer.trans hs.gap)

private lemma miss_pre {x v : Ul (V d)}
    (hm : SD.Miss c.f c.L x v (b - a)) (ht : t ≤ b) :
    SD.Miss c.g c.L x v (t - a) :=
  fun _ hu => by utrop [hm _ ⟨hu.1, hu.2.trans (sub_le_sub_right ht a)⟩]

namespace Window
variable (w : Window c T a b)
include w

private lemma safe (s : Sites m Bool)
    (hclose : un (s.uY (T.q a)) ≼⟦c.g⟧ 1)
    (hgap : c.X ≼₀ un (s.uY (T.q a)))
    (hunit : un (s.uY (T.v a)) ≍⟦c.f⟧ 1)
    (hr : 0 ≤ inn (s.uY (T.q a)) (s.uY (T.v a)))
    (hb : un (s.ux (T.q a)) ≼⟦c.f⟧ 1)
    (hv : ∀ i, un (s.upos i (T.v a)) ≼₀ c.B)
    (hm : SD.Miss c.f c.L (s.uedge C D (T.q a)) (s.uedge C D (T.v a)) (b - a))
    (ht : t ∈ Icc a b) :
    SD.Safe c.g s (T.q a) (T.v a) (T.q t) :=
  w.flight.opening w.energy w.left (w.sub ht) ht.1 (by utrop [ht, w.duration])
    (by utrop [w.radius])
    ⟨hclose, by utrop [hunit], by utrop [hunit, hgap], hr, by utrop [hgap, hb],
      (fun i => by utrop [hv i]), w.modes_here s (by utrop [hb]) hclose⟩
    (miss_pre hm ht.2)

/-- Free flight from an opening. -/
lemma straight (h : Spread c T O P a) (hg : O.f.gap T a ≼⟦c.g⟧ 1)
    (hv : O.f.speed T a ≍⟦c.f⟧ 1) (hr : 0 ≤ O.f.dot T a) (hm : P.Miss c T a b) :
    Through c T O P a b := by
  exact ⟨w.toSeg, fun ht => h.of_safe (w.point ht) hv
    (w.safe _ hg h.gap_outer hv hr h.bin h.vel hm ht)⟩

/-- Enter at an aligned cut. -/
lemma aligned (h : Spread c T O P a) (hv : O.f.speed T a ≍⟦c.f⟧ 1)
    (hu : 0 < u) (ht : u ≍⟦c.f⟧ c.L)
    (hx : ∀ z : Edge O.core, pd T z.i z.j a ≍⟦c.f⟧ c.L ∧ u * c.B ≺₀ pd T z.i z.j a)
    (ha : un (O.f.y T a - u • O.f.z T a) ≼⟦c.g⟧ 1)
    (hm : P.Miss c T a b)
    {dura} (hd : dura ≍⟦c.f⟧ c.L) (hr : SD.Ready c.g c.L T a dura) :
    Through c T O P a b := by
  let s := O.sites P T.pos
  have hdisp (n : SD.Edge) :
      un (SD.disp s (T.q a) n) ≍⟦c.g⟧ u ∧
      u * un (SD.disp s (T.v a) n) ≺₀ un (SD.disp s (T.q a) n) := by
    change un (O.edge P T n.1 n.2 a) ≍⟦c.g⟧ u ∧
      u * un (O.rel P T n.1 n.2 a) ≺₀ un (O.edge P T n.1 n.2 a)
    obtain ⟨i, hi⟩ := O.f.ne n.1
    obtain ⟨j, hj⟩ := P.ne n.2
    utrop [hx ⟨j, i, P.sub _ hj, O.not_core (O.f.sub _ hi)⟩,
      h.close_edge hi hj, ht, h.rel_le n.1 n.2]
  refine ⟨w.toSeg, fun {v} hv' => h.of_safe (w.point hv') hv
    (hr (τ := u) (w.sub hv') (by utrop [hd, ht]) ?_)⟩
  exact {
    pos := hu
    large := by utrop [ht]
    nonneg := sub_nonneg.mpr hv'.1
    horizon := by utrop [hv', w.duration]
    miss := miss_pre hm hv'.2
    speed := show O.f.speed T a ≍⟦c.g⟧ 1 by utrop [hv]
    align := ha
    vel := fun i => by utrop [h.vel i]
    binary := by utrop [h.bin]
    lower := fun i => (hdisp i).1.2
    bound := fun i => by utrop [ht, (hdisp i).1]
    near := ⟨_, (hdisp default).1.1⟩
    early := fun i => (hdisp i).2 }

end Window

/-! ## Diagonal opening -/

private def row (k l : Bool) : Site Bool → Site Bool
  | .inl false => .inl k
  | .inl true => .inr l
  | .inr false => .inl (!k)
  | .inr true => .inr (!l)

private def diag (k l : Bool) : Equiv.Perm (Site Bool) :=
  Equiv.ofBijective (row k l) (Finite.surjective_iff_bijective.mp (by
    rintro (r | r)
    · rcases eq_or_ne k r with rfl | hn
      · exact ⟨A, rfl⟩
      · exact ⟨C, congrArg Sum.inl (Bool.not_eq.mpr hn)⟩
    · rcases eq_or_ne l r with rfl | hn
      · exact ⟨B, rfl⟩
      · exact ⟨D, congrArg Sum.inr (Bool.not_eq.mpr hn)⟩))

private lemma Window.diagonal (w : Window c T a b) (h : Spread c T O P a)
    (hg : un (O.edge P T k l a) ≼⟦c.g⟧ 1)
    (hv : un (O.rel P T k l a) ≍⟦c.f⟧ 1)
    (hr : 0 ≤ inn (O.edge P T k l a) (O.rel P T k l a))
    (hm : ∀ t ∈ Icc 0 (b - a),
      un (O.edge P T (!k) (!l) a + t • O.rel P T (!k) (!l) a) ≍⟦c.f⟧ c.L) :
    1 ≺⟦c.g⟧ O.f.gap T b ∧ 1 ≺⟦c.g⟧ P.gap T b := by
  let s := (O.sites P T.pos).rename (diag k l)
  have hs := w.safe s hg (h.edge k l) hv hr h.bin (fun r => h.vel (diag k l r)) hm w.finish
  rw [← O.f.between T b k, ← P.between T b l]
  exact ⟨hs.far C A (fun h => by cases h), hs.far D B (fun h => by cases h)⟩

lemma Outer.edge_rev (O : Outer ι) (P : Fork O.core) (T : UArc m d) (k l t) :
    O.edge P T.reverse k l (-t) = O.edge P T k l t := by
  unfold Outer.edge; rw [P.x_rev, O.f.x_rev]

lemma Outer.rel_rev (O : Outer ι) (P : Fork O.core) (T : UArc m d) (k l t) :
    O.rel P T.reverse k l (-t) = -O.rel P T k l t := by
  unfold Outer.rel; rw [P.v_rev, O.f.v_rev, neg_sub_neg, neg_sub]

lemma Outer.edge_bound (O : Outer ι) (P : Fork O.core) (p : Point c T a) (k l) :
    un (O.edge P T k l a) ≼⟦c.f⟧ c.L := by
  utrop <Outer.edge> [p.radius, loc_le_R p.centered p.mem (P.ne l),
    loc_le_R p.centered p.mem (O.f.ne k)]

lemma dot_neg_right (x y : Ul (V d)) : inn x (-y) = -inn x y := by
  transfer; exact inner_neg_right ..

/-- At a return to a diagonal after either spacing started small, the
opposite diagonal must run into trouble too, on straight extrapolation
towards the start. -/
lemma Window.crash (w : Window c T a b) (h : Spread c T O P b)
    (hi : O.f.gap T a ≼⟦c.g⟧ 1 ∨ P.gap T a ≼⟦c.g⟧ 1)
    (hg : un (O.edge P T k l b) ≼⟦c.g⟧ 1)
    (hv : un (O.rel P T k l b) ≍⟦c.f⟧ 1)
    (hr : inn (O.edge P T k l b) (O.rel P T k l b) ≤ 0) :
    ∃ t ∈ Icc 0 (b - a),
      un (O.edge P T (!k) (!l) b - t • O.rel P T (!k) (!l) b) ≺⟦c.f⟧ c.L := by
  by_contra hn
  have he : 1 ≺⟦c.g⟧ O.f.gap T a ∧ 1 ≺⟦c.g⟧ P.gap T a := by
    rw [← O.f.gap_rev, ← P.gap_rev]
    apply w.rev.diagonal (k := k) (l := l) h.rev
    · rwa [O.edge_rev]
    · rwa [O.rel_rev, un_neg]
    · rwa [O.edge_rev, O.rel_rev, dot_neg_right, neg_nonneg]
    · rw [neg_sub_neg]
      intro t ht
      rw [O.edge_rev, O.rel_rev, smul_neg, ← sub_eq_add_neg]
      have hbad := not_exists.mp hn t
      utrop [ht, ht.1, ht.2, w.duration, hbad, h.rel_le (!k) (!l),
        O.edge_bound P w.last (!k) (!l)]
  utrop [he, hi]

/-! ## Virial

The leading terms of the virial are the root and outer terms of the
fork expansion. We give two forms of this, one suited to forward
flight and one to backward flight. We only apply at times admitting
a controlled four-site description.
-/

/-- Root and outer terms account for virial to leading order. -/
def Virial (c : Context) (T : UArc m d) (O : Outer ι) (t : Ul ℝ) : Prop :=
  ∃ r : Ul ℝ, r ≺⟦c.f⟧ c.L ∧ vir T Finset.univ t =
    r + O.f.mu T * O.f.dot T t + O.root.mu T * O.root.dot T t

namespace Spread
variable (h : Spread c T O P t)
include h

private lemma cell_vir (k) : vir T (O.f.cell k) t ≼⟦c.f⟧ 1 := by
  have hc := h.margin.clear T h.mem
  have hd : O.f.width T k t ≤ un ((O.sites P T.pos).ux (T.q t)) :=
    le_bin T (O.sites P T.pos) t (.inl k)
  have hv : vdiam T (O.f.cell k) t ≼₀ un (T.v t) := by
    utrop <vdiam, ucDiam> [ucDiam_nonneg (O.f.cell k) (T.v t), ucDiam_le (O.f.cell k) (T.v t)]
  utrop [vir_bound T (O.f.cell k) t, hd, h.bin, hv, hc.speed_arc T h.mem, h.energy]

lemma virial (hd : diam T O.core t ≺⟦c.f⟧ c.L) :
    Virial c T O t := by
  have hc : vir T O.core t ≺⟦c.f⟧ c.L := by
    have hv (k) : vir T (P.cell k) t ≼⟦c.f⟧ 1 := h.swap.cell_vir k
    utrop [P.vir_eq T t, hv false, hv true, hd, P.gap_le T t, h.speed_core]
  refine ⟨vir T (O.f.cell false) t + vir T (O.f.cell true) t + vir T O.core t,
    by utrop [hc, h.cell_vir false, h.cell_vir true], ?_⟩
  rw [O.root.vir_eq, O.f.vir_eq, add_right_comm _ _ (vir T O.core t)]

end Spread

namespace Outer
variable (O : Outer ι)

/-- Arm from a cell to the core, and relative velocity there. -/
def arm (T : UArc m d) (k t) := loc T O.core t - O.f.x T k t
def wind (T : UArc m d) (k t) := vel T O.core t - O.f.v T k t

section
variable (T : UArc m d) (t : Ul ℝ)

lemma arm_eq (k) : O.arm T k t = O.root.y T t - O.f.coeff T k • O.f.y T t := by
  rw [← O.f.x_rel, Fork.y, sub_sub_sub_cancel_right]
  rfl

lemma wind_eq (k) : O.wind T k t = O.root.z T t - O.f.coeff T k • O.f.z T t := by
  rw [← O.f.v_rel, Fork.z, sub_sub_sub_cancel_right]
  rfl

private lemma cov (x v y z : Ul (V d)) (a b : Ul ℝ) (h : a + b = 1) :
    a * inn (x - (-b) • y) (v - (-b) • z) + b * inn (x - a • y) (v - a • z) =
      inn x v + (a * b) * inn y z := by
  uvector [h]

lemma arm_cov :
    O.f.share T false * inn (O.arm T false t) (O.wind T false t) +
      O.f.share T true * inn (O.arm T true t) (O.wind T true t) =
    O.root.dot T t + (O.f.share T false * O.f.share T true) * O.f.dot T t := by
  rw [O.arm_eq, O.arm_eq, O.wind_eq, O.wind_eq]
  exact cov _ _ _ _ _ _ (O.f.share_sum T)

private lemma coeff_id (a b s j n : Ul ℝ) (h : n = s + j) (hs : 0 < s) (hn : 0 < n) :
    a * b / s = (s / n) * (a * b / s) + (s * j / n) * (a / s * (b / s)) := by
  uvector [h, hs, hn]

private lemma mu_id : O.f.mu T =
    O.root.share T false * O.f.mu T + O.root.mu T * (O.f.share T false * O.f.share T true) :=
  coeff_id _ _ _ _ _ (O.root.mass_sum T)
    (mass_unit T O.f.nonempty).1 (mass_unit T O.root.nonempty).1
end

end Outer

/-- Both outer cells aimed (in reverse) at the core. -/
def DoubleHit (c : Context) (T : UArc m d) (O : Outer ι) (a b : Ul ℝ) : Prop :=
  ∀ k, ∃ t ∈ Icc 0 (b - a),
    un (O.arm T k b - t • O.wind T k b) ≺⟦c.f⟧ c.L

lemma Spread.wind_le (h : Spread c T O P b) (k) : un (O.wind T k b) ≼⟦c.f⟧ 1 := by
  obtain ⟨l, hl⟩ := P.max_speed T b
  utrop <Outer.wind> [h.vel_outer k, hl, h.vel_core l]

section
variable (O : Outer ι) (P : Fork O.core) (T : UArc m d)

lemma Outer.arm_diff (t k l) :
    un (O.edge P T k l t - O.arm T k t) ≼₀ diam T O.core t := by
  rw [edge, arm, sub_sub_sub_cancel_right, P.x_rel]
  utrop [P.gap_le T t]

lemma Outer.wind_diff (t k l) :
    un (O.rel P T k l t - O.wind T k t) ≼₀ P.speed T t := by
  rw [rel, wind, sub_sub_sub_cancel_right, P.v_rel]
  utrop

end

/-- Use `Window.crash` to force a double hit. Crucial inputs are that
the core sites are together (on the macroscopic scale) and moving
together, so that we can replace both of them by the core CM in
straight-line predictions. -/
lemma Window.double (w : Window c T a b) (h : Spread c T O P b)
    (hs : diam T O.core b ≺⟦c.f⟧ c.L)
    (hp : P.speed T b ≺⟦c.f⟧ 1)
    (hi : O.f.gap T a ≼⟦c.g⟧ 1 ∨ P.gap T a ≼⟦c.g⟧ 1)
    (hg : un (O.edge P T k l b) ≼⟦c.g⟧ 1)
    (hv : un (O.rel P T k l b) ≍⟦c.f⟧ 1)
    (hr : inn (O.edge P T k l b) (O.rel P T k l b) ≤ 0) : DoubleHit c T O a b := by
  intro j
  by_cases hj : j = k
  · subst j
    exact ⟨0, ⟨le_rfl, w.nn⟩, by
      rw [zero_smul, sub_zero]
      utrop [hg, O.arm_diff P T b k l, hs]⟩
  have hj' : j = !k := (Bool.not_eq.mpr (Ne.symm hj)).symm
  subst j
  obtain ⟨t, ht, hc⟩ := w.crash h hi hg hv hr
  refine ⟨t, ht, ?_⟩
  vtrop [O.wind_diff P T b (!k) (!l), hp, ht.1, ht.2, w.duration,
      O.arm_diff P T b (!k) (!l), hs, hc] via
    [t • (O.rel P T (!k) (!l) b - O.wind T (!k) b)]

private lemma ray_dot (x y : Ul (V d)) (t : Ul ℝ) :
    inn x y = inn (x - t • y) y + t * un y ^ 2 := by
  transfer
  rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
    sub_add_cancel]

-- Rewrite the root and outer terms as positive combinations
-- of the arm and outer radial products.
private lemma Virial.arms (h : Virial c T O t) :
    ∃ r : Ul ℝ, r ≺⟦c.f⟧ c.L ∧ vir T Finset.univ t =
      r + O.root.share T false * O.f.mu T * O.f.dot T t +
        O.root.mu T *
          (O.f.share T false * inn (O.arm T false t) (O.wind T false t) +
           O.f.share T true * inn (O.arm T true t) (O.wind T true t)) := by
  obtain ⟨r, hr, he⟩ := h
  refine ⟨r, hr, ?_⟩
  rw [he, O.arm_cov]
  conv_lhs => rw [O.mu_id]
  ring

lemma Virial.backward (h : Virial c T O b)
    (hr : vir T Finset.univ b ≤ 0)
    (hout : 0 < O.f.dot T b ∧ O.f.dot T b ≍⟦c.f⟧ c.L)
    (hw : ∀ k, un (O.wind T k b) ≼⟦c.f⟧ 1) :
    ¬ DoubleHit c T O a b := by
  intro hm
  let d k := inn (O.arm T k b) (O.wind T k b)
  have hn (k) : max (-d k) 0 ≺⟦c.f⟧ c.L := by
    obtain ⟨t, ht, hx⟩ := hm k
    utrop [ray_dot (O.arm T k b) (O.wind T k b) t, hx, ht.1, hw k]
  obtain ⟨r, hr', hv⟩ := h.arms
  utrop [hv, hr, hr', hn false, hn true, hout]

private lemma dot_both (x y : Ul (V d)) (t : Ul ℝ) :
    inn (t • x) (t • y) = t ^ 2 * inn x y := by
  uvector

/-- In the backward case there cannot even be approximate co-location
with the core at low relative speed. -/
lemma Virial.not_colocated (h : Virial c T O b)
    (hr : vir T Finset.univ b ≤ 0)
    (hg : O.f.gap T b ≼⟦c.f⟧ c.L)
    (hv : O.f.speed T b ≼⟦c.f⟧ 1)
    (hout : 0 < O.f.dot T b ∧ O.f.dot T b ≍⟦c.f⟧ c.L)
    (hw : un (O.wind T k b) ≺⟦c.f⟧ 1) :
    c.L ≼⟦c.f⟧ un (O.arm T k b) := by
  rw [O.wind_eq] at hw
  rw [O.arm_eq]
  by_contra hn
  have hd : 0 < O.root.dot T b := by
    have e := dot_delta (O.f.coeff T k • O.f.y T b) (O.f.coeff T k • O.f.z T b)
      (O.root.y T b) (O.root.z T b)
    rw [dot_both] at e
    utrop [hn, hw, hg, hv, hout, e]
  obtain ⟨r, hr', he⟩ := h
  utrop [hr, hr', he, hd, hout]

namespace Cruise
variable (s : Cruise c T O a b)
include s

lemma wind (k) : un (O.wind T k b - O.wind T k a) ≺⟦c.f⟧ 1 := by
  vtrop <Outer.wind> [s.stable.drift k, s.core_drift]

lemma arm (hd : b - a ≼⟦c.f⟧ c.L) (k) :
    un (O.arm T k b - O.arm T k a - (b - a) • O.wind T k a) ≺⟦c.f⟧ c.L := by
  obtain ⟨t, ht, h⟩ := umvt_sub (O.arm T k) (O.wind T k a) s.le
  have deriv : UDeriv (O.arm T k) (O.wind T k t) t :=
    (loc_deriv (s.sub ht) _).sub (loc_deriv (s.sub ht) _)
  utrop [h deriv, (s.pre ht).wind k, hd]

end Cruise

/-- In the forward case appeal to virial at launch, extrapolating
back from hits. The two arms would have to point backwards
relative to their velocities, violating expansion. -/
lemma Virial.forward (h : Virial c T O a) (hr : 0 ≤ vir T Finset.univ a)
    (hx : ∀ k, un (O.arm T k a) ≍⟦c.f⟧ c.L)
    (hy : O.f.gap T a ≺⟦c.f⟧ c.L)
    (s : Cruise c T O a b) (hd : b - a ≼⟦c.f⟧ c.L) :
    ¬ DoubleHit c T O a b := by
  intro hm
  let d k := inn (O.arm T k a) (O.wind T k a)
  have hn (k) : d k < 0 ∧ c.L ≼⟦c.f⟧ d k := by
    obtain ⟨t, ht, hit⟩ := hm k
    have he : un (O.arm T k a - (t - (b - a)) • O.wind T k a) ≺⟦c.f⟧ c.L := by
      vtrop [s.arm hd k, hit, ht.1, ht.2, hd, s.wind k] via
        [t • (O.wind T k b - O.wind T k a)]
    utrop [he, hx k, ray_dot (O.arm T k a) (O.wind T k a) (t - (b - a)), hd,
      sub_nonpos.mpr ht.2, ht.1, ht.2]
  obtain ⟨r, hr', hv⟩ := h.arms
  utrop [hv, hr, hr', hn false, hn true, hy, s.unit]

end OAI.MathematicalPhysics.NewtonianGravity.One.SE
