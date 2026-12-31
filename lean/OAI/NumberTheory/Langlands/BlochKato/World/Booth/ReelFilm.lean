module

public import OAI.NumberTheory.Langlands.BlochKato.World.Booth.Journey
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.HorizontalFresh

/-!
# Stationary film before truncation to a cube
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

namespace World.Booth

open scoped Pointwise
open Descent Section Fam

open ArithmeticIntersections Packet Mark Section

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {C : Reel K} {k : ℕ} {B E : Base} {r : Arith.Reversal B.R E.R}
  {s : Stock E.R} {W : World C k B E r s} [HaveMarker]
  {T : Surface (C.G k)}

variable (b : W.Booth T) (i : Bool)

local notation "G" => C.G k
local notation "J" => Chart G Early
local notation "X" => Cut W.fresh.space

structure ReelFilm (u : Set Wire) (d c : ℝ) (x : b.F) (v : J → X)
    (a : W.mega.space.pred Mat.one) : Prop where
  near : Local u
  nonneg : 0 ≤ d
  integral : x ≤ b.F.scalar 0
  eval {P : Square.Post G Early} :
    Sky u d (P.get i) → Sky u 0 (P.get (!i)) →
    b.viewer.FilmStrip P i x (v (P.get i))
  size {P : J} : Sky u d P → (W.slots.obj P).size (v P) = P.width * W.mega.space.len a + c
  epi {P Q : J} {R} :
    Sky u d P → Sky u d Q → W.slots.Good P Q R → Apart u R → v Q ≤ R.image (v P)
  gen {P Q : J} : Sky u d P → Sky u d Q →
    Convolution.Generated W.stage.slots u (P.reindex Subtype.val) (Q.reindex Subtype.val)
      (W.high (v P)) (W.high (v Q))
  spark {P : Pack} : Sky u d (P.chart : J) →
    Tinder W.stage.slots 0 P (W.high (v P.chart)) (.place (.single 0) a)

namespace ReelFilm

open _root_.Filter

omit [HaveMarker] in
theorem apart_u {u} (l : Local u) {P : J} (p : P.wire ∉ u) : Apart u P := by
  apply Apart.symm
  exact l.apart_set.mpr ⟨_, Local.singleton _, P.supports, Set.disjoint_singleton_left.mpr p⟩

omit [HaveMarker] in
theorem exists_post {u} (l : Local u) (w : Width) (i : Bool) :
    ∃ P : Square.Post G Early, P.w = w ∧
      (P.get i).wire ∉ u ∧ (P.get (!i)).wire ∉ u := by
  obtain ⟨Q,e,n⟩ := l.exists_width G Early (w i)
  obtain ⟨P,h,j,k⟩ := FilmPath.post l i Q (w (!i))
  subst Q
  refine ⟨P, ?_, n, j⟩
  funext b
  cases i <;> cases b <;> assumption

variable {b i} {u : Set Wire} {d c : ℝ} {x : b.F}
  {v : Chart (C.G k) Early → Cut W.fresh.space} {a : W.mega.space.pred Mat.one}
  (f : b.ReelFilm i u d c x v a)
include f

theorem has {P : J} (p : Sky u d P) : (W.slots.obj P).Has (v P) := by
  obtain ⟨Q,h,q,e⟩ := FilmPath.post f.near i P 1
  subst P
  exact (f.eval p ⟨q, by rw [e]; exact zero_lt_one⟩).has

theorem integral' : x ≤ b.F.free.val := by rw [val_free]; exact f.integral

theorem generic [b.F.Sound] [BasicAPI] :
    1 - rk (b.F.gen x) = W.mega.space.len a := by
  apply sub_eq_iff_eq_add'.mpr
  rw [← sub_eq_iff_eq_add]
  symm
  apply rk_gen_affine (i := i) (c := c) f.integral'
  refine Eventually.frequently ?_
  filter_upwards [eventually_gt_atTop d] with h p
  refine Eventually.frequently ?_
  filter_upwards [eventually_gt_atTop 0] with t q
  obtain ⟨P,e,n,m⟩ := exists_post (C := C) (k := k) f.near (wp i h t) i
  have j : (P.get i).width = h := by change P.w i = _; rw [e, wp_self]
  have p' : Sky u d (P.get i) := ⟨n, j.symm ▸ p⟩
  have q' : 0 < P.w (!i) := by rw [e, wp_not]; exact q
  rw [← e, (f.eval p' ⟨m, q'⟩).cost b.payload.toSeams, max_eq_left q'.le, f.size p', j, e,
    wp_not]

variable [W.slots.DetectionLaws]

theorem overlap (D : W.slots.Divisor) {P : J} (p : Sky u (D.deg + d) P) :
    (W.slots.obj P).size (v P ⊓ D P) ≤ D.deg * W.mega.space.len a := by
  obtain ⟨Q,e,n⟩ := f.near.exists_width G Early (P.width - D.deg)
  have q : Sky u d Q := ⟨n, by linarith [p.2]⟩
  obtain ⟨R,g,s⟩ := D.fresh_rep_to b.payload.toScene (apart_u f.near p.1) (apart_u f.near n)
    e (f.nonneg.trans_lt q.2)
  have p' : Sky u d P := ⟨p.1, by linarith [p.2, D.nonneg]⟩
  have t := (W.slots.obj Q).size_mono (f.epi p' q g.good s)
  rw [g.good.horizontal.hom.size_image (f.has p'), g.ker, f.size q, f.size p', e] at t
  linarith

end ReelFilm
end World.Booth
end OAI.NumberTheory.Langlands.BlochKato
