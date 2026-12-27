module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed.Trim
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed.Return
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed.Corner.Corner
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Relax

/-!
# Trimmers

Cross the gate separately on each shred. Add to get the trimmer operator.
-/
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed
open _root_.CategoryTheory CategoryTheory Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound SharedCat P2 P3 Odd.Trip.Couple Fence

variable {R : Realization} [R.World] {p : Nat.Primes}

private structure Court (R : Realization) (p : Nat.Primes) where
  q : Odd.Trip.Couple
  n : ℕ
  s : ℝ
  d : NNReal
  t : Stamp p
  h : Fuzz p

namespace Court
variable (k : Court R p)

abbrev a : Gate R p :=
  ⟨k.q, k.n, k.s, k.d, ⟨R.b,R.b_pos.le⟩, smudged k.t k.h.δ, ⊤⟩

abbrev withK (j : ℕ) : Gate R p := { k.a with K := k.h.strip j }

abbrev σ (j : ℕ) : k.a.Y ⟶ k.a.Y := k.a.y.shred k.n 0 k.h j

abbrev w := Corner.bank p R.b * (1+k.d) * k.h.δ

omit [R.World] in
lemma w_nonneg : 0 ≤ k.w :=
  mul_nonneg (mul_nonneg (Corner.bank_nonneg R.b_pos.le) (by positivity)) k.h.pos.le


variable {I : Type} {r : Budget I} {K : I → Court R p}

omit [R.World] in
lemma kron (q : I → Odd.Trip.Couple)
    {X X' : ∀ i, RawOver ((q i).left R)} {Y Y' : ∀ i, RawOver ((q i).right R)}
    {f : ∀ i, X i ⟶ X' i} {g : ∀ i, Y i ⟶ Y' i}
    (x : R.plot.GoodOver r f) (y : R.plot.GoodOver r g) :
    R.plot.GoodOver r (fun i => ((q i).K R).map (f i) (g i)) :=
  Plot.Good.kron x y

structure Ready (r : Budget I) (K : I → Court R p) : Prop where
  d : ExpLin r.u (fun i => (K i).d)
  s : ExpLin r.u (fun i => (K i).s)
  fuzz : ExpLin r.u (fun i => (K i).h.δ⁻¹)
  pos : ∀ i, 1 ≤ (K i).n
  poly : Poly r.v (fun i => (K i).n)

namespace Ready
variable (u : Ready r K)
include u


omit [R.World] in
lemma pull {J : Type} (v : J → I) :
    Ready (r.comp v) (K ∘ v) :=
  ⟨u.d.comp v,u.s.comp v,u.fuzz.comp v,fun _ => u.pos _,u.poly.comp v⟩

omit [R.World] in
lemma width : ExpLin r.u (fun i => (K i).w) :=
  ((ExpLin.const ..).mul ((ExpLin.const ..).add u.d)).mul
    ((ExpLin.const r.u 1).of_le' (fun i => by
      rw [abs_of_pos (K i).h.pos]; exact (K i).h.one))

omit [R.World] u in
lemma track_ok (s : I → ℝ) {t} (h : ExpLin r.u t) :
    WidthOK r (fun i => track p (s i) (t i)) :=
  r.scaledModerate_of_expLin (h.of_le (fun i => by
    rw [mass_track,abs_of_nonneg (posPart_nonneg _)]
    exact sup_le (le_abs_self _) (abs_nonneg _)))

omit [R.World] in
lemma X : Loom.OK r (fun i => (K i).a.x) :=
  r.scaledModerate_of_expLin u.d

omit u [R.World] in
lemma Y (_ : Ready r K) : Loom.OK r (fun i => (K i).a.y) :=
  ScaledModerate.const ..

abbrev q (K : I → Court R p) := fun i => (K i).q

lemma spectator : R.plot.GoodOver r (fun i => 𝟙 (K i).a.Y) :=
  (R.tidy_sWire r _).id (u.Y.width _)

lemma clean : R.plot.GoodOver r (fun i => 𝟙 (K i).a.pair) :=
  (kron (q K) ((R.tidy_sWire r _).id (u.X.width (fun i => (K i).s))) u.spectator).congr
    (fun _ => Kronecker.map_id ..)

lemma enter : R.plot.GoodOver r (fun i => (K i).a.enter) :=
  kron (q K)
    ((R.tidy_sWire r _).go (track_ok _ u.d) _)
    ((R.tidy_sWire r _).go (track_ok _ (.const ..)) _)

lemma leave : R.plot.GoodOver r (fun i => (K i).a.leave (K i).w) :=
  kron (q K)
    ((R.tidy_sWire r _).pane_read (track_ok _ u.width) (u.X.width _)
      (fun i => ((K i).a.x.fits_track _ _).fits)) u.spectator


variable (j : I → ℕ)

lemma shred : R.plot.GoodOver r (fun i => (K i).σ (j i)) :=
  have nice : Loom.Nice r (fun _ => Set.univ) (fun i => (K i).a.y) :=
    ⟨u.Y, fun _ => Set.mem_univ _⟩
  (nice.shred _ (r.scaledModerate_of_expLin u.fuzz) u.poly j).good

lemma pawn {y} (hy : ExpLin r.u y)
    {g : ∀ i, (K i).a.sheet (K i).d R.b ⟶ (K i).a.sheet (K i).w (y i)}
    (hg : R.plot.GoodOver r g) :
    R.plot.GoodOver r (fun i => (K i).a.pawn ((K i).σ (j i)) (g i)) :=
  u.enter.comp (hg.comp (kron (q K)
    ((R.tidy_sWire r _).id (track_ok _ u.width))
    (((R.tidy_sWire r _).pane_read (track_ok _ hy) (u.Y.width _)
      (fun i => ((K i).a.y.fits_track _ _).fits)).comp (u.shred j))))

def yard : Yard r.u where
  s := ⟨_,u.s⟩
  d := ⟨_,u.d⟩
  b := ⟨fun _ => R.b,.const ..⟩
  h := ⟨_,u.width⟩
  hd _ := NNReal.coe_nonneg _
  hb _ := R.b_pos.le
  hh i := (K i).w_nonneg
  E := ⟨⟨_,Corner.controlled (b := R.b) (fun i => (K i).t)
    (fun i => (K i).h.point (j i)) u.fuzz u.d⟩,
    fun i => Corner.nonneg R.b_pos.le (K i).d.2 _ _ _⟩

omit [R.World] in
lemma cheap : (u.yard j).Cheap where
  short := Corner.short ..
  cost := ⟨_, fun i => (K i).h.pos, u.fuzz, fun i => Corner.cost R.b_pos.le (K i).d.2 ..⟩

lemma single_shred :
    ∃ m : ∀ i, (K i).a.pair ⟶ (K i).a.desk (K i).w,
      R.plot.GoodOver r m ∧ ∀ i, (K i).a.Takes ((K i).σ (j i)) (m i) := by
  obtain ⟨y,hy⟩ := (u.yard j).fits p (u.cheap j)
  obtain ⟨g,hg,pass⟩ := (u.yard j).stile r R p (q K) hy
  refine ⟨_,u.pawn j y.expLin hg,fun i => ?_⟩
  let A := (K i).withK (j i)
  change A.Takes ((K i).σ (j i)) (A.pawn (y := y i) ((K i).σ (j i)) (g i))
  exact A.pawn_takes _ _
    (A.y.tap_shred _ _ _ (u.pos i) (j i))
    (A.crossed ⟨_,(u.yard j).E.2 i⟩ ((u.cheap j).short.compact i)
      (Corner.heavy R.b_pos.le A.d.2 _ _ _) (pass i A.t))

lemma play :
    ∃ m : ∀ i, (K i).a.pair ⟶ (K i).a.desk (K i).w,
      R.plot.GoodOver r m ∧ ∀ i, (K i).a.Wins (m i ≫ (K i).a.leave (K i).w) := by
  let n (i) : Log.Shape := ⟨Fin (K i).h.count⟩
  have fit : r.Fits n :=
    (Fuzz.count_ok (r.scaledModerate_of_expLin u.fuzz)).congr
      (fun i => congrArg _ (Fintype.card_fin (K i).h.count).symm)
  let J := Σ i : I, Fin (K i).h.count
  obtain ⟨m,tame,take⟩ := (u.pull (Sigma.fst : J → I)).single_shred (fun e => e.2)
  let a (i) (j : Fin (K i).h.count) : (K i).a.pair ⟶ (K i).a.desk (K i).w := m ⟨i,j⟩
  exact ⟨fun i => ∑ j, a i j,Plot.GoodOver.sum fit a u.leave.tgt u.leave.src tame,
    fun i => (K i).a.wins_sum (fun j : Fin (K i).h.count => (K i).σ j)
      ((K i).a.y.sum_shred ..) (a i) (fun j => take ⟨i,j⟩)⟩

end Ready

def factor (R : Realization) (p : Nat.Primes) := Corner.bank p R.b / R.b

def trim {m : k.a.pair ⟶ k.a.desk k.w} (h : k.a.Wins (m ≫ k.a.leave k.w)) :
    Trim (factor R p) k.a.x k.n k.s k.t k.h where
  cut := k.a.solitary rfl (m ≫ k.a.leave k.w)
  small := (k.a.solitary_rank rfl k.w_nonneg m).trans (le_of_eq (by
    unfold factor w; change _ = _ * (1 + (k.d:ℝ)) * _; ring))
  fix := k.a.solitary_fixes _ _ h

lemma trimmers {S : I → Set ℝ}
    (supp : ∀ i, {(K i).q.x,(K i).q.y} ⊆ S i)
    (d : ScaledModerate r.v r.T (fun i => (K i).d))
    (s : ScaledModerate r.v r.T (fun i => (K i).s))
    (f : ScaledModerate r.v r.T (fun i => (K i).h.δ⁻¹))
    (pos : ∀ i, 1 ≤ (K i).n)
    (poly : Poly r.v (fun i => (K i).n)) :
    ∃ z : ∀ i, Trim (factor R p) (K i).a.x (K i).n (K i).s (K i).t (K i).h,
      Tight R r S (fun i => (z i).cut) := by
  obtain ⟨b,⟨le,ge⟩,d',s',f'⟩ := (r.relax_equiv.and
    ((r.scalable_iff.mp d).and ((r.scalable_iff.mp s).and (r.scalable_iff.mp f)))).exists
  have u : Ready b K := ⟨d',s',f',pos,ge.rel.trans poly⟩
  obtain ⟨m,tame,win⟩ := u.play
  exact ⟨fun i => (K i).trim (win i),
    (Gate.solitary_tight (fun i => (K i).a) (fun _ => rfl) supp u.clean
      (tame.comp u.leave)).mono le⟩

end Court

public theorem trims (R : Realization) [R.World] (p : Nat.Primes) : Trims R p := by
  refine ⟨Court.factor R p, div_nonneg (Corner.bank_nonneg R.b_pos.le) R.b_pos.le, ?_⟩
  intro I u S W n stage s t h ok cheap
  choose y mem ne using stage.spare
  let K (i : I) : Court R p :=
    ⟨⟨(W i).x,y i,ne i⟩, n i, s i, ⟨(W i).d,(W i).h⟩, t i, h i⟩
  exact Court.trimmers (K := K) (r := Budget.basic u)
    (fun i => Set.pair_subset (stage.mem i) (mem i))
    stage.ok (ok.scaled _) cheap stage.pos stage.poly

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed
