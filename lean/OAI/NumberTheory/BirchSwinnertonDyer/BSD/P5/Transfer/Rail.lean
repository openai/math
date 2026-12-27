module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer.Wave
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer.Casing

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Depth P3.Vol CategoryTheory Panel

variable {C : Type*} [Category* C] [Preadditive C] [CostCat C]
variable {I J : Type} {T : Profile I}

open Casing
variable {V : Type} {h : V → ℝ} {s : Sea T h}
  {X Z : Sounding C s}
  {W : Weather T}
variable {B : Type} [Fintype B]

/-- High total pole. H is our reserve, also used for
long-band estimates and in the home presentation. -/
def Tall (H : Cut T) (x : Caps s) : Prop := ∀ i, (H i : ℝ) ≤ x.degree i

/-- Removing the band [k,j) leaves high total pole. -/
def Enough (H : Cut T) (x : Caps s) (k j : Cut T) : Prop :=
  k ≤ j ∧ ∀ i, (H i : ℝ) ≤ x.degree i + k i - j i

/-- Removing the band leaves low total pole. -/
def Long (H : Cut T) (x : Caps s) (k j : Cut T) : Prop :=
  k ≤ j ∧ ∀ i, x.degree i + k i - j i ≤ -(H i : ℝ)

/-- Band at least twice degree-plus-reserve. -/
def Signal (H : Cut T) (x : Caps s) (k j : Cut T) : Prop :=
  ∀ i, 2 * (H i + x.degree i) ≤ (j i : ℝ) - k i

/-- Priced gauges needed for the square transfer. -/
structure Rail (X : Sounding C s) (H : Cut T) where
  high {x} : Tall H x → X.High x
  col {x} : Tall H x → Casing (X.E x)
  bar (v : s.Channel) (k j) : Casing (X.B v k j)
  perfect (v k j) : (bar v k j).Perfect
  read {x} (t : Tall H x) (v : s.Channel) {k : Cut T} (hk : ∀ i, (k i : ℝ) = -x.pole i (v i)) (j) :
    (col t).Fare (bar v k j) (X.read v j (high t) (fun i => (hk i).le))
  seat {x} (t : Tall H x) (v : s.Channel) {k : Cut T} (hk : ∀ i, (k i : ℝ) = -x.pole i (v i))
    {j} (e : Enough H x k j) :
    (col t).Seat (bar v k j) (X.read v j (high t) (fun i => (hk i).le))
  detect {x} (t : Tall H x) (v : s.Channel) {k : Cut T} (hk : ∀ i, (k i : ℝ) = -x.pole i (v i))
    {j} (e : Long H x k j) :
    (col t).Detect (bar v k j) (X.read v j (high t) (fun i => (hk i).le))
  tr (v) {k k' j j'} (e : k' ≤ k) (g : j' ≤ j) :
    (bar v k j).Fare (bar v k' j') (X.tr v e g)
  ret (v) {k k' j} (e : k' ≤ k) (g : k ≤ j) :
    ∃ r, (bar v k' j).Fare (bar v k j) r ∧ X.tr v e le_rfl ≫ r = 𝟙 _

structure Mount (G : Glass B X Z) (H : Cut T) where
  prim : Rail X H
  raw : Rail Z H
  mundane (v k j) : (raw.bar v k j).Mundane
  color (k j b) : (prim.bar s.arch k j).Fare plain (G.color b k j)
  decode {x} (t : Tall H x) {j} (e : Signal H x (-x.a) j) :
    (prim.col t).Decode plain (G.peek (prim.high t) j)

structure Rig (R : Beacon B C s) (H : Cut T) extends Mount R.G H where
  pos : 1 ≤ H
  past : R.M.Past H
  past' : R.N.Past H

variable {x y : Caps s} {p p' j H H' : Cut T}

theorem Mount.peek {G : Glass B X Z} (m : Mount G H) (t : Tall H x) (j b) :
    (m.prim.col t).Fare plain (G.peek (m.prim.high t) j b) :=
  (m.prim.read t s.arch x.arch_neg j).comp (m.color _ _ b)

/-! Parameter selection for the two variations. -/

lemma Buoy.Past.mono {M : Buoy X} (h : M.Past H) (le : H ≤ j) : M.Past j :=
  fun i => (h i).trans (le i)

lemma long_enough (y : Caps s) (k H j : Cut T) :
    ∃ l, j ≤ l ∧ Signal H y k l ∧ Long H y k l := by
  have m := ((ExpLin.const _ 2).mul (H.bound.add y.degree_bound).abs).add k.bound
  refine ⟨max j (Cut.ceil m), fun _ => le_max_left .., ?_⟩

  have e i : 2 * |(H i : ℝ) + y.degree i| + k i ≤ (max j (Cut.ceil m) i : ℝ) :=
    (Int.le_ceil _).trans (Int.cast_le.mpr (le_max_right _ _))
  exact ⟨fun i => by linarith [e i, le_abs_self ((H i : ℝ) + y.degree i)],
    fun i => Int.cast_le.mp ((le_add_of_nonneg_left (by positivity)).trans (e i)),
    fun i => by linarith [e i, le_abs_self ((H i : ℝ) + y.degree i),
      abs_nonneg ((H i : ℝ) + y.degree i)]⟩

namespace Weather

lemma next (W : Weather T) (a b : Cut T) :
    ∃ p p', W.Open p p' ∧ a ≤ p ∧ b ≤ p' := by
  let p := max W.base a
  refine ⟨p,max b (Cut.ceil (((ExpLin.const _ 2).mul W.bound).mul p.bound)),
    ?_,fun _ => le_max_right ..,fun _ => le_max_left ..⟩
  exact fun i => ⟨le_max_left .., (Int.le_ceil _).trans (Int.cast_le.mpr (le_max_right ..))⟩

theorem triple (a : W.Open p p') {q q'} (g : W.Open q q') {r r'} (e : W.Open r r') :
    W.Swings (s.triple p q r) (s.triple p' q' r') := by
  intro i v
  unfold Caps.pick Caps.pickAt
  split_ifs
  exact a i
  exact g i
  exact e i

private lemma enough {q : Cut T} (pq : 0 ≤ p) (hj : 0 ≤ j) (qH : H + j ≤ q) :
    Tall H (s.triple p q p) ∧ Enough H (s.triple p q p) (-p) j := by
  have hp i : 0 ≤ (p i : ℝ) := Int.cast_nonneg (pq i)
  have e i : (H i : ℝ) + j i ≤ q i := by exact_mod_cast (show H i + j i ≤ q i from qH i)
  have r i : 0 ≤ (p i : ℝ) * s.rest i :=
    mul_nonneg (hp i) (Int.cast_nonneg (s.rest_nonneg i))
  refine ⟨fun i => ?_,fun i => (neg_nonpos.mpr (pq i)).trans (hj i),fun i => ?_⟩
  · rw [Caps.degree_triple]
    linarith [hp i,e i,r i,Int.cast_nonneg (R:=ℝ) (hj i)]
  · rw [Caps.degree_triple,Cut.neg_apply,Int.cast_neg]
    linarith [e i,r i]

theorem raised (a : W.Open p p') (hj : W.base ≤ j) (H H') :
    ∃ q q', W.Open q q' ∧
      Tall H (s.triple p q p) ∧ Tall H' (s.triple p' q' p') ∧
      Enough H (s.triple p q p) (-p) j :=
  let ⟨_,_,g,k,l⟩ := W.next (H + j) (H' + j)
  have n := W.nonneg.trans hj
  have m := W.nonneg.trans (fun i => (a i).1)
  ⟨_,_,g,(enough m n k).1,(enough (m.trans (fun i => (a i).le)) n l).1,(enough m n k).2⟩

theorem Open.arch (e : W.Swings x y) : W.Open x.a y.a :=
  fun i => by simpa using e i (s.arch i)
theorem Open.giant (e : W.Swings x y) : W.Open x.g y.g :=
  fun i => by simpa using e i (s.giant i)

end Weather


private lemma Swell.from_lifts {M : Buoy X} {N : Buoy Z} (U : Swell W M N)
    (m : Rail X H) (n : Rail Z H')
    (cost : ∀ (x y : Caps s) (_ : W.Swings x y) (i : Tall H x) (i' : Tall H' y),
      (m.col i).Fare (n.col i') (U.lift (m.high i) (n.high i')))
    (a : W.Open p p') (hj : W.base ≤ j) (pm : M.Past j) (pn : N.Past j) :
    (m.bar s.arch (-p) j).Fare (n.bar s.arch (-p') j) (U.band s.arch p p' j) := by
  obtain ⟨q,q',g,i,i',high⟩ := Weather.raised (s:=s) a hj H H'
  let x := s.triple p q p
  let y := s.triple p' q' p'
  have e : W.Swings x y := Weather.triple a g a
  apply (m.seat i s.arch x.arch_neg high).use
  apply ((cost _ _ e i i').comp (n.read i' s.arch y.arch_neg j)).red
  exact (U.read s.arch x.pick_arch y.pick_arch e _ _ hj pm pn).symm

variable {A : Type} [Fintype A]
  {R R' : Beacon B C s}

namespace Wave

/-- Giant-price hypotheses for all scalar operators. -/
def Launched (U : Wave A W R R') : Prop :=
  ∀ (a : A) {p p' : Cut T}, W.Open p p' → ∀ {j}, W.base ≤ j →
    Good ((U.scalar a).band s.giant p p' j)

variable {U : Wave A W R R'} (launch : U.Launched)
  (m : Rig R H) (n : Rig R' H')

private lemma step (y : Caps s) (k : Cut T) (W : Weather T) (H H') :
    ∃ j, W.base ≤ j ∧ H ≤ j ∧ H' ≤ j ∧ Signal H' y k j ∧ Long H' y k j :=
  let ⟨_,e,r⟩ := long_enough y k H' (max W.base (max H H'))
  ⟨_,fun i => le_trans (le_max_left ..) (e i),
    fun i => le_trans (le_max_of_le_right (le_max_left ..)) (e i),
    fun i => le_trans (le_max_of_le_right (le_max_right ..)) (e i), r⟩

include launch m n

lemma scalar_lift (a : A) (x y : Caps s) (e : W.Swings x y)
    (i : Tall H x) (i' : Tall H' y) :
    (m.raw.col i).Fare (n.raw.col i') ((U.scalar a).lift (m.raw.high i) (n.raw.high i')) := by
  obtain ⟨j,hj,h,h',_,long⟩ := step y (-y.g) W H H'
  have paid := ((m.mundane ..).compare (n.mundane ..)).mpr (launch a (.giant e) hj)
  apply (n.raw.detect i' s.giant y.giant_neg long).use
  apply ((m.raw.read i s.giant x.giant_neg j).comp paid).red
  exact (U.scalar a).read _ x.pick_giant y.pick_giant e _ _ hj
    (m.past'.mono h) (n.past'.mono h')

lemma scalar_band (a : A) (o : W.Open p p') (hj : W.base ≤ j)
    (pm : R.N.Past j) (pn : R'.N.Past j) :
    Good ((U.scalar a).band s.arch p p' j) :=
  ((m.mundane ..).compare (n.mundane ..)).mp
    ((U.scalar a).from_lifts _ _ (scalar_lift launch m n a) o hj pm pn)

lemma coeff_lift (x y : Caps s) (e : W.Swings x y)
    (i : Tall H x) (i' : Tall H' y) :
    (m.prim.col i).Fare (n.prim.col i') (U.coeff.lift (m.prim.high i) (n.prim.high i')) := by
  obtain ⟨j,hj,h,h',sig,_⟩ := step y (-y.a) W H H'
  apply (n.decode i' sig).use
  intro b
  refine Fare.red ?_ (U.peek e _ _ hj (m.past.mono h) (n.past.mono h') b)
  refine Fare.sum (fun c => Fare.sum (fun a => Fare.zsmul ?_ _) _) _
  exact (m.toMount.peek i j c).comp (plain_iff.mpr
    (scalar_band launch m n a (.arch e) hj (m.past'.mono h) (n.past'.mono h')))

theorem infinity (o : W.Open p p') (hj : W.base ≤ j)
    (pm : R.M.Past j) (pn : R'.M.Past j) :
    (m.prim.bar s.arch (-p) j).Fare (n.prim.bar s.arch (-p') j)
      (U.coeff.band s.arch p p' j) :=
  U.coeff.from_lifts _ _ (coeff_lift launch m n) o hj pm pn

end Wave
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer
