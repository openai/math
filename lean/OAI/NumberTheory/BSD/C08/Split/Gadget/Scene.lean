module

public import OAI.NumberTheory.BSD.C08.Split.Gadget.Decoder
public import OAI.NumberTheory.BSD.C08.Split.Gadget.Readout
public import OAI.NumberTheory.BSD.C08.Split.Gadget.Prescribe
import OAI.NumberTheory.RankCircuits.Cash

/-!
# Recovery from scene estimates

Interface for testing a seven-node configuration. Here the slots are already
instantiated; only the resulting tests are visible.

Two sides (a,b), two site indices on each side (i,j), and three external nodes
(H,U,V). We pack all tests in a single scene and use a list of ten queries. Thus
the same readout and estimates suffice for the classical decoder, predictor
estimate and fourfold test.

This file derives recovery given:
* a common classical model for the two-link observations,
* small missing joint-readout mass on matching averages.

It also reduces the latter to leakage, debt and spike intersection estimates.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C08.Split.GadgetProof

open Finset
open scoped BigOperators
open HeckeWeil.AR ShaFiniteness Stage Stage.Obj

namespace Scene

/-- H is none; U,V are respectively on the false and true sides. -/
abbrev Port := Option Bool

abbrev H : Port := none
abbrev U : Port := some false
abbrev V : Port := some true

/-- Four sites plus three external nodes. -/
abbrev Node := (Bool × Bool) ⊕ Port

lemma node_card : Fintype.card Node = 7 := by simp [Node, Port]

inductive Query
  | link (side bit : Bool) (t : Port)
  | internal (side : Bool)
  | external

def Query.src : Query → Node
  | .link s b _ => .inl (s,b)
  | .internal s => .inl (s,false)
  | .external => .inr U

def Query.dst : Query → Node
  | .link _ _ t => .inr t
  | .internal s => .inl (s,true)
  | .external => .inr V

lemma Query.ne (q : Query) : q.src ≠ q.dst := by
  cases q <;> simp [src, dst, U, V]

def Query.toggle (r : Bool) : Query → Query
  | .link s b t => .link s b t
  | .internal s => if r then .internal s else .external
  | .external => .external

def order (k : Fin 10) : Query :=
  match k.val with
  | 0 => .link false false H
  | 1 => .link true false H
  | 2 => .link false true U
  | 3 => .link true true U
  | 4 => .link false true H
  | 5 => .link true true H
  | 6 => .link true true V
  | 7 => .external
  | 8 => .internal false
  | _ => .internal true

/-- Query selector. In the plain version (r=false), suppress internals. -/
def query (r : Bool) (k : Fin 10) := (order k).toggle r

end Scene

open Scene

variable {C : Stage} [C.Full] {Ω : C.Obj} {n L N m D : ℕ}

/-- Tests in one ambient object and distinguished cut. -/
structure Scene (Ω : C.Obj) (n L : ℕ) where
  Y : Ω.Cut
  lenY : len Y = 1
  link : Bool → Fin n → Port → Test Ω (Fin L)
  edge : Bool → Edge n → Test Ω (Fin L)
  outer : Test Ω (Fin L)

namespace Scene

variable (s : Scene Ω n L)

def answer (e : Edge n) : Query → Test Ω (Fin L)
  | .link a b t => s.link a (e.atBit b) t
  | .internal a => s.edge a e
  | .external => s.outer

def tests (r : Bool) (e : Edge n) (k : Fin 10) := s.answer e (query r k)

abbrev Word (L : ℕ) := Readout.Assignment L 10

def fst (y : Word L) : Obs L := (y 0, y 1)
def snd (y : Word L) : Obs L := (y 2, y 3)

/-- Domination requirement on a common model. -/
def Model {X : Type} [Fintype X] (p : Weights X) (obs : Fin n → X → Obs L) : Prop :=
  ∀ (r : Bool) (e : Edge n) (good : Word L → Prop)
    (P : Obs L → Obs L → Prop), (∀ y, good y → P (fst y) (snd y)) →
    len (Readout.span (s.tests r e) good s.Y) ≤
      p.prob (fun x => P (obs e.i x) (obs e.j x))

variable {K : Type} [Group K] [MetricSpace K]
  (val : Fin L → K) (δ : ℝ)

/-- Compatibility in the plain or graph version. -/
def ok (r : Bool) (y : Word L) : Prop :=
  ∃ u : Node → K, ∀ k,
    dist (val (y k)) ((u (query r k).src)⁻¹ * u (query r k).dst) ≤ δ

def pinned (l : Fin L) (y : Word L) : Prop :=
  (ok val δ true y ∧ y 8 = l) ∧ y 9 = l

def plainMiss (e : Edge n) : ℝ :=
  Readout.miss (s.tests false e) (ok val δ false) s.Y

def graphMiss (e : Edge n) (l : Fin L) : ℝ :=
  Readout.miss (s.tests true e) (pinned val δ l) s.Y

def miss (i j : Fin n) : ℝ :=
  if h : i ≠ j then s.plainMiss val δ ⟨i,j,h⟩ else 1

/-- Needed bounds on readout losses. -/
structure LossOK (g : Graph n D m) (w : Script D m L) (κ : ℝ) : Prop where
  plain (M : Matching n m) : 𝔼 k, s.plainMiss val δ (M.e k) ≤ κ
  graph (d : Fin D) : 𝔼 k, s.graphMiss val δ ((g.layer d).e k) (w (d,k)) ≤ κ

variable (bucket : K → Fin N)

/-- Bucket event of a link. -/
def eventCut (a : Bool) (j : Fin n) (t : Port) (h : Fin N) : Ω.Cut :=
  (s.link a j t).blocks.mask {l | bucket (val l) = h}

/-- Consistency of the fourfold test on the scene cut. -/
def Consistent (j : Fin n) (d : Fin N → K) (ε : ℝ) : Prop :=
  ∀ (J : Set (Fin L)) (Z : Ω.Cut),
    (∀ a b c d' l, l ∈ J →
      dist ((d a)⁻¹ * d b * (d c)⁻¹ * d d') (val l) < ε →
      s.Y ⊓ s.eventCut val bucket false j U a ⊓ s.eventCut val bucket false j H b ⊓
        s.eventCut val bucket true j H c ⊓ s.eventCut val bucket true j V d' ≤ Z) →
    gap (s.outer.blocks.mask J ⊓ s.Y) Z ≤ ε

/-- Predictor on two tests, before compression. -/
def guess (t u : Test Ω (Fin L)) (g : K) (l : Fin L) : Ω ⟶ₒ Ω :=
  ∑ a, ∑ b,
    (↑((bucket (predict g (val l) (val a) (val b))).val) : Ω ⟶ₒ Ω) * (t.p a * u.p b)

/-- Row error for one sample. Cmp is an optional compression fixing the scene cut. -/
def err (i j : Fin n) (Cmp : Ω ⟶ₒ Ω) (g : K) (l : Fin L) (h : Fin N) : Ω ⟶ₒ Ω :=
  (s.link false i H).p l * (Cmp *
    (guess val bucket (s.link true i H) (s.link true j U) g l - ↑h.val))

def errLen (i j : Fin n) (Cmp : Ω ⟶ₒ Ω) (g : K) (l : Fin L) (h : Fin N) : ℝ :=
  len ((s.err val bucket i j Cmp g l h).map
    (s.eventCut val bucket false j U h ⊓ s.Y))

def Predicts (j : Fin n) (conj : Fin n → K) (ξ : ℝ) : Prop :=
  ∀ (Cmp : Ω ⟶ₒ Ω), (∀ x ∈ s.Y, Cmp x = x) → ∀ h : Fin N,
    𝔼 z : Fin n × Fin L, s.errLen val bucket z.1 j Cmp (conj z.1) z.2 h ≤ ξ / L

omit [C.Full] [MetricSpace K] in
lemma map_guess {Ω' : C.Obj} (F : (Ω ⟶ₒ Ω) →+* (Ω' ⟶ₒ Ω'))
    (t u : Test Ω (Fin L)) (g l) :
    F (guess val bucket t u g l) =
      guess val bucket (t.via F) (u.via F) g l := by
  simp only [guess, map_sum, map_mul, map_natCast, Test.via_p]

omit [C.Full] in
private lemma cast_apply (a : ℕ) (x : Ω) : (↑a : Ω ⟶ₒ Ω) x = a • x := by
  induction a with
  | zero => simp
  | succ a ih => rw [Nat.cast_succ, Hom.add_apply, ih, Hom.one_apply, succ_nsmul]

omit [MetricSpace K] in
private lemma guess_apply (t u : Test Ω (Fin L)) (g l)
    {a b : Fin L} {x : Ω} (ha : x ∈ t.block a) (hb : x ∈ u.block b) :
    guess val bucket t u g l x = (bucket (predict g (val l) (val a) (val b))).val • x := by
  simp only [guess, Hom.sum_apply, Hom.mul_apply, u.acts hb, apply_ite,
    map_zero, t.acts ha, cast_apply]

  simp

private def costly (g : K) (l : Fin L) (a b : Obs L) : Prop :=
  l = a.1 ∧ wrong val bucket g a b

variable (Cmp : Ω ⟶ₒ Ω)

omit [MetricSpace K] in
private lemma err_cell (hcmp : ∀ x ∈ s.Y, Cmp x = x)
    (e : Edge n) (g : K) (l : Fin L) (h : Fin N) (y : Word L)
    (hy : bucket (val (y 2)) = h)
    (safe : ¬ costly val bucket g l (fst y) (snd y)) :
    Readout.cell (s.tests false e) s.Y y ≤ (s.err val bucket e.i e.j Cmp g l h).ker := by
  intro x hx
  have blk (k) := Readout.cell_le_block _ _ _ k hx
  rw [Hom.mem_ker, err, Hom.mul_apply, Hom.mul_apply, Hom.sub_apply,
    guess_apply val bucket (s.link true e.i H) (s.link true e.j U) _ _
      (a := y 1) (b := y 3) (blk 1) (blk 3), cast_apply]
  by_cases he : l = y 0
  · have hb : ¬ wrong val bucket g (fst y) (snd y) := fun hw => safe ⟨he, hw⟩
    have hb' : bucket (predict g (val (y 0)) (val (y 1)) (val (y 3))) =
        bucket (val (y 2)) := not_not.mp hb
    rw [he, hb', hy, sub_self, map_zero, map_zero]
  · simp only [map_sub, map_nsmul, hcmp x (Readout.cell_le _ _ _ hx)]
    rw [(s.link false e.i H).acts (i := y 0) (blk 0), ite_eq_right he,
      smul_zero, smul_zero, sub_self]

variable {X : Type} [Fintype X] {p : Weights X} {obs : Fin n → X → Obs L}

private lemma errLen_le (hcmp : ∀ x ∈ s.Y, Cmp x = x) (modl : s.Model p obs)
    (i j : Fin n) (g : K) (l : Fin L) (h : Fin N) :
    s.errLen val bucket i j Cmp g l h ≤ s.miss val δ i j +
      p.prob (fun x => costly val bucket g l (obs i x) (obs j x)) := by
  rw [errLen, Hom.len_map, miss]
  split
  case isFalse =>
    refine (gap_le_len ..).trans (le_trans ?_ (le_add_of_nonneg_right (p.prob_nonneg _)))
    exact (len_mono inf_le_right).trans s.lenY.le
  rename_i ne
  let e : Edge n := ⟨i,j,ne⟩
  let ker := (s.err val bucket i j Cmp g l h).ker
  let badCell (y : Word L) := costly val bucket g l (fst y) (snd y)
  let B := Readout.span (s.tests false e) badCell s.Y
  refine (gap_triangle _ (ker ⊔ B) _).trans (add_le_add ?_ ?_)
  · refine gap_mask (s.link false j U).blocks _ _
      (fun y : {y // ok val δ false y} => Readout.cell (s.tests false e) s.Y y)
      (fun y => y.val 2) (fun _ => Readout.cell_le_block (s.tests false e) _ _ 2) _ ?_
    rintro ⟨y,_⟩ hy
    by_cases hb : badCell y
    · exact le_trans (le_iSup_of_le (⟨y,hb⟩ : {y // badCell y}) le_rfl)
        (show B ≤ ker ⊔ B from le_sup_right)
    · exact (s.err_cell val bucket Cmp hcmp e g l h y hy hb).trans le_sup_left
  · have : gap (ker ⊔ B) ker ≤ len B := by simpa using gap_le_len B ker
    exact this.trans (modl false e badCell (costly val bucket g l) (fun _ hy => hy))

omit [MetricSpace K] in
private lemma sum_costly (g : K) (i j : Fin n) :
    ∑ l, p.prob (fun x => costly val bucket g l (obs i x) (obs j x)) =
      p.prob (fun x => wrong val bucket g (obs i x) (obs j x)) := by
  unfold Weights.prob
  rw [← p.avg_sum]
  congr 1
  funext x
  rw [sum_eq_single (obs i x).1]
  · simp only [costly, true_and]
  · intro l _ hl
    exact ind_neg fun h => hl h.1
  · exact fun h => False.elim (h (mem_univ _))

variable {ε ξ κ : ℝ} {d : Fin N → K}

private lemma predicts (modl : s.Model p obs)
    (j : Fin n) (conj : Fin n → K)
    (cost : 𝔼 i, (L * s.miss val δ i j + p.prob (fun x =>
      wrong val bucket (conj i) (obs i x) (obs j x))) ≤ ξ) :
    s.Predicts val bucket j conj ξ := by
  intro Cmp hcmp h
  rw [← univ_product_univ, expect_product]
  refine le_trans ?_ (div_le_div_of_nonneg_right cost (Nat.cast_nonneg L))
  rw [expect_div]
  refine expect_le_expect fun i _ => ?_
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin]
  refine div_le_div_of_nonneg_right ((sum_le_sum (fun l _ =>
    s.errLen_le val δ bucket Cmp hcmp modl i j (conj i) l h)).trans ?_) (Nat.cast_nonneg L)
  rw [sum_add_distrib, sum_costly, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

lemma miss_pair (e : Edge n) : s.miss val δ e.i e.j = s.plainMiss val δ e := by
  rw [miss, dite_eq_left e.ne]

section recovery
variable [IsIsometricSMul K K] [IsIsometricSMul Kᵐᵒᵖ K]

private lemma bad_le (modl : s.Model p obs) (e : Edge n) (l : Fin L) :
    p.prob (fun x => bad val δ l (obs e.i x) (obs e.j x)) ≤ s.graphMiss val δ e l := by
  rw [← sub_le_sub_iff_left (1:ℝ), ← p.prob_not, graphMiss, ← s.lenY, ← Readout.len_span]
  apply modl true e _ (fun a b => ¬ bad val δ l a b)
  rintro y ⟨⟨⟨u,hu⟩,h8⟩,h9⟩ bady
  apply bady
  have hu8 := hu 8
  have hu9 := hu 9
  rw [h8] at hu8
  rw [h9] at hu9
  exact predict_close (hu 0) (hu 1) (hu 2) (hu 3) hu8 hu9

private lemma consistent (hε : 0 < ε) (hδ : δ ≤ ε/20)
    (close : ∀ x, dist (d (bucket x)) x ≤ ε/20)
    (e : Edge n) (hm : s.miss val δ e.i e.j ≤ ε) :
    s.Consistent val bucket e.j d ε := by
  intro J Z hz
  rw [s.miss_pair] at hm
  refine (gap_mask s.outer.blocks J s.Y
    (fun y : {y // ok val δ false y} => Readout.cell (s.tests false e) s.Y y)
    (fun y => y.val 7) (fun _ => Readout.cell_le_block (s.tests false e) _ _ 7) Z ?_).trans hm
  rintro ⟨y,u,hu⟩ hy
  let b (k) := bucket (val (y k))
  have dist' := return_close hε hδ _ close (hu 2) (hu 4) (hu 5) (hu 6) (hu 7)
  have blk (k) : Readout.cell (s.tests false e) s.Y y ≤
      (s.tests false e k).blocks.mask {l | bucket (val l) = b k} :=
    (Readout.cell_le_block _ _ _ k).trans
      ((s.tests false e k).blocks.block_le_mask (Set.mem_ofPred.mpr rfl))
  refine le_trans ?_ (hz (b 2) (b 4) (b 5) (b 6) (y 7) hy dist')
  exact le_inf (le_inf (le_inf (le_inf (Readout.cell_le ..) (blk 2))
    (blk 4)) (blk 5)) (blk 6)

/-- Scene recovery. -/
theorem recover (hε : 0 < ε) (hδ : δ ≤ ε/20)
    {g : Graph n D m} {w : Script D m L}
    (dec : Decodes g.layer val d ε ξ δ κ)
    (modl : s.Model p obs)
    (loss : s.LossOK val δ g w κ) :
    ∃ (bucket : K → Fin N) (j : Fin n) (conj : Fin n → K),
      s.Consistent val bucket j d ε ∧ s.Predicts val bucket j conj ξ := by
  have nn (i j) : 0 ≤ s.miss val δ i j := by
    unfold miss
    split
    · exact gap_nonneg ..
    · exact zero_le_one
  have le (i j) : s.miss val δ i j ≤ 1 := by
    unfold miss
    split
    · exact (gap_le_len ..).trans s.lenY.le
    · exact le_rfl
  have plain (M : Matching n m) :
      𝔼 k, s.miss val δ (M.e k).i (M.e k).j ≤ κ := by
    simpa only [miss_pair] using loss.plain M
  obtain ⟨j,b,conj,close,⟨i,ne,hm⟩,cost⟩ := dec p obs (fun a k => w (a,k))
    (fun a => (expect_le_expect fun _ _ => s.bad_le val δ modl _ _).trans (loss.graph a))
    (s.miss val δ) nn le (fun _ => dite_eq_right (not_not.mpr rfl)) plain
  exact ⟨b, j, conj, s.consistent val δ b hε hδ close ⟨i,j,ne⟩ hm,
    s.predicts val δ b modl j conj cost⟩

end recovery

/-! ## Loss estimates -/

/-- Intersection with the spike. -/
def hit (r : Bool) (e : Edge n) : ℝ :=
  len (Readout.spike (s.tests r e) (ok val δ r) ⊓ s.Y)

/-- Local leakage and debt bounds. -/
structure Control (g : Graph n D m) (w : Script D m L)
    (f : Fin n → ℝ) (u : Idx D m → ℝ) : Prop where
  link (a i t l) : leak s.Y ((s.link a i t).p l) ≤ f i
  outer (l) : leak s.Y (s.outer.p l) ≤ 0
  edge (a z) : gap s.Y ((s.edge a (g.edge z)).block (w z)) ≤ u z

/-- Parameter condition for obtaining loss bounds. -/
def rawCost (L P : ℕ) (η : ℝ) :=
  Readout.coeff L 10 * (10 * L * (P * η + η) + η)

theorem choose_eta (L P : ℕ) (hκ : 0 < κ) :
    ∃ η, 0 < η ∧ rawCost L P η + η + η ≤ κ := by
  let c := rawCost L P 1 + 2
  have hc : 0 < c := by
    have := Readout.coeff_pos L 10
    unfold c rawCost
    positivity
  refine ⟨κ/c, div_pos hκ hc, ?_⟩
  calc
    _ = c * (κ/c) := by cash only [] unfold [c, rawCost]
    _ ≤ κ := (mul_div_cancel₀ κ hc.ne').le

variable {P : ℕ} {η : ℝ} {g : Graph n D m} {w : Script D m L}
  {f : Fin n → ℝ} {u : Idx D m → ℝ}

private lemma raw_avg
    (hp : 0 < P) (hn : n = P*m) (hη : 0 ≤ η)
    (ctl : s.Control g w f u)
    (fn : ∀ i, 0 ≤ f i) (fa : 𝔼 i, f i ≤ η)
    (r : Bool) (M : Matching n m)
    (hitAvg : 𝔼 k, s.hit val δ r (M.e k) ≤ η)
    (edgeAvg : r = true → ∀ a l, 𝔼 k, leak s.Y ((s.edge a (M.e k)).p l) ≤ η) :
    𝔼 k, Readout.miss (s.tests r (M.e k)) (ok val δ r) s.Y ≤ rawCost L P η := by
  have pe : 0 ≤ P * η := mul_nonneg (Nat.cast_nonneg P) hη
  have out (l) : (𝔼 _k : Fin m, leak s.Y (s.outer.p l)) ≤ P * η + η := by
    have h := le_antisymm (ctl.outer l) (leak_nonneg ..)
    rw [h, expect_const_zero]
    exact add_nonneg pe hη
  have qbound (q : Query) (l) :
      𝔼 k, leak s.Y ((s.answer (M.e k) (q.toggle r)).p l) ≤ P * η + η := by
    cases q with
    | external => exact out l
    | internal a =>
      cases r
      · exact out l
      · exact (edgeAvg rfl a l).trans (le_add_of_nonneg_left pe)
    | link a b t =>
      calc
        _ ≤ 𝔼 k, f ((M.e k).atBit b) :=
          expect_le_expect fun _ _ => ctl.link a _ t l
        _ ≤ 𝔼 k, (f (M.e k).i + f (M.e k).j) := by
          refine expect_le_expect fun _ _ => ?_
          cases b
          · exact le_add_of_nonneg_right (fn _)
          · exact le_add_of_nonneg_left (fn _)
        _ ≤ P * η := (M.expect_endpoints hp hn f fn).trans
          (mul_le_mul_of_nonneg_left fa (Nat.cast_nonneg _))
        _ ≤ _ := le_add_of_nonneg_right hη
  refine (expect_le_expect fun _ _ => Readout.miss_bound ..).trans ?_
  rw [← mul_expect, expect_add_distrib]
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ hitAvg) (Readout.coeff_pos ..).le
  simp only [Readout.leakage, expect_sum_comm]
  calc
    _ ≤ ∑ _k : Fin 10, ∑ _l : Fin L, (P * η + η) :=
      sum_le_sum fun k _ => sum_le_sum fun l _ => qbound (order k) l
    _ = _ := by simp [mul_assoc, mul_add]

private lemma graph_le (ctl : s.Control g w f u) (z : Idx D m) :
    s.graphMiss val δ (g.edge z) (w z) ≤
      Readout.miss (s.tests true (g.edge z)) (ok val δ true) s.Y + u z + u z := by
  let t := s.tests true (g.edge z)
  let ok' (y) := ok val δ true y ∧ y 8 = w z
  refine (Readout.miss_prescribe t ok' s.Y 9 (w z)).trans (add_le_add ?_ (ctl.edge true z))
  exact (Readout.miss_prescribe t _ s.Y 8 (w z)).trans
    (add_le_add le_rfl (ctl.edge false z))

/-- Sufficient estimates for readout loss. -/
theorem lossOK
    (hp : 0 < P) (hn : n = P*m) (hη : 0 ≤ η)
    (cost : rawCost L P η + η + η ≤ κ)
    (ctl : s.Control g w f u)
    (fn : ∀ i, 0 ≤ f i) (fa : 𝔼 i, f i ≤ η)
    (debt : (∑ z, u z) / m ≤ η)
    (hitAvg : ∀ r (M : Matching n m), 𝔼 k, s.hit val δ r (M.e k) ≤ η) :
    s.LossOK val δ g w κ := by
  constructor
  · intro M
    exact (s.raw_avg val δ hp hn hη ctl fn fa false M (hitAvg _ _)
      (by intro h; contradiction)).trans (by cash only [cost,hη])
  · intro d
    have ua : 𝔼 k, u (d,k) ≤ η := (expect_index d u (fun z =>
      (gap_nonneg ..).trans (ctl.edge false z))).trans debt
    refine (expect_le_expect (fun k _ => s.graph_le val δ ctl (d,k))).trans ?_
    rw [expect_add_distrib, expect_add_distrib]
    refine le_trans (add_le_add (add_le_add ?_ ua) ua) cost
    refine s.raw_avg val δ hp hn hη ctl fn fa true (g.layer d) (hitAvg _ _) ?_
    intro _ a l
    exact le_trans (expect_le_expect fun k _ =>
      (Test.leak_le_block _ _ (w (d,k)) _).trans (ctl.edge a (d,k))) ua

end Scene
end OAI.NumberTheory.BSD.C08.Split.GadgetProof
