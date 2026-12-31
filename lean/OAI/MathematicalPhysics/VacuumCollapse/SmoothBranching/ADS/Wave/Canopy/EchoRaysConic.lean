module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveEchoRaysWeights
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# Incidence exclusions for primary chambers

This is the algebraic part of the argument near a primary site (ADS qecho).
It allows extended as well as ordinary rows.

We have a list of rows through a spot `(X, z)`. Each has a triple of momenta
(the `stamp`) and satisfies to a specified price the incidence equation
`z + 2XT = I`. In particular the stamps lie, after normalization and reduction,
on a common cone.

The main result here is `hard_net`: if even the sum lies on the cone, there
is total cancellation or collapse onto a single row through that spot. This
is in the "hard" case where `z` is larger than the errors or where extensions aren't
allowed. The proof uses independent chamber dilations as derivations in the
residue field.

We also need `weak_net`, near a vertex, with extensions. Here we don't
assume the sum lies on the cone and we forget the energy component of the sum.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Canopy

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped KArith
open ZoomCalc

variable [Request] [Design] [Block] [Loom]

/-! ### Addition of stamps -/

/-- Triple (energy, dilation momentum, angular momentum). -/
def stamp (C : Canopy) (r : Key) : K × K × K := (C.V r, C.A r.w, C.G r.w 0)

/-- Reduction of a stamp, normalized by dividing by the common energy scale. -/
def res3 (e : K) (k : K × K × K) : RF × RF × RF :=
  (res (k.1/e), res (k.2.1/e), res (k.2.2/e))

/-- Total cancellation, or survival of one row. -/
def Matches (C : Canopy) (P : Key → Prop) (w : Word) (k : K × K × K) : Prop :=
  (w = 0 ∧ k = 0) ∨ (∃ r, r.w = w ∧ C.stamp r = k ∧ P r)

/-- Same but ignoring total energy. -/
def MatchesTail (C : Canopy) (P : Key → Prop) (w : Word) (k : K × K × K) : Prop :=
  (w = 0 ∧ k.2 = 0) ∨ (∃ r, r.w = w ∧ (C.stamp r).2 = k.2 ∧ P r)

variable {C : Canopy} {pr mode : Bool} {r s t : Key} {e : K} {w : Word}
  {P P' : Key → Prop} {k : K × K × K}
  {ι : Type*} {S : Finset ι} {l : ι → Key}

lemma Matches.tail (h : C.Matches P w k) : C.MatchesTail P w k := by
  rcases h with ⟨rfl, rfl⟩ | ⟨_, rfl, rfl, p⟩
  · exact .inl ⟨rfl, rfl⟩
  · exact .inr ⟨_, rfl, rfl, p⟩

lemma Matches.mp (h : C.Matches P w k)
    (g : ∀ s, s.w = w → C.stamp s = k → P s → P' s) :
    C.Matches P' w k := by
  rcases h with hz | ⟨s, rfl, rfl, p⟩
  · exact .inl hz
  · exact .inr ⟨_, rfl, rfl, g s rfl rfl p⟩

lemma A_zero (C : Canopy) : C.A 0 = 0 := by rw [A, F_zero, mul_zero]

lemma Basic.stamp_tail (h : C.Basic pr) (hw : C.Shot w)
    (hl : ∀ i ∈ S, C.InRoom (l i).w (C.room w)) :
    (∑ i ∈ S, C.stamp (l i)).2 =
      (C.A (∑ i ∈ S, (l i).w), C.G (∑ i ∈ S, (l i).w) 0) := by
  rw [h.A_sum hw hl, G_sum, Prod.snd_sum]
  exact Prod.ext (Prod.fst_sum ..) (Prod.snd_sum ..)

lemma Basic.stamp_net (h : C.Basic pr) (hr : C.Eligible mode r)
    (hl : ∀ i ∈ S, C.Shot (l i).w)
    (hc : ∀ i ∈ S, C.Coherent r (l i)) :
    C.Matches (fun s => C.Eligible mode s ∧ C.Coherent r s)
      (∑ i ∈ S, (l i).w) (∑ i ∈ S, C.stamp (l i)) := by
  have t := h.stamp_tail hr.1 (l := l) (S := S)
    (fun i hi => (hc i hi).room_eq.symm ▸ (hl i hi).inRoom)
  have v : (∑ i ∈ S, C.stamp (l i)).1 =
      C.F (∑ i ∈ S, (l i).w) 0 * C.factor r := by
    rw [Prod.fst_sum]
    exact coherent_energy hc 0
  by_cases n : ∑ i ∈ S, (l i).w = 0
  · rw [n, A_zero, G_zero] at t
    rw [n, F_zero, zero_mul] at v
    exact .inl ⟨n, Prod.ext v t⟩
  obtain ⟨s, w, hs, g⟩ := h.coherent_net hr hl hc n
  rw [← w] at t v
  rw [g.factor_eq, ← V_eq] at v
  exact .inr ⟨_, w, Prod.ext v.symm t.symm, hs, g⟩

lemma Leaf.res3_add (h : C.Leaf e r) (g : C.Leaf e s) :
    res3 e (C.stamp r + C.stamp s) = res3 e (C.stamp r) + res3 e (C.stamp s) := by
  unfold res3 stamp
  simp only [Prod.mk_add_mk, add_div, RF.res_add h.eV.price g.eV.price,
    RF.res_add h.eA.price g.eA.price, RF.res_add h.eG.price g.eG.price]

lemma Leaf.res3_slope (h : C.Leaf e r) :
    (res3 e (C.stamp r)).2.1 = res (C.T r) * (res3 e (C.stamp r)).1 := by
  change res (C.A r.w / e) = res (C.T r) * res (C.V r / e)
  rw [← h.basic.TV h.shot, mul_div_assoc, RF.res_mul h.eT.price h.eV.price]

/-! ### Sheet incidence -/

structure Spot where
  X : K
  z : K
  tol : ℝ
  mode : Bool

def Spot.Hard (p : Spot) : Prop := p.mode = true → ¬ Price p.tol p.z

/-- The line equation, evaluated at the spot. -/
def err (C : Canopy) (p : Spot) (r : Key) : K :=
  p.z + 2 * p.X * C.T r - C.I r

structure Arena (C : Canopy) (e : K) (p : Spot) : Prop extends Rooted C e where
  X : Price 0 p.X
  z : Price 0 p.z
  pos : 0 < p.tol

structure Through (C : Canopy) (e : K) (p : Spot) (r : Key) : Prop extends Arena C e p where
  ok : C.Eligible p.mode r
  inc : Price p.tol (C.err p r)

variable {p : Spot} {D : Delta}

lemma Through.shot (h : C.Through e p r) : C.Shot r.w := h.ok.1

lemma Through.row (h : C.Through e p r) : C.Leaf e r := h.toRooted.leaf h.shot

/-- Through in residue. -/
def Line (C : Canopy) (p : Spot) (r : Key) : Prop :=
  res p.z + 2 * res p.X * res (C.T r) = res (C.I r)

lemma Through.line (h : C.Through e p r) : C.Line p r :=
  ((h.z.red.add ((Red.two.mul h.X.red).mul h.row.eT.red)).high_sub_iff
    h.row.eI.red).mp (h.inc.high h.pos)

lemma Line.equal (h : C.Line p r) (g : C.Line p s)
    (eq : res (C.T r) = res (C.T s)) : res (C.I r) = res (C.I s) := by
  rw [← h, ← g, eq]

lemma Through.transport (h : C.Through e p r) (g : C.Eligible p.mode s)
    (ht : C.T r = C.T s) (hi : C.I r = C.I s) :
    C.Through e p s :=
  ⟨h.toArena, g, by rw [err, ← ht, ← hi]; exact h.inc⟩

/-! ### Conic -/

/-- Null polynomial in residue. -/
def Q (p : Spot) (u : RF × RF × RF) : RF :=
  res p.z * u.1^2 + 2 * res p.X * u.1 * u.2.1 - u.2.1^2 - u.2.2^2

/-- Conic constraint on a stamp. -/
def Cone (e : K) (p : Spot) (k : K × K × K) : Prop :=
  Q p (res3 e k) = 0

lemma Leaf.cone (h : C.Leaf e r) :
    Cone e p (C.stamp r) ↔ C.Line p r := by
  have g : (res3 e (C.stamp r)).2.2 =
      res (C.B r.w) / res (C.factor r) * (res3 e (C.stamp r)).1 := by
    change res (C.G r.w 0 / e) = _ * res (C.V r/e)
    rw [h.res_V, mul_comm (res (C.F _ _ / _)), ← mul_assoc,
      div_mul_cancel₀ _ h.efactor.resNe, h.res_BF]
  have id : Q p (res3 e (C.stamp r)) =
      (res p.z + 2 * res p.X * res (C.T r) - res (C.I r)) * (res3 e (C.stamp r)).1^2 := by
    rw [Q, h.res_I, h.res3_slope, g]
    karith
  have nz : (res3 e (C.stamp r)).1 ≠ 0 := h.eV.resNe
  rw [Cone, id, mul_eq_zero_iff_right (pow_ne_zero _ nz), sub_eq_zero]
  rfl

lemma Through.cone (h : C.Through e p r) : Cone e p (C.stamp r) :=
  h.row.cone.mpr h.line

omit [Loom] in
lemma Q_wedge {u v : RF × RF × RF} (hu : Q p u = 0) (hv : Q p v = 0)
    (h : Q p (u+v) = 0) :
    u.2.1 * v.1 = v.2.1 * u.1 := by
  unfold Q at *
  simp only [Prod.fst_add, Prod.snd_add] at h
  have wedge : (u.2.1 * v.1 - v.2.1 * u.1)^2 + (u.2.2 * v.1 - v.2.2 * u.1)^2 = 0 := by
    karith [hu * (v.1^2 + u.1*v.1), hv * (u.1^2 + u.1*v.1), h * (u.1*v.1)]
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp
    ((add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp wedge).1)

lemma Leaf.cone_eq (h : C.Leaf e r) (g : C.Leaf e s)
    (hr : Cone e p (C.stamp r)) (hs : Cone e p (C.stamp s))
    (hc : Cone e p (C.stamp r + C.stamp s)) :
    res (C.T r) = res (C.T s) := by
  rw [Cone, h.res3_add g] at hc
  have w := Q_wedge hr hs hc
  rw [h.res3_slope, g.res3_slope, mul_assoc, mul_assoc,
    mul_comm (res3 e (C.stamp s)).1] at w
  exact mul_right_cancel₀ (mul_ne_zero h.eV.resNe g.eV.resNe) w

/-! ### Differentiation in residue

If two lines of distinct slopes are stationary, so is the spot.
Then

* a third line through the spot can't have a length dilation;
* we can apply frequency dilations to derive conic constraints
  chamber by chamber.
-/

lemma Weight.split {a b c : RF} (x : Weight D 0 a) (y : Weight D 1 b) (z : Weight D 2 c)
    (h : a+b+c = 0) : a = 0 ∧ c = 0 := by
  have f := congrArg D h
  rw [map_add, map_add, map_zero, x.fixed, y.own, z.eq, zero_add] at f
  have g := congrArg D f
  rw [map_add, map_zero, y.own, delta_mul, delta_two, z.eq] at g
  constructor <;> karith [h, f, g]

structure Stationary (D : Delta) (p : Spot) : Prop where
  X : Weight D 0 (res p.X)
  z : Weight D 0 (res p.z)

variable {b n m : RF}

lemma Through.dot (h : C.Through e p r)
    (d : C.Dilate e D (C.room r.w) 0 n) :
    D (res p.z) + 2 * D (res p.X) * res (C.T r) = 0 := by
  have f := congrArg D h.line
  rw [map_add, delta_mul, delta_mul, delta_two, (h.row.wt_T d).fixed, (h.row.wt_I d).eq] at f
  karith [f]

lemma Through.stationary (h : C.Through e p r) (g : C.Through e p s)
    (ne : res (C.T r) ≠ res (C.T s))
    (d : C.Dilate e D (C.room r.w) 0 n)
    (d' : C.Dilate e D (C.room s.w) 0 m) : Stationary D p := by
  have f := h.dot d
  have hx : D (res p.X) = 0 := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr ne)
    karith [f, g.dot d']
  rw [hx, mul_zero, zero_mul, add_zero] at f
  exact ⟨.of_fixed hx, .of_fixed f⟩

lemma Through.no_third (h : C.Through e p r) (g : C.Through e p s)
    (j : C.Through e p t) (ne : res (C.T r) ≠ res (C.T s))
    (hr : C.room r.w ≠ C.room t.w) (hs : C.room s.w ≠ C.room t.w) :
    False := by
  classical
  obtain ⟨D, d, a⟩ := h.toRooted.dilate (C.room t.w) {C.room r.w, C.room s.w}
    (by simpa using Finset.card_insert_le (C.room r.w) {C.room s.w}) 1 0
  have u := h.stationary g ne (a _ (by simp) hr) (a _ (by simp) hs)
  have eq := sub_eq_zero.mpr j.line
  rw [sub_eq_add_neg] at eq
  have m := u.z.split (((Weight.two.mul u.X).mul (j.row.wt_T d)).re (by karith))
    ((j.row.wt_I d).neg.re (mul_one _)) eq
  exact j.row.eI.resNe (neg_eq_zero.mp m.2)

/-- Non-symmetric polarization. -/
def bil (p : Spot) (u v : RF × RF × RF) : RF :=
  res p.z * (u.1 * v.1) + 2 * res p.X * (u.1 * v.2.1)
    - u.2.1 * v.2.1 - u.2.2 * v.2.2

section
omit [Loom]

lemma bil_diag (u : RF × RF × RF) : bil p u u = Q p u := by
  unfold bil Q
  karith

lemma Q_add (u v : RF × RF × RF) :
    Q p (u+v) = Q p v + (bil p u v + bil p v u) + Q p u := by
  simp only [bil, Q, Prod.fst_add, Prod.snd_add]
  karith

end

section

structure TripleWt (D : Delta) (n : RF) (u : RF × RF × RF) : Prop where
  fst : Weight D n u.1
  mid : Weight D n u.2.1
  last : Weight D n u.2.2

variable {u v : RF × RF × RF}

lemma Stationary.wt_bil (h : Stationary D p) (a : TripleWt D n u) (b : TripleWt D m v) :
    Weight D (n+m) (bil p u v) := by
  refine Weight.sub (Weight.sub (Weight.add ?_ ?_) (a.mid.mul b.mid)) (a.last.mul b.last)
  · exact (h.z.mul (a.fst.mul b.fst)).re (zero_add _)
  · exact ((Weight.two.mul h.X).mul (a.fst.mul b.mid)).re (by karith)

lemma Stationary.Q_split (h : Stationary D p) (a : TripleWt D 1 u) (b : TripleWt D 0 v)
    (hc : Q p (u+v) = 0) : Q p v = 0 ∧ Q p u = 0 := by
  rw [Q_add] at hc
  refine Weight.split (D := D) ?_ ?_ ?_ hc
  · rw [← bil_diag]
    exact (h.wt_bil b b).re (zero_add _)
  · exact ((h.wt_bil a b).re (add_zero _)).add ((h.wt_bil b a).re (zero_add _))
  · rw [← bil_diag]
    exact (h.wt_bil a a).re (by karith)

end

lemma Leaf.tripleWt (h : C.Leaf e r) (d : C.Dilate e D (C.room r.w) 0 n) :
    TripleWt D n (res3 e (C.stamp r)) :=
  ⟨h.wt_V d, (h.wt_A d).re (zero_add _), (h.wt_G d).re (zero_add _)⟩

/-! ### Distinct slopes in one room

Extended rows through a spot obey a dual formula after multiplication
by the extension factor. In the hard case this determines the factor
in residue, hence exactly.
-/

def center (C : Canopy) (p : Spot) (w : Word) : K :=
  C.time w ^ 2 + C.rad w ^ 2 - 2 * p.X * C.time w

lemma Basic.room_center (h : C.Basic pr) {v : Word} (hw : C.Shot w) (hv : C.Shot v)
    (he : C.room w = C.room v) : C.center p w = C.center p v := by
  obtain ⟨ht, hb⟩ := h.room_data hw hv he
  rw [center, center, ht, hb]

lemma Leaf.dual (h : C.Leaf e r) (ex : C.factor r = C.extRatio r.w) :
    C.factor r * C.err p r = C.factor r * p.z - C.center p r.w := by
  have ht : C.factor r * C.T r = C.time r.w := by
    rw [T_eq, mul_div_cancel₀ _ h.efactor.ne_zero]
  have hi : C.factor r * C.I r = C.time r.w ^ 2 + C.rad r.w ^ 2 := by
    apply mul_left_cancel₀ h.efactor.ne_zero
    rw [← mul_assoc, ← sq, I, T_eq, mul_add, ← mul_pow, ← mul_pow,
      mul_div_cancel₀ _ h.efactor.ne_zero, mul_div_cancel₀ _ h.efactor.ne_zero,
      ex, h.ratio_mul]
  unfold err center
  karith [hi, ht * p.X]

lemma Leaf.inc_dual (h : C.Leaf e r) (ex : C.factor r = C.extRatio r.w) :
    Price p.tol (C.err p r) ↔ Price p.tol (C.factor r * p.z - C.center p r.w) := by
  rw [← h.dual ex]
  constructor
  · exact fun g => (h.efactor.price.mul g).mono (zero_add _).ge
  · intro g
    simpa only [sub_zero, mul_div_cancel_left₀ _ h.efactor.ne_zero] using g.div h.efactor.low

lemma Through.factor_ne (h : C.Through e p r) (g : C.Through e p s)
    (room : C.room r.w = C.room s.w) (ne : res (C.T r) ≠ res (C.T s)) :
    res (C.factor r) ≠ res (C.factor s) := by
  intro eq
  apply ne
  rw [h.row.res_T, g.row.res_T, (h.basic.room_data h.shot g.shot room).1, eq]

lemma ord_of_not_dual (h : C.factor r ≠ C.extRatio r.w) :
    C.factor r = 1 ∧ C.extRatio r.w ≠ 1 := by
  have hf : C.factor r = 1 :=
    Classical.byContradiction fun n => h (factor_mixed n).2
  exact ⟨hf, fun eq => h (hf.trans eq.symm)⟩

namespace Through
variable (h : C.Through e p r) (g : C.Through e p s) (hard : p.Hard)
  (room : C.room r.w = C.room s.w) (ne : res (C.T r) ≠ res (C.T s))
include h g hard room ne

lemma other (fs : C.factor s ≠ 1) : C.factor r = 1 ∧ C.extRatio r.w ≠ 1 := by
  obtain ⟨ex, es⟩ := factor_mixed fs
  refine ord_of_not_dual fun er => hard (g.ok.2 ex) ?_
  have a := (h.row.inc_dual er).mp h.inc
  have b := (g.row.inc_dual es).mp g.inc
  rw [h.basic.room_center h.shot g.shot room] at a
  have d := a.sub_trans b.sub_symm
  rw [← sub_mul] at d
  have u := (h.row.efactor.red.sub g.row.efactor.red).exact_iff.mpr
    (sub_ne_zero.mpr (h.factor_ne g room ne))
  simpa only [sub_zero, mul_div_cancel_left₀ _ u.ne_zero] using d.div u.low

lemma toggle : C.factor r = 1 ↔ C.factor s ≠ 1 :=
  ⟨fun fr fs => h.factor_ne g room ne (by rw [fr, fs]),
    fun fs => (h.other g hard room ne fs).1⟩

lemma mixed : C.extRatio r.w ≠ 1 := by
  by_cases fr : C.factor r = 1
  · exact (h.other g hard room ne ((h.toggle g hard room ne).mp fr)).2
  rwa [← (factor_mixed fr).2]

omit room ne

/-- No three distinct slopes pass through the spot. -/
lemma no_three (j : C.Through e p t) (rs : res (C.T r) ≠ res (C.T s))
    (rt : res (C.T r) ≠ res (C.T t)) (st : res (C.T s) ≠ res (C.T t)) :
    False := by
  have u : C.room r.w = C.room s.w := by
    by_contra n
    by_cases a : C.room t.w = C.room s.w
    · exact g.no_third j h st (Ne.symm n) (by rw [a]; exact Ne.symm n)
    · exact h.no_third j g rt n a
  have v : C.room s.w = C.room t.w := by
    by_contra n
    exact h.no_third g j rs (by rwa [u]) n
  have a := h.toggle g hard u rs
  have b := h.toggle j hard (u.trans v) rt
  have c := g.toggle j hard v st
  exact iff_not_self (c.trans (b.symm.trans a))

end Through

/-! ### Sum in a single slope cluster -/

lemma Through.B_eq (h : C.Through e p r) (g : C.Through e p s)
    (eq : res (C.T r) = res (C.T s)) (hm : C.extRatio r.w ≠ 1) :
    C.B r.w = C.B s.w := by
  have ei := h.line.equal g.line eq
  rw [h.row.res_I, g.row.res_I, eq, add_right_inj,
    h.row.factor_of_T g.row eq, div_pow, div_pow,
    div_left_inj' (pow_ne_zero _ g.row.efactor.resNe)] at ei
  exact h.row.B_eq g.row (h.row.room_of_T g.row eq) hm ei

/-- A surviving row after a sum, relative to a representative of the cluster. -/
structure Survivor (C : Canopy) (mode : Bool) (r s : Key) : Prop where
  ok : C.Eligible mode s
  coh : C.Coherent r s
  mixed : C.extRatio r.w ≠ 1 → C.B r.w = C.B s.w

lemma Through.cluster (h : C.Through e p r)
    (hl : ∀ i ∈ S, C.Through e p (l i))
    (eq : ∀ i ∈ S, res (C.T r) = res (C.T (l i))) :
    C.Matches (C.Survivor p.mode r) (∑ i ∈ S, (l i).w) (∑ i ∈ S, C.stamp (l i)) := by
  have hshot := fun i hi => (hl i hi).shot
  have hc := fun i hi => h.row.coherent (hl i hi).row (eq i hi)
  apply (h.basic.stamp_net h.ok hshot hc).mp
  rintro s w _ ⟨hs, g⟩
  refine ⟨hs, g, fun hm => ?_⟩
  rw [w]
  exact (h.basic.B_sum hshot (fun i hi => (h.B_eq (hl i hi) (eq i hi) hm).symm)
    (w ▸ hs.1)).symm

namespace Survivor
variable (g : C.Survivor p.mode r s) (h : C.Through e p r)
include g h

lemma leaf : C.Leaf e s := h.toRooted.leaf g.ok.1

lemma T_eq : C.T r = C.T s := g.coh.slope h.basic h.shot g.ok.1

lemma of_cone (hc : Cone e p (C.stamp s)) : C.Through e p s :=
  h.transport g.ok (g.T_eq h) (by
    have eq := congrArg res (g.T_eq h)
    exact h.row.I_eq_of_res (g.leaf h) eq
      (h.line.equal ((g.leaf h).cone.mp hc) eq))

lemma of_mixed (hm : C.extRatio r.w ≠ 1) : C.Through e p s :=
  h.transport g.ok (g.T_eq h) (by
    rw [I, I, g.T_eq h, g.coh.factor_eq, g.mixed hm])

end Survivor

lemma Matches.of_cone (a : C.Matches (C.Survivor p.mode r) w k)
    (h : C.Through e p r) (hc : Cone e p k) :
    C.Matches (C.Through e p) w k :=
  a.mp fun _ _ hk g => g.of_cone h (hk.symm ▸ hc)

lemma Matches.of_mixed (a : C.Matches (C.Survivor p.mode r) w k)
    (h : C.Through e p r) (hm : C.extRatio r.w ≠ 1) :
    C.Matches (C.Through e p) w k :=
  a.mp fun _ _ _ g => g.of_mixed h hm

/-! ### Hard case -/

/-- With the conic constraint there cannot be surviving rows in two clusters.

* In distinct rooms, split the conic constraint using a frequency dilation,
  obtaining a conic constraint also for each survivor.
* In the same room, everything is mixed; again individual conic constraints
  hold.
* But these constraints force the slopes equal. -/
lemma Through.clash {r' s' : Key} (h : C.Through e p r) (g : C.Through e p s)
    (hard : p.Hard) (ne : res (C.T r) ≠ res (C.T s))
    (a : C.Survivor p.mode r r') (b : C.Survivor p.mode s s')
    (hc : Cone e p (C.stamp r' + C.stamp s')) :
    False := by
  suffices both : Cone e p (C.stamp s') ∧ Cone e p (C.stamp r') by
    apply ne
    rw [a.T_eq h, b.T_eq g]
    exact (a.leaf h).cone_eq (b.leaf g) both.2 both.1 hc
  by_cases room : C.room r.w = C.room s.w
  · exact ⟨(b.of_mixed g (g.mixed h hard room.symm ne.symm)).cone,
      (a.of_mixed h (h.mixed g hard room ne)).cone⟩
  obtain ⟨D, d, d'⟩ := h.toRooted.dilate_pair room 0 1
  rw [Cone, (a.leaf h).res3_add (b.leaf g)] at hc
  exact (h.stationary g ne d d').Q_split
    ((a.leaf h).tripleWt (a.coh.room_eq ▸ d))
    ((b.leaf g).tripleWt (b.coh.room_eq ▸ d')) hc

lemma Matches.combine {w' : Word} {k' : K × K × K}
    (a : C.Matches (C.Survivor p.mode r) w k)
    (b : C.Matches (C.Survivor p.mode s) w' k')
    (h : C.Through e p r) (g : C.Through e p s)
    (hard : p.Hard) (ne : res (C.T r) ≠ res (C.T s))
    (hc : Cone e p (k+k')) :
    C.Matches (C.Through e p) (w+w') (k+k') := by
  rcases a with ⟨rfl, rfl⟩ | ⟨_, rfl, rfl, a⟩
  · rw [zero_add] at hc
    rw [zero_add, zero_add]
    exact b.of_cone g hc
  rcases b with ⟨rfl, rfl⟩ | ⟨_, rfl, rfl, b⟩
  · rw [add_zero] at hc
    rw [add_zero, add_zero]
    exact .inr ⟨_, rfl, rfl, a.of_cone h hc⟩
  · exact (h.clash g hard ne a b hc).elim

/-- If the sum is conic there is cancellation or collapse, with exact
addition of stamps. -/
theorem hard_net (hl : ∀ i ∈ S, C.Through e p (l i))
    (hard : p.Hard) (hc : Cone e p (∑ i ∈ S, C.stamp (l i))) :
    C.Matches (C.Through e p) (∑ i ∈ S, (l i).w) (∑ i ∈ S, C.stamp (l i)) := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | ⟨u, hu⟩
  · rw [Finset.sum_empty, Finset.sum_empty]
    exact .inl ⟨rfl, rfl⟩
  have h := hl u hu
  let J := fun i => res (C.T (l u)) = res (C.T (l i))
  by_cases eq : ∀ i ∈ S, J i
  · exact (h.cluster hl eq).of_cone h hc
  obtain ⟨v, hnot⟩ := not_forall.mp eq
  obtain ⟨hv, ne⟩ := Classical.not_imp.mp hnot
  have g := hl v hv
  rw [← Finset.sum_filter_add_sum_filter_not S J] at hc
  rw [← Finset.sum_filter_add_sum_filter_not S J fun i => (l i).w,
    ← Finset.sum_filter_add_sum_filter_not S J fun i => C.stamp (l i)]
  refine Matches.combine (h.cluster ?_ ?_) (g.cluster ?_ ?_) h g hard ne hc
  · exact fun i hi => hl i (Finset.mem_filter.mp hi).1
  · exact fun i hi => (Finset.mem_filter.mp hi).2
  · exact fun i hi => hl i (Finset.mem_filter.mp hi).1
  · intro i hi
    obtain ⟨hi', n⟩ := Finset.mem_filter.mp hi
    by_contra m
    exact h.no_three g hard (hl i hi') ne n m

/-! ### Near vertex -/

lemma Through.room_near (h : C.Through e p r) (g : C.Through e p s)
    (hz : Price p.tol p.z) : C.room r.w = C.room s.w := by
  apply h.row.room_of_I_div_T g.row
  rw [← h.line, ← g.line, (hz.high h.pos).red.eq, zero_add, zero_add,
    mul_div_cancel_right₀ _ h.row.eT.resNe, mul_div_cancel_right₀ _ g.row.eT.resNe]

lemma Through.ord (h : C.Through e p r) (mode : p.mode = false) : C.factor r = 1 :=
  ite_eq_right (by simpa only [mode, Bool.false_eq_true] using h.ok.2)

lemma Through.away (h : C.Through e p r) (hz : Price p.tol p.z)
    (away : ¬ Price p.tol (C.center p r.w)) :
    C.factor r = 1 ∧ C.extRatio r.w ≠ 1 := by
  refine ord_of_not_dual fun er => away ?_
  have d := ((h.row.inc_dual er).mp h.inc).sub_symm.add
    ((h.row.efactor.price.mul hz).mono (zero_add _).ge)
  rwa [sub_add_cancel] at d

lemma Through.single_near (h : C.Through e p r) (g : C.Through e p s)
    (hz : Price p.tol p.z)
    (branch : p.mode = false ∨ ¬ Price p.tol (C.center p r.w)) :
    res (C.T r) = res (C.T s) := by
  have room := h.room_near g hz
  apply congrArg res
  rw [T_eq, T_eq, (h.basic.room_data h.shot g.shot room).1]
  rcases branch with m | away
  · rw [h.ord m, g.ord m]
  · rw [(h.away hz away).1]
    rw [h.basic.room_center h.shot g.shot room] at away
    rw [(g.away hz away).1]

lemma Arena.ext_through (h : C.Arena e p) (hz : Price p.tol p.z)
    (mode : p.mode = true) (hw : C.Shot w)
    (near : Price p.tol (C.center p w)) :
    C.Through e p ⟨w, true⟩ := by
  have g : C.Leaf e ⟨w, true⟩ := h.toRooted.leaf hw
  exact ⟨h, ⟨hw, fun _ => mode⟩, (g.inc_dual rfl).mpr
    (((g.efactor.price.mul hz).mono (zero_add _).ge).sub near)⟩

/-- Ordinary rows only, spot near vertex (for radial criterion). -/
theorem hard_vertex (hl : ∀ i ∈ S, C.Through e p (l i)) (hz : Price p.tol p.z)
    (mode : p.mode = false) :
    C.Matches (C.Eligible p.mode) (∑ i ∈ S, (l i).w) (∑ i ∈ S, C.stamp (l i)) := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨u, hu⟩
  · rw [Finset.sum_empty, Finset.sum_empty]
    exact .inl ⟨rfl, rfl⟩
  have h := hl u hu
  exact (h.cluster hl fun i hi => h.single_near (hl i hi) hz (.inl mode)).mp
    fun _ _ _ g => g.ok

/-- With extensions, spot near vertex (also for radial criterion).
No conic constraint needed; discard the energy component of the sum. -/
theorem weak_net (hl : ∀ i ∈ S, C.Through e p (l i)) (hz : Price p.tol p.z)
    (mode : p.mode = true) :
    C.MatchesTail (C.Through e p) (∑ i ∈ S, (l i).w) (∑ i ∈ S, C.stamp (l i)) := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨u, hu⟩
  · rw [Finset.sum_empty, Finset.sum_empty]
    exact .inl ⟨rfl, rfl⟩
  have h := hl u hu
  by_cases near : Price p.tol (C.center p (l u).w)
  · have rooms : ∀ i ∈ S, C.InRoom (l i).w (C.room (l u).w) :=
      fun i hi => (hl i hi).room_near h hz ▸ (hl i hi).shot.inRoom
    have t := h.basic.stamp_tail h.shot rooms
    by_cases n : ∑ i ∈ S, (l i).w = 0
    · rw [n, A_zero, G_zero] at t
      exact .inl ⟨n, t⟩
    have shot := (InRoom.sum rooms).shot n
    rw [← h.basic.room_center shot h.shot ((InRoom.sum rooms).room_eq n)] at near
    exact .inr ⟨⟨_, true⟩, rfl, t.symm, h.toArena.ext_through hz mode shot near⟩
  · have a := h.cluster hl fun i hi => h.single_near (hl i hi) hz (.inr near)
    exact (a.of_mixed h (h.away hz near).2).tail

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Canopy
