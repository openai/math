module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Radial.Fourier
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Radial.Bed.Squares
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# Two routes through the reciprocal phases

`Kill d b k x`: F(d, k)x vanishes on the d-slot of thickness b.
We move one endpoint, reducing thickness, on a confined input.
Applying this across both routes gives individual injectivity tests
for Fourier projection onto the two opposite phases.

-/

@[expose] public section
noncomputable section
universe v u

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P3.Radial
open scoped Classical
open Function

namespace Bed

variable {ι : Type} {V : Type*} [AddCommGroup V]
variable {R : Bed ι V} {t : Twin ι} {p : ℕ} [NeZero p]

variable [Fintype ι] {d : t.Ray} {x : V} {I : Band}

namespace Tone

variable (q : R.Tone t p)

def Kill (d : t.Ray) (b : ℝ) (k : ZMod p) (x) := R.Same d b (q.F d k x) 0

lemma F_clip (d : t.Ray) (k) (m : R.Match t x) {f} (a : t.e.Balanced f)
    (b : d.toEdge.Balanced f) (J) :
    q.F d k (R.clip f J x) = R.clip f J (q.F d k x) := by
  have c (n : ℕ) : R.flow d n (R.clip f J x) = R.clip f J (R.flow d n x) := by
    induction n with
    | zero => rw [flow_zero, flow_zero]
    | succ n ih =>
      rw [flow_succ, flow_succ, ih, (m.flow d n).clip_comm d a b]
  simp only [q.F_eq, map_sum, c, clip, q.cut_z]

lemma F_in (d : t.Ray) (k) (m : R.Match t x) {f} (a : t.e.Balanced f)
    (b : d.toEdge.Balanced f) (i : R.In f I x) : R.In f I (q.F d k x) := by
  change R.clip f I _ = _
  rw [← q.F_clip d k m a b, clip, i.eq]

variable {q} {r : ℝ} {k l : ZMod p}

lemma Hot.clip (h : q.Hot d I k x) {f} (a : t.e.Balanced f)
    (b : d.toEdge.Balanced f) (J) : q.Hot d I k (R.clip f J x) := by
  refine ⟨h.toMatch.clip a J, h.loc.clip .., ?_⟩
  have e := h.eig.same.clip b J
  rw [h.toMatch.clip_comm d a b] at e
  unfold Bed.clip at e
  rw [q.cut_z] at e
  exact e

namespace Kill

lemma clip (h : q.Kill d r k x) (m : R.Match t x) {f} (a : t.e.Balanced f)
    (b : d.toEdge.Balanced f) (J) : q.Kill d r k (R.clip f J x) := by
  rw [Kill, q.F_clip d k m a b]
  exact Same.clip_zero h b _

private lemma replace (m : R.Match t x) (k) (d g a : t.Ray)
    (agree : ∀ y, R.Match t y → R.Same a r (R.U d y) (R.U g y)) :
    R.Same a r (q.F d k x) (q.F g k x) := by
  have step (n : ℕ) : R.Same a r (R.flow d n x) (R.flow g n x) := by
    induction n with
    | zero => rw [flow_zero, flow_zero]; exact .refl _
    | succ n ih =>
      rw [flow_succ, flow_succ]
      exact (agree _ (m.flow d n)).trans (ih.U g)
  rw [q.F_eq, q.F_eq]
  exact .sum fun _ => (step _).z q _

/-- Propagate vanishing, moving second endpoint when constrained on the input. -/
lemma move₂ (hk : q.Kill d r k x) (mx : R.Match t x)
    (g : t.Ray) (hi : g.i = d.i) (hne : d.j ≠ g.j)
    {I : Band} (xi : R.In (ax d.j) I x) (small : I.width ≤ t.r)
    (s) (le : I.width + s ≤ r) :
    q.Kill g s k x := by
  let a : t.Ray := ⟨⟨d.j, g.j, hne⟩, d.ok.2, g.ok.2⟩
  have away : g.toEdge.Away a.i := ⟨by rw [hi]; exact d.ne.symm, hne⟩
  have ci := q.F_in g k mx a.ok.1.bal away.bal xi
  have agree := replace (q := q) mx k d g a fun _ m => m.parallel d g hi hne
  have hk' := (Same.rev hk).pivot a g rfl hi rfl I s le
  rwa [agree.rewrite small ci, map_zero] at hk'

lemma move₁ (hk : q.Kill d r k x) (mx : R.Match t x)
    (g : t.Ray) (hj : g.j = d.j) (hne : d.i ≠ g.i)
    {I : Band} (xi : R.In (ax d.i) I x) (small : I.width ≤ t.r)
    (s) (le : I.width + s ≤ r) :
    q.Kill g s k x := by
  let a : t.Ray := ⟨⟨d.i, g.i, hne⟩, d.ok.1, g.ok.1⟩
  have away : g.toEdge.Away a.i := ⟨hne, by rw [hj]; exact d.ne⟩
  have ci := q.F_in g k mx a.ok.1.bal away.bal xi
  have agree := replace (q := q) mx k d g a fun _ m => m.parallel' d g hj hne
  have hk' := (Same.pivot hk a g.toEdge.rev rfl hj rfl I s le).rev
  rwa [agree.rewrite small ci, map_zero] at hk'
omit [Fintype ι] in
lemma solve (hk : q.Kill d r k x) (e : q.Eigen d r k x) : R.Same d r x 0 := by
  apply q.cancel
  rw [smul_zero]
  exact e.hit.symm.trans hk

/-- First injectivity, when narrow on both ends. -/
lemma both (h : q.Hot d I k x) (g : t.Ray) (a : d.toEdge.Apart g)
    (side : l = k ∨ l = -k)
    (kill : q.Kill g (I.width+2*t.v) l x)
    {J K : Band} (j : J.width ≤ t.v) (u : K.width ≤ t.v)
    (xj : R.In (ax g.i) J x) (xk : R.In (ax g.j) K x) : x = 0 := by
  have route (b : t.Ray) (c : b.toEdge.Apart g) : q.Kill b I.width l x := by
    let f : t.Ray := ⟨⟨g.i, b.j, c.1.2⟩, g.ok.1, b.ok.2⟩
    have e := kill.move₂ h.toMatch f rfl c.2.2 xk (u.trans t.v_le)
      (I.width+t.v) (by linarith)
    exact e.move₁ h.toMatch b rfl c.1.1 xj (j.trans t.v_le) _ (by linarith)
  suffices R.Same d I.width x 0 from this.eq le_rfl h.loc .zero
  rcases side with rfl|rfl
  · exact (route d a).solve h.eig
  · exact ((route d.rev (Edge.rev_apart.mpr a)).solve (h.eig.rev h.toMatch)).rev

/-- Still injective when narrow only on second, by subdividing the pair total. -/
lemma second (h : q.Hot d I k x) (g : t.Ray) (a : d.toEdge.Apart g)
    (side : l = k ∨ l = -k)
    (kill : q.Kill g (I.width+2*t.v) l x)
    {K : Band} (u : K.width ≤ t.v/2) (xk : R.In (ax g.j) K x) : x = 0 := by
  apply R.narrow_zero x g.pair (half_pos t.vp)
  intro H hw
  let J : Band := ⟨H.lo-K.hi, t.v, t.vp⟩
  refine both (h.clip g.ok.symm.bal a.symm.bal H) g a side
    (kill.clip h.toMatch g.ok.symm.bal g.pair_balanced H)
    (J := J) le_rfl (u.trans (by linarith [t.vp])) ?_ (xk.clip ..)
  refine ((R.clip_in ..).inf (xk.clip ..)).mono ?_
  rw [Zone.le_def]
  simp only [Zone.mem_inf, Band.mem_cut, Edge.pair_apply, ax_apply, Band.mem, J, Band.hi]
  intro z hz
  constructor <;> linarith

/-- Last injectivity, extending once more with a spare axis. -/
lemma inject (h : q.Hot d I k x) (g : t.Ray) (a : d.toEdge.Apart g)
    (j : ι) (jt : t.e.Away j) (jd : d.toEdge.Away j) (jg : g.toEdge.Away j)
    (side : l = k ∨ l = -k)
    (kill : q.Kill g (I.width+2*t.v+t.w) l x)
    {K : Band} (u : K.width ≤ t.w) (xk : R.In (ax g.j) K x) : x = 0 := by
  apply R.narrow_zero x (ax j) (half_pos t.vp)
  intro J hw
  have hy := h.clip jt.bal jd.bal J
  have ky := kill.clip h.toMatch jt.bal jg.bal J
  let f : t.Ray := ⟨⟨g.i, j, jg.1.symm⟩, g.ok.1, jt⟩
  exact second hy f ⟨a.1, jd⟩ side
    (ky.move₂ hy.toMatch f rfl jg.2.symm (xk.clip ..) (u.trans t.w_le) _ (by linarith))
    hw.le (R.clip_in ..)

end Kill
end Tone
end Bed
end BSD.P3.Radial

/-!
# Price contradiction on a slice

The reciprocal injections are jointly injective in the slot and die in
an earlier slot. On the slice they give the first map of a complex,
with last (restriction) map surjective.
-/

namespace BSD.P3.Radial
open scoped Classical
open Function

namespace Bed

variable {ι : Type} {V : Type*} [AddCommGroup V]
variable {R : Bed ι V} {t : Twin ι} {p : ℕ} [NeZero p]

/-- Two injections on lanes J, K with disjoint images in lane H. Both die
in restriction to width L. -/
lemma Slice.squeeze {P : R.Price} {e : Edge ι} (A : Slice P e)
    (r : 0 < A.rate) (J K H L : Band) (dis : J.hi ≤ K.lo)
    (le : L.width ≤ H.width)
    {f g} (fi : f ∈ P.ink) (gi : g ∈ P.ink)
    (fl : ∀ x ∈ A.lane J, f x ∈ A.body ∧ R.Same e L.width (f x) 0)
    (gl : ∀ y ∈ A.lane K, g y ∈ A.body ∧ R.Same e L.width (g y) 0)
    (join : ∀ x ∈ A.lane J, ∀ y ∈ A.lane K,
      R.Same e H.width (f x) (g y) → x = 0 ∧ y = 0) :
    J.width + K.width + L.width ≤ H.width := by
  let c := R.clip (ax e.i) J
  let d := 1 - c
  have ci : c ∈ P.ink := P.clip ..
  have di : d ∈ P.ink := P.ink.sub_mem P.ink.one_mem ci
  let F := R.W e H * (f*c - g*d)
  have ink : F ∈ P.ink :=
    P.ink.mul_mem (P.wr ..) (P.ink.sub_mem (P.ink.mul_mem fi ci) (P.ink.mul_mem gi di))
  have eq (z) : F z = R.W e H (f (c z) - g (d z)) := rfl
  have src {z} (hz : z ∈ A.double J K) : c z ∈ A.lane J ∧ d z ∈ A.lane K := by
    refine ⟨⟨A.leaf hz.1 _, R.clip_in ..⟩, A.eqns.sub hz.1 (A.leaf hz.1 J), ?_⟩
    have : d z = R.P (J.cut (ax e.i))ᶜ z := (R.compl ..).symm
    rw [this]
    exact ((hz.2.cut _).inf (R.cut ..)).mono fun _ h =>
      (Zone.mem_sup.mp h.1).resolve_left h.2
  apply le_of_mul_le_mul_left _ r
  rw [mul_add, ← A.len_double dis, ← A.len_lane, ← A.len_lane]
  refine (P.complex (A.double_team J K) (A.lane_team H) (A.lane_team L)
    ink (P.wr e L) ?_ (fun _ hz => A.wr_lane _ hz.1) ?_ ?_ ?_).1
  · intro z hz
    exact A.wr_lane _ (A.eqns.sub (fl _ (src hz).1).1 (gl _ (src hz).2).1)
  · intro z hz
    rw [eq, R.shrink _ _ _ _ (.inl rfl) le, map_sub, (fl _ (src hz).1).2 L le_rfl,
      (gl _ (src hz).2).2 L le_rfl, sub_self]
  · intro z hz zero
    rw [eq, map_sub, sub_eq_zero] at zero
    obtain ⟨x, y⟩ := join _ (src hz).1 _ (src hz).2 (same_one.mpr zero)
    change z - c z = 0 at y
    rwa [x, sub_zero] at y
  · intro z hz
    exact ⟨_, A.wr_lane _ hz.1, (R.same_wrt e H z).rewrite le hz.2⟩

namespace Tone

variable {q : R.Tone t p} {d : t.Ray} {I : Band} {k : ZMod p} {x : V}

lemma Hot.wr (h : q.Hot d I k x) (g : t.Ray) (a : d.toEdge.Apart g) (J) :
    q.Hot d I k (R.W g J x) := by
  refine ⟨h.toMatch.wrt g J, h.loc.spec a.symm.1 _, ?_⟩
  have e := h.eig.same.wrt a.1 J
  rw [Match.wrt_comm d g a, q.wr_z] at e
  exact e

lemma Hot.z (h : q.Hot d I k x) (i) : q.Hot d I k (q.z i x) := by
  refine ⟨h.toMatch.z q _, h.loc.z q _, ?_⟩
  rw [Eigen, q.U_z, q.zz, add_comm, ← q.zz]
  exact h.eig.same.z q _

lemma hot_eqns : q.cost.Eqns {x | q.Hot d I k x} := by
  have m : q.cost.Eqns {x | R.Match t x} := by
    simp only [match_iff]
    exact (q.cost.zone _).inter ((q.cost.zone _).pre (q.cost.wr ..))
  let f := R.W d I * (R.U d - q.z k)
  have eq : {x | q.Hot d I k x} =
      ({x | R.Match t x} ∩ {x | R.In (ax d.i) I x}) ∩ {x | f x = 0} := by
    ext x
    simp only [_root_.Set.mem_ofPred_eq, Set.mem_inter_iff, f, op_mul, op_sub, map_sub,
      sub_eq_zero, ← same_one]
    exact ⟨fun h => ⟨⟨h.toMatch, h.loc⟩, h.eig⟩, fun h => ⟨h.1.1, h.1.2, h.2⟩⟩
  rw [eq]
  have u : R.U d ∈ q.cost.ink :=
    q.cost.ink.mul_mem (q.cost.wr ..)
      (q.cost.ink.mul_mem (q.cost.wr ..) (q.cost.wr ..))
  exact (m.inter (q.cost.band ..)).inter
    (.ker (q.cost.ink.mul_mem (q.cost.wr ..) (q.cost.ink.sub_mem u (q.z_ink k))))

variable [Fintype ι]

/-- A slice of hot representatives. Use any fresh g; take the second
endpoint of g as leaf (hence rewrite on g.rev). -/
lemma hot_slice (b : q.First d I k) (g : t.Ray) (a : d.toEdge.Apart g) :
    ∃ A : Slice q.cost g.rev, 0 < A.rate ∧ (∀ x ∈ A.body, q.Hot d I k x) ∧
      ∀ x ∈ A.body, ∀ l, q.F g l x ∈ A.body := by
  obtain ⟨x, n, h⟩ := b.warm
  obtain ⟨s, u, xs⟩ := R.side g.rev x
  let A : Slice q.cost g.rev := {
    body := {y | q.Hot d I k y ∧ R.On s y}
    eqns := hot_eqns.inter (q.cost.zone s)
    bound := ⟨s, u, fun _ y => y.2⟩
    leaf := fun y J => ⟨y.1.clip g.ok.2.bal a.2.bal J, y.2.clip ..⟩
    wr := fun y J => ⟨y.1.wr g.rev (Edge.apart_rev.mpr a) J, y.2.wr u.flat J⟩
  }
  refine ⟨A, A.rate_pos ⟨h, xs⟩ n, fun _ y => y.1, ?_⟩
  have uclosed (y) (hy : y ∈ A.body) : R.U g y ∈ A.body := by
    apply R.narrow y (ax g.j) t.pos (fun z => R.U g z ∈ A.body)
    · rw [map_zero]; exact A.eqns.zero
    · intro x y i j; rw [map_add]; exact A.eqns.add i j
    intro J w
    have m : R.Match t (R.clip (ax g.j) J y) := (A.leaf hy J).1.toMatch
    have eq := (m.same g).symm.rev.rewrite
      ((t.drift_narrow w (-t.s)).trans t.w_le) (m.shift_j g (R.clip_in ..))
    rw [← eq]
    exact A.wr (A.leaf hy J) _
  intro y hy l
  have flow (n) : R.flow g n y ∈ A.body := by
    induction n with
    | zero => rwa [flow_zero]
    | succ n ih => rw [flow_succ]; exact uclosed _ ih
  rw [q.F_eq]
  exact Finset.sum_induction _ _ (fun _ _ => A.eqns.add) A.eqns.zero
    (fun i _ => ⟨(flow i.val).1.z _, (flow i.val).2.z q _⟩)

lemma absurd (q : R.Tone t p) (hc : 7 ≤ Fintype.card ι) : False := by
  obtain ⟨d, I, k, b⟩ := q.first hc
  obtain ⟨g', j, ag, a, jt, jd, jg⟩ := Edge.spares hc t.e d
  let g : t.Ray := ⟨g', ag⟩
  obtain ⟨A, r, hot, F⟩ := hot_slice b g a

  have v : 10*t.v = t.w := by unfold Twin.v; ring
  let J : Band := ⟨0, t.w, t.wp⟩
  let K := J.move J.hi
  let H : Band := ⟨0, I.width+2*t.v+t.w, by linarith [I.pos, t.wp]⟩
  let L : Band := ⟨0, I.width-t.v, by linarith [b.start, t.w_le, t.wp]⟩
  have le : L.width ≤ H.width := by dsimp [L, H]; linarith [t.wp]
  have max : H.width ≤ p*t.r := by
    dsimp [H]; linarith [t.w_le, q.large, b.stop, t.sp, t.rp]
  have early {M} {x} (hx : x ∈ A.lane M) {l} (n : l ≠ -l) :
      q.F g l x ∈ A.body ∧ R.Same g.rev L.width (q.F g l x) 0 := by
    have m := (hot x hx.1).toMatch
    exact ⟨F x hx.1 l, (b.early g n (m.F q g l) (q.eigen_F g (le.trans max) l m)).rev⟩

  have bad : H.width < J.width + K.width + L.width := by
    dsimp [K, Band.move, J, H, L]; linarith [t.wp]
  apply bad.not_ge
  refine A.squeeze r J K H L le_rfl le (q.F_ink g k) (q.F_ink g (-k))
    (fun _ hx => early hx b.neq) (fun _ hy => early hy (neg_injective.ne b.neq)) ?_
  intro x hx y hy s
  have xh := hot x hx.1
  have yh := hot y hy.1
  have ex := q.eigen_F g max k xh.toMatch
  have ey := q.eigen_F g max (-k) yh.toMatch
  have u := ex.apart ey b.neq s.rev
  exact ⟨Kill.inject xh g a j jt jd jg (.inl rfl) u le_rfl hx.2,
    Kill.inject yh g a j jt jd jg (.inr rfl) (s.rev.symm.trans u) le_rfl hy.2⟩

end Tone
end Bed
end BSD.P3.Radial

/-!
# Extension of scalars: cyclotomic matrices
-/

namespace BSD.P3.Radial
open scoped Classical
open Function

open Finset

theorem roots (n : ℕ) [NeZero n] :
    ∃ (κ : Type) (_ : Fintype κ) (Z : ZMod n → Mat κ),
      Nonempty κ ∧ Z 0 = 1 ∧ (∀ i j, Z (i+j) = Z i * Z j) ∧
      ∀ j, j ≠ 0 → ∑ i, Z (i*j) = 0 := by
  suffices ∀ (A : Type) [CommRing A] [IsDomain A] [Module.Free ℤ A] [Module.Finite ℤ A]
      (χ : AddChar (ZMod n) A), χ.IsPrimitive → _ by
    let A := CyclotomicRing n ℤ ℚ
    have fin : Module.Finite ℤ A := IsCyclotomicExtension.finite {n} ℤ A
    have tor (D : Type) [CommRing D] [Algebra D ℚ] [IsDomain D] [IsFractionRing D ℚ] :
        Module.IsTorsionFree D (CyclotomicRing n D ℚ) := inferInstance
    have tf : Module.IsTorsionFree ℤ A := tor ℤ
    exact this A _ (AddChar.zmodChar_primitive_of_primitive_root n
      (IsCyclotomicExtension.zeta_spec n ℤ A))
  intro A _ _ _ _ χ h
  let b := Module.Free.chooseBasis ℤ A
  let κ := Module.Free.ChooseBasisIndex ℤ A
  let M : A →ₐ[ℤ] Mat κ := Algebra.leftMulMatrix b
  refine ⟨κ, inferInstance, fun i => M (χ i), b.index_nonempty, ?_, ?_, ?_⟩
  · beta_reduce; rw [χ.map_zero_eq_one, map_one]
  · intro i j
    beta_reduce; rw [χ.map_add_eq_mul, map_mul]
  · intro j hj
    rw [← map_sum, AddChar.sum_mulShift j h, _root_.ite_eq_right hj, Nat.cast_zero, map_zero]

end BSD.P3.Radial


namespace BSD.P3.Radial
open scoped Classical
open Function

namespace Bed

variable {ι : Type} {V : Type*} [AddCommGroup V]
variable {R : Bed ι V} {t : Twin ι} {p : ℕ}

section
variable {κ : Type} [Fintype κ]

lemma power_U (d : t.Ray) (x : κ → V) (i) :
    (R.power κ).U d x i = R.U d (x i) := rfl

lemma power_flow (d : t.Ray) (n) (x : κ → V) (i) :
    (R.power κ).flow d n x i = R.flow d n (x i) := by
  induction n with
  | zero => rw [flow_zero, flow_zero]
  | succ n ih => rw [flow_succ, flow_succ, power_U, ih]

lemma power_match (x : κ → V) :
    (R.power κ).Match t x ↔ ∀ i, R.Match t (x i) := by
  simp only [match_iff, power_on, switch, power_W, forall_and]

variable (κ)

lemma Signal.power [Nonempty κ] (a : R.Signal t p) : (R.power κ).Signal t p where
  large := a.large
  injects := fun _ _ e => funext fun i => a.injects (congrFun e i)
  nonzero := by
    obtain ⟨x, n, m⟩ := a.nonzero
    exact ⟨fun _ => x, fun e => n (congrFun e (Classical.ofNonempty)), (power_match _).mpr fun _ => m⟩
  period m d I w := by
    funext i
    rw [power_W, power_W, power_flow]
    exact a.period ((power_match _).mp m i) d I w

end

/-- Use finite free extension to make phases available. -/
lemma Signal.tone [NeZero p] (a : R.Signal t p) (hp : R.Priced) :
    ∃ (κ : Type) (_ : Fintype κ), Nonempty ((R.power κ).Tone t p) := by
  obtain ⟨κ, f, Z, ne, z0, add, orth⟩ := roots p
  obtain ⟨c, ink⟩ := hp.2 κ
  refine ⟨κ, f, ⟨?_⟩⟩
  exact {
    toSignal := a.power κ
    cost := c
    z := fun i => actHom V (Z i)
    z_zero := by rw [z0, map_one]
    z_add := by intros; rw [add, map_mul]
    z_orth := by intro i h; rw [← map_sum, orth i h, map_zero]
    cut_z := fun _ _ _ => diagonal_act ..
    wr_z := fun _ _ _ _ => diagonal_act ..
    z_ink := fun _ => ink _
  }

/-- Two-interval interpolation. -/
theorem interpolates [Fintype ι] (hc : 7 ≤ Fintype.card ι)
    (hp : R.Priced) (ha : R.CanAmplify.{v}) : R.Interpolates := by
  intro e K I J dis w
  by_contra n
  obtain ⟨_, _, a, _⟩ := Edge.spares hc e e
  obtain ⟨_, _, d, s, sq⟩ := separated hp.1.some dis w n a
  obtain ⟨p, _, h, b⟩ := signal ha d s sq
  have : NeZero p := ⟨h.ne'⟩
  obtain ⟨_, _, ⟨q⟩⟩ := b.tone hp
  exact q.absurd hc

end Bed
end BSD.P3.Radial

end OAI.NumberTheory.BirchSwinnertonDyer
