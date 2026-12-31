module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.InteriorSeam.Seam
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.InteriorSeam.Unrolled
import Mathlib.Tactic.LinearCombination
import OAI.Analysis.AsymptoticField.VectorOps

/-!
# Internal seams

Apply the overlap argument in the stack. We handle both unforced seams
and comparison of threads (for use with forcing). The equations of motion need only be
valid in collars.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.InteriorSeam
open Analysis.AsymptoticField Set

variable [Scale]

open Seam

/-- Hypotheses for seam agreement; still to specify suitable forcing. -/
structure Junction (W : Window) (g : Graph) (f : Spool Values)
    (F : StripGridPoint → Spot → AsymptoticVector3) (C : ℝ) : Prop extends Sound W g f where
  joined : Joined W g f
  caps : f.Caps W C
  force_reg : ∀ p, RegularOn (F p) (W.strip (ribbon p))
  motion : ∀ p, ∀ s ∈ W.strip (ribbon p), rim p s → MotionAt (f.strip p) g s (F p s)

namespace Junction
variable {W : Window} {g : Graph} {f : Spool Values} {F : StripGridPoint → Spot → AsymptoticVector3} {C : ℝ}

structure Side (f : Spool Values) (F : StripGridPoint → Spot → AsymptoticVector3) {c : Collar}
    (S : Setup c) (p : StripGridPoint) : Prop where
  sub : c.disk ⊆ ribbon p
  ok : Sheet c.w c.disk (f.strip p) S.graph S.e S.b (F p) S.C

def Side.face {c : Collar} {S : Setup c} {p} (h : Side f F S p) : Face S where
  f := f.strip p
  force := F p
  ok := h.ok

lemma side {c : Collar} {S : Setup c} {p : StripGridPoint}
    (h : Junction c.w S.graph f F S.C)
    (he : c.center ∈ edges p) (hr : c.radius ≤ wide.margin)
    (hl : ∀ s ∈ c.dom, LaunchAt c.w (f.strip p) S.graph S.e S.b s) :
    Side f F S p := by
  have hq {x} (hx : x ∈ c.disk) : ‖x - c.center‖ ≤ wide.margin :=
    (le_of_eq (dist_eq_norm ..).symm).trans ((Metric.mem_closedBall.mp hx).trans hr)
  have sub : c.disk ⊆ ribbon p := fun _ hx => (edge_rim he (hq hx)).1
  have r (s) (hs : s ∈ c.dom) : rim p s := (edge_rim he (hq hs.2)).2
  have i : c.w.strip c.disk ⊆ c.w.strip (ribbon p) :=
    fun _ hs => ⟨hs.1, sub hs.2⟩
  refine ⟨sub, ?_⟩
  exact {
    reg := (h.regular.atPin p).mono i
    jet := fun s hs => h.caps p s (i hs)
    positive := fun s hs => h.positive p s (i hs)
    continuity := fun s hs => h.continuity p s (i hs)
    graph := h.graph
    regular := (h.force_reg p).mono i
    flat := fun s hs => h.collar p s (i hs) (r s hs)
    surface := fun s hs => h.surface p s (i hs)
    motion := fun s hs => h.motion p s (i hs) (r s hs)
    launch := hl
  }

/-- Find a uniform width and data to run the overlap argument. -/
lemma prepare (h : Junction W g f F C) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ⦃p p' : StripGridPoint⦄, p.Adj p' → ∀ ⦃s : Spot⦄, s.1 ∈ W.base →
      ‖s.2 2 - p'.offset‖ ≤ δ →
      ∃ (c : Collar) (S : Setup c), c.w = W ∧ S.graph = g ∧ S.C = C ∧
        Side f F S p ∧ Side f F S p' ∧ Traces (f.strip p) (f.strip p') c ∧
        s ∈ c.dom ∧ ‖s.2 2 - c.center‖ ≤ Real.exp (-1 - S.C) := by
  obtain ⟨r, hr, hm, hj⟩ := h.joined
  refine ⟨_, lt_min hr (Real.exp_pos (-1 - C)), fun p p' hp s hs hq => ?_⟩
  have t := hj hp
  obtain ⟨e, b, hb, hl⟩ := t.momentum
  let c : Collar := ⟨W, p'.offset, r, hr⟩
  let S : Setup c := ⟨g, e, b, hb, fun x hx => (hl x hx).1, C⟩
  refine ⟨c, S, rfl, rfl, rfl,
    side h (Or.inr (adjacent_upper hp)) hm (fun x hx => (hl x hx).2.1),
    side h (Or.inl rfl) hm (fun x hx => (hl x hx).2.2),
    ⟨t.height, t.pressure, t.init, t.mass⟩,
    ⟨hs, ?_⟩, (le_min_iff.mp hq).2⟩
  exact (dist_eq_norm ..).trans_le (le_min_iff.mp hq).1

lemma overlap_zero (h : Junction W g f 0 C) :
    f.Overlap W := by
  obtain ⟨δ, hd, hh⟩ := h.prepare
  refine ⟨δ, hd, fun p p' hp s hs hq => ?_⟩
  obtain ⟨_, _, _, _, _, x, y, t, hm, hc⟩ := hh hp hs hq
  exact Seam.overlap (x := x.face) (y := y.face) t
    (higher_zero (fun _ _ => rfl) (fun _ _ => rfl)) hm hc

end Junction
end HarmonicTransfer.InteriorSeam

/-!
## Thread comparison on a seam

In addition to the solution variables the seam carries an advected
horizontal tangent. We transfer comparison to this vector via its dual one-form:
contract the volume form (including density) with the tangent. This
satisfies the same momentum equation (with zero force), and its tested
Lagrangian vanishes upon plugging in the surface velocity.

The force built from the thread thus matches as well, with a gain of one jet
order since we take the load to vanish at parameter zero.
-/

namespace HarmonicTransfer.InteriorSeam.Seam
open Analysis.AsymptoticField Set Filter Topology

variable [Scale] {c : Collar} {k : ℕ}

variable {S : Setup c}

def act (w : Spot → AsymptoticVector3) (g : Spot → AsymptoticVector3) (s : Spot) :=
  dirDerivWithin univ (0, w s) g s

def normalized (r : 𝓡 → 𝓡) (x : AsymptoticVector3) :=
  r (dotProduct x x) • x

/-- A common higher-order load on both sides of a seam.
The normalization factor is applied to squared length. -/
structure Load (c : Collar) where
  factor : 𝓡 → 𝓡
  regular : RegularOn factor (Ioi 0)
  coeff : Spot → 𝓡
  reg : RegularOn coeff c.dom
  higher : ∀ s ∈ c.mid, coeff s = 0

/-- Thread and force data on one side of a seam. -/
structure Thread (a : Face S) (L : Load c) where
  w : Spot → AsymptoticVector3
  reg : RegularOn w c.dom
  jet : ∀ s ∈ c.dom, JetBound (seamBox c.w.rad S.C) w s (Real.exp S.C)
  start : ∀ s ∈ c.dom, s.1.1 = c.w.start → w s = asymptoticUnitVec 1
  transported : ∀ s ∈ c.dom, a.f.D w s = act w a.f.v s
  strand : ∀ s ∈ c.dom, act w (a.f.place S.graph) s ≠ 0
  force : ∀ s ∈ c.dom, a.force s =
    L.coeff s • act w (normalized L.factor ∘ act w (a.f.place S.graph)) s

namespace Thread

variable {a b : Face S} {L : Load c}
variable (r : Thread a L)

def dir (j : Fin 3) : A c := A.lift (r.reg.apply j)

lemma has_dir : Has r.dir r.w := .lift r.reg

def push (f : A c) := r.dir 0 * dz f + r.dir 1 * da f

lemma boot_dir (j) : boot (r.dir j) = cn (asymptoticUnitVec 1 j) := by
  ext s hs
  rw [boot_apply _ hs, r.has_dir _ (c.w.initial_mem hs), r.start _ (c.w.initial_mem hs) rfl,
    A.cn_apply]

/-- Vertical component is transported homogeneously from zero. -/
lemma zero : r.dir 2 = 0 := by
  refine transport_zero a.current.speed_z a.current.speed_a
    (by simp [r.boot_dir, asymptoticUnitVec]) ?_
  ext s hs
  rw [a.flow_has r.has_dir s hs, r.transported s hs, act, ← a.has_speed.pd_apply _ hs,
    a.no_drift, map_zero]

lemma horizontal (s) (hs : s ∈ c.dom) : r.w s 2 = 0 := by
  rw [← r.has_dir s hs 2, r.zero, A.zero_apply]

lemma apply_push {f : Fin 3 → A c} {g} (h : Has f g) :
    Has (fun j => r.push (f j)) (act r.w g) := by
  intro s hs j
  rw [act, ← h.pd_apply _ hs, r.has_dir.horizontal_pd _ hs (r.horizontal s hs)]
  rfl

lemma direction (j) :
    flow a.sys.u a.sys.v (r.dir j) = r.push (a.speed j) := by
  ext s hs
  exact (a.flow_has r.has_dir s hs j).trans ((congrFun (r.transported s hs) j).trans
    (r.apply_push a.has_speed s hs j).symm)

/-- Dual form: horizontal volume evaluated against the tangent
(as second argument). -/
def form :=
  Form.ofLag a.sys.u a.sys.v (a.m * r.dir 1) (-(a.m * r.dir 0)) 0

lemma unforced : r.form.forceZ a.sys.v = 0 ∧ r.form.forceA a.sys.u = 0 := by
  have hz : flow a.sys.u a.sys.v (r.dir 0) = r.push a.sys.u := r.direction 0
  have ha : flow a.sys.u a.sys.v (r.dir 1) = r.push a.sys.v := r.direction 1
  have hm := a.current.continuity
  unfold balance at hm
  constructor
  · rw [form, Form.cartanZ, flow_mul, ha, push, map_zero]
    linear_combination r.dir 1 * hm
  · rw [form, Form.cartanA, map_neg, flow_mul, hz, push, map_zero]
    linear_combination - r.dir 0 * hm

/-- Compare threads using momentum comparison with zero force on dual forms. -/
lemma dir_eq (r' : Thread b L) (h : Agree a b k) (j) :
    cut k (r.dir j) = cut k (r'.dir j) := by
  have comp : cut k r.form.z = cut k r'.form.z ∧ cut k r.form.a = cut k r'.form.a := by
    refine r.form.agree r'.form a.current ?_ ?_
      (by rw [r.unforced.1, r'.unforced.1])
      (by rw [r.unforced.2, r'.unforced.2])
      (by rw [h.axial]) (by rw [h.angular])
      a.current.speed_z a.current.speed_a ?_
    · simp only [form, Form.ofLag, map_mul, boot_dir, cut_boot h.mass]
    · simp only [form, Form.ofLag, map_neg, map_mul, boot_dir, cut_boot h.mass]
    · calc
        _ = cut k (r'.form.atSpeed b.sys.u b.sys.v) := by simp only [form, Form.atSpeed_lag]
        _ = _ := by simp only [Form.atSpeed, map_add, map_mul, h.axial, h.angular]
  simp only [form, Form.ofLag, map_mul, map_neg, neg_inj, h.mass] at comp
  have unit := b.current.unit.map (cut k)
  fin_cases j
  · exact unit.mul_left_cancel comp.2
  · exact unit.mul_left_cancel comp.1
  · exact congrArg _ (r.zero.trans r'.zero.symm)

/-- Physical thread vector. -/
def tan (j) := r.push (a.sys.P j)

lemma has_tan : Has r.tan (act r.w (a.f.place S.graph)) := r.apply_push a.has_P

def square := ∑ j, r.tan j * r.tan j

lemma square_apply {s : Spot} (hs : s ∈ c.dom) :
    r.square s = dotProduct (act r.w (a.f.place S.graph) s)
      (act r.w (a.f.place S.graph) s) := by
  simp only [square, A.sum_apply, A.mul_apply, r.has_tan s hs, dotProduct]

lemma pos {s : Spot} (hs : s ∈ c.dom) : 0 < r.square s := by
  rw [r.square_apply hs]
  exact asymptoticVector_dot_self_pos (r.strand s hs)

def factor : A c :=
  A.lift (L.regular.comp r.square.regular (fun _ hs => r.pos hs))

lemma factor_apply {s} (hs : s ∈ c.dom) :
    r.factor s = L.factor (r.square s) := A.lift_apply _ hs

lemma along_factor : Along (fun p => L.factor p.2) r.square :=
  ⟨_, isOpen_Ioi.preimage continuous_snd,
    L.regular.comp RegularOn.id.snd (fun _ h => h), fun _ hs => r.pos hs⟩

lemma has_normalized : Has (fun j => r.factor * r.tan j)
    (normalized L.factor ∘ act r.w (a.f.place S.graph)) := by
  intro s hs j
  rw [A.mul_apply, r.factor_apply hs, r.square_apply hs, r.has_tan s hs]
  rfl

def tension (j) := r.push (r.factor * r.tan j)

lemma forceField_eq (j) : a.forceField j = A.lift L.reg * r.tension j := by
  ext s hs
  rw [a.has_force s hs, r.force s hs, A.mul_apply, A.lift_apply _ hs, tension,
    r.apply_push r.has_normalized s hs]
  rfl

lemma push_congr (r' : Thread b L) (h : Agree a b k)
    {f g : A c} (hf : cut k f = cut k g) :
    cut k (r.push f) = cut k (r'.push g) := by
  simp only [push, map_add, map_mul, r.dir_eq r' h, cut_dz hf, cut_da hf]

lemma tension_eq (r' : Thread b L) (h : Agree a b k) (j) :
    cut k (r.tension j) = cut k (r'.tension j) := by
  have ht i : cut k (r.tan i) = cut k (r'.tan i) := r.push_congr r' h (h.pos i)
  have hs : cut k r.square = cut k r'.square := by
    simp only [square, map_sum, map_mul, ht]
  have hf := cut_curve r.along_factor r'.along_factor
    (fun _ => r.factor_apply) (fun _ => r'.factor_apply) hs
  apply r.push_congr r' h
  rw [map_mul, map_mul, hf, ht]

include r in
lemma higher (r' : Thread b L) : Higher a b := by
  have hm : cut 1 (A.lift L.reg) = 0 := cut_zero.mpr (van_one.mpr
    (fun s hs => (A.lift_apply _ hs.1).trans (L.higher s hs)))
  constructor
  · intro j
    rw [r'.forceField_eq, map_mul, hm, zero_mul]
  · intro k h j
    rw [r.forceField_eq, r'.forceField_eq, map_mul, map_mul]
    exact cut_gain (r.tension_eq r' h j) hm

lemma overlap (r' : Thread b L) (tr : Traces a.f b.f c)
    {s} (hs : s ∈ c.dom)
    (hq : ‖s.2 2 - c.center‖ ≤ Real.exp (-1 - S.C)) :
    a.f s = b.f s ∧ r.w s = r'.w s := by
  have h := r.higher r'
  refine ⟨Seam.overlap tr h hs hq, funext fun j => ?_⟩
  exact point_eq hs hq (fun k => r.dir_eq r' (agree tr h k) j)
    (fun t ht => (r.jet t ht).apply j) (fun t ht => (r'.jet t ht).apply j)

end Thread

end HarmonicTransfer.InteriorSeam.Seam

end

end OAI.MathematicalPhysics.NavierStokes
