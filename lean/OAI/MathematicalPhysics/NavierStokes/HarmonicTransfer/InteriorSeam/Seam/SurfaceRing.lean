module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.InteriorSeam.Spool
import OAI.Analysis.AsymptoticField.DirectionalDerivative
import OAI.Analysis.AsymptoticField.Param
import Mathlib.RingTheory.Ideal.Quotient.Defs

/-!
# Surface function ring for seam verification

On a collar of a seam we have a smooth family of particle systems on
graphs; the vertical coordinate is a material label. The family has two
parameters (vertical position and any extra external parameter).

To verify that two sets of such data agree, we work in the differential
ring of regular real functions on this collar. The main reason for this
packaging is to be able to do algebra modulo vanishing ideals, as well
as not having to propagate domain membership and differentiability hypotheses
through fairly large calculations.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.InteriorSeam.Seam
open Analysis.AsymptoticField Set Filter Topology

variable [Scale]

structure Collar where
  w : Window
  /-- Vertical position at which to compare traces. -/
  center : 𝓡
  radius : ℝ
  pos : 0 < radius

variable {c : Collar}

def Collar.disk (c : Collar) : Set 𝓡 := Metric.closedBall c.center c.radius

def Collar.dom (c : Collar) : Set Spot := c.w.strip c.disk

lemma Collar.isOpen (c : Collar) : IsOpen c.dom :=
  c.w.open_strip (IsUltrametricDist.isOpen_closedBall _ c.pos.ne')

lemma Collar.center_mem (c : Collar) : c.center ∈ c.disk :=
  Metric.mem_closedBall_self c.pos.le

lemma Collar.nonempty (c : Collar) : c.dom.Nonempty :=
  ⟨((c.w.start, 0), fun _ => c.center),
    ⟨c.w.start_mem, (norm_zero.trans_lt c.w.pos)⟩, c.center_mem⟩

open Classical in
def Collar.proj (c : Collar) (s : Spot) : c.dom :=
  if h : s ∈ c.dom then ⟨s, h⟩ else ⟨_, c.nonempty.choose_spec⟩

lemma Collar.proj_mem {s : Spot} (hs : s ∈ c.dom) : c.proj s = ⟨s, hs⟩ := dite_eq_left hs

/-- Regular functions on the collar. To speak of regularity (and below
also for evaluation), extend functions to the full space, by projecting
the exterior to a chosen base point. -/
def Collar.algebra (c : Collar) : Subalgebra 𝓡 (c.dom → 𝓡) where
  carrier := {f | RegularOn (fun s => f (c.proj s)) c.dom}
  add_mem' := fun hf hg => RegularOn.add hf hg
  mul_mem' := fun hf hg => RegularOn.mul hf hg
  algebraMap_mem' := fun _ => RegularOn.const _

/-- Surface ring. -/
@[no_expose] def A (c : Collar) := ↥c.algebra

@[no_expose] instance : CommRing (A c) := (inferInstance : CommRing c.algebra)

/-- Constants in the surface ring. -/
@[no_expose] def cn : 𝓡 →+* A c := algebraMap 𝓡 c.algebra

namespace A
variable {s : Spot}

/-- Evaluation. -/
@[no_expose] def ev (s : Spot) : A c →+* 𝓡 :=
  (Pi.evalRingHom (fun _ : c.dom => 𝓡) (c.proj s)).comp c.algebra.val.toRingHom

def atSpot (f : A c) (s : Spot) : 𝓡 := ev s f

instance : CoeFun (A c) (fun _ => Spot → 𝓡) := ⟨atSpot⟩

@[ext] lemma ext {f g : A c} (h : ∀ s ∈ c.dom, f s = g s) : f = g := by
  refine Subtype.ext (funext fun ⟨s, hs⟩ => ?_)
  rw [← Collar.proj_mem hs]
  exact h s hs

lemma regular (f : A c) : RegularOn f c.dom := f.2

lemma regAt (f : A c) (hs : s ∈ c.dom) : RegularAt f s :=
  f.regular.regAt (c.isOpen.mem_nhds hs)

@[no_expose] def lift {f : Spot → 𝓡} (hf : RegularOn f c.dom) : A c :=
  ⟨fun x => f x, hf.congr fun _ hs => congrArg (fun x : c.dom => f x) (Collar.proj_mem hs)⟩

lemma lift_apply {f : Spot → 𝓡} (hf : RegularOn f c.dom) (hs : s ∈ c.dom) :
    lift hf s = f s := congrArg (fun x : c.dom => f x) (Collar.proj_mem hs)

@[simp] lemma cn_apply (r : 𝓡) (s : Spot) : (cn r : A c) s = r := by rfl

variable (f g : A c)

@[simp] lemma zero_apply (s : Spot) : (0 : A c) s = 0 := by rfl
@[simp] lemma one_apply (s : Spot) : (1 : A c) s = 1 := by rfl
@[simp] lemma neg_apply (s : Spot) : (-f) s = -f s := by rfl
@[simp] lemma add_apply (s : Spot) : (f + g) s = f s + g s := by rfl
@[simp] lemma sub_apply (s : Spot) : (f - g) s = f s - g s := by rfl
@[simp] lemma mul_apply (s : Spot) : (f * g) s = f s * g s := by rfl

@[simp] lemma sum_apply {ι : Type} (t : Finset ι) (g : ι → A c) (s : Spot) :
    (∑ i ∈ t, g i) s = ∑ i ∈ t, g i s :=
  map_sum (ev s) g t

lemma isUnit (h : ∀ s ∈ c.dom, f s ≠ 0) : IsUnit f := by
  refine IsUnit.of_mul_eq_one (lift (f.regular.inv h)) ?_
  ext s hs
  rw [mul_apply, lift_apply _ hs]
  exact mul_inv_cancel₀ (h s hs)

end A

/-- A constant-direction derivative. -/
@[no_expose]
def pd (v : Spot) : A c →+ A c where
  toFun f := A.lift (f.regular.cds_univ c.isOpen [v])
  map_zero' := by
    ext s hs
    rw [A.lift_apply _ hs]
    exact dirDerivWithin_const ..
  map_add' f g := by
    ext s hs
    rw [A.add_apply, A.lift_apply _ hs, A.lift_apply _ hs, A.lift_apply _ hs]
    exact ((f.regAt hs).cdr.dirDerivWithin_add (g.regAt hs).cdr _)

variable {s : Spot}

lemma pd_apply (v : Spot) (f : A c) (hs : s ∈ c.dom) :
    pd v f s = dirDerivWithin univ v f s :=
  A.lift_apply (f.regular.cds_univ c.isOpen [v]) hs

lemma pd_apply_of_eq (v : Spot) {f : A c} {g : Spot → 𝓡} (h : EqOn f g c.dom)
    (hs : s ∈ c.dom) : pd v f s = dirDerivWithin univ v g s := by
  rw [pd_apply _ _ hs]
  exact cds_congr_nhds (h.eventuallyEq_of_mem (c.isOpen.mem_nhds hs)) [v]

lemma pd_lift (v : Spot) {f : Spot → 𝓡} (hf : RegularOn f c.dom) (hs : s ∈ c.dom) :
    pd v (A.lift hf) s = dirDerivWithin univ v f s :=
  pd_apply_of_eq v (fun _ ht => A.lift_apply hf ht) hs

lemma pd_comm (v w : Spot) (f : A c) : pd v (pd w f) = pd w (pd v f) := by
  ext s hs
  rw [pd_apply_of_eq v (fun _ ht => pd_apply w f ht) hs,
      pd_apply_of_eq w (fun _ ht => pd_apply v f ht) hs]
  exact (f.regAt hs).dirDerivWithin_comm v w

lemma pd_add (v w : Spot) (f : A c) : pd (v + w) f = pd v f + pd w f := by
  ext s hs
  simp [pd_apply _ _ hs, dirDerivWithin]

lemma pd_smul (r : 𝓡) (v : Spot) (f : A c) : pd (r • v) f = cn r * pd v f := by
  ext s hs
  simp [pd_apply _ _ hs, dirDerivWithin]

lemma pd_mul (v : Spot) (f g : A c) : pd v (f * g) = pd v f * g + f * pd v g := by
  ext s hs
  simp only [A.add_apply, A.mul_apply, pd_apply _ _ hs]
  exact (f.regAt hs).cdr.dirDerivWithin_mul (g.regAt hs).cdr _

@[simp] lemma pd_cn (v : Spot) (r : 𝓡) : pd v (cn r : A c) = 0 := by
  ext s hs
  rw [pd_apply _ _ hs]
  exact dirDerivWithin_const ..

def time : Spot := ((1, 0), 0)

abbrev dt : A c →+ A c := pd time
abbrev dz : A c →+ A c := pd (axis 0)
abbrev da : A c →+ A c := pd (axis 1)
abbrev dq : A c →+ A c := pd (axis 2)

/-- Freeze at initial time. -/
@[no_expose]
def boot : A c →+* A c where
  toFun f := A.lift (f.regular.comp (f := c.w.initial) (by unfold Window.initial; fun_prop)
    (fun _ hs => c.w.initial_mem hs))
  map_zero' := A.ext fun _ hs => by rw [A.lift_apply _ hs]; rfl
  map_one' := A.ext fun _ hs => by rw [A.lift_apply _ hs]; rfl
  map_add' f g := A.ext fun _ hs => by simp [A.lift_apply _ hs]
  map_mul' f g := A.ext fun _ hs => by simp [A.lift_apply _ hs]

lemma boot_apply (f : A c) (hs : s ∈ c.dom) : boot f s = f (c.w.initial s) := by
  change (A.lift _ : A c) s = _
  exact A.lift_apply _ hs

private lemma pd_boot (d : Spot) (f : A c) (hs : s ∈ c.dom) :
    pd d (boot f) s = dirDerivWithin univ ((0, d.1.2), d.2) f (c.w.initial s) := by
  rw [pd_apply_of_eq d (fun _ ht => boot_apply f ht) hs]
  change dirDerivWithin _ _ (fun t => f (c.w.initial t)) s = _
  apply HasRegularDerivAlongAt.eqn
  exact HasRegularDerivAlongAt.after f (by unfold Window.initial; jets; rfl)
    (f.regAt (c.w.initial_mem hs))

lemma boot_pd {d : Spot} (f : A c) (hd : d.1.1 = 0) :
    boot (pd d f) = pd d (boot f) := by
  ext s hs
  rw [pd_boot _ _ hs, boot_apply _ hs, pd_apply _ _ (c.w.initial_mem hs), ← hd]

/-- Time primitive, zero at launch. -/
lemma primitive (f : A c) : ∃ g, dt g = f ∧ boot g = 0 := by
  let r (s : Spot) (t : 𝓡) : Spot := ((t, s.1.2), s.2)
  have mem {s t} (hs : s ∈ c.dom) (ht : t ∈ c.w.I) : r s t ∈ c.dom :=
    ⟨⟨ht, hs.1.2⟩, hs.2⟩
  let v (s : Spot) (t : 𝓡) := f (r s t)
  have reg : RegularOn (fun s => intervalIntegral c.w.start s.1.1 (v s)) c.dom :=
    RegularOn.ci
      (f.regular.comp (f := fun p : Spot × 𝓡 => r p.1 p.2)
        (by unfold r; fun_prop) (fun _ hs =>
          mem hs.1 (c.w.ord.uIcc_subset c.w.start_mem hs.1.1.1 hs.2)))
      (.const _) (.fst (.fst .id)) (.of_isOpen c.isOpen) c.isOpen.uniqueDiffOn
  have zero : boot (A.lift reg) = 0 := A.ext fun s hs => by
    rw [boot_apply _ hs, A.lift_apply reg (c.w.initial_mem hs)]
    simp [Window.initial]
  refine ⟨A.lift reg, A.ext fun s hs => ?_, zero⟩
  have hd : HasRegularDerivAlongAt s.1.1 1 (r s) time := (HasRegularDerivAlongAt.id.prod
    (HasRegularDerivAlongAt.const _)).prod (HasRegularDerivAlongAt.const _)
  have hv : NearlyInternalOn (v s) c.w.I :=
    f.regular.ni.comp (f := r s) (by unfold r; fun_prop) (fun _ => mem hs)
  rw [dt, pd_lift _ _ hs]
  have eq := HasRegularDerivAlongAt.after _ hd (reg.regAt (c.isOpen.mem_nhds hs))
  refine eq.eqn.symm.trans (dirDerivWithin_of_hasDerivAt ?_)
  exact (hasDerivWithinAt_intervalIntegral c.w.ord hv c.w.start_mem hs.1.1).hasDerivAt
    (c.w.open_I.mem_nhds hs.1.1)

/-!
## Comparison jets at a seam

Vanishing to total order in both the vertical label and extra parameter.
Convenient as ideals: products, inverting units, and calculations involving
two sets of data and their differences can be done in the ring.

There are two ways to prove vanishing. From vanishing on the entire seam
(all extra parameters), use the vertical derivative. Or, solve a horizontal
transport equation. These two ways will let us alternate between vertical
equations and horizontal ones through the recovery.
-/

def level (c : Collar) (ℓ q : 𝓡) : Set Spot :=
  {s | s ∈ c.dom ∧ s.1.2 = ℓ ∧ s.2 2 = q}

/-- Mid-slice (at seam and parameter zero). -/
def Collar.mid (c : Collar) : Set Spot := level c 0 c.center

/-- Vanishing of value on the mid-slice. -/
def null (f : A c) : Prop := ∀ s ∈ c.mid, f s = 0

private def raise (J : Ideal (A c)) : Ideal (A c) where
  carrier := {f | f ∈ J ∧ null f ∧ ∀ d : Spot, d.1.1 = 0 → pd d f ∈ J}
  zero_mem' := ⟨J.zero_mem, fun _ _ => rfl, by simp⟩
  add_mem' := by
    rintro f g ⟨hf, f0, f'⟩ ⟨hg, g0, g'⟩
    exact ⟨J.add_mem hf hg, fun s hs => by rw [A.add_apply, f0 s hs, g0 s hs, zero_add],
      fun d hd => by rw [map_add]; exact J.add_mem (f' d hd) (g' d hd)⟩
  smul_mem' := by
    rintro r f ⟨hf, f0, f'⟩
    rw [smul_eq_mul]
    refine ⟨J.mul_mem_left _ hf, fun s hs => by rw [A.mul_apply, f0 s hs, mul_zero],
      fun d hd => ?_⟩
    rw [pd_mul]
    exact J.add_mem (J.mul_mem_left _ hf) (J.mul_mem_left _ (f' d hd))

/-- Non-time jets of degree < k vanish on the mid-slice. -/
@[no_expose] def van : ℕ → Ideal (A c)
  | 0 => ⊤
  | k + 1 => raise (van k)

variable {k : ℕ} {f g : A c}

lemma van_zero (f : A c) : f ∈ van 0 := by
  rw [van]; trivial

lemma van_succ :
    f ∈ van (k + 1) ↔ f ∈ van k ∧ null f ∧ ∀ d : Spot, d.1.1 = 0 → pd d f ∈ van k := by
  rw [van]
  rfl

lemma van_one : f ∈ van 1 ↔ null f := by
  rw [van_succ]
  simp [van_zero]

lemma van_mul (hf : null f) (hg : g ∈ van k) : f * g ∈ van (k + 1) := by
  have hn (g : A c) : null (f * g) :=
    fun s hs => by rw [A.mul_apply, hf s hs, zero_mul]
  induction k generalizing g with
  | zero => exact van_one.mpr (hn g)
  | succ k ih =>
    obtain ⟨h, -, g'⟩ := van_succ.mp hg
    refine van_succ.mpr ⟨ih h, hn g, fun d hd => ?_⟩
    rw [pd_mul]
    exact (van _).add_mem ((van _).mul_mem_left _ hg) (ih (g' d hd))

private lemma tangent {s d : Spot} (hs : s ∈ c.dom)
    (h : ∀ t : 𝓡, s + t • d ∈ c.dom → f (s + t • d) = 0) : pd d f s = 0 := by
  rw [pd_apply _ _ hs]
  refine (hasDerivAt_dirDerivWithin_line (f.regAt hs).diff d).unique
    ((hasDerivAt_const _ 0).congr_of_eventuallyEq ?_)
  exact Eventually.mono (tendsto_line s d (c.isOpen.mem_nhds hs)) h

lemma van_horizontal (hf : f ∈ van k)
    {d : Spot} (hl : d.1.2 = 0) (hq : d.2 2 = 0) : pd d f ∈ van k := by
  induction k generalizing f with
  | zero => exact van_zero _
  | succ k ih =>
    obtain ⟨hf, h0, f'⟩ := van_succ.mp hf
    refine van_succ.mpr ⟨ih hf, ?_, fun v hv => pd_comm d v f ▸ ih (f' v hv)⟩
    exact fun s hs => tangent hs.1 fun t ht => h0 _ ⟨ht,
      by simp [hl, hs.2.1], by simp [hq, hs.2.2]⟩

lemma van_boot (hf : f ∈ van k) : boot f ∈ van k := by
  induction k generalizing f with
  | zero => exact van_zero _
  | succ k ih =>
    obtain ⟨hf, h0, f'⟩ := van_succ.mp hf
    refine van_succ.mpr ⟨ih hf, fun s hs => ?_, fun d hd => boot_pd f hd ▸ ih (f' d hd)⟩
    rw [boot_apply _ hs.1]
    exact h0 _ ⟨c.w.initial_mem hs.1, hs.2⟩

/-- From vanishing on the full seam to vanishing jets. -/
lemma van_vertical (h : ∀ s ∈ c.dom, s.2 2 = c.center → f s = 0)
    (hq : dq f ∈ van k) : f ∈ van (k + 1) := by
  induction k generalizing f with
  | zero => exact van_one.mpr fun s hs => h s hs.1 hs.2.2
  | succ k ih =>
    obtain ⟨hm, -, q'⟩ := van_succ.mp hq
    have tan (d : Spot) (hd : d.1.1 = 0) (hv : d.2 2 = 0) : pd d f ∈ van (k + 1) :=
      ih (fun _ hs he => tangent hs fun _ ht => h _ ht (by simp [he, hv]))
        (pd_comm d _ f ▸ q' d hd)
    refine van_succ.mpr ⟨ih h hm, fun s hs => h s hs.1 hs.2.2, fun d hd => ?_⟩
    rw [← sub_add_cancel d (d.2 2 • axis 2), pd_add, pd_smul]
    exact (van _).add_mem (tan _ (by simp [axis, hd]) (by simp [axis, asymptoticUnitVec]))
      ((van _).mul_mem_left _ hq)

/-- Jet ring. -/
@[no_expose] def TraceRing (c : Collar) (k : ℕ) := A c ⧸ van k

@[no_expose] instance : CommRing (TraceRing c k) :=
  (inferInstance : CommRing (A c ⧸ van k))

/-- Projection to jets. -/
@[no_expose] def cut (k : ℕ) : A c →+* TraceRing c k := Ideal.Quotient.mk _

lemma cut_eq : cut k f = cut k g ↔ f - g ∈ van k := Ideal.Quotient.eq

lemma cut_zero : cut k f = 0 ↔ f ∈ van k := Ideal.Quotient.eq_zero_iff_mem

lemma cut_trivial (f g : A c) : cut 0 f = cut 0 g :=
  cut_eq.mpr (van_zero _)

lemma cut_succ :
    cut (k + 1) f = cut (k + 1) g ↔ cut k f = cut k g ∧
      (∀ s ∈ c.mid, f s = g s) ∧
      ∀ d : Spot, d.1.1 = 0 → cut k (pd d f) = cut k (pd d g) := by
  simp only [cut_eq, van_succ, null, A.sub_apply, sub_eq_zero, map_sub]

lemma cut_horizontal (h : cut k f = cut k g) {d : Spot}
    (hl : d.1.2 = 0) (hq : d.2 2 = 0) : cut k (pd d f) = cut k (pd d g) :=
  cut_eq.mpr (map_sub (pd d) f g ▸ van_horizontal (cut_eq.mp h) hl hq)

lemma cut_dt (h : cut k f = cut k g) : cut k (dt f) = cut k (dt g) :=
  cut_horizontal h rfl rfl

lemma cut_dz (h : cut k f = cut k g) : cut k (dz f) = cut k (dz g) :=
  cut_horizontal h rfl (by simp [axis, asymptoticUnitVec])

lemma cut_da (h : cut k f = cut k g) : cut k (da f) = cut k (da g) :=
  cut_horizontal h rfl (by simp [axis, asymptoticUnitVec])

lemma cut_dq (h : cut (k + 1) f = cut (k + 1) g) : cut k (dq f) = cut k (dq g) :=
  (cut_succ.mp h).2.2 _ rfl

lemma cut_boot (h : cut k f = cut k g) : cut k (boot f) = cut k (boot g) :=
  cut_eq.mpr (map_sub boot f g ▸ van_boot (cut_eq.mp h))

lemma cut_vertical (h : ∀ s ∈ c.dom, s.2 2 = c.center → f s = g s)
    (hq : cut k (dq f) = cut k (dq g)) : cut (k + 1) f = cut (k + 1) g :=
  cut_eq.mpr (van_vertical (fun s hs h0 => sub_eq_zero.mpr (h s hs h0)) (by
    rw [map_sub]; exact cut_eq.mp hq))

/-- Multiplying a difference by something vanishing at the mid-slice gains
one jet order. -/
lemma cut_gain (h : cut k f = cut k g) {m : A c} (hm : cut 1 m = 0) :
    cut (k + 1) m * cut (k + 1) f = cut (k + 1) m * cut (k + 1) g := by
  rw [← map_mul, ← map_mul, cut_eq, ← mul_sub]
  exact van_mul (van_one.mp (cut_zero.mp hm)) (cut_eq.mp h)

section Composition
variable {r : Spot × 𝓡 → 𝓡}

/-- Regular along a graph. -/
def Along (r : Spot × 𝓡 → 𝓡) (f : A c) : Prop :=
  ∃ S, IsOpen S ∧ RegularOn r S ∧ ∀ s ∈ c.dom, (s, f s) ∈ S

lemma Along.cd (hf : Along r f) (d) : Along (dirDerivWithin univ d r) f :=
  let ⟨S, ho, h, hm⟩ := hf
  ⟨S, ho, h.cds_univ ho [d], hm⟩

private lemma Along.lift (hf : Along r f) : ∃ p : A c, ∀ s ∈ c.dom, p s = r (s, f s) := by
  obtain ⟨_, -, h, hm⟩ := hf
  have reg := h.comp (RegularOn.id.prod f.regular) (fun s => hm s)
  exact ⟨A.lift reg, fun _ hs => A.lift_apply _ hs⟩

private lemma curve_pd (hf : Along r f) (p : A c) (hp : ∀ s ∈ c.dom, p s = r (s, f s))
    (d : Spot) : ∃ x y : A c,
      (∀ s ∈ c.dom, x s = dirDerivWithin univ (d, 0) r (s, f s)) ∧
      (∀ s ∈ c.dom, y s = dirDerivWithin univ (0, 1) r (s, f s)) ∧
      pd d p = x + pd d f * y := by
  obtain ⟨x, hx⟩ := (hf.cd (d, 0)).lift
  obtain ⟨y, hy⟩ := (hf.cd (0, 1)).lift
  refine ⟨x, y, hx, hy, A.ext fun s hs => ?_⟩
  obtain ⟨S, ho, h, hm⟩ := hf
  have hd : HasRegularDerivAlongAt s d (fun t => r (t, f t))
    (dirDerivWithin univ (d, dirDerivWithin univ d f s) r (s, f s)) :=
    HasRegularDerivAlongAt.after r
      (HasRegularDerivAlongAt.id.prod ((f.regAt hs).cdat d)) ⟨_, ho, hm s hs, h⟩
  have split (a : 𝓡) : (d, a) = (d, 0) + a • ((0, 1) : Spot × 𝓡) := by
    ext <;> simp
  rw [pd_apply_of_eq (g := fun t => r (t, f t)) d (fun t => hp t) hs, hd.eqn,
      A.add_apply, A.mul_apply, hx _ hs, hy _ hs, pd_apply _ _ hs, split]
  rw [dirDerivWithin, map_add, map_smul]
  rfl

/-- Composition with the same regular function preserves matching. -/
lemma cut_curve (hf : Along r f) (hg : Along r g)
    {p q : A c} (hp : ∀ s ∈ c.dom, p s = r (s, f s))
    (hq : ∀ s ∈ c.dom, q s = r (s, g s)) (h : cut k f = cut k g) :
    cut k p = cut k q := by
  induction k generalizing r p q with
  | zero => exact cut_trivial _ _
  | succ k ih =>
    obtain ⟨h, h0, h'⟩ := cut_succ.mp h
    refine cut_succ.mpr ⟨ih hf hg hp hq h, fun s hs => ?_, fun d hd => ?_⟩
    · rw [hp s hs.1, hq s hs.1, h0 s hs]
    · obtain ⟨x, y, hx, hy, h1⟩ := curve_pd hf p hp d
      obtain ⟨x', y', hx', hy', h2⟩ := curve_pd hg q hq d
      rw [h1, h2, map_add, map_add, map_mul, map_mul,
          ih (hf.cd _) (hg.cd _) hx hx' h, ih (hf.cd _) (hg.cd _) hy hy' h, h' d hd]

end Composition

/-! ## From vanishing jets to vanishing on a collar -/

private lemma flat_cds {d : Spot} (hd : d.1.1 = 0)
    (hs : s ∈ c.mid) (hf : ∀ k, f ∈ van k) (n : ℕ) :
    cds univ (List.replicate n d) f s = 0 := by
  induction n generalizing f with
  | zero => exact van_one.mp (hf 1) s hs
  | succ n ih =>
    have e : cds univ [d] f =ᶠ[𝓝 s] (pd d f : Spot → 𝓡) :=
      Eventually.mono (c.isOpen.mem_nhds hs.1) fun _ ht => (pd_apply _ _ ht).symm
    rw [List.replicate_succ', cds_append, cds_congr_nhds e]
    exact ih (fun k => (van_succ.mp (hf (k + 1))).2.2 d hd)

private lemma segment {a : Spot} (ha : a ∈ c.dom) (hs : s ∈ c.dom)
    {t r : 𝓡} (ht : 0 < t) (hr : r ∈ uIcc 0 t) :
    a + r • t⁻¹ • (s - a) ∈ c.dom := by
  rw [smul_smul, ← div_eq_mul_inv]
  rw [uIcc_of_le ht.le] at hr
  have h : r / t ∈ Icc 0 1 := ⟨div_nonneg hr.1 ht.le, (div_le_one ht).mpr hr.2⟩
  exact ⟨⟨c.w.ord.uIcc_subset ha.1.1 hs.1.1 (lerp_uIcc h ..),
    mem_ball_zero_iff.mp (seg_ball' (mem_ball_zero_iff.mpr ha.1.2)
      (mem_ball_zero_iff.mpr hs.1.2) h)⟩, seg_closedBall' ha.2 hs.2 h⟩

lemma vanish (hf : ∀ k, f ∈ van k) {C M : ℝ}
    (hj : ∀ s ∈ c.dom, JetBound (seamBox c.w.rad C) f s M)
    {s : Spot} (hs : s ∈ c.dom)
    (hq : ‖s.2 2 - c.center‖ ≤ Real.exp (-1 - C)) :
    f s = 0 := by
  let t := cpowN (-1)
  have ht : 0 < t := cpowN_pos _
  have nt : ‖t‖ = Real.exp (-1) := norm_cpowN _
  have inv : ‖t⁻¹‖ = Real.exp 1 := by rw [norm_inv, nt, Real.exp_neg, inv_inv]
  let a : Spot := ((s.1.1, 0), s.2 - Pi.single 2 (s.2 2 - c.center))
  have eq : a.2 2 = c.center := by simp [a]
  have ha : a ∈ c.mid := ⟨⟨⟨hs.1.1, norm_zero.trans_lt c.w.pos⟩,
    show a.2 2 ∈ _ by rw [eq]; exact c.center_mem⟩, rfl, eq⟩
  let d := t⁻¹ • (s - a)
  have hd : d.1.1 = 0 := by simp [d, a]
  have box : d ∈ seamBox c.w.rad C := by
    refine ⟨by simp [hd, Real.exp_nonneg], le_max_of_le_left ?_, ?_⟩
    · simpa [d, a, norm_smul, inv] using
        mul_le_mul_of_nonneg_left (le_of_lt hs.1.2) (Real.exp_nonneg 1)
    · simpa [d, a, norm_smul, inv, Pi.norm_single, ← Real.exp_add, ← add_sub_assoc] using
        mul_le_mul_of_nonneg_left hq (Real.exp_nonneg 1)
  have seg : ∀ r ∈ uIcc 0 t, a + r • d ∈ c.dom := fun _ => segment ha.1 hs ht
  have e : a + t • d = s := by simp [d, ht.ne']
  rw [← e]
  exact f.regular.zero_taylor_open c.isOpen (by simp [nt]) seg
    (fun r hr _ => (hj _ (seg r hr)).bound _
      fun _ h => (List.mem_replicate.mp h).2.symm ▸ box) (flat_cds hd ha hf)

end HarmonicTransfer.InteriorSeam.Seam

end

end OAI.MathematicalPhysics.NavierStokes
