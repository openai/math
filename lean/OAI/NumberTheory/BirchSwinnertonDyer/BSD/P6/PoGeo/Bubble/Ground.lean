module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Bubble.Fill
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Bubble.Rewind

/-!
# Pullbacks over an algebraic family of points

For `Ground`, a scheme over K equipped with a parameter to the plane,
we have an algebraic pullback of a model, also seen as a topological
pullback. Fiber inclusion maps are algebraic after complex base
change and have Galois equivariance.

Then construct the two-step ramification tower:
first a filled marking cover of a root line
(in coordinates over the complex numbers); then a further root line
power pullback realized on a scheme, needed for Galois.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Set Metric Filter
open _root_.Topology Topology

namespace BSD.P6.PoGeo.Bubble

open CategoryTheory
open BSD.Common BSD.Plate BSD.Ad.Door
open scoped BSD.Common.Analytic

/-- Parameter space over the plane. Here `z` is redundant; included
for strict compatibility. -/
structure Ground (L : Latch) where
  E : Sch L.K
  p : E.PointMap L.A
  const (e) : (p.app L.σ e).comp L.plus.C = L.σ
  z : E.pt L.σ → ℂ
  var (e) : p.app L.σ e L.plus.z = z e

namespace Ground

variable {L : Latch} {Y : QP L.R} {A : QP L.K}
    (d : Ground L) (m : Model L Y A)

abbrev points := d.E.pt L.σ

def locate (e : d.points) : Plane.Base L := ⟨_, d.const e⟩

abbrev param := d.p.param L.σ

/-- Pulled-back family. -/
@[instance_reducible]
def total := m.X.space.along d.p

abbrev F := (d.total m).pt L.σ

/-- This family realizes the topological pullback. -/
def cart : Cart m d.z (d.F m) :=
  ⟨m.down d.param d.const, (m.X.space.projAlong d.p).app L.σ,
   m.down_sq _ _ d.var⟩

/-- Inclusion of an X-fiber lifts algebraically. -/
lemma algebraic (e : d.points) (q : Plane.Base L) (hq : Plane.z L q = d.z e) :
    ∃ u : m.X.space.bc q.val ⟶ (d.total m).bc L.σ,
      ∀ x : m.X.space.pt q.val,
        (d.cart m).map (u.app (.id _) x) = ⟨q, x⟩ ∧
        (d.cart m).proj (u.app (.id _) x) = e := by
  obtain rfl : q = d.locate e :=
    Plane.injective_z L (hq.trans (d.var e).symm)
  use m.X.space.fiberAlong (d.p.bc L.σ) e
  intro x
  rw [m.X.space.fiberAlong_app]
  exact ⟨rfl, rfl⟩

lemma punct_algebraic {r : L.R →+* ℂ} (hr : r.comp L.minus.C = L.σ)
    (e : d.points) (h : d.z e = r L.minus.z) :
    ∃ u : Y.space.bc r ⟶ (d.total m).bc L.σ,
      ∀ y : Y.space.pt r, u.app (.id _) y = (d.cart m).punct hr e h y := by
  obtain ⟨u, hu⟩ := d.algebraic m e (Plane.punct L r hr)
    ((Plane.z_punct L hr).trans h.symm)
  refine ⟨m.punct.hom.hom.bc r ≫ u, fun y ↦ ?_⟩
  have hw := hu (m.punct.hom.hom.app r y)
  exact (d.cart m).sq.ext (hw.1.trans ((d.cart m).map_punct ..).symm)
    (hw.2.trans ((d.cart m).proj_punct ..).symm)

lemma center_algebraic (c : d.points) (h : d.z c = 0) :
    ∃ u : A.space.bc L.σ ⟶ (d.total m).bc L.σ,
      ∀ a : A.space.pt L.σ, u.app (.id _) a = (d.cart m).center c h a := by
  obtain ⟨u, hu⟩ := d.algebraic m c (Plane.zero L)
    ((Plane.z_zero L).trans h.symm)
  refine ⟨m.center.hom.hom.bc L.σ ≫ u, fun a ↦ ?_⟩
  have hw := hu (m.center.hom.hom.app L.σ a)
  apply (d.cart m).sq.ext
  · rw [Cart.map_center, m.T_center]
    exact hw.1
  · rw [Cart.proj_center]
    exact hw.2

variable (g : ℂ →+* ℂ) (hg : g.comp L.σ = L.σ)

/-- `Model.total` is defined over K, hence gets a semilinear map. -/
def act (hg : g.comp L.σ = L.σ) : m.total → m.total :=
  (m.X.space.restrict L.plus.C).map g hg

lemma map_act (x : d.F m) :
    (d.cart m).map ((d.total m).map g hg x) = act m g hg ((d.cart m).map x) := by
  refine m.X.space.total_ext (Plane.all L)
    (Subtype.ext (d.p.naturality g hg x.1).symm) ?_
  exact (Sch.probe_map ..).trans (Sch.probe_map ..).symm

lemma proj_act (x : d.F m) :
    (d.cart m).proj ((d.total m).map g hg x) = d.E.map g hg ((d.cart m).proj x) :=
  rfl

lemma act_into {r : L.R →+* ℂ} (y : Y.space.pt r)
    (hr : r.comp L.minus.C = L.σ)
    (hr' : (g.comp r).comp L.minus.C = L.σ) :
    act m g hg (m.into hr y) = m.into hr' (Y.space.map g rfl y) :=
  congrArg (Sigma.mk _) (m.punct.hom.hom.naturality g rfl y).symm

lemma act_center (a : A.space.pt L.σ) :
    act m g hg (m.T.center a) = m.T.center (A.space.map g hg a) := by
  rw [m.T_center, m.T_center, m.center.hom.hom.naturality g hg a]
  refine m.X.space.total_ext (Plane.all L) ?_ ?_
  · exact Subtype.ext (congrArg (·.comp L.center) hg)
  · exact (Sch.probe_map ..).trans (Sch.probe_map ..).symm

lemma z_map (e : d.points) : d.z (d.E.map g hg e) = g (d.z e) := by
  rw [← d.var, ← d.p.naturality, RingHom.comp_apply, d.var]

lemma map_punct {r : L.R →+* ℂ} (y : Y.space.pt r)
    (e : d.points) (hr h hr' h') :
    (d.total m).map g hg ((d.cart m).punct hr e h y) =
      (d.cart m).punct hr' (d.E.map g hg e) h' (Y.space.map (g := g.comp r) g rfl y) := by
  apply (d.cart m).sq.ext
  · rw [d.map_act, Cart.map_punct, Cart.map_punct]
    exact act_into ..
  · rw [d.proj_act, Cart.proj_punct, Cart.proj_punct]

lemma map_center (c : d.points) (a : A.space.pt L.σ) (h h') :
    (d.total m).map g hg ((d.cart m).center c h a) =
      (d.cart m).center (d.E.map g hg c) h' (A.space.map g hg a) := by
  apply (d.cart m).sq.ext
  · rw [d.map_act, Cart.map_center, Cart.map_center, act_center]
  · rw [d.proj_act, Cart.proj_center, Cart.proj_center]

end Ground

/-! ## Two ramifications

The first root, of degree `k`, permits filling arithmetic markings.
Use the pullback model `stage` over the filling cover; compare on the
punctured cover with the pullback `prelim` on which a marking gives
a tautological section.

Then ramify further, degree `n`, to obtain a model `top` carrying a
global class (cohomology later). This last model is exhibited as
algebraic via a `Ground`.
-/

structure Ram (L : Latch) where
  k : ℕ+
  w : Fill (L.root k)

namespace Ram

variable {L : Latch} {Y : QP L.R} {A : QP L.K}
    (r : Ram L) (m : Model L Y A)

abbrev J := L.root r.k

def z (e : r.w.E) : ℂ := (r.w.z e)^(r.k : ℕ)

lemma continuous_z : Continuous r.z := r.w.continuous_z.pow _

lemma z_eq_zero (e) : r.z e = 0 ↔ r.w.z e = 0 :=
  pow_eq_zero_iff r.k.ne_zero

abbrev Stage := TopPB.Obj m.p r.z

def stage : Cart m r.z (r.Stage m) :=
  .obj m r.continuous_z

/-- Stage projection, in root variable. -/
def s (x : r.Stage m) : ℂ := r.w.z ((r.stage m).proj x)

lemma continuous_s : Continuous (r.s m) :=
  r.w.continuous_z.comp (r.stage m).sq.continuous_snd

lemma rewind : Nonempty (Rewind (r.s m)) :=
  (Rewind.of_cover (r.J.plus.isOpen_U.mem_nhds r.J.zero_mem)
      r.w.cover_proj.isCoveringMap).elim fun s ↦
    Rewind.of_pullback_pow (m.T.rewind m.covers) s (r.stage m).sq _ r.k.2 (fun _ ↦ rfl)

/-! ### Punctured pullback -/

/-- Image of a punctured point. -/
abbrev down (q : r.J.R →+* ℂ) := q.comp (L.power r.k)

lemma over_const {e q} (h : r.w.Over e q) : (r.down q).comp L.minus.C = L.σ := by
  ext a
  rw [RingHom.comp_apply, down, RingHom.comp_apply, L.power_C]
  exact DFunLike.congr_fun h.const a

lemma over_z {e q} (h : r.w.Over e q) : r.z e = r.down q L.minus.z := by
  rw [z, h.z, down, RingHom.comp_apply, L.power_z, map_pow]

abbrev param : Param L.R r.w.P := r.w.param.pre (L.power r.k)

lemma const (e) : (r.param e).comp L.minus.C = L.σ :=
  r.over_const (r.w.over_param e)

abbrev Prelim (Y : QP L.R) := Y.space.total r.param

def prelim : Cart m (fun e : r.w.P ↦ r.z e) (r.Prelim Y) :=
  ⟨m.lower _ r.const, Y.space.projTotal _, m.lower_sq _ r.const
    (fun e ↦ (r.over_z (r.w.over_param e)).symm)⟩

lemma prelim_punct (e : r.w.P) (y : Y.space.pt (r.param e)) (hr h) :
    (r.prelim m).punct hr e h y = ⟨e, y⟩ :=
  (r.prelim m).sq.ext ((r.prelim m).map_punct ..) ((r.prelim m).proj_punct ..)

def j : r.Prelim Y → r.Stage m :=
  (r.prelim m).changeBase (r.stage m) Subtype.val (fun _ ↦ rfl)

lemma j_sq :
    TopPB (r.j m) (r.prelim m).proj (r.stage m).proj Subtype.val :=
  (r.prelim m).changeBase_sq (r.stage m) _ _ continuous_subtype_val

lemma isEmbedding_j : IsEmbedding (r.j m) :=
  (r.j_sq m).isEmbedding_fst .subtypeVal

lemma range_j : range (r.j m) = {x | r.s m x ≠ 0} := by
  exact (r.j_sq m).range_fst.trans (congrArg (Set.preimage (r.stage m).proj)
    (Subtype.range_val (s := {e | r.w.z e ≠ 0})))

/-! ### Second ramification -/

variable (n : ℕ+)

def ground : Ground L where
  E := r.w.marked n
  p := ((r.w.value n).pre r.w.f).pre (L.powerA r.k)
  const e := by
    change (((r.w.ev (r.w.π n e)).comp r.w.f).comp (L.powerA r.k)).comp _ = _
    ext x
    rw [r.w.ev_base, RingHom.comp_apply, RingHom.comp_apply, L.powerA_C,
        Strip.atPoint_C]
  z := fun x ↦ r.z (r.w.π n x)
  var e := by
    change (((r.w.ev (r.w.π n e)).comp r.w.f).comp (L.powerA r.k)) _ = _
    rw [r.w.ev_base, RingHom.comp_apply, L.powerA_z, map_pow, Strip.atPoint_z]
    rfl

abbrev Last := (r.ground n).F m

def top : Cart m (r.z ∘ r.w.π n) (r.Last m n) :=
  (r.ground n).cart m

def lower : r.Last m n → r.Stage m :=
  (r.top m n).changeBase (r.stage m) (r.w.π n) (fun _ ↦ rfl)

lemma lower_sq :
    TopPB (r.lower m n) (r.top m n).proj (r.stage m).proj (r.w.π n) :=
  (r.top m n).changeBase_sq (r.stage m) _ _ (r.w.sq_ν n).continuous_fst

/-- Last projection in final variable. -/
def t (x : r.Last m n) : ℂ := r.w.ν n ((r.top m n).proj x)

lemma continuous_t : Continuous (r.t m n) :=
  continuous_subtype_val.comp ((r.w.continuous_ν n).comp (r.top m n).sq.continuous_snd)

lemma lower_pow (x : r.Last m n) :
    r.s m (r.lower m n x) = r.t m n x ^ (n : ℕ) :=
  congrArg r.w.z ((r.lower_sq m n).w x)

/-- Inclusion at any punctured point over any root parameter. -/
def restrictP (c : r.w.Points n) (q : r.J.R →+* ℂ)
    (h : r.w.Over (r.w.π n c) q) : Y.space.pt (r.down q) → r.Last m n :=
  (r.top m n).punct (r.over_const h) c (r.over_z h)

lemma continuous_restrictP (c q h) : Continuous (r.restrictP m n c q h) :=
  (r.top m n).continuous_punct ..

lemma lower_restrictP (c : r.w.Points n) (e : r.w.P) (hc : r.w.π n c = e)
    (y : Y.space.pt (r.param e)) (h) :
    r.lower m n (r.restrictP m n c (r.w.param e) h y) = r.j m ⟨e, y⟩ := by
  have h' := r.over_z (r.w.over_param e)
  let i := (r.stage m).punct (r.const e) e h'
  have hi : r.j m ⟨e, y⟩ = i y :=
    (congrArg (r.j m) (r.prelim_punct m e y (r.const e) h').symm).trans
      ((r.prelim m).changeBase_punct (r.stage m) Subtype.val (fun _ ↦ rfl) _ rfl y)
  refine Eq.trans ?_ hi.symm
  exact (r.top m n).changeBase_punct (r.stage m) (r.w.π n) (fun _ ↦ rfl) _ hc y

def Center (c : r.w.Points n) : Prop := r.w.z (r.w.π n c) = 0

def restrictC (c) (hc : r.Center n c) : A.space.pt L.σ → r.Last m n :=
  (r.top m n).center c ((r.z_eq_zero _).mpr hc)

lemma continuous_restrictC (c hc) : Continuous (r.restrictC m n c hc) :=
  (r.top m n).continuous_center ..

lemma center_map (g : ℂ →+* ℂ) (hg : g.comp L.σ = L.σ)
    (c) (hc : r.Center n c) :
    r.Center n ((r.w.marked n).map g hg c) :=
  (r.w.z_π_map n g hg c).trans ((congrArg g hc).trans (map_zero g))

lemma ev_center {c} (hc : r.Center n c) :
    (r.w.ev (r.w.π n c)).comp r.w.f = r.J.plus.atPoint r.J.zero :=
  (r.w.ev_base _).trans (congrArg _ (Subtype.ext hc))

/-- Bridge for the first root-log. -/
abbrev RootBridge (u : Tip L.U) :=
  Bridge (u.root r.k) (r.w.z ∘ r.w.π n)

lemma exists_bridge (u : Tip L.U) (c) (hc : r.Center n c) :
    ∃ d, Nonempty (r.RootBridge n u c d) := r.w.exists_bridge n _ _ hc

def descend (u : Tip L.U) {c d} (B : r.RootBridge n u c d) :
    Bridge u (r.z ∘ r.w.π n) c d :=
  B.pow u r.k (fun _ ↦ rfl)

lemma over_tip (u : Tip L.U) {c d} (B : r.RootBridge n u c d) :
    r.w.Over (r.w.π n d) (r.J.minus.atPoint (u.root r.k).base) :=
  (r.w.ev_base _).trans ((congrArg _ (Subtype.ext B.tip)).trans
    (r.J.atPoint_delete _).symm)

end Ram
end BSD.P6.PoGeo.Bubble

end OAI.NumberTheory.BirchSwinnertonDyer
