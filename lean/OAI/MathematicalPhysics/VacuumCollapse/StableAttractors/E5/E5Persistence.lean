module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.E5.Defs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSecondProduct -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SecondEPeriodCompact -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SecondERegBase -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.E5.Persistence -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.E5.Stability -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPeriod -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierRoll -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntEmbedding -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntPatch -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntTorusBridge -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobIntTorusRoll -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchyCalculus -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchyGlue -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchyPath -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchyRegularity -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchySlice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveClip -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveCoeffAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Ports -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.LinearBlock.FIRRobust -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.RestPoly

-- internal

/-!
# High persistence (V E5.3; Stow.4 and full-order tracking)

Two results (at the end of this file):

* `persists` for a single periodic cycle (regain high Cᵏ).
* `top_tracking` for an ancient chain near a smooth cycle (top order Y estimate,
  with the decay factor; here Y refers to integer Sobolev Cauchy data).

Both require high regularity on a buffer (annulus including the rim), and
transport decay through the desired integer order. The gain of regularity
mechanism is the same in both cases. We use V E5.3 with a variant cutoff
arrangement.

Proof structure (internals in namespace `Persistence`):

* `Chain.tracked`: regularity gain on the torus (from `Ancient`).
* `extend`: the quasilinear symbol for use with a cutoff.
* `Kit.upgrade`: apply to solutions on a cylinder via cutoff.
* `Reference.calibrated`: anchor at a cycle of the actual Einstein reduction.
* `tracking`: ancient case for the actual reduction.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.E5

set_option autoImplicit false

noncomputable section

-- begin internal

section
open scoped Accelerate

/-!
## Exact equation on a cutoff

Suppose `v + w` solves a quasilinear equation with symbol `q`, data
`d`. We seek an equation of the same class solved by `u = χ w`, with
parameters:

* `d`,
* the second jet `H` of the background `v`,
* the second jet (`Mask`) of the cutoff `χ`,
* a tag `T` equal to the **first** jet of `w` on the transition region
  (not needed on the core, where χ is identically 1, or the exterior).

By product rule, we have

```
J²u = χ • J²w + spill (J²χ) T.
```

This determines an additive shift `offset` such that `offset + J²u =
χ • J²(v+w)`. We have a second shift `pull` at first order, such
that `pull + J¹u = J¹(v+w)` even without a factor of χ (in the core
and transition). Now multiply the original equation by χ and write
it in terms of `offset + J²u` (second derivative inputs) and
`pull + J¹u` (lower inputs).
-/

section
namespace Persistence

open Filter Topology ER Wave SecondJet

variable {k : ℕ∞} {x : X 4} {χ : X 4 → ℝ} {w : TenF}

section

abbrev Mask := ℝ × (Fin 4 → ℝ) × (Fin 4 → Fin 4 → ℝ)
abbrev Env := Data ℝ × SecondJet × Mask × FirstJet

def mask (χ : X 4 → ℝ) (x : X 4) : Mask :=
  (χ x, fun i => pd i χ x, fun i j => pds [i, j] χ x)

def Mask.cross (m : Mask) (T : FirstJet) (i j : Fin 4) : Ten ℝ :=
  m.2.2 i j • T none + m.2.1 j • T (some i) + m.2.1 i • T (some j)

def Mask.spill (m : Mask) (T : FirstJet) : SecondJet :=
  (Slot.make (fun i => i.elim 0 (fun j => m.2.1 j • T none))
    (fun i => m.cross T i.succ), m.cross T 0 0)

namespace Env
def m (e : Env) := e.2.2.1
def factor (e : Env) := e.m.1
def offset (e : Env) := e.factor • e.2.1 - e.m.spill e.2.2.2
def pull (e : Env) := (1-e.factor) • (e.2.1.lo + e.2.2.2) + e.offset.lo

end Env

abbrev Sym := QSym IdS (Data ℝ)

def lead (q : Sym) (e : Env) (z : Ten ℝ) :=
  q.wp (e.1, e.pull none + z)

def extend (q : Sym) : QSym IdS Env where
  wp z := lead q z.1 z.2
  low z := (lead q z.1 (z.2 none)).rhs z.1.offset.1 +
    z.1.factor • q.low (z.1.1, z.1.pull + z.2) - z.1.offset.2

end

/-! ### Mask identities -/

theorem mask_ca (h : CAt (k+2) χ x) : CAt k (mask χ) x :=
  (h.lower le_self_add).prodMk ((CAt.pi_iff.mpr fun i => h.pd i (by gcongr; decide)).prodMk
    (CAt.pi_iff.mpr fun i => CAt.pi_iff.mpr fun j => h.pds _ le_rfl))

theorem mask_const {c} (h : χ =ᶠ[𝓝 x] fun _ => c) :
    mask χ x = (c, 0) :=
  Prod.ext h.eq_of_nhds (Prod.ext
    (funext fun i => (pd_congr i h).trans (pd_const ..))
    (funext fun i => funext fun j =>
      (pds_congr _ h).trans (pds_const_of_ne_nil _ (by simp) _)))

theorem spill_const (c : ℝ) (T) : Mask.spill (c, 0) T = 0 := by
  have hz (i j) : Mask.cross (c, 0) T i j = 0 := by simp [Mask.cross]
  refine Prod.ext (funext ?_) (hz _ _)
  rintro ⟨(_ | i) | ⟨i, j⟩, a⟩
  · rfl
  · exact congrFun (zero_smul ℝ (T none)) a
  · exact congrFun (hz i.succ j) a

theorem spill_product (hc : CAt 2 χ x) (hw : CAt 2 w x) :
    atPoint (fun y => χ y • w y) x =
      (mask χ x).spill (atPoint w x).lo + χ x • atPoint w x := by
  have hh (i j) :
      pds [i, j] (fun y => χ y • w y) x =
        (mask χ x).cross (atPoint w x).lo i j + χ x • pds [i, j] w x :=
    pd_pd_smul i j hc hw
  refine Prod.ext (funext ?_) (hh 0 0)
  rintro ⟨(_ | i) | ⟨i, j⟩, a⟩
  · exact congrFun (zero_add (χ x • w x)).symm a
  · exact congrFun (pd_smul i (hc.diff (by decide)) (hw.diff (by decide))) a
  · exact congrFun (hh i.succ j) a

/-! ### Symbol on jet space -/

variable {e : Env} {q : Sym} {U G : SecondJet}

theorem formula (q : Sym) (e : Env) (v : Slots) :
    (extend q).rhs e v =
      (lead q e (Slot.lower v none)).rhs (e.offset.1 + v) +
      e.factor • q.low (e.1, e.pull + Slot.lower v) - e.offset.2 := by
  rw [WP.rhs_add, add_comm ((lead q e _).rhs _), add_assoc, add_sub_assoc]
  rfl

theorem rhs_edge (q : Sym) (he : e.m = 0) :
    (extend q).rhs e 0 = 0 := by
  have hz : e.m = (0, 0) := he
  have h : e.offset = 0 := by simp [Env.offset, Env.factor, hz, spill_const]
  have z (p : WP) : p.rhs (0 : Slots) = 0 := by
    have hh := p.rhs_add (0 : Slots) 0
    rw [add_zero] at hh
    exact left_eq_add.mp hh
  simp [formula, h, Env.factor, he, z]

theorem rhs_acc (h : q.rhs e.1 G.1 = G.2)
    (h₂ : e.offset + U = e.factor • G)
    (h₁ : e.pull + U.lo = G.lo) :
    (extend q).rhs e U.1 = U.2 := by
  have v : e.offset.1 + U.1 = e.factor • G.1 := congrArg Prod.fst h₂
  have lo : e.pull + Slot.lower U.1 = Slot.lower G.1 := h₁
  have p : lead q e (Slot.lower U.1 none) = q.wp (e.1, Slot.lower G.1 none) := by rw [← lo]; rfl
  rw [formula, p, lo, v, WP.rhs_smul, ← smul_add, ← QSym.rhs, h,
    sub_eq_iff_eq_add, add_comm]
  exact congrArg Prod.snd h₂.symm

theorem rhs_transition {W : SecondJet}
    (h : q.rhs e.1 (e.2.1 + W).1 = (e.2.1 + W).2)
    (ht : e.2.2.2 = W.lo)
    (hp : U = e.m.spill W.lo + e.factor • W) :
    (extend q).rhs e U.1 = U.2 := by
  have h₂ : e.offset + U = e.factor • (e.2.1 + W) := by
    rw [Env.offset, ht, hp, smul_add, ← add_assoc, sub_add_cancel]
  have he : e.offset.lo + U.lo = e.factor • (e.2.1.lo + W.lo) :=
    congrArg SecondJet.lo h₂
  apply rhs_acc h h₂
  rw [Env.pull, ht, add_assoc, he, ← add_smul, sub_add_cancel, one_smul]
  rfl

section Core
variable (hc : e.m = (1, 0))
include hc

theorem pull_core : e.pull = e.2.1.lo := by
  simp [Env.pull, Env.offset, Env.factor, hc, spill_const]

theorem rhs_core (q : Sym) (v : Slots) :
    (extend q).rhs e v = q.rhs e.1 (e.2.1.1 + v) - e.2.1.2 := by
  rw [formula, lead, pull_core hc]
  have h : e.factor = 1 := congrArg Prod.fst hc
  have g : e.offset = e.2.1 := by simp [Env.offset, h, hc, spill_const]
  rw [h, g, one_smul]; rfl

theorem coeff_core (q : Sym) (v : Slots) :
    (extend q).coeff e v = q.coeff e.1 (e.2.1.1 + v) := by
  unfold QSym.coeff
  apply Prod.ext
  · change lead q e _ = _
    rw [lead, pull_core hc]; rfl
  · rw [funext (rhs_core hc q)]
    simp only [pd, fderiv_sub_const, fderiv_comp_add_left]

end Core

/-! ### Symbol growth -/

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem spill_poly {m : E → Mask} {T : E → FirstJet}
    (hm : GPoly m) (ht : GPoly T) : GPoly (fun y => (m y).spill (T y)) := by
  have hi i := hm.snd.fst.apply i
  have h i j : GPoly (fun y => (m y).cross (T y) i j) :=
    ((((hm.snd.snd.apply i).apply j).smul (ht.apply none)).add
      ((hi j).smul (ht.apply (some i)))).add ((hi i).smul (ht.apply (some j)))
  refine GPoly.prodMk (GPoly.pi ?_) (h 0 0)
  rintro ⟨(_ | i) | ⟨i, j⟩, a⟩
  · exact GPoly.const 0
  · exact ((hi i).smul (ht.apply none)).apply a
  · exact (h i.succ j).apply a

theorem wp_rhs_poly {p : E → WP} {f : E → Slots}
    (hp : GPoly p) (hf : GPoly f) : GPoly (fun y => (p y).rhs (f y)) := by
  have h i j : GPoly (fun y => Slot.hess (f y) i j) :=
    GPoly.pi fun a => hf.apply (.inr (i, j), a)
  exact .add
    (.sum fun i => .sum fun j => ((hp.fst.apply i).apply j).smul (h i j.succ))
    (.sum fun i => .smul (.mul (.const 2) (hp.snd.apply i)) (h i 0))

theorem lo_poly {f : E → SecondJet} (hf : GPoly f) : GPoly (fun y => (f y).lo) :=
  .pi fun i => .pi fun a => hf.fst.apply (.inl i, a)

variable {e : E → Env} (he : GPoly e)
include he

theorem off_poly : GPoly (fun y => (e y).offset) :=
  (he.snd.snd.fst.fst.smul he.snd.fst).sub (spill_poly he.snd.snd.fst he.snd.snd.snd)

theorem pull_poly : GPoly (fun y => (e y).pull) :=
  .add (.smul (.sub (.const 1) he.snd.snd.fst.fst)
    ((lo_poly he.snd.fst).add he.snd.snd.snd)) (lo_poly (off_poly he))

theorem lead_poly {z : E → Ten ℝ} (hz : GPoly z)
    (hq : q.Nice) : GPoly (fun y => lead q (e y) (z y)) :=
  .comp hq.wp (he.fst.prodMk (((pull_poly he).apply none).add hz))
end

theorem extend_nice (hq : q.Nice) : (extend q).Nice := by
  refine QSym.nice_of_poly (lead_poly GPoly.id.fst GPoly.id.snd hq) ?_
  have h := GPoly.id (E := Env × FirstJet)
  have o := off_poly h.fst
  exact ((wp_rhs_poly (lead_poly h.fst (h.snd.apply none) hq) o.fst).add
    (h.fst.snd.snd.fst.fst.smul
      (GPoly.comp hq.low (h.fst.fst.prodMk ((pull_poly h.fst).add h.snd))))).sub o.snd

end Persistence
end

/-!
## Cutoff and tagging

For a solution in shifted form `w = field − background` on the
cylinder, build a tape (cutoff solution on the torus), using the extended
symbol. `Kit` packages the choices made once per persistence argument:
symbol, background second jets `H`, and four tapers ψ, χ, β, φ (in
increasing order). We use χ for the actual cutoff, φ to extend the domain
by moving points (`pull`). The tag is the first jet of `(β−ψ) pull w`.

Here we handle the classical parts: exact solution and limiting
linearization on the tape. High (slice) estimates separately.
-/

section
namespace Persistence

open Filter Topology Set ER Wave Torus SecondJet
open Cyl

abbrev region (R : ℝ) (I : Set ℝ) := {x : X 4 | x 0 ∈ I ∧ rad x ≤ R}

/-- Four cutoffs in the buffer, the clipped symbol and background second jet. -/
structure Kit (r R : ℝ) where
  b : ℝ
  c : ℝ
  d : ℝ
  ψ : Taper r b
  χ : Taper b c
  β : Taper c d
  φ : Taper d R
  q : Sym
  nice : q.Nice
  good (x) : (q.wp x).Good
  H : X 4 → SecondJet

/-- Inputs to record: the frozen data and the field (after
subtracting background). The `Kit` turns these into an environment `e`
and a solution `u`. -/
structure Tape where
  D : X 4 → Data ℝ
  w : TenF

namespace Kit

variable {r R l h : ℝ} (K : Kit r R) {p : Tape} {x : X 4} {I : Set ℝ} {k : ℕ∞}
  {E : Type}

/-- Well-formedness of a tape, including that it solves the clipped equation. -/
structure Fits (I : Set ℝ) (p : Tape) : Prop where
  field : COn 300 p.w (region R I)
  data : COn 300 p.D (region R I)
  bg : COn 300 K.H (region R I)
  solves : ∀ y ∈ region R I,
    let G := K.H y + atPoint p.w y
    K.q.rhs (p.D y) G.1 = G.2

structure Repeats (L : ℝ) (p : Tape) : Prop where
  field : Cyl.Periodic p.w L
  data : Cyl.Periodic p.D L
  bg : Cyl.Periodic K.H L

def pull (f : X 4 → E) := f ∘ K.φ.move

def u (p : Tape) (x : X 4) := K.χ.gain x • K.pull p.w x

def shell (C : Taper l h) (p : Tape) (x : X 4) :=
  (C.gain x - K.ψ.gain x) • K.pull p.w x

def tag (p : Tape) (x : X 4) := (atPoint (K.shell K.β p) x).lo

def e (p : Tape) (x : X 4) : Env :=
  (K.pull p.D x, K.pull K.H x, mask K.χ.gain x, K.tag p x)

def L (p : Tape) : LinearEq IdS :=
  ((extend K.q).rebase (K.e p)).linear (K.u p)

theorem L_app (p x) :
    K.L p x = (extend K.q).coeff (K.e p x) (atPoint (K.u p) x).1 := by
  rw [SecondJet.fst]; rfl

theorem bc : K.b < K.c := K.χ.sep.2
theorem cd : K.c < K.d := K.β.sep.2
theorem dR : K.d < R := K.φ.sep.2
theorem bd : K.b < K.d := K.bc.trans K.cd
theorem bR : K.b < R := K.bd.trans K.dR
theorem cR : K.c < R := K.cd.trans K.dR

theorem move_in (hx : x ∈ Wave.slab I) : K.φ.move x ∈ region R I :=
  ⟨K.φ.move_time x ▸ hx, K.φ.moved x⟩

variable {K} in
theorem Fits.mono (hp : K.Fits I p) {J} (h : J ⊆ I) : K.Fits J p :=
  let g : region R J ⊆ region R I := fun _ hy => ⟨h hy.1, hy.2⟩
  ⟨fun _ hy => hp.field _ (g hy), fun _ hy => hp.data _ (g hy), fun _ hy => hp.bg _ (g hy),
   fun _ hy => hp.solves _ (g hy)⟩

/-! ### Translations -/

variable {s : X 4}

theorem pds_per [NormedAddCommGroup E] [NormedSpace ℝ E] {f : X 4 → E}
    (hf : Function.Periodic f s) (w) : Function.Periodic (pds w f) s := by
  have he := pds_translate w s f
  rw [funext hf] at he
  exact congrFun he.symm

theorem at_per {f : TenF} (hf : Function.Periodic f s) :
    Function.Periodic (atPoint f) s :=
  fun x => Prod.ext (funext fun _ => congrFun (pds_per hf _ x) _) (pds_per hf _ x)

structure Period (p : Tape) (s : X 4) : Prop where
  field : Function.Periodic (K.u p) s
  env : Function.Periodic (K.e p) s

theorem period (hw : Function.Periodic (K.pull p.w) s)
    (hd : Function.Periodic (K.pull p.D) s) (hv : Function.Periodic (K.pull K.H) s)
    (hc : ∀ {l h} (C : Taper l h), Function.Periodic C.gain s) : K.Period p s := by
  have hs : Function.Periodic (K.shell K.β p) s := fun y => by
    rw [shell, shell, hc K.β y, hc K.ψ y, hw y]
  have hm : Function.Periodic (mask K.χ.gain) s := fun y =>
    Prod.ext (hc K.χ y) (Prod.ext (funext fun i => pds_per (hc K.χ) [i] y)
      (funext fun i => funext fun j => pds_per (hc K.χ) [i, j] y))
  exact ⟨fun y => by rw [u, u, hc K.χ y, hw y],
         fun y => by rw [e, e, tag, tag, hd y, hv y, hm y, at_per hs y]⟩

theorem pull_hop (f : X 4 → E) (x m) : K.pull f (hop x m) = K.pull f x :=
  congrArg f (K.φ.move_hop x m)

theorem spatial (p m) : K.Period p (X.cons 0 (step m)) :=
  K.period (fun y => K.pull_hop _ y m) (fun y => K.pull_hop _ y m)
    (fun y => K.pull_hop _ y m) (fun C y => C.gain_hop y m)

theorem pull_time {a : ℝ} {f : X 4 → E} (h : Cyl.Periodic f a) : Cyl.Periodic (K.pull f) a :=
  fun y => (congrArg f (K.φ.move_shift y _)).trans (h _)

theorem time {a : ℝ} (hp : K.Repeats a p) : K.Period p (X.cons a 0) :=
  K.period (K.pull_time hp.field) (K.pull_time hp.data) (K.pull_time hp.bg)
    fun C y => C.gain_time y _

variable {K} in
theorem Period.lin (hp : K.Period p s) : Function.Periodic (K.L p) s :=
  fun y => by rw [L_app, L_app, at_per hp.field y, hp.env y]

theorem per_u (p t) : Per (slice (K.u p) t) :=
  per_hop fun y _ m => (K.spatial p m).field y

theorem per_e (p t) : Per (slice (K.e p) t) :=
  per_hop fun y _ m => (K.spatial p m).env y

/-! ### Triple zone -/

theorem pulled (f : X 4 → E) (hb : rad x ≤ K.d) :
    K.pull f =ᶠ[𝓝 x] f :=
  (K.φ.move_id hb).mono fun _ hy => congrArg f hy

theorem core (p) (hb : rad x ≤ K.b) :
    K.u p =ᶠ[𝓝 x] p.w := by
  filter_upwards [K.χ.gain_one hb, K.pulled p.w (hb.trans K.bd.le)] with y hy hy'
  rw [u, hy, one_smul, hy']

theorem at_congr {f g : TenF} (he : f =ᶠ[𝓝 x] g) : atPoint f x = atPoint g x :=
  Prod.ext (funext fun _ => congrFun (pds_congr _ he) _) (pds_congr _ he)

theorem env_phys (p) (hd : rad x ≤ K.d) :
    K.e p x = (p.D x, K.H x, mask K.χ.gain x, K.tag p x) := by
  rw [e, (K.pulled _ hd).eq_of_nhds, (K.pulled _ hd).eq_of_nhds]

theorem lin_core (p) (hb : rad x ≤ K.b) :
    K.L p x = K.q.coeff (p.D x) (K.H x + atPoint p.w x).1 := by
  rw [L_app, env_phys _ _ (hb.trans K.bd.le),
    mask_const (K.χ.gain_one hb), coeff_core rfl, at_congr (K.core p hb)]
  rfl

theorem tag_phys (p) (hb : K.b ≤ rad x) (hc : rad x ≤ K.c) :
    K.tag p x = (atPoint p.w x).lo := by
  have h : K.shell K.β p =ᶠ[𝓝 x] p.w := by
    filter_upwards [K.β.gain_one hc, K.ψ.gain_zero (K.χ.big.cube hc) hb,
      K.pulled p.w (hc.trans K.cd.le)] with y hy hz hy'
    rw [shell, hy, hz, sub_zero, one_smul, hy']
  rw [tag, at_congr h]

theorem exact_cube (hp : K.Fits I p) (hx : x ∈ Wave.slab I) (hy : x.tail ∈ cube 3) :
    (extend K.q).rhs (K.e p x) (atPoint (K.u p) x).1 = (atPoint (K.u p) x).2 := by
  rcases le_total K.c (rad x) with hc | hc
  · have h := K.χ.gain_zero hy hc
    have hz : K.u p =ᶠ[𝓝 x] 0 := h.mono fun _ hh => by rw [u, hh, zero_smul]; rfl
    rw [at_congr hz, SecondJet.zero]
    exact rhs_edge K.q (mask_const h)
  have hd := hc.trans K.cd.le
  have h : x ∈ region R I := ⟨hx, hc.trans K.cR.le⟩
  rw [K.env_phys p hd]
  rcases le_total (rad x) K.b with hb | hb
  · rw [mask_const (K.χ.gain_one hb), rhs_core rfl, at_congr (K.core p hb),
      sub_eq_iff_eq_add, add_comm (atPoint p.w x).2]
    exact hp.solves x h
  · have hg : K.u p =ᶠ[𝓝 x] fun y => K.χ.gain y • p.w y :=
      (K.pulled p.w hd).mono fun _ e => by rw [u, e]
    refine rhs_transition (W := atPoint p.w x) (hp.solves x h) (K.tag_phys p hb hc) ?_
    rw [at_congr hg]
    exact spill_product K.χ.gain_cAt ((hp.field x h).lower (by decide))

theorem exact_eq (hp : K.Fits I p) (hx : x ∈ Wave.slab I) :
    (extend K.q).rhs (K.e p x) (atPoint (K.u p) x).1 = (atPoint (K.u p) x).2 := by
  obtain ⟨m, hm⟩ := hop_cube x
  rw [← at_per (K.spatial p m).field x, ← (K.spatial p m).env x]
  exact K.exact_cube hp (hop_slab hx m) hm

/-! ### Smoothness -/

section
variable [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem pull_reg {f : X 4 → E} (hf : COn k f (region R I)) :
    COn k (K.pull f) (Wave.slab I) :=
  fun _ hy => (hf _ (K.move_in hy)).comp _ K.φ.move_cAt

theorem pull_cv {f : ℋ (X 4 → E)} {g : X 4 → E}
    (hf : JetsCv k (region R I) f g) :
    JetsCv k (Wave.slab I) (K.pull f) (K.pull g) := by
  intro y hy z hz cv
  have hm := CvJet.fixed (K.φ.move_cAt (k := k)) cv
  exact (hf (K.φ.move y) (hy.mono (K.move_in ·)) _ (K.move_in hz) hm.val).comp hm
end

theorem u_reg (hp : K.Fits I p) : COn 300 (K.u p) (Wave.slab I) :=
  fun y hy => K.χ.gain_cAt.smul (K.pull_reg hp.field y hy)

theorem solves {a b : ℝ} (hab : a < b) (hp : K.Fits (Icc a b) p) :
    QSol 300 (Icc a b) ((extend K.q).rebase (K.e p)) 0 (K.u p) := by
  refine ⟨(K.u_reg hp).lower (by decide), fun y hy => ?_,
    yPath_ydata hab (by decide) (K.u_reg hp) (fun t _ => K.per_u p t)⟩
  have he := K.exact_eq hp hy
  rw [SecondJet.fst] at he
  rw [Pi.zero_apply, add_zero, QSym.acc, ← QSym.rhs_slots]
  exact he.symm

theorem shell_reg (hp : K.Fits I p) (C : Taper l h) :
    COn 300 (K.shell C p) (Wave.slab I) :=
  fun y hy => (C.gain_cAt.sub K.ψ.gain_cAt).smul (K.pull_reg hp.field y hy)

theorem lin_cv {P : ℋ Tape} (hp : K.Fits I p)
    (hd : JetsCv 300 (region R I) P.D p.D)
    (hw : JetsCv 300 (region R I) P.w p.w) :
    JetsCv 100 (Wave.slab I) (K.L P) (K.L p) := by
  intro y hy z hz cv
  have pw := K.pull_cv hw y hy z hz cv
  have gd := K.pull_cv hd y hy z hz cv
  have ua : CvJet 300 (K.u P) y (K.u p) z :=
    (CvJet.fixed K.χ.gain_cAt cv).smul pw
  have sh : CvJet 300 (K.shell K.β P) y (K.shell K.β p) z :=
    (CvJet.fixed (K.β.gain_cAt.sub K.ψ.gain_cAt) cv).smul pw
  have tg : CvJet 100 (K.tag P) y (K.tag p) z :=
    (SecondJet.at_cv (sh.lower (by decide))).smooth (lo_cAt contDiffAt_id)
  have bg := ((K.pull_reg hp.bg z hz).lower (show (100 : ℕ∞) ≤ 300 by decide))
  have en : CvJet 100 (K.e P) y (K.e p) z :=
    (gd.lower (by decide)).prodMk ((CvJet.fixed bg cv).prodMk
      ((CvJet.fixed (mask_ca K.χ.gain_cAt) cv).prodMk tg))
  have slots := (SecondJet.at_cv (k := 100) (ua.lower (by decide))).fst
  simp only [SecondJet.fst] at slots
  exact (en.prodMk slots).smooth ((((extend_nice K.nice).reg _ _).of_le le_top).coeff)

theorem backdrop (hp : K.Fits I p) : (K.L p).Backdrop 100 I where
  reg y hy :=
    (K.lin_cv (P := p) hp
      (fun _ _ z hz => CvJet.fixed (hp.data z hz))
      (fun _ _ z hz => CvJet.fixed (hp.field z hz))
      y (Ev.all hy) y hy cv_const).reg
  per _ _ := per_hop fun y _ m => (K.spatial p m).lin y
  good _ _ := K.good _

end Persistence.Kit
end

/-!
## Using collar regularity

Sharp spatial bounds on slices of the tape. Need to exploit the support
of the errors; we don't yet know that the field is regular to high order
in the core.

* `shell_data`: high data bounds for arbitrary shell cutoffs.
* `tag_bd`: hence high tag bound (the first jet).
* `loc`: localization of the tape to the core modulo a high-order term.
* `recover`: passing back out to the ball.
-/

section
namespace Persistence

open Set Filter Topology ER Wave Torus
open Cyl
open Cyl.Stow

variable {n : ℕ} {r R l h : ℝ} {I : Set ℝ} {D : Set (X 3)} {σ : ℋ ℝ}

/-! ### Cut and periodize -/

namespace Kit

variable (K : Kit r R)

def move (y : X 3) := (K.φ.move (X.cons 0 y)).tail

theorem move_mem (y) : K.move y ∈ ball R := K.φ.moved _

theorem move_cons (t y) : K.φ.move (X.cons t y) = X.cons t (K.move y) := by
  simp [move, Taper.move]

def window (F : X 3 → ℝ) (f : X 3 → Ten ℝ) (y) := F y • f (K.move y)

section
variable {p : Tape} {t : ℝ}

theorem data_win (hp : K.Fits I p) (ht : t ∈ I)
    (F : X 3 → ℝ) {v : TenF} (hv : COn 300 v (Wave.slab I))
    (he : ∀ x, v x = F x.tail • K.pull p.w x) :
    ydata v t = (K.window F (ydata p.w t).1, K.window F (ydata p.w t).2) := by
  have e (s y) : slice v s y = F y • slice p.w s (K.move y) := by
    simp only [slice, he, pull, Function.comp_apply, X.tail_cons, K.move_cons]
  refine Prod.ext (funext (e t)) (funext fun y => ?_)
  have hw := hp.field (X.cons t (K.move y)) ⟨ht, by rw [rad_cons]; exact K.move_mem y⟩
  apply (hasDerivAt_slice ((hv (X.cons t y) ht).diff (by decide))).unique
  simp_rw [e]
  exact (hasDerivAt_slice (hw.diff (by decide))).const_smul (F y)

theorem data_u (hp : K.Fits I p) (ht : t ∈ I) :
    let F := roll K.χ.χ
    ydata (K.u p) t = (K.window F (ydata p.w t).1, K.window F (ydata p.w t).2) :=
  K.data_win hp ht _ (K.u_reg hp) (fun _ => rfl)

theorem data_shell (hp : K.Fits I p) (ht : t ∈ I) (C : Taper l h) :
    let F := roll C.χ - roll K.ψ.χ
    ydata (K.shell C p) t = (K.window F (ydata p.w t).1, K.window F (ydata p.w t).2) :=
  K.data_win hp ht _ (K.shell_reg hp C) (fun _ => rfl)

theorem seam {p' : Tape} {t'}
    (hp : K.Fits I p) (ht : t ∈ I) (hp' : K.Fits I p') (ht' : t' ∈ I)
    (he : PairOn (ball R) (ydata p.w t) (ydata p'.w t')) :
    ydata (K.u p) t = ydata (K.u p') t' := by
  rw [K.data_u hp ht, K.data_u hp' ht']
  exact Prod.ext (funext fun y => congrArg (_ • ·) (he.1 (K.move_mem y)))
    (funext fun y => congrArg (_ • ·) (he.2 (K.move_mem y)))

theorem exterior (hp : K.Fits I p) (ht : t ∈ I) :
    PairOn (outside (ball K.b)) (ydata (K.u p) t) (ydata (K.shell K.χ p) t) := by
  have hs : Function.support K.ψ.χ ⊆ interior (ball K.b) :=
    interior_maximal K.ψ.support (K.ψ.smooth (k := 0)).continuous.isOpen_support
  have hz {y} (hy : y ∈ outside (ball K.b)) : roll K.ψ.χ y = 0 :=
    by_contra fun hn => hy (orbit_mono hs (support_roll _ hn))
  rw [K.data_u hp ht, K.data_shell hp ht]
  constructor <;> intro y hy <;> simp only [window, Pi.sub_apply, hz hy, sub_zero]

end

theorem support (C : Taper l h) (hl : r ≤ l) (hh : h ≤ K.d) :
    tsupport (C.χ - K.ψ.χ) ⊆ {y | r < len y ∧ len y < K.d} := by
  intro y hy
  constructor
  · refine lt_of_not_ge fun ge => notMem_tsupport_iff_eventuallyEq.mpr ?_ hy
    filter_upwards [C.core (ge.trans hl), K.ψ.core ge] with z h₁ h₂
    rw [Pi.sub_apply, h₁, h₂, sub_self, Pi.zero_apply]
  · refine lt_of_not_ge fun ge => notMem_tsupport_iff_eventuallyEq.mpr ?_ hy
    filter_upwards [C.edge (hh.trans ge), K.ψ.edge (K.bd.le.trans ge)] with z h₁ h₂
    rw [Pi.sub_apply, h₁, h₂, sub_self, Pi.zero_apply]

theorem roll_window (C : Taper l h) (hl : r ≤ l) (hh : h ≤ K.d) (f : X 3 → Ten ℝ) :
    roll (fun z => (C.χ - K.ψ.χ) z • f z) = K.window (roll C.χ - roll K.ψ.χ) f := by
  let φ := C.χ - K.ψ.χ
  have sp := K.support C hl hh
  -- Enough to check on the cube by periodicity.
  have wp : Per (K.window (roll C.χ - roll K.ψ.χ) f) := by
    intro y m
    simp only [window, Pi.sub_apply, per_roll _ y m, move, Taper.move, X.tail_cons]
  funext y₀
  obtain ⟨m, hm⟩ := (existsUnique_cube y₀).exists
  rw [← per_roll _ y₀ m, ← wp y₀ m]
  generalize y₀ + step m = y at hm ⊢
  -- Tapers roll without aliasing; move is the identity on the support of the window.
  have s : Function.support (fun z => φ z • f z) ⊆ cube 3 :=
    fun z hz => K.φ.small.cube
      ((sp <| tsupport_smul_subset_left _ _ (subset_tsupport _ hz)).2.le)
  rw [window, Pi.sub_apply, roll_eqOn_cube s hm,
    roll_eqOn_cube (C.support.trans C.big.cube) hm,
    roll_eqOn_cube (K.ψ.support.trans K.ψ.big.cube) hm]
  change φ y • f y = φ y • f (K.move y)
  by_cases hz : φ y = 0
  · simp [hz]
  have hd : rad (X.cons 0 y) ≤ K.d := by
    rw [rad_cons]
    exact (sp (subset_tsupport _ hz)).2.le
  rw [move, (K.φ.move_id hd).eq_of_nhds, X.tail_cons]

theorem window_bd (C : Taper l h) (hl : r ≤ l) (hh : h ≤ K.d)
    {f : ℋ (X 3 → Ten ℝ)} (hf : HDom n f (ann r R) σ) :
    TDom n (K.window (roll C.χ - roll K.ψ.χ) f) σ := by
  let φ := C.χ - K.ψ.χ
  have sp := K.support C hl hh
  have hs : tsupport φ ⊆ interior (ann r R) :=
    fun y hy => interior_maximal (t := len ⁻¹' Ioo r R) (s := ann r R)
      (fun _ hz => ⟨hz.1.le, hz.2.le⟩) (isOpen_Ioo.preimage continuous_len)
      ⟨(sp hy).1, (sp hy).2.trans K.dR⟩
  obtain ⟨B, -, hb⟩ := roll_cutoff_bound (Ten ℝ) (n := n) (C.smooth.sub K.ψ.smooth)
    (C.compact.sub K.ψ.compact) hs
  refine hf.map_const (C := B) ?_
  evt []
  intro hf
  rw [← K.roll_window C hl hh]
  have h := hb hf
  exact ⟨h.1, h.2⟩

variable {p : ℋ Tape} {t : ℋ ℝ}

theorem shell_data (C : Taper l h) (hl : r ≤ l) (hh : h ≤ K.d)
    (hp : Ev (K.Fits I p)) (ht : Ev (t ∈ I))
    (hc : YDom n (ydata p.w t) (ann r R) σ) :
    DataBd n (ydata (K.shell C p) t) σ := by
  have he := (hp.and ht).mono fun h => (K.data_shell h.1 h.2 C).symm
  exact ⟨(K.window_bd C hl hh hc.1).congr (he.mono (congrArg Prod.fst)),
    (K.window_bd C hl hh hc.2).congr (he.mono (congrArg Prod.snd))⟩

/-! ### Tag and core -/

theorem tag_bd (hn : 3 ≤ n) (hp : Ev (K.Fits I p)) (ht : Ev (t ∈ I))
    (hc : YDom n (ydata p.w t) (ann r R) σ) :
    TDom (n-1 : ℕ) (slice (K.tag p) t) σ := by
  let y : ℋ (YData (Ten ℝ)) := ydata (K.shell K.β p) t
  have hy : DataBd n y σ :=
    K.shell_data K.β (K.ψ.sep.2.trans K.bc).le le_rfl hp ht hc
  have hd : ordinary.Dom (ynorm n y) σ := by
    refine (hy.1.tNorm.add hy.2.tNorm).mono_left ?_
    evt []
    rw [Real.norm_of_nonneg (ynorm_nonneg ..)]
    refine le_trans ?_ (le_abs_self _)
    exact max_le (le_add_of_nonneg_right (hnorm_nonneg ..))
      (le_add_of_nonneg_left (hnorm_nonneg ..))
  have hj := (RDom.tOfBd (hy.has.mono fun h => h.jet_bd hn)).trans (hd.const_mul _)
  refine hj.congr ?_
  evt [hp, ht]
  funext z
  have hw := K.shell_reg hp K.β (X.cons t z) ht
  rw [slice, tag, SecondJet.lo_atPoint]
  exact jet_ydata (hw.diff (by decide))

theorem loc (hp : Ev (K.Fits I p)) (ht : Ev (t ∈ I))
    (hc : YDom n (ydata p.w t) (ann r R) σ) :
    Trimmed (ball K.b) n (ydata (K.u p) t) σ :=
  ⟨_, K.shell_data K.χ K.ψ.sep.2.le K.cd.le hp ht hc,
    (hp.and ht).mono fun h => K.exterior h.1 h.2⟩

/-! ### Recovery -/

theorem read {f : ℋ (X 3 → Ten ℝ)} (hf : TDom n f σ) (b) :
    HDom n f (ball b) σ := by
  refine hf.map_const (C := Module.finrank ℝ (Ten ℝ) * readCost 3 n b) ?_
  evt []
  intro h
  change Has _ _ at h
  exact ⟨h.hOn (ball_compact _).isBounded, h.bd.hNorm_le fun y hy =>
    mem_closedBall_zero_iff.mpr ((norm_le_len y).trans hy)⟩

theorem stitch {f : ℋ (X 3 → Ten ℝ)} (hb : HDom n f (ball K.b) σ)
    (hr : HDom n f (ann r R) σ) :
    HDom n f (ball R) σ := by
  have s : interior (ball R) ⊆ interior (ball K.b) ∪ interior (ann r R) := by
    rw [ann, show {x : X 3 | len x ∈ Icc r R} = {x | r ≤ len x} ∩ ball R by rfl,
      interior_inter]
    intro y hy
    rcases lt_or_ge (len y) K.b with lt | ge
    · exact Or.inl (mem_interior_iff_mem_nhds.mpr
        (continuous_len.continuousAt.eventually (ge_mem_nhds lt)))
    · exact Or.inr ⟨mem_interior_iff_mem_nhds.mpr
        (continuous_len.continuousAt.eventually (le_mem_nhds (K.ψ.sep.2.trans_le ge))), hy⟩
  refine (RDom.of_bd ?_).trans (hb.hNormDom.add hr.hNormDom)
  have cover : ball R ⊆ ball K.b ∪ ann r R := fun y hy =>
    (le_total (len y) K.b).imp id (fun ge => ⟨K.ψ.sep.2.le.trans ge, hy⟩)
  evt [hb.hHas, hr.hHas] with hb hr
  have hc := (hb.2.union_of_isClosed hr.2 (ball_compact _).isClosed
    (isClosed_Icc.preimage continuous_len)).mono cover
  exact ⟨⟨memH_cover₂ s hb.mem hr.mem, hc⟩, hNorm_cover₂ s hb.mem hr.mem⟩

theorem recover (hc : YDom n (ydata p.w t) (ann r R) σ)
    (hu : DataBd n (ydata (K.u p) t) σ) :
    YDom n (ydata p.w t) (ball R) σ := by
  refine ⟨K.stitch ((read hu.1 _).hEq ?_) hc.1, K.stitch ((read hu.2 _).hEq ?_) hc.2⟩
  · exact Ev.all fun [_] {y} hy =>
      (K.core p (show rad (X.cons t y) ≤ _ from rad_cons t y ▸ hy)).eq_of_nhds
  · exact Ev.all fun [_] {y} hy => pd_congr _ (K.core p (rad_cons t y ▸ hy))

/-! ### Classical tag regularity -/

theorem shell_reg_cube {k : ℕ∞} {p : Tape}
    (hc : COn k p.w {x | rad x ∈ Icc r R}) (x : X 4) (hx : x.tail ∈ cube 3) :
    CAt k (K.shell K.β p) x := by
  by_cases h : rad x ∈ Ioo r K.d
  · have hw : CAt k (K.pull p.w) x :=
      (hc x ⟨h.1.le, (h.2.trans K.dR).le⟩).congr_of_eventuallyEq (K.pulled p.w h.2.le)
    exact (K.β.gain_cAt.sub K.ψ.gain_cAt).smul hw
  have hz : x.tail ∉ tsupport (K.β.χ - K.ψ.χ) := fun hz =>
    h (K.support K.β (K.ψ.sep.2.trans K.bc).le le_rfl hz)
  apply (contDiffAt_const (c := 0)).congr_of_eventuallyEq
  filter_upwards [K.β.gain_eq hx, K.ψ.gain_eq hx, X.continuous_tail.continuousAt.eventually
    (notMem_tsupport_iff_eventuallyEq.mp hz)] with y h₁ h₂ hy
  change K.β.mask y - K.ψ.mask y = 0 at hy
  rw [shell, h₁, h₂, hy, zero_smul]

theorem tag_reg {k : ℕ∞} {p : Tape} (hc : COn (k+1) p.w {x | rad x ∈ Icc r R})
    (x) : CAt k (K.tag p) x := by
  obtain ⟨m, hm⟩ := hop_cube x
  have h : CAt (k+1) (fun y => K.shell K.β p (hop y m)) x :=
    cAt_translate (K.shell_reg_cube hc _ hm)
  have he y : K.shell K.β p (hop y m) = K.shell K.β p y := by
    rw [shell, shell, Taper.gain_hop, Taper.gain_hop, pull_hop]
  rw [funext he] at h
  unfold tag
  simp only [SecondJet.lo_atPoint]
  exact h.jet (h.pd 0 le_rfl)

end Kit

/-!
## Putting it together

Apply `Chain.tracked` on the tapes of a `Kit`.

* Verify the hypotheses for a sequence of blocks relative to a
  `Base`, in particular the centering of the environment. `Kit.upgrade`.
* For a periodic tape, upgrade path regularity over two periods
  (`dbl_period`) and return to classical regularity.

### Basic estimates from classical bounds
-/

variable {a b : ℝ}

theorem slice_norm {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {f : ℋ (X 4 → E)}
    (hc : IsCompact D)
    (hf : JetDom n f (cyl D a b) σ) {t : ℋ ℝ} (ht : Ev (t ∈ Icc a b)) :
    HDom n (slice f t) D σ := by
  obtain ⟨_, -, cv⟩ := exists_cv_mem isCompact_Icc ht
  have hj : JetDom n (X.cons t) D 1 :=
    ((JetDom.const cv.dom).prod (JetDom.fixed hc fun _ _ => contDiffAt_id)).clm
      (X.consEquiv 3).toLinearIsometry.toContinuousLinearMap
  exact (hf.comp hj (ht.mono fun h => fun y hy => ⟨h, (X.tail_cons _ _) ▸ hy⟩)).hDom hc

theorem sliceDom {f : ℋ TenF} (hn : 1 ≤ n)
    (hc : IsCompact D)
    (hf : JetDom n f (cyl D a b) σ) :
    SliceDom n f D a b σ := fun _ ht =>
  ⟨slice_norm hc hf ht,
    slice_norm hc (hf.pd 0 (by rw [← Nat.cast_succ]; exact Nat.cast_le.mpr (by omega))) ht⟩

abbrev pad := Metric.closedBall (0 : X 3) (2 * Real.pi)

theorem pad_c : IsCompact pad := isCompact_closedBall ..

theorem from_pad {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {f : ℋ (X 3 → E)} (hf : HDom n f pad σ)
    (hp : Ev (Per f)) : TDom n f σ := by
  have hs : cube 3 ⊆ pad := (cube_subset_ball _).trans
    (Metric.closedBall_subset_closedBall (by linarith only [Real.pi_pos]))
  refine hf.map_const (C := writeCost 3 n) ?_
  evt [hp]
  intro h
  change HOn _ _ _ at h
  have ht := (h.mono Metric.ball_subset_closedBall).torus hp
  exact ⟨ht, ht.hnorm_le.trans (mul_le_mul_of_nonneg_left
    (h.mem.norm_mono hs) (writeCost_nonneg ..))⟩

namespace Kit
variable (K : Kit r R)

section

/-- Reference tape: high-order environment and transport decay. -/
structure Base (J : ℕ) (a b : ℝ) (p₀ : Tape) : Prop where
  levels : 300 ≤ J
  span : a < b
  fits : K.Fits univ p₀
  env : COn (J-1 : ℕ) (K.e p₀) univ
  decay (i : ℕ) : 300 ≤ i → i ≤ J → Anchor (K.L p₀) a b (ball K.b) i

/-- One block (a family) over the reference.
Two modes: the reference itself with weight one; or near a reference
of field zero with a vanishing weight. -/
structure Block (J : ℕ) (a b : ℝ) (p₀ : Tape) (p : ℋ Tape) (σ : ℋ ℝ) : Prop where
  fits : Ev (K.Fits (Icc a b) p)
  field : JetDom 300 p.w (region R (Icc a b)) σ
  data : JetDom J (p.D - p₀.D) (region R (Icc a b)) σ
  collar : SliceDom J p.w (ann r R) a b σ
  mode : (@p = fun _ => p₀) ∧ (@σ = fun _ => 1) ∨ p₀.w = 0 ∧ Cv σ 0

end

theorem pull_dom {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ∞}
    {f : ℋ (X 4 → E)} (hf : JetDom k f (region R (Icc a b)) σ) :
    JetDom k (K.pull f) (cyl pad a b) σ :=
  hf.comp (JetDom.fixed (compact_cyl pad_c _ _) (fun _ _ => K.φ.move_cAt))
    (Ev.all fun hx => K.move_in hx.1)

variable {K} {J : ℕ} {p₀ : Tape} (hb : K.Base J a b p₀)
include hb

section
variable {p : ℋ Tape} (hp : K.Block J a b p₀ p σ) {t : ℋ ℝ}
include hp

theorem low (ht : Ev (t ∈ Icc a b)) :
    DataBd 300 (ydata (K.u p) t) σ := by
  have hu : JetDom 300 (K.u p) (cyl pad a b) σ := by
    simpa only [one_mul] using!
      (JetDom.fixed (compact_cyl pad_c a b) (fun _ _ => K.χ.gain_cAt)).smul_field
        (K.pull_dom hp.field)
  have hy := sliceDom (by decide) pad_c hu t ht
  have hs : Ev (YHas 300 (ydata (K.u p) t)) :=
    (hp.fits.and ht).mono fun h => (K.solves hb.span h.1).path.has _ h.2
  exact ⟨from_pad hy.1 (hs.mono fun h => h.1.per),
         from_pad hy.2 (hs.mono fun h => h.2.per)⟩

theorem center (ht : Ev (t ∈ Icc a b)) :
    Centered (extend K.q) (J-1 : ℕ) (slice (K.e p) t) σ := by
  have he := JetDom.fixed (compact_cyl pad_c a b) (fun y _ => hb.env y trivial)
  have ht₀ := from_pad (slice_norm pad_c he ht) (Ev.all (K.per_e p₀ t))
  rcases hp.mode with ⟨hp, hσ⟩ | ⟨hw, _⟩
  · rw [show @p = _ from hp, show @σ = _ from hσ]
    exact ⟨0, RDom.zero, by simp only [sub_zero]; exact ht₀, Ev.all fun _ => rhs_edge _ rfl⟩
  refine ⟨_, ht₀, ?_, ?_⟩
  · have tg : K.tag p₀ = 0 := by
      have hs : K.shell K.β p₀ = 0 := funext fun x => by simp [shell, pull, hw]
      funext x
      rw [tag, hs, SecondJet.zero]
      rfl
    have h₁ := K.pull_dom (hp.data.lower (Nat.cast_le.mpr (Nat.sub_le J 1)))
    have h₂ := from_pad (slice_norm pad_c h₁ ht) (Ev.all (per_hop
      (fun y _ m => K.pull_hop _ y m)))
    have h₃ := K.tag_bd (le_trans (by decide) hb.levels) hp.fits ht (hp.collar t ht)
    refine (h₂.tPair ((RDom.zero (E := X 3 → SecondJet)).tPair
      ((RDom.zero (E := X 3 → Mask)).tPair h₃))).congr ?_
    evt []
    funext y
    simp only [Pi.sub_apply, slice, e, pull, Function.comp_apply,
      Prod.mk_sub_mk, tg, Pi.zero_apply, sub_self, sub_zero]
  · refine Ev.all fun y => ?_
    have hu : K.u p₀ = 0 := funext fun x => by simp [u, pull, hw]
    have h := K.exact_eq hb.fits (x := X.cons t y) trivial
    rw [hu, SecondJet.zero] at h
    exact h

theorem limit : Limit (Icc a b) (K.L p) (K.L p₀) := by
  have fits := hb.fits.mono (subset_univ (Icc a b))
  refine ⟨hp.fits.mono (K.backdrop ·), K.backdrop fits, ?_⟩
  rcases hp.mode with ⟨he, _⟩ | ⟨hw, hσ⟩
  · rw [show @p = _ from he]
    exact fun _ _ y hy => CvJet.fixed ((K.backdrop fits).reg _ hy)
  · exact K.lin_cv fits
      ((hp.data.lower (Nat.cast_le.mpr hb.levels)).cv hσ fits.data)
      (JetDom.cv (by rw [hw]; simpa only [sub_zero] using hp.field) hσ fits.field)

end

/-- Ancient upgrade on tapes. Besides the path on the torus,
recover high slice bounds on the cylinder. -/
theorem upgrade {p : ℋ (ℕ → Tape)} {σ : ℋ (ℕ → ℝ)}
    (hw : Weight σ)
    (hp : ∀ j : ℋ ℕ, K.Block J a b p₀ (p j) (σ j))
    (hs : ∀ j : ℋ ℕ, Ev (PairOn (ball R) (ydata (p j).w a) (ydata (p (j+1)).w b)))
    (j : ℋ ℕ) :
    Ev (YPath J (Icc a b) (ydata (K.u (p j)))) ∧
      SliceDom J (p j).w (ball R) a b (σ j) := by
  have ha := left_mem_Icc.mpr hb.span.le
  have hb' := right_mem_Icc.mpr hb.span.le
  have chain : Chain J (extend K.q) (K.L p₀) a b (ball K.b) σ
      (fun i => K.e (p i)) (fun i => K.u (p i)) := {
    nice := extend_nice K.nice
    decay := hb.decay
    weight := hw
    solves i := (hp i).fits.mono (K.solves hb.span ·)
    low i _ := low hb (hp i)
    center i _ := center hb (hp i)
    lim i := limit hb (hp i)
    seam i := by
      evt [(hp i).fits, (hp (i+1)).fits, hs i] with h h' s
      exact K.seam h ha h' hb' s
    loc i := K.loc (hp i).fits (Ev.all hb') ((hp i).collar b (Ev.all hb'))
  }
  have h := chain.tracked hb.levels j
  exact ⟨h.path, fun t ht => K.recover ((hp j).collar t ht) (h.sliceBd t ht)⟩

omit hb

theorem env_reg
    (hd : COn (J-1 : ℕ) p₀.D (region R I)) (hg : COn (J-1 : ℕ) K.H (region R I))
    (hc : COn ((J-1 : ℕ) + (1 : ℕ∞)) p₀.w {x | rad x ∈ Icc r R}) :
    COn (J-1 : ℕ) (K.e p₀) (Wave.slab I) :=
  fun y hy => (K.pull_reg hd _ hy).prodMk ((K.pull_reg hg _ hy).prodMk
    ((mask_ca K.χ.gain_cAt).prodMk (K.tag_reg hc y)))

/-! ### Periodic persistence -/

variable {T : ℝ}

theorem ydata_per {u : TenF} (hu : Cyl.Periodic u T) : Function.Periodic (ydata u) T := by
  have h := periodic_pds hu [0]
  change Cyl.Periodic (pd 0 u) T at h
  have e t (y : X 3) : X.cons (t+T) y = X.cons t y + X.cons T 0 := by rw [← X.cons_add, add_zero]
  intro t
  exact Prod.ext
    (funext fun y => (congrArg u (e t y)).trans (hu _))
    (funext fun y => (congrArg (pd 0 u) (e t y)).trans (h _))

variable (base : K.Base J a (a+T) p₀) (hp : K.Repeats T p₀)
  (hc : COn J p₀.w {x | rad x ∈ Icc r R})
include base hp hc

theorem dbl_period :
    YPath J (Icc (a-T) (a+T)) (ydata (K.u p₀)) := by
  have ha : IsCompact (ann r R) :=
    (ball_compact R).of_isClosed_subset (isClosed_Icc.preimage continuous_len)
      (fun _ hx => hx.2)
  have hf := base.fits.mono (subset_univ (Icc a (a+T)))
  have hp' : K.Block J a (a+T) p₀ p₀ 1 :=
    { fits := Ev.all hf
      field := JetDom.fixed (compact_box R a T) hf.field
      data := by simp only [sub_self]; exact JetDom.zero
      collar := sliceDom (le_trans (by decide) base.levels) ha
        (JetDom.fixed (compact_cyl ha _ _) (fun _ hx => hc _ hx.2))
      mode := .inl ⟨rfl, rfl⟩ }
  have hw : Weight (fun _ => 1) := ⟨Ev.all (fun _ => ⟨zero_le_one, le_rfl⟩), Ev.all fun _ => le_rfl⟩
  have seam : PairOn (ball R) (ydata p₀.w a) (ydata p₀.w (a+T)) := by
    rw [ydata_per hp.field a]
    exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  have hy := Ev.const_iff.mp (upgrade base (p := fun _ => p₀) hw (fun _ => hp')
    (fun _ => Ev.all seam) 0).1
  have hal := sub_lt_self a (pos_of_lt_add_right base.span)
  rw [← Icc_union_Icc_eq_Icc hal.le base.span.le]
  refine YPath.union_of_closed ?_ hy isClosed_Icc isClosed_Icc
  have e := ydata_per (K.time hp).field
  have m : MapsTo (· + T) (Icc (a-T) a) (Icc a (a+T)) :=
    fun _ hx => ⟨sub_le_iff_le_add.mp hx.1, add_le_add_left hx.2 _⟩
  refine ⟨fun t ht => e t ▸ hy.has _ (m ht), fun t ht => ?_⟩
  simpa only [Function.comp_def, Pi.add_apply, id_eq, e _] using
    (hy.tends _ (m ht)).comp
      ((continuousWithinAt_id.add continuousWithinAt_const).tendsto_nhdsWithin m)

/-- Regain high regularity for a single periodic tape. -/
theorem persistent : COn (J-10 : ℕ) p₀.w (Cyl.tube R) := by
  have hJ := base.levels
  have hT := pos_of_lt_add_right base.span
  have hal := sub_lt_self a hT
  have hu := K.solves (hal.trans base.span) (base.fits.mono (subset_univ _))
  have hh : QSol J _ _ _ _ := { hu with path := dbl_period base hp hc }
  have reg y z := (((extend_nice K.nice).reg (K.e p₀ y) z).of_le le_top).rebase (base.env y trivial)
  have near := hh.hNear (hal.trans base.span) (by omega)
    (fun _ _ => (reg _ _).wp)
    (fun _ _ => ((reg _ _).low _ rfl).lower (by norm_cast; omega)) hNear_zero
  intro x hx
  rcases le_total r (rad x) with h | h
  · exact (hc x ⟨h, hx⟩).lower (by norm_cast; omega)
  refine ContDiffAt.congr_of_eventuallyEq ?_ (K.core p₀ (h.trans K.ψ.sep.2.le)).symm
  obtain ⟨n, y, hy, rfl⟩ := exists_base a hT x
  apply (shift_cAt_iff ..).mp
  have e : ER.shift (n * T) (K.u p₀) = K.u p₀ :=
    funext (Cyl.Periodic.int_mul (K.time hp).field n)
  rw [e]
  apply HAt.cAt (near.hAt ?_) (by omega)
  apply (continuous_apply (0 : Fin 4)).continuousAt.eventually
  exact Icc_mem_nhds (hal.trans_le hy.1) hy.2

end Persistence.Kit
end

/-!
## Cylinder persistence

Apply the ancient upgrade. Use common background `v`: zero in the periodic
case, the smooth reference `g₀` in the tracking case.

1. `Calibration` chooses the cutoffs and extended symbol.
2. Reference: verify the tape hypotheses, especially the transport conditions
   for the limiting linearization on the torus.
3. Tracking: also control the difference in frozen data due to caps and
   change of settings.
-/

namespace Persistence
open Filter Topology Set ER Wave Cyl Cyl.Stow SecondJet

variable {r R a L : ℝ} {J : ℕ} {v g₀ : TenF} {s₀ : Settings}

/-- The choices applied to the actual symbol around the periodic solution. -/
structure Calibration (v g₀ : TenF) (K : Kit r R) (U : Set (Ten ℝ)) : Prop where
  bg : K.H = atPoint v
  strict (x) : rad x = K.b → Strict .supp x (g₀ x)
  isOpen : IsOpen U
  maps : MapsTo g₀ (Cyl.tube R) U
  agrees (d) (z) : z ∈ U → K.q.Agrees qsym d z

theorem calibrate (h : Cycle 300 .supp R a L s₀ g₀) (hr : r ∈ Ioo 0 R) (v) :
    ∃ K : Kit r R, ∃ U, Calibration v g₀ K U := by
  -- Clip for the reference range; one period suffices.
  have compact := (PeriodCompact.tube h.period R).image h.periodic_g
    (fun _ hx => (h.field _ hx).continuousAt.continuousWithinAt)
  obtain ⟨q, hq, good, U, hu, sub, agrees⟩ := exists_clip compact (by
    rintro _ ⟨x, hx, rfl⟩; exact h.temporal x hx)
  have maps := mapsTo_iff_image_subset.mpr sub
  -- Choose core where rim outflow still works.
  have collar := h.rim.collar h.period h.periodic_g h.field
  obtain ⟨b, hb, hs⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsLT hr.2)).and
    (collar.filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨c, bc, hc⟩ := exists_between hb.2
  obtain ⟨d, cd, hd⟩ := exists_between hc
  have b0 := hr.1.trans hb.1
  have c0 := b0.trans bc
  obtain ⟨φ⟩ := Radius.taper h.radius ⟨c0.trans cd, hd⟩
  obtain ⟨β⟩ := φ.small.taper ⟨c0, cd⟩
  obtain ⟨χ⟩ := β.small.taper ⟨b0, bc⟩
  obtain ⟨ψ⟩ := χ.small.taper ⟨hr.1, hb.1⟩
  exact ⟨⟨b, c, d, ψ, χ, β, φ, q, hq, good, atPoint v⟩, U, rfl,
         fun x hx => hs x (hx.trans_le hb.2.le) hx.ge, hu, maps, agrees⟩

/-- The reference is calibrated, satisfies collar regularity
and has transport decay. See `Reference.calibrated`. -/
structure Reference (J : ℕ) (a L : ℝ) (s₀ : Settings) (v g₀ : TenF)
    (K : Kit r R) (U : Set (Ten ℝ)) : Prop extends Calibration v g₀ K U where
  levels : 300 ≤ J
  cycle : Cycle 300 .supp R a L s₀ g₀
  base : s₀.RegBase (J+10 : ℕ) (Cyl.tube R)
  back : COn (J+10 : ℕ) v (Cyl.tube R)
  per : Cyl.Periodic v L
  collar : COn J (g₀ - v) {x | rad x ∈ Icc r R}
  decay (i : ℕ) : 300 ≤ i → i ≤ J → Decay R a L s₀ g₀ i

def record (w : Law) (v g : TenF) : Tape :=
  ⟨(w.freeze g).data, g - v⟩

variable {K : Kit r R} {U : Set (Ten ℝ)}

local notation "D₀" => (Frozen.data (Law.freeze (s₀.repeated a L) g₀))
local notation "p₀" => (record (s₀.repeated a L) v g₀)

namespace Reference
variable (h : Reference J a L s₀ v g₀ K U) {x : X 4} {g : TenF}
include h

theorem steps : (300 : ℕ∞) ≤ J := by exact_mod_cast h.levels

theorem back_low : COn 300 v (Cyl.tube R) :=
  h.back.lower (h.steps.trans (Nat.cast_le.mpr (Nat.le_add_right ..)))

theorem bg_reg : COn J K.H (Cyl.tube R) := by
  rw [h.bg]
  exact fun _ hx => at_cAt ((h.back _ hx).lower (by norm_cast; omega))

theorem offset (hx : x ∈ Cyl.tube R) (hg : CAt 2 g x) :
    K.H x + atPoint (g - v) x = atPoint g x := by
  have hv := (h.back_low _ hx).lower (show (2 : ℕ∞) ≤ 300 by decide)
  rw [h.bg, ← SecondJet.add (w := g - v) hv (hg.sub hv), add_sub_cancel]

theorem fits_of_solution {w : Law} {I : Set ℝ}
    (hg : COn 300 g (region R I))
    (ht : ∀ x ∈ region R I, Temporal (unpack (g x)))
    (hu : MapsTo g (region R I) U)
    (he : ∀ x ∈ region R I, w.F g x = 0)
    (hd : COn 300 (w.freeze g).data (region R I)) :
    K.Fits I (record w v g) where
  field x hx := (hg x hx).sub (h.back_low _ hx.2)
  data := hd
  bg _ hx := (h.bg_reg _ hx.2).lower h.steps
  solves x hx := by
    have hc : CAt 2 g x := (hg _ hx).lower (by decide)
    have eq := he x hx
    rw [Law.F, frozen _ (ht _ hx) hc, SecondJet.F, sub_eq_zero] at eq
    simp only [record, h.offset hx.2 hc]
    exact (QSym.Agrees.rhs (u := (atPoint g x).1) (h.agrees _ _ (hu hx))).trans eq.symm

theorem data_reg : COn J D₀ (Cyl.tube R) := by
  obtain ⟨d, _, hs⟩ := h.cycle.channels
  have cap := h.cycle.cap rfl
  rw [cap.repeated, funext (plus_f s₀.base _)]
  intro x hx
  have rep := (capRepeat (hs.lower (show (J : ℕ∞) ≤ ⊤ from le_top)) h.cycle.period).cd g₀
  exact addCap_cAt (Ports.base_data (h.base.lower (by norm_cast; omega)) hx) rep.contDiffAt

theorem fits : K.Fits univ p₀ :=
  h.fits_of_solution (fun _ x => h.cycle.field _ x.2)
    (fun _ x => h.cycle.temporal _ x.2) (fun _ x => h.maps x.2)
    (fun _ x => h.cycle.solves _ x.2) (fun _ x => (h.data_reg _ x.2).lower h.steps)

theorem repeats : K.Repeats L p₀ where
  field := h.cycle.periodic_g.sub h.per
  data := by
    have m := h.cycle.periodic.move a h.cycle.period 1
    rw [Int.cast_one, one_mul] at m
    have f := m.freeze (Match.of_eq (funext h.cycle.periodic_g))
    exact congrFun f.data.shift_eq
  bg := by rw [h.bg]; exact SecondJet.periodic h.per

theorem env : COn (J-1 : ℕ) (K.e p₀) univ := by
  have c : (↑(J-1 : ℕ) : ℕ∞) ≤ J := by norm_cast; omega
  have c' : (↑(J-1 : ℕ) : ℕ∞) + 1 ≤ J := by
    have := h.levels
    norm_cast; omega
  exact fun _ _ => Kit.env_reg (I := univ)
    (fun _ hx => (h.data_reg _ hx.2).lower c) (fun _ hx => (h.bg_reg _ hx.2).lower c)
    (h.collar.lower c') _ (mem_univ _)

/-! ### Transport anchor on the core -/

theorem core (hx : rad x ≤ K.b) :
    K.L p₀ x = qsym.coeff (D₀ x) (atPoint g₀ x).1 := by
  have hy : x ∈ Cyl.tube R := hx.trans K.bR.le
  rw [K.lin_core _ hx, record, h.offset hy ((h.cycle.field _ hy).lower (by decide))]
  exact QSym.Agrees.coeff (h.agrees _ _ (h.maps hy))

theorem flux (I) : Flux .supp K.b I (K.L p₀).prin := by
  refine Flux.of_strict fun x _ hx =>
    ⟨_, ?_, h.cycle.temporal _ (hx.trans_le K.bR.le), h.strict _ hx⟩
  change (K.L p₀ x).1 = _
  rw [h.core hx.le]; rfl

theorem same : EqOn (s₀.eBlock g₀).eqn (K.L p₀) (box K.b a L) := by
  intro x hx
  have hy : x ∈ Cyl.tube R := hx.2.trans K.bR.le
  rw [h.core hx.2, h.cycle.data_eq (show x ∈ strip _ _ from hx.1), SecondJet.fst]
  exact (Frozen.linear_eq (s₀.law.freeze g₀) (h.cycle.temporal _ hy)
    ((h.cycle.field _ hy).lower (by decide))).symm

theorem span : a < a + L := lt_add_of_pos_right _ h.cycle.period

omit h in
theorem restrict {i : ℕ} (hd : Decay R a L s₀ g₀ i) :
    Decay K.b a L s₀ g₀ i := by
  obtain ⟨_, reg, per, eq, small⟩ := hd
  refine ⟨_, (fun _ hx => reg _ (le_trans hx K.bR.le)), per,
    eq.mono (box_mono K.bR.le), fun ε hε => ?_⟩
  filter_upwards [small ε hε] with _ hn e z hz
  exact hn e z ⟨hz.1, hz.2.1, fun _ t => le_trans (hz.2.2 _ t) K.bR.le⟩

theorem anchor (i : ℕ) (hi : 300 ≤ i) (hJ : i ≤ J) :
    Anchor (K.L p₀) a (a + L) (ball K.b) i := by
  have hb := K.backdrop h.fits
  have ready : HF.Ready (K.L p₀) univ :=
    ⟨_, isOpen_univ, subset_rfl, { hb with reg := hb.reg.lower (by decide) }⟩
  have hr := K.χ.small
  constructor
  · exact LinearBlock.torDecay_of hr.domain h.span ready
      (by rw [add_sub_cancel_left]; exact (K.time h.repeats).lin)
      (fun _ _ => rfl) h.same (restrict (h.decay i hi hJ))
  · intro t u
    exact (h.flux (Icc t u)).outflow hr fun s _ y m =>
      congrArg Prod.fst (hb.per s (mem_univ s) y m)
  · exact hr.domain

theorem calibrated : K.Base J a (a + L) p₀ :=
  ⟨h.levels, h.span, h.fits, h.env, h.anchor⟩

end Reference

/-! ### One tracking block -/

/-- One tracking block at a single weight (size σ). -/
structure Sample (J : ℕ) (r R a L : ℝ) (s₀ : Settings) (g₀ : TenF)
    (s : Settings) (g : TenF) (σ : ℝ) : Prop where
  near : Near (J + 10 : ℕ) (box R a L) s s₀ σ
  rough : JetsBd 300 (g - g₀) (box R a L) σ
  solves : ∀ x ∈ box R a L, s.law.F g x = 0
  temporal : ∀ x ∈ box R a L, Temporal (unpack (g x))
  collar : SliceBd J (ann r R) a (a + L) (g - g₀) σ

namespace Reference

local notation "B" => (box R a L)

variable (ref : Reference J a L s₀ g₀ g₀ K U)
include ref

theorem smooth : COn 300 g₀ B := fun _ hx => ref.cycle.field _ hx.2

theorem reg {s g σ} (h : Sample J r R a L s₀ g₀ s g σ) :
    COn 300 g B := reg_of_sub ref.smooth h.rough

section
variable {s : ℋ Settings} {g : ℋ TenF} {σ : ℋ ℝ}
  (tiny : Tiny σ) (h : Ev (Sample J r R a L s₀ g₀ s g σ))
include tiny h

/-- High regularity of the parameter on the tape, relative to the
reference. This uses support in the box for the channels and that in
this exterior problem only caps are present. -/
theorem data_diff : JetDom J ((s.law.freeze g).data - D₀) B σ := by
  have low := JetDom.of_bd (h.mono Sample.rough)
  have near := h.mono Sample.near
  have le : (J : ℕ∞) + 1 ≤ (J + 10 : ℕ) := by norm_cast; omega
  have base := (ref.base.lower le).mono (show B ⊆ Cyl.tube R from fun _ hx => hx.2)
  have hc := compact_box R a L
  have hd := base_diff hc base tiny (near.mono fun n => n.mono subset_rfl le le_rfl)
  obtain ⟨d, _, hs⟩ := ref.cycle.channels
  have cap := (hs.lower (show (J : ℕ∞) ≤ ⊤ from le_top)).cap_on
  have hr := response_bound cap hc interior_subset
    (h.mono fun h _ hx => (ref.reg h _ hx).continuousAt.continuousWithinAt)
    (Ev.all fun _ hx => (ref.smooth _ hx).continuousAt.continuousWithinAt)
    (fun x hx => (low x hx).val)

  -- Assemble, as for the single law on both sides.
  let pair (s : Settings) (g : TenF) (x) := (s.base.data x, response s₀.cap g x)
  have hp : JetDom J (pair s g - pair s₀ g₀) B σ := hd.prod hr
  have post := hp.sub_post (q := fun p => addCap p.1 p.2) tiny hc
    (fun _ hx => (Ports.base_data base hx).prodMk (cap.cd g₀).contDiffAt)
    (fun _ _ => addCap_cAt contDiffAt_fst contDiffAt_snd)
  -- For the reference we actually use the repeated law; matched on the strip.
  intro x hx
  apply (post x hx).congr
  evt [near, hx]
  have match_data := (ref.cycle.start.freeze (.refl g₀)).data.at0 (show x ∈ strip _ _ from hx.1)
  have c₀ := ref.cycle.cap rfl
  have c : CapOnly s :=
    ⟨near.gauge.trans c₀.gauge, near.constraint.trans c₀.constraint, near.scale.trans c₀.scale⟩
  filter_upwards [match_data] with y hy
  rw [Pi.sub_apply, hy, c.law, c₀.law, plus_f, plus_f, near.cap]
  rfl

theorem block : K.Block J a (a + L) (record (s₀.repeated a L) g₀ g₀)
    (record s.law g₀ g) σ := by
  have low := JetDom.of_bd (h.mono Sample.rough)
  have high := ref.data_diff tiny h
  refine ⟨?_, low, high, SliceDom.of_bd (h.mono Sample.collar),
          .inr ⟨sub_self _, tiny.cv⟩⟩
  have maps : Ev (∀ x ∈ B, g x ∈ U) := by
    refine Ev.forall_iff.mpr fun x => Ev.imp_iff.mpr fun hx => ?_
    obtain ⟨y, hy, cv⟩ := exists_cv_mem (compact_box R a L) hx
    exact (low.cv tiny.cv ref.smooth x hx y hy cv).val.eventually
      (ref.isOpen.mem_nhds (ref.maps hy.2))
  have hd := high.reg_of_sub (Ev.all fun _ hx => ref.data_reg _ hx.2)
  evt [h, maps, hd]
  exact ref.fits_of_solution (ref.reg h) h.temporal (fun _ => maps _) h.solves
    (hd.lower ref.steps)

end

theorem seam {s : ℕ → Settings} {g : ℕ → TenF} {σ : ℕ → ℝ}
    (h : ∀ j, Sample J r R a L s₀ g₀ (s j) (g j) (σ j))
    (j : ℕ) (seam : Joins (ball R) a L g) :
    PairOn (ball R) (ydata (g j - g₀) a) (ydata (g (j+1) - g₀) (a + L)) := by
  have per := Kit.ydata_per ref.cycle.periodic_g a
  constructor
  · intro x hx
    exact congrArg₂ (· - ·) ((seam j).1 hx).symm (congrFun (congrArg Prod.fst per.symm) x)

  · intro x hx
    have eq (i) (t) (ht : t ∈ Icc a (a + L)) :
        (ydata (g i - g₀) t).2 x = (ydata (g i) t).2 x - (ydata g₀ t).2 x := by
      have mem : X.cons t x ∈ B := cons_cyl.mpr ⟨ht, hx⟩
      exact pd_sub _ ((ref.reg (h i) _ mem).diff (by decide))
        ((ref.smooth _ mem).diff (by decide))
    rw [eq j a (left_mem_Icc.mpr ref.span.le), eq _ _ (right_mem_Icc.mpr ref.span.le),
      (seam j).2 hx, per]

end Reference

/-! ### Tracking: smooth reference as background -/

/-- Top-order tracking for small nonincreasing weights; uniform over chains. -/
theorem tracking
    (hJ : 300 ≤ J) (h : Cycle (J + 10 : ℕ) .supp R a L s₀ g₀)
    (hd : ∀ i : ℕ, 300 ≤ i → i ≤ J → Decay R a L s₀ g₀ i)
    (hr : r ∈ Ioo 0 R) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (σ : ℕ → ℝ) (s : ℕ → Settings) (g : ℕ → TenF),
      Antitone σ → (∀ j, σ j ∈ Ioc 0 C⁻¹) →
      (∀ j, Sample J r R a L s₀ g₀ (s j) (g j) (σ j)) →
      Joins (ball R) a L g →
      ∀ j, SliceBd J (ball R) a (a + L) (g j - g₀) (C * σ j) := by
  have low : Cycle 300 .supp R a L s₀ g₀ := h.lower (by norm_cast; omega)
  obtain ⟨k, u, hu⟩ := calibrate low hr g₀
  have ref : Reference J a L s₀ g₀ g₀ k u :=
    ⟨hu, hJ, low, h.base, h.field, h.periodic_g,
     by rw [sub_self]; exact fun _ _ => contDiffAt_const, hd⟩
  -- Enough to prove with any infinite C (tiny chain).
  have test {P : ℝ → Prop} (ok : ∀ c : ℋ ℝ, Huge c → Ev (P c)) :
      ∃ c, 1 ≤ c ∧ P c := by
    obtain ⟨c, hc, hp⟩ := of_huge ok
    exact ⟨c, hc, Ev.const_iff.mp hp⟩
  apply test
  intro C hC
  refine Ev.forall_iff.mpr fun σ => Ev.forall_iff.mpr fun s => Ev.forall_iff.mpr fun g =>
    Ev.imp_iff.mpr fun ha => Ev.imp_iff.mpr fun hs => Ev.imp_iff.mpr fun hp =>
    Ev.imp_iff.mpr fun hj => Ev.forall_iff.mpr fun j => ?_
  have weight : Weight σ :=
    ⟨(hs.and hC.one).mono (fun w i =>
      ⟨(w.1 i).1.le, (w.1 i).2.trans (inv_le_one_of_one_le₀ w.2)⟩), ha⟩
  have tiny (i : ℋ ℕ) : Tiny (σ i) :=
    Tiny.iff.mpr ⟨hs.mono fun h => (h i).1,
      tendsto_of_tendsto_of_tendsto_of_le_of_le' cv_const (huge_inv hC).cv
        (hs.mono fun h => (h i).1.le) (hs.mono fun h => (h i).2)⟩
  have result := Kit.upgrade ref.calibrated (p := fun i => record (s i).law g₀ (g i)) weight
    (fun i => ref.block (tiny i) (hp.mono fun h => h i))
    (fun i => (hp.and hj).mono fun w => ref.seam w.1 i w.2) j
  exact result.2.bd hC (tiny j).pos

end Persistence

end

-- end internal

/-! ## Results -/

public section

open Set ER Wave Cyl

variable {R a L : ℝ} {s₀ : Settings} {g₀ : TenF}

/-- Periodic persistence. Buffer regularity, high regularity of the
settings, and transport decay give high regularity of the whole solution,
reported here in the classical scale with some spare loss. -/
theorem persists (h : Cycle 300 .supp R a L s₀ g₀)
    (J : ℕ) (hJ : 300 ≤ J) (hb : s₀.RegBase (J + 10 : ℕ) (Cyl.tube R))
    (hd : ∀ i : ℕ, 300 ≤ i → i ≤ J → Decay R a L s₀ g₀ i)
    {r : ℝ} (hr : r ∈ Ioo 0 R) (hc : COn J g₀ {x | rad x ∈ Icc r R}) :
    COn (J - 10 : ℕ) g₀ (Cyl.tube R) := /-impl-/ by
  obtain ⟨k, u, hu⟩ := Persistence.calibrate h hr 0
  have ref : Persistence.Reference J a L s₀ 0 g₀ k u :=
    ⟨hu, hJ, h, hb, (fun _ _ => contDiffAt_const), (fun _ => rfl), by rwa [sub_zero], hd⟩
  simpa only [Persistence.record, sub_zero] using
    Persistence.Kit.persistent ref.calibrated ref.repeats ref.collar

/-- Top-order convergence. Blocks numbered to the past. Low exponential
tracking and top-order tracking in the buffer imply top-order tracking
everywhere, on slices. Here all levels and periods are fixed. -/
theorem top_tracking
    (J : ℕ) (hJ : 300 ≤ J) (h : Cycle (J + 10 : ℕ) .supp R a L s₀ g₀)
    (hd : ∀ i : ℕ, 300 ≤ i → i ≤ J → Decay R a L s₀ g₀ i)
    {r θ : ℝ} (hr : r ∈ Ioo 0 R) (hθ : θ ∈ Ioo 0 1) :
    ∃ δ > 0, ∃ K > 0, ∀ {ε : ℝ}, 0 < ε → ε ≤ δ →
    ∀ {s : ℕ → Settings} {g : ℕ → TenF},
    (∀ j, Near (J + 10 : ℕ) (box R a L) (s j) s₀ (ε * θ ^ j)) →
    (∀ j, JetsBd 300 (g j - g₀) (box R a L) (ε * θ ^ j)) →
    (∀ j, ∀ x ∈ box R a L, (s j).law.F (g j) x = 0) →
    (∀ j, ∀ x ∈ box R a L, Temporal (unpack (g j x))) →
    Joins (ball R) a L g →
    (∀ j, SliceBd J (ann r R) a (a + L) (g j - g₀) (ε * θ ^ j)) →
    ∀ j, SliceBd J (ball R) a (a + L) (g j - g₀) (K * (ε * θ ^ j)) := /-impl-/ by
  obtain ⟨C, hC, track⟩ := Persistence.tracking hJ h hd hr
  have hC' := zero_lt_one.trans_le hC
  refine ⟨C⁻¹, inv_pos.mpr hC', C, hC', ?_⟩
  intro ε he he' s g near rough solves temp joins collar
  have pow : Antitone (fun j : ℕ => ε * θ ^ j) :=
    fun _ _ le => mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hθ.1.le hθ.2.le le) he.le
  exact track _ s g pow
    (fun j => ⟨mul_pos he (pow_pos hθ.1 _),
      (pow (Nat.zero_le j)).trans (by simpa using he')⟩)
    (fun j => ⟨near j, rough j, solves j, temp j, collar j⟩) joins

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.E5
