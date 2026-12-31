module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Principal.Dress

/-!
# Linearity and locality of the leading operator

We will develop the carrier solver for `Camp.score` in a chamber
model. In particular this includes a live-only solver, a necessary
separation (for instance the satellite lane can have different
angular bandwidth, and we want bandwidth locality for the live solver).

We formalize this locality together with linearity and invariance
under swapping helicities. We do not enforce state regularity etc.
at this stage.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Principal

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Ultra

open Pack Hart
open Classical

set_option genSizeOf false
set_option genInjectivity false
set_option linter.unusedSectionVars false

variable [Request] [Design] [Block] [Loom] [Selection] [Limit] [Hart.Theory]
variable [ArcTheory] [IntegrationTheory] [GenericTheory] [KIPTheory] [SobTheory]
  [FogTrapTheory] [QuadTheory] [ElemTheory] [GalTheory] [CLogTheory]
  [Tied] [ModeTheory] [LinChangeTheory] [FourierTheory]

variable {T : Troupe}

/-- A scope for the carrier solver. -/
structure Tray (T : Troupe) where
  has : Clr → Prop
  earn {i} : T.Live i → has i
  play {i} : has i → T.Play i

def Troupe.all (T : Troupe) : Tray T where
  has := T.Play
  earn := fun a => a.play
  play := id

def Troupe.castOnly (T : Troupe) : Tray T where
  has := T.Live
  earn := id
  play := fun a => a.play

namespace Tray
variable (U : Tray T) {i : Clr}

theorem pinned (hi : T.Pin i) : U.has i := U.earn hi.live

def onLane {A : Type} [Zero A] (x : Clr → A) := fun i => if U.has i then x i else 0

/-- Clip away all harmonics and carriers outside the scope. Does not
touch `geo` — insist separately that it lives only at pins. -/
def clip (x : Vars) : Vars where
  m := U.onLane x.m
  f := U.onLane x.f
  u := U.onLane x.u
  nu := U.onLane x.nu
  b := x.b
  geo := x.geo
  harm := 0

structure Cut (x : Vars) : Prop where
  off {i : Clr} : ¬ U.has i → x.m i = 0 ∧ x.f i = 0 ∧ x.u i = 0 ∧ x.nu i = 0
  harm : x.harm = 0

structure Holds (x : Vars) : Prop extends U.Cut x where
  geo_off {i : Clr} : ¬ T.Pin i → x.geo i = 0

theorem cut (x : Vars) : U.Cut (U.clip x) where
  off h := by simp [clip,onLane,h]
  harm := rfl

variable (x y : Vars)

theorem get {A : Type} [Zero A] {f : Clr → A} (hi : U.has i) : U.onLane f i = f i := ite_eq_left hi

theorem clip_m (hi : U.has i) : (U.clip x).m i = x.m i := U.get hi
theorem clip_f (hi : U.has i) : (U.clip x).f i = x.f i := U.get hi
theorem clip_u (hi : U.has i) : (U.clip x).u i = x.u i := U.get hi
theorem clip_nu (hi : U.has i) : (U.clip x).nu i = x.nu i := U.get hi

@[simp] theorem clip_b : (U.clip x).b = x.b := rfl
@[simp] theorem clip_geo : (U.clip x).geo = x.geo := rfl
@[simp] theorem clip_harm : (U.clip x).harm = 0 := rfl

section
variable {A : Type} [AddCommGroup A] [Module K A] (v w : Clr → A)

theorem on_add : U.onLane (v+w) = U.onLane v + U.onLane w := by
  funext i; simp only [onLane,Pi.add_apply]; split <;> simp

theorem on_smul (c : K) : U.onLane (c • v) = c • U.onLane v := by
  funext i; simp only [onLane, Pi.smul_apply]; split <;> simp

end

theorem clip_add : U.clip (x + y) = U.clip x + U.clip y := by
  apply Vars.ext <;> simp [clip,U.on_add]

theorem clip_smul (c : K) : U.clip (c • x) = c • U.clip x := by
  apply Vars.ext <;> simp [clip,U.on_smul]

def clipping : Vars →ₗ[K] Vars where
  toFun := U.clip
  map_add' := U.clip_add
  map_smul' c v := U.clip_smul v c

@[simp] theorem clip_zero : U.clip 0 = 0 := U.clipping.map_zero
theorem clip_sub : U.clip (x-y) = U.clip x - U.clip y := U.clipping.map_sub x y

variable {U x y}

theorem Cut.ext (h : U.Cut x) (g : U.Cut y)
    (m : ∀ i, U.has i → x.m i = y.m i)
    (f : ∀ i, U.has i → x.f i = y.f i)
    (u : ∀ i, U.has i → x.u i = y.u i)
    (nu : ∀ i, U.has i → x.nu i = y.nu i)
    (b : x.b = y.b) (geo : x.geo = y.geo) : x = y := by
  have k (i) : x.m i = y.m i ∧ x.f i = y.f i ∧ x.u i = y.u i ∧ x.nu i = y.nu i := by
    by_cases s : U.has i
    · exact ⟨m i s, f i s, u i s, nu i s⟩
    simp only [(h.off s).1, (g.off s).1,(h.off s).2.1, (g.off s).2.1,
      (h.off s).2.2.1, (g.off s).2.2.1, (h.off s).2.2.2, (g.off s).2.2.2,and_self]
  exact Vars.ext (funext fun i => (k i).1) (funext fun i => (k i).2.1)
    (funext fun i => (k i).2.2.1) (funext fun i => (k i).2.2.2) b geo
    (h.harm.trans g.harm.symm)

theorem clip_eq (h : U.Cut x) : U.clip x = x :=
  (U.cut x).ext h (fun _ => U.clip_m _) (fun _ => U.clip_f _)
    (fun _ => U.clip_u _) (fun _ => U.clip_nu _) rfl rfl

theorem cut_of_clip (e : U.clip x = x) : U.Cut x := e ▸ U.cut x

@[simp] theorem clip_self (U : Tray T) (x) : U.clip (U.clip x) = U.clip x :=
  clip_eq (U.cut x)

namespace Holds

theorem zero : U.Holds 0 :=
  ⟨cut_of_clip U.clip_zero, fun _ => rfl⟩

theorem add (h : U.Holds x) (g : U.Holds y) : U.Holds (x+y) where
  toCut := cut_of_clip (by rw [clip_add,clip_eq h.toCut,clip_eq g.toCut])
  geo_off hi := by rw [Vars.add_geo,Pi.add_apply,h.geo_off hi,g.geo_off hi,zero_add]

theorem sub (h : U.Holds x) (g : U.Holds y) : U.Holds (x-y) where
  toCut := cut_of_clip (by rw [clip_sub,clip_eq h.toCut,clip_eq g.toCut])
  geo_off hi := by rw [Vars.sub_geo,Pi.sub_apply,h.geo_off hi,g.geo_off hi,sub_self]

theorem smul (h : U.Holds x) (c : K) : U.Holds (c • x) where
  toCut := cut_of_clip (by rw [clip_smul,clip_eq h.toCut])
  geo_off hi := by rw [Vars.smul_geo,Pi.smul_apply,h.geo_off hi,smul_zero]

theorem clip (h : U.Holds x) (U' : Tray T) : U'.Holds (U'.clip x) :=
  ⟨U'.cut x,h.geo_off⟩

theorem ext (h : U.Holds x) (g : U.Holds y)
    (m : ∀ i, U.has i → x.m i = y.m i)
    (f : ∀ i, U.has i → x.f i = y.f i)
    (u : ∀ i, U.has i → x.u i = y.u i)
    (nu : ∀ i, U.has i → x.nu i = y.nu i)
    (b : x.b = y.b)
    (geo : ∀ c, x.geo (T.pin c) = y.geo (T.pin c)) : x = y := by
  refine h.toCut.ext g.toCut m f u nu b (funext fun i => ?_)
  by_cases e : T.Pin i
  · obtain ⟨c,rfl⟩ := e; exact geo c
  rw [h.geo_off e,g.geo_off e]

end Holds

variable (U) (p : Camp T) (lock : Bool) (z : Vars)

/-- Carrier part of the score. -/
def mark := U.clip (p.score lock z)

theorem marked : U.Holds (U.mark p lock z) where
  toCut := U.cut _
  geo_off hi := ite_eq_right hi

theorem mark_m (hi : U.has i) :
    (U.mark p lock z).m i =
      p.massRow z.m z.f (p.tangent z.u) z.nu z.b i :=
  (U.clip_m _ hi).trans <| ite_eq_left (U.play hi)

theorem mark_f (hi : U.has i) (j) :
    (U.mark p lock z).f i j =
      nc (p.clockRow z.m z.f (p.tangent z.u) z.nu i j) := by
  simp [mark,U.clip_f _ hi,Camp.score,Troupe.script,Troupe.mask,U.play hi]

theorem mark_u (hi : U.has i) :
    (U.mark p lock z).u i =
      p.stateRow z.m z.f (p.tangent z.u) z.geo i + p.parallel z.u i :=
  (U.clip_u _ hi).trans <| ite_eq_left (U.play hi)

theorem mark_nu (hi : U.has i) : (U.mark p lock z).nu i = z.energy i :=
  (U.clip_nu _ hi).trans <| ite_eq_left (U.play hi)

theorem mark_geo (hi : T.Pin i) : (U.mark p lock z).geo i = p.glance (p.tangent z.u) i :=
  ite_eq_left hi

theorem mark_b : (U.mark p lock z).b = z.b -
    if lock then p.readout z.m z.f (p.tangent z.u) else 0 := rfl

end Tray

/-! ## Tracking linear combinations -/

section
variable {A B : Type} [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
variable {c : K} {x y z x' y' z' : A}

def Combo (c : K) (x y z : A) := z = x + c • y

namespace Combo

theorem eq (h : Combo c x y z) : z = x + c • y := h

variable {I : Type}

theorem app {f g u : I → A} (h : Combo c f g u) (i : I) :
    Combo c (f i) (g i) (u i) :=
  congrFun h.eq i

theorem pi {f g u : I → A} (h : ∀ i, Combo c (f i) (g i) (u i)) :
    Combo c f g u :=
  funext fun i => (h i).eq

theorem zero : Combo c (0 : A) 0 0 := by simp [Combo]

theorem add (h : Combo c x y z) (g : Combo c x' y' z') :
    Combo c (x+x') (y+y') (z+z') := by
  rw [h.eq,g.eq,Combo,smul_add,add_add_add_comm]

theorem sub (h : Combo c x y z) (g : Combo c x' y' z') :
    Combo c (x-x') (y-y') (z-z') := by
  rw [h.eq,g.eq,Combo,smul_sub,add_sub_add_comm]

theorem smul (h : Combo c x y z) (d : K) : Combo c (d • x) (d • y) (d • z) := by
  rw [h.eq,Combo,smul_add,smul_comm d]

theorem neg (h : Combo c x y z) : Combo c (-x) (-y) (-z) := by simpa using h.smul (-1)

theorem sum {S : Finset I} {f g u : I → A} (h : ∀ i ∈ S, Combo c (f i) (g i) (u i)) :
    Combo c (∑ i ∈ S, f i) (∑ i ∈ S, g i) (∑ i ∈ S, u i) := by
  rw [Combo,Finset.smul_sum,←Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i hi => (h i hi).eq

theorem reindex [Fintype I] (e : Equiv.Perm I) {f g u : I → A}
    (h : ∀ i, Combo c (f (e i)) (g (e i)) (u i)) :
    Combo c (∑ i, f i) (∑ i, g i) (∑ i, u i) := by
  rw [←Equiv.sum_comp e f, ←Equiv.sum_comp e g]
  exact sum fun i _ => h i

theorem mean {f g u : K → K} (h : Combo c f g u) :
    Combo c (integralZ circleZ f) (integralZ circleZ g) (integralZ circleZ u) := by
  rw [Combo,h.eq]
  exact (integralZ_add ..).trans (by rw [←integralZ_smul];rfl)

theorem nc {f g u : K → K} (h : Combo c f g u) : Combo c (nc f) (nc g) (nc u) := by
  rw [Combo,h.eq,nc_add,nc_smul]

variable {d e f : K}

theorem scale (h : Combo c d e f) (a : A) : Combo c (d • a) (e • a) (f • a) := by
  rw [Combo,h.eq,add_smul,smul_assoc]

theorem left (h : Combo c d e f) (a : K) : Combo c (a*d) (a*e) (a*f) := h.smul _
theorem right (h : Combo c d e f) (a : K) : Combo c (d*a) (e*a) (f*a) := h.scale _

theorem div (h : Combo c d e f) (a : K) : Combo c (d/a) (e/a) (f/a) := by
  simp only [div_eq_mul_inv]; exact h.right _

variable {u v w : Orbital}

theorem real {a b d : KC} (h : Combo c a b d) : Combo c a.re b.re d.re := by
  rw [Combo,h.eq,KC.add_re, KC.smul_re];rfl

theorem kip (h : Combo c u v w) (s : Orbital) : Combo c (kip2 s u) (kip2 s v) (kip2 s w) := by
  rw [Combo,h.eq,kip2_add_right,kip2_real_right]

theorem ikp (h : Combo c u v w) (s : Orbital) : Combo c (kip2 u s) (kip2 v s) (kip2 w s) := by
  rw [Combo,h.eq,kip2_add_left,kip2_real_left]

theorem alongside (h : Combo c u v w) (s : Orbital) :
    Combo c (alongside s u) (alongside s v) (alongside s w) := by
  unfold Mem.alongside; rw [Combo,(h.kip s).eq,add_smul,smul_assoc]

theorem across (h : Combo c u v w) (s) :
    Combo c (across s u) (across s v) (across s w) := h.sub (h.alongside s)

theorem field (h : Combo c u v w) (p : Camp T) (d l a ψ) :
    Combo c (p.field d l a ψ u) (p.field d l a ψ v) (p.field d l a ψ w) := by
  unfold Camp.field
  rw [Combo,h.eq,T.mass_add_u,T.mass_smul_u]

theorem diagonal (h : Combo c u v w) (p : Camp T) (i ψ) :
    Combo c (p.diagonal i ψ u) (p.diagonal i ψ v) (p.diagonal i ψ w) :=
  (h.field p _ _ _ _).sub (h.smul _)

theorem resonator (h : Combo c u v w) (p : Camp T) (n ψ) :
    Combo c (p.resonator n ψ u) (p.resonator n ψ v) (p.resonator n ψ w) :=
  (h.smul _).sub (h.field p _ _ _ _)

end Combo
end

abbrev Perm := Fin 2 ≃ Fin 2

def exchange (e : Perm) (x : Vars) : Vars :=
  { x with
    m := fun i j => x.m i (e j)
    f := fun i j => x.f i (e j)
    u := fun i j => x.u i (e j)
    harm := fun n j => x.harm n (e j) }

namespace Tray

/-- Linear combination on scoped carrier lanes, allowing for
a simultaneous reindexing. -/
structure Blend (U : Tray T) (e : Perm) (c : K) (x y z : Vars) : Prop where
  m {i} : U.has i → ∀ j, Combo c (x.m i (e j)) (y.m i (e j)) (z.m i j)
  f {i} : U.has i → ∀ j, Combo c (x.f i (e j)) (y.f i (e j)) (z.f i j)
  u {i} : U.has i → ∀ j, Combo c (x.u i (e j)) (y.u i (e j)) (z.u i j)
  nu {i} : U.has i → Combo c (x.nu i) (y.nu i) (z.nu i)
  b : Combo c x.b y.b z.b
  geo : Combo c x.geo y.geo z.geo

variable {U : Tray T} {e : Perm} {c : K} {x y z : Vars} {i : Clr}
namespace Blend
variable (h : U.Blend e c x y z) (p : Camp T)
include h

theorem parallel (hi : U.has i) (j) :
    Combo c (p.parallel x.u i (e j)) (p.parallel y.u i (e j)) (p.parallel z.u i j) :=
  .pi fun _ => ((h.u hi j).app _).alongside _

theorem tangent (hi : U.has i) (j) :
    Combo c (p.tangent x.u i (e j)) (p.tangent y.u i (e j)) (p.tangent z.u i j) :=
  .pi fun _ => ((h.u hi j).app _).across _

theorem ratio (hi : U.has i) (j ψ) :
    Combo c (p.ratio x.f i (e j) ψ) (p.ratio y.f i (e j) ψ) (p.ratio z.f i j ψ) :=
  ((h.f hi j).app ψ).div _

theorem shrink (hi : U.has i) (j ψ) :
    Combo c (p.shrink x.f i (e j) ψ) (p.shrink y.f i (e j) ψ) (p.shrink z.f i j ψ) :=
  (h.ratio p hi j ψ).neg.div _

theorem target (hi : U.has i) (d j ψ) :
    Combo c (p.target x.f d i (e j) ψ) (p.target y.f d i (e j) ψ) (p.target z.f d i j ψ) :=
  (h.shrink p hi j ψ).scale _

theorem knock (d i₀ ψ) :
    Combo c (p.knock x.m x.f d i₀ ψ) (p.knock y.m y.f d i₀ ψ) (p.knock z.m z.f d i₀ ψ) := by
  unfold Camp.knock Camp.onSlot Troupe.massOp
  refine .add (.sum fun i hi => .reindex e fun j => ?_) (.sum fun i hi => .reindex e fun j => ?_)
  · have k := U.earn ((T.mem_live i).mp (Finset.mem_filter.mp hi).1)
    unfold Camp.uu Camp.ww
    rw [(h.m k j).eq,send_madd,send_mscale,Combo]
  · have k := U.earn ((T.mem_live i).mp (Finset.mem_filter.mp hi).1)
    have w : Combo c ((p.mm * p.shrink x.f) i (e j)) ((p.mm * p.shrink y.f) i (e j))
        ((p.mm * p.shrink z.f) i j) := .pi fun _ => (h.shrink p k j _).left _
    unfold Camp.uu Camp.ww
    rw [w.eq,send_madd,send_mscale,Combo]

theorem trade (d i₀ ψ) :
    Combo c (p.trade (p.tangent x.u) d i₀ ψ)
      (p.trade (p.tangent y.u) d i₀ ψ)
      (p.trade (p.tangent z.u) d i₀ ψ) := by
  unfold Camp.trade Camp.onSlot Troupe.massOp
  refine .add (.sum fun i hi => .reindex e fun j => ?_) (.sum fun i hi => .reindex e fun j => ?_)
  · have k := U.earn ((T.mem_live i).mp (Finset.mem_filter.mp hi).1)
    unfold Camp.uu Camp.ww Camp.mm
    rw [(h.tangent p k j).eq,send_wadd,send_wscale,Combo]
  · have k := U.earn ((T.mem_live i).mp (Finset.mem_filter.mp hi).1)
    unfold Camp.uu Camp.ww Camp.mm
    rw [(h.tangent p k j).eq,send_vadd,send_vscale,Combo]

theorem source (d i₀ ψ) :
    Combo c (p.source x.m x.f (p.tangent x.u) d i₀ ψ)
      (p.source y.m y.f (p.tangent y.u) d i₀ ψ)
      (p.source z.m z.f (p.tangent z.u) d i₀ ψ) :=
  (h.knock p _ _ _).add (h.trade p _ _ _)

theorem voice (d i₀ ψ) :
    Combo c (p.voice x.m x.f (p.tangent x.u) d i₀ ψ)
      (p.voice y.m y.f (p.tangent y.u) d i₀ ψ)
      (p.voice z.m z.f (p.tangent z.u) d i₀ ψ) :=
  ((h.source p _ _ _).kip _).real

theorem pitchfork (i₀ ψ) :
    Combo c (p.pitchfork x.m x.f (p.tangent x.u) i₀ ψ)
      (p.pitchfork y.m y.f (p.tangent y.u) i₀ ψ)
      (p.pitchfork z.m z.f (p.tangent z.u) i₀ ψ) := by
  refine Combo.sub (.sum fun i hi => .reindex e fun j => ?_) (h.voice p _ _ _)
  rw [Combo,(h.m (U.earn ((T.mem_live i).mp hi)) j).eq,p.classic_add,p.classic_smul]
  rfl

theorem arrival (hi : U.has i) (j ψ) :
    Combo c (p.arrival x.m x.f (p.tangent x.u) i (e j) ψ)
      (p.arrival y.m y.f (p.tangent y.u) i (e j) ψ)
      (p.arrival z.m z.f (p.tangent z.u) i j ψ) :=
  (h.pitchfork p _ _).add ((h.ratio p hi j ψ).right _)

theorem echoWidth (hi : U.has i) (j ψ) :
    Combo c (p.echoWidth x.m x.f (p.tangent x.u) i (e j) ψ)
      (p.echoWidth y.m y.f (p.tangent y.u) i (e j) ψ)
      (p.echoWidth z.m z.f (p.tangent z.u) i j ψ) :=
  (((h.voice p _ _ _).add ((h.shrink p hi j ψ).right _)).div _).add
    (((h.tangent p hi j).app ψ).ikp _).real

theorem massRow (hi : U.has i) (j) :
    Combo c (p.massRow x.m x.f (p.tangent x.u) x.nu x.b i (e j))
      (p.massRow y.m y.f (p.tangent y.u) y.nu y.b i (e j))
      (p.massRow z.m z.f (p.tangent z.u) z.nu z.b i j) :=
  .pi fun ψ => ((h.pitchfork p _ _).sub h.b).add
    (((((h.f hi j).app ψ).right _).sub (h.nu hi)).div _)

theorem routed (hi : U.has i) (j ψ) :
    Combo c (p.routed x.m x.f (p.tangent x.u) x.nu i (e j) ψ)
      (p.routed y.m y.f (p.tangent y.u) y.nu i (e j) ψ)
      (p.routed z.m z.f (p.tangent z.u) z.nu i j ψ) :=
  (((h.echoWidth p hi j ψ).add ((h.nu hi).div _)).sub
    ((h.ratio p hi j ψ).right _)).left _

theorem clockRow (hi : U.has i) (j) :
    Combo c (p.clockRow x.m x.f (p.tangent x.u) x.nu i (e j))
      (p.clockRow y.m y.f (p.tangent y.u) y.nu i (e j))
      (p.clockRow z.m z.f (p.tangent z.u) z.nu i j) :=
  .pi fun ψ => ((((h.m hi j).app ψ).div _).right _).add (h.routed p hi j ψ)

theorem click (i₀ ψ) :
    Combo c (p.click x.geo i₀ ψ) (p.click y.geo i₀ ψ) (p.click z.geo i₀ ψ) := by
  unfold Camp.click
  rw [Combo,(h.geo.app i₀).eq,T.press_add,T.press_smul]

theorem stateRow (hi : U.has i) (j) :
    Combo c (p.stateRow x.m x.f (p.tangent x.u) x.geo i (e j))
      (p.stateRow y.m y.f (p.tangent y.u) y.geo i (e j))
      (p.stateRow z.m z.f (p.tangent z.u) z.geo i j) :=
  .pi fun ψ =>
    ((((h.click p _ _).sub (h.source p _ _ _)).sub (h.target p hi _ j ψ)).across _).sub
      (((h.tangent p hi j).app ψ).diagonal p i ψ)

theorem glance (hi : U.has i) :
    Combo c (p.glance (p.tangent x.u) i) (p.glance (p.tangent y.u) i)
      (p.glance (p.tangent z.u) i) :=
  .pi fun _ => .reindex e fun j => .mean (.pi fun _ =>
    (((((h.tangent p hi j).app _).kip _).real).left _ |>.left _))

theorem readout :
    Combo c (p.readout x.m x.f (p.tangent x.u))
      (p.readout y.m y.f (p.tangent y.u))
      (p.readout z.m z.f (p.tangent z.u)) := by
  unfold Camp.readout audience crowd
  refine (.add
    ((Combo.sum fun i hi => .reindex e fun j =>
      (h.m (U.earn ((T.mem_live i).mp hi)) j).mean).div _) ?_)
  refine Combo.div (.add (.sum fun i hi => .reindex e fun j => .mean (.pi fun ψ => ?_))
    (.sum fun i hi => .reindex e fun j => .mean (.pi fun ψ => ?_))) _
  · exact ((h.m (U.earn ((T.mem_live i).mp hi)) j).app ψ).right _
  · exact (h.arrival p (U.earn ((T.mem_live i).mp hi)) j ψ).left _

theorem mark (l) :
    U.Blend e c (U.mark p l x) (U.mark p l y) (U.mark p l z) where
  m hi j := by rw [mark_m _ _ _ _ hi, mark_m _ _ _ _ hi, mark_m _ _ _ _ hi]; exact h.massRow p hi j
  f hi j := by simp only [mark_f _ _ _ _ hi]; exact (h.clockRow p hi j).nc
  u hi j := by
    simp only [mark_u _ _ _ _ hi]
    exact (h.stateRow p hi j).add (h.parallel p hi j)
  nu hi := by simp only [mark_nu _ _ _ _ hi]; exact .reindex e fun j => (h.m hi j).mean
  b := by
    simp only [mark_b]
    exact h.b.sub (by split; exact h.readout p; exact .zero)
  geo := .pi fun i => by
    by_cases hi : T.Pin i
    · simp only [mark_geo _ _ _ _ hi]
      exact h.glance p (U.pinned hi)
    · simp only [(U.marked _ _ _).geo_off hi]; exact .zero

end Blend

theorem Cut.exchange (h : U.Cut x) (e : Perm) : U.Cut (exchange e x) where
  off hi := by
    obtain ⟨m,f,u,n⟩ := h.off hi
    simp only [Principal.exchange,m,f,u,n]
    exact ⟨rfl,rfl,rfl,trivial⟩
  harm := by simp [Principal.exchange,h.harm]; rfl

theorem Holds.exchange (h : U.Holds x) (e : Perm) : U.Holds (exchange e x) :=
  ⟨h.toCut.exchange e,h.geo_off⟩

variable (U e c x y z)
variable (p : Camp T) (l : Bool)

theorem mark_blend (h : U.Blend e c x y z) :
    U.mark p l z = exchange e (U.mark p l x) + c • exchange e (U.mark p l y) :=
  let b := h.mark p l
  (U.marked p l z).toCut.ext
    (((U.marked p l x).exchange e).add (((U.marked p l y).exchange e).smul c)).toCut
    (fun _ hi => funext fun j => (b.m hi j).eq)
    (fun _ hi => funext fun j => (b.f hi j).eq)
    (fun _ hi => funext fun j => (b.u hi j).eq)
    (fun _ hi => (b.nu hi).eq) b.b.eq b.geo.eq

theorem mark_combo :
    U.mark p l (x + c • y) = U.mark p l x + c • U.mark p l y :=
  U.mark_blend (.refl _) c x y _ p l
    ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl,rfl,rfl⟩

section
variable {e c x y z}

theorem mark_add (x y) : U.mark p l (x+y) = U.mark p l x + U.mark p l y := by
  simpa only [one_smul] using U.mark_combo 1 x y p l

theorem mark_zero : U.mark p l 0 = 0 := by
  have a := U.mark_add p l 0 0
  rw [zero_add] at a
  exact (add_eq_left).mp a.symm

theorem mark_smul (c : K) (x) : U.mark p l (c • x) = c • U.mark p l x := by
  simpa only [mark_zero,zero_add] using U.mark_combo c 0 x p l

def marking : Vars →ₗ[K] Vars where
  toFun := U.mark p l
  map_add' := U.mark_add p l
  map_smul' := U.mark_smul p l

theorem mark_sub (x y) : U.mark p l (x-y) = U.mark p l x - U.mark p l y :=
  (U.marking p l).map_sub x y

theorem mark_exchange (e x) : U.mark p l (exchange e x) = exchange e (U.mark p l x) := by
  rw [U.mark_blend e 0 x x _ p l, zero_smul, add_zero]
  constructor <;> intros <;> rw [Combo,zero_smul,add_zero] <;> rfl

theorem mark_clip (x) : U.mark p l (U.clip x) = U.mark p l x := by
  rw [U.mark_blend (.refl _) 0 x x _ p l,zero_smul,add_zero]
  · rfl
  constructor <;> intros <;> rw [Combo,zero_smul,add_zero]
  · rw [clip_m]; rfl; assumption
  · rw [clip_f]; rfl; assumption
  · rw [clip_u]; rfl; assumption
  · rw [clip_nu]; assumption
  · rfl
  · rfl

end
end Tray

def attach (x : Vars) (w : Word → Sheets) : Vars :=
  { x with harm := w }

@[simp] theorem attach_m (x w) : (attach x w).m = x.m := rfl
@[simp] theorem attach_f (x w) : (attach x w).f = x.f := rfl
@[simp] theorem attach_u (x w) : (attach x w).u = x.u := rfl
@[simp] theorem attach_nu (x w) : (attach x w).nu = x.nu := rfl
@[simp] theorem attach_b (x w) : (attach x w).b = x.b := rfl
@[simp] theorem attach_geo (x w) : (attach x w).geo = x.geo := rfl
@[simp] theorem attach_harm (x w) : (attach x w).harm = w := rfl

theorem Tray.clip_attach (U : Tray T) (x w) : U.clip (attach x w) = U.clip x := rfl

namespace Camp
variable (p : Camp T) (l : Bool)

theorem score_eq (x) :
    p.score l x = attach (T.all.mark p l x)
      (fun n j ψ => p.resonator n ψ (x.harm n j ψ)) := by
  have cut {A : Type} [Zero A] (w : Clr → A) :
      T.mask w = T.all.onLane (T.mask w) := by
    funext i; simp only [Troupe.all, Troupe.mask, Tray.onLane]; split <;> rfl
  exact Vars.ext (cut _) (cut _) (cut _) (cut _) rfl rfl rfl

def resonating (n : Word) (ψ : K) : Orbital →ₗ[K] Orbital :=
  let h (c : K) (a b) :
      p.resonator n ψ (a + c • b) = p.resonator n ψ a + c • p.resonator n ψ b :=
    Combo.resonator rfl p n ψ
  let g a b : p.resonator n ψ (a+b) = p.resonator n ψ a + p.resonator n ψ b := by
    simpa only [one_smul] using h 1 a b
  let z : p.resonator n ψ 0 = 0 := by
    have e := g 0 0; rw [zero_add] at e; exact add_eq_left.mp e.symm
  { toFun := p.resonator n ψ
    map_add' := g
    map_smul' := fun c a => by simpa only [z,zero_add,RingHom.id_apply] using h c 0 a }

theorem score_add (x y) : p.score l (x + y) = p.score l x + p.score l y := by
  rw [score_eq,p.score_eq l x,p.score_eq l y,Tray.mark_add]
  exact Vars.ext rfl rfl rfl rfl rfl rfl (funext fun n => funext fun _ => funext fun ψ =>
    (p.resonating n ψ).map_add _ _)

theorem score_smul (c : K) (x) : p.score l (c • x) = c • p.score l x := by
  rw [score_eq,p.score_eq l x,Tray.mark_smul]
  exact Vars.ext rfl rfl rfl rfl rfl rfl (funext fun n => funext fun _ => funext fun ψ =>
    (p.resonating n ψ).map_smul _ _)

def scoring : Vars →ₗ[K] Vars where
  toFun := p.score l
  map_add' := p.score_add l
  map_smul' := p.score_smul l

@[simp] theorem score_zero : p.score l 0 = 0 := (p.scoring l).map_zero
theorem score_sub (x y) : p.score l (x-y) = p.score l x - p.score l y := (p.scoring l).map_sub x y

end Camp

/-! ## Carrier structure -/

abbrev Timbre := Bool → ℝ

namespace Tray

/-- Symmetries. -/
structure Twist (U : Tray T) (z : Vars) : Prop extends U.Holds z where
  m (i) : Returns (z.m i)
  f (i) : Returns (z.f i)
  u (i) : Wings (T.role i).parity (z.u i)
  mean (i j) : integralZ circleZ (z.f i j) = 0

/-- Carrier space. Regularity qualitatively in angle, without angular
analyticity. -/
structure Room (U : Tray T) (q : Timbre) (z : Vars) : Prop extends U.Twist z where
  pm (i j) : PeriodicAngle (z.m i j)
  pf (i j) : PeriodicAngle (z.f i j)
  lm (i j) : Lifts (z.m i j)
  lf (i j) : Lifts (z.f i j)
  lace (i j) : Laced (q (tag i)) (z.u i j)

namespace Room
variable {U : Tray T} {q : Timbre} {z w : Vars}

theorem zero : U.Room q 0 where
  toHolds := .zero
  m _ := .zero
  f _ := .zero
  u _ := .zero
  mean _ _ := integralZ_zero _
  pm _ _ := .const _
  pf _ _ := .const _
  lm _ _ := .const _
  lf _ _ := .const _
  lace _ _ := ⟨.const _,.const _,fun _ => .zero⟩

theorem widen (h : U.Room q z) {r : Timbre} (le : q ≤ r) : U.Room r z :=
  { h with
    lace := fun i j =>
      { h.lace i j with band := fun ψ => ((h.lace i j).band ψ).mono (le _) (le _) } }

theorem band (h : U.Room q z) (i j ψ) : Band (q (tag i)) (z.u i j ψ) :=
  (h.lace i j).band ψ

theorem add (h : U.Room q z) (g : U.Room q w) : U.Room q (z+w) where
  toHolds := h.toHolds.add g.toHolds
  m i := (h.m i).add (g.m i)
  f i := (h.f i).add (g.f i)
  u i := (h.u i).add (g.u i)
  mean _ _ := (integralZ_add ..).trans (by rw [h.mean,g.mean,zero_add])
  pm i j := (h.pm i j).add (g.pm i j)
  pf i j := (h.pf i j).add (g.pf i j)
  lm i j := (h.lm i j).add (g.lm i j)
  lf i j := (h.lf i j).add (g.lf i j)
  lace i j :=
    ⟨(h.lace i j).periodic.add (g.lace i j).periodic,
     (h.lace i j).lifts.add (g.lace i j).lifts,
     fun _ => (h.band ..).add (g.band ..)⟩

theorem smul (h : U.Room q z) (c : K) : U.Room q (c • z) where
  toHolds := h.toHolds.smul c
  m i := (h.m i).map (c • ·)
  f i := (h.f i).map (c • ·)
  u i j ψ := (h.u i j ψ).smul _
  mean _ _ := (integralZ_smul ..).trans (by rw [h.mean,smul_zero])
  pm i j := .smul (.const c) (h.pm i j)
  pf i j := .smul (.const c) (h.pf i j)
  lm i j := .smul (.const c) (h.lm i j)
  lf i j := .smul (.const c) (h.lf i j)
  lace i j :=
    ⟨.smul (.const c) (h.lace i j).periodic,
     .smul (.const c) (h.lace i j).lifts,
     fun ψ => (h.band i j ψ).const_smul c⟩

theorem sub (h : U.Room q z) (g : U.Room q w) : U.Room q (z-w) := by
  rw [sub_eq_add_neg,←neg_one_smul K w]; exact h.add (g.smul _)

theorem energy (h : U.Room q z) (i j) :
    integralZ circleZ (z.m i j) = z.energy i / 2 := by
  have e := (h.m i).mean (h.pm _ _) (h.lm _ _)
  rw [Vars.energy, Fin.sum_univ_two, e]
  fin_cases j
  · change integralZ circleZ (z.m i 0) = _; rw [e]; ring
  · change integralZ circleZ (z.m i 1) = _; ring

end Room

theorem Room.swap {U : Tray T} {q z} (h : U.Room q z) :
    U.Room q (exchange Fin.revPerm z) where
  toHolds := h.toHolds.exchange _
  m i j := h.m i j.rev
  f i j := h.f i j.rev
  u i j := h.u i j.rev
  mean i j := h.mean i j.rev
  pm i j := h.pm i j.rev
  pf i j := h.pf i j.rev
  lm i j := h.lm i j.rev
  lf i j := h.lf i j.rev
  lace i j := h.lace i j.rev

theorem twist_of {U : Tray T} {z} (h : U.Holds z)
    (m : ∀ i, U.has i → Returns (z.m i))
    (f : ∀ i, U.has i → Returns (z.f i))
    (u : ∀ i, U.has i → Wings (T.role i).parity (z.u i))
    (mean : ∀ i, U.has i → ∀ j, integralZ circleZ (z.f i j) = 0) :
    U.Twist z where
  toHolds := h
  m i := by
    by_cases hi : U.has i
    · exact m i hi
    · rw [(h.off hi).1]; exact .zero
  f i := by
    by_cases hi : U.has i
    · exact f i hi
    · rw [(h.off hi).2.1]; exact .zero
  u i := by
    by_cases hi : U.has i
    · exact u i hi
    · rw [(h.off hi).2.2.1]; exact .zero
  mean i j := by
    by_cases hi : U.has i
    · exact mean i hi j
    · rw [(h.off hi).2.1]; exact integralZ_zero _

end Tray

/-! ## Half-turn -/

/-- A broad-band pair related by a quarter-space symmetry
(reflect one oscillator axis). -/
structure Clasp (s : K) (u v : Orbital) : Prop where
  band : Band 1 u
  wing : Wing 1 s u v

namespace Clasp
variable {s : K} {u v w z : Orbital}

theorem add (h : Clasp s u v) (g : Clasp s w z) : Clasp s (u+w) (v+z) :=
  ⟨h.band.add g.band, h.wing.add g.wing⟩
theorem sub (h : Clasp s u v) (g : Clasp s w z) : Clasp s (u-w) (v-z) :=
  ⟨h.band.sub g.band, h.wing.sub g.wing⟩
theorem smul (h : Clasp s u v) (c : K) : Clasp s (c • u) (c • v) :=
  ⟨h.band.const_smul c,h.wing.smul c⟩

theorem kip (h : Clasp s u v) (g : Clasp s w z) (hs : s^2 = 1) :
    kip2 v z = kip2 u w :=
  h.wing.kip g.wing hs h.band.softZ g.band.softZ

theorem alongside (h : Clasp s u v) (g : Clasp s w z) (hs : s^2 = 1) :
    Clasp s (alongside u w) (alongside v z) :=
  ⟨h.band.const_smul (kip2 u w),
    h.wing.alongside g.wing hs h.band.softZ g.band.softZ⟩
theorem across (h : Clasp s u v) (g : Clasp s w z) (hs : s^2 = 1) :
    Clasp s (across u w) (across v z) :=
  g.sub (h.alongside g hs)

end Clasp

structure Return (m : Chirps) : Prop where
  flip : Returns m
  lifts (j) : Lifts (m j)

structure Plume (s : K) (w : Sheets) : Prop where
  wings : Wings s w
  clear (j) : Clear 1 (w j)

theorem Plume.clasp {w s} (h : Plume s w) (j : Fin 2) (ψ) :
    Clasp s (w j ψ) (w j.rev (ψ+K.pi)) :=
  ⟨(h.clear j).band ψ trivial,h.wings j ψ⟩

theorem plume_of {w : Sheets} {s} (h : Wings s w)
    {q} (le : q ≤ 1) (l : ∀ j, Laced q (w j)) : Plume s w where
  wings := h
  clear j := ⟨(l j).lifts.mono (Set.subset_univ _),fun ψ _ => ((l j).band ψ).mono le le⟩

namespace Camp.Standard
variable {p : Camp T} (a : p.Standard) {i : Clr}
include a

theorem mm_return (hi : T.Play i) : Return (p.mm i) :=
  ⟨a.mm_ret hi, fun _ => (a.m_slow hi).lifts⟩

theorem plume (hi : T.Play i) : Plume (T.role i).parity (p.uu i) :=
  ⟨a.wings hi, fun _ => (a.clear hi).widen zero_le_one⟩

theorem clasp (hi : T.Play i) (ψ) :
    Clasp (T.role i).parity (p.u i ψ) (p.u i (ψ+K.pi)) :=
  (a.plume hi).clasp 0 ψ

omit a in
private theorem band_sum {r} {I : Type} {S : Finset I} {f : I → Orbital}
    (h : ∀ i ∈ S, Band r (f i)) : Band r (∑ i ∈ S, f i) := by
  simpa only [←Finset.sum_apply] using PhaseBand.sum h

theorem matched (hi : T.Play i) {k} (hk : T.Live k) {q} (hq : 0 ≤ q) (ψ) :
    Match q q (p.width i ψ) (p.width k) := by
  have h := a.pairing le_rfl hi hk ψ
  exact ⟨hq,hq,h.target,h.source,h.width,fun φ => by simpa using h.ratio φ⟩

theorem feed (d) (hi : T.Play i) {ψ s u v} (hu : Clasp s u v)
    {m : Chorus} {g h : Swarm}
    (src : ∀ k, T.Live k → Return (m k) ∧
      Plume (T.role k).parity (g k) ∧ Plume (T.role k).parity (h k)) :
    Clasp s (p.onSlot d m g h i ψ u) (p.onSlot d m g h i (ψ+K.pi) v) where
  band := by
    unfold Camp.onSlot Troupe.massOp
    refine band_sum fun k hk => band_sum fun j _ => ?_
    have z := (T.mem_live k).mp (Finset.mem_filter.mp hk).1
    obtain ⟨m',g',h'⟩ := src k z
    exact (a.matched hi z zero_le_one ψ).band (m'.lifts _) (g'.clear _) (h'.clear _) hu.band ψ
  wing := by
    unfold Camp.onSlot
    rw [a.width_free T.pi hi]
    refine hu.wing.mass_half d _ _ (a.wpos hi ψ).ne' hu.band.softZ fun k hk => ?_
    have z := (T.mem_live k).mp hk
    obtain ⟨m',g',h'⟩ := src k z
    exact ⟨a.ww_ret z.play,m'.flip,g'.wings,h'.wings,fun j φ =>
      ⟨(a.wpos z.play φ).ne',(g'.clasp j φ).band.softZ,(h'.clasp j φ).band.softZ⟩⟩

theorem wall_clasp (d) (hi : T.Play i) {s u v} (ψ) (hu : Clasp s u v) :
    Clasp s (p.wall d i ψ u) (p.wall d i (ψ+K.pi) v) :=
  a.feed d hi hu fun _ hk => ⟨a.mm_return hk.play,a.plume hk.play,a.plume hk.play⟩

theorem diagonal_clasp (hi : T.Play i) {s u v} (ψ) (hu : Clasp s u v) :
    Clasp s (p.diagonal i ψ u) (p.diagonal i (ψ+K.pi) v) := by
  unfold Camp.diagonal
  rw [a.cost_free T.pi hi]
  exact (a.wall_clasp [] hi ψ hu).sub (hu.smul _)

theorem click_clasp (hi : T.Play i) (geo) (ψ) :
    Clasp (T.role i).parity (p.click geo i ψ) (p.click geo i (ψ+K.pi)) where
  band := by
    change Band 1 (∑ k, geo i k • p.pole i ψ k (p.u i ψ))
    exact band_sum fun k _ =>
      (((a.shade.pinned hi k).band stillSkid.x ψ).mono zero_le_one zero_le_one).const_smul (geo i k)
  wing := by
    unfold Camp.click
    rw [a.D_free T.pi hi]
    exact (a.clasp hi ψ).wing.press (a.soft hi ψ) T ..

variable {X Y : Chorus} {v : Swarm}

theorem shrink_return (hi : T.Play i) (h : Return (Y i)) : Return (p.shrink Y i) where
  flip j ψ := by rw [Camp.shrink,Camp.shrink,Camp.ratio,Camp.ratio,h.flip,a.f_free T.pi hi]
  lifts j := (((h.lifts j).div (a.f_slow hi).lifts (fun _ _ => (a.f_pos hi _).ne')).neg.div
    (.const 2) (fun _ _ => two_ne_zero))

theorem knock_clasp (hi : T.Play i)
    (X' : ∀ k, T.Live k → Return (X k)) (Y' : ∀ k, T.Live k → Return (Y k)) (d ψ) :
    Clasp (T.role i).parity
      (p.knock X Y d i ψ) (p.knock X Y d i (ψ+K.pi)) := by
  refine (a.feed d hi (a.clasp hi ψ) (m := X) (g := p.uu) (h := p.uu)
    (fun k z => ⟨X' k z,a.plume z.play,a.plume z.play⟩)).add
      (a.feed _ hi (a.clasp hi ψ) fun k z => ?_)
  have sh := a.shrink_return z.play (Y' k z)
  have m := a.mm_return z.play
  exact ⟨⟨m.flip.bin sh.flip (·*·),fun j => (m.lifts j).mul (sh.lifts j)⟩,
    a.plume z.play,a.plume z.play⟩

theorem trade_clasp (hi : T.Play i)
    (v' : ∀ k, T.Live k → Plume (T.role k).parity (v k)) (d ψ) :
    Clasp (T.role i).parity (p.trade v d i ψ) (p.trade v d i (ψ+K.pi)) :=
  (a.feed d hi (a.clasp hi ψ) (m := p.mm) (g := v) (h := p.uu)
    (fun k z => ⟨a.mm_return z.play,v' k z,a.plume z.play⟩)).add
    (a.feed d hi (a.clasp hi ψ) (m := p.mm) (g := p.uu) (h := v)
      (fun k z => ⟨a.mm_return z.play,a.plume z.play,v' k z⟩))

theorem target_clasp (hi : T.Play i) (h : Return (Y i)) (d) (j : Fin 2) (ψ) :
    Clasp (T.role i).parity
      (p.target Y d i j ψ) (p.target Y d i j.rev (ψ+K.pi)) := by
  rw [Camp.target,Camp.target,(a.shrink_return hi h).flip]
  exact (a.wall_clasp _ hi ψ (a.clasp hi ψ)).smul _

end Camp.Standard

namespace Tray.Room
variable {p : Camp T} {U : Tray T} {z : Vars}
variable (h : U.Room 1 z)
include h

theorem return_m (i) : Return (z.m i) := ⟨h.m i,h.lm i⟩
theorem return_f (i) : Return (z.f i) := ⟨h.f i,h.lf i⟩
theorem plume (i) : Plume (T.role i).parity (z.u i) := plume_of (h.u i) le_rfl (h.lace i)

variable (a : p.Standard) {i : Clr}
include a

theorem tangent (hi : T.Play i) :
    Plume (T.role i).parity (p.tangent z.u i) where
  wings j ψ := ((a.clasp hi ψ).across ((h.plume i).clasp j ψ) (T.parity i)).wing
  clear j :=
    let b := (a.clear hi).widen zero_le_one
    let c := (h.plume i).clear j
    c.sub (.csmul (b.ip c) b)

local notation "vz" => p.tangent z.u

theorem source (hi : T.Play i) (d ψ) :
    Clasp (T.role i).parity
      (p.source z.m z.f vz d i ψ)
      (p.source z.m z.f vz d i (ψ+K.pi)) :=
  (a.knock_clasp hi (fun k _ => h.return_m k) (fun k _ => h.return_f k) d ψ).add
    (a.trade_clasp hi (fun _ z => h.tangent a z.play) d ψ)

theorem voice (hi : T.Play i) (d ψ) :
    p.voice z.m z.f vz d i (ψ+K.pi) = p.voice z.m z.f vz d i ψ :=
  congrArg KC.re ((a.clasp hi ψ).kip (h.source a hi d ψ) (T.parity i))

theorem pitch (hi : T.Play i) (ψ) :
    p.pitchfork z.m z.f vz i (ψ+K.pi) = p.pitchfork z.m z.f vz i ψ :=
  congrArg₂ (·-·) (p.chorus_half (fun k _ => ⟨h.m k,h.pm k,h.lm k⟩) _ ψ)
    (h.voice a hi [] ψ)

theorem echo (hi : T.Play i) :
    Returns (p.echoWidth z.m z.f vz i) := by
  intro j ψ
  rw [Camp.echoWidth,Camp.echoWidth,h.voice a hi,
    (a.shrink_return hi (h.return_f i)).flip,a.expect_free T.pi hi]
  rw [((h.tangent a hi).clasp j ψ).kip (a.wall_clasp _ hi ψ (a.clasp hi ψ)) (T.parity i)]

theorem clock (hi : T.Play i) (nu) :
    Returns (p.clockRow z.m z.f vz nu i) := by
  intro j ψ
  simp only [Camp.clockRow,Camp.routed,Camp.ratio,h.m i j ψ,h.f i j ψ,
    a.raised_free T.pi hi,a.m_free T.pi hi,a.f_free T.pi hi,a.h_free T.pi hi,h.echo a hi j ψ]

/-- Given period and liftability of the raw cadence, obtain the
symmetries and frequency condition for carrier score. -/
theorem mark_twist (l)
    (k : ∀ i, U.has i → ∀ j, PeriodicAngle (p.clockRow z.m z.f vz z.nu i j) ∧
      Lifts (p.clockRow z.m z.f vz z.nu i j)) :
    U.Twist (U.mark p l z) := by
  refine twist_of (U.marked p l z) ?_ ?_ ?_ ?_
  · intro i hi
    rw [mark_m _ _ _ _ hi]
    intro j ψ
    rw [Camp.massRow,Camp.massRow,h.pitch a (U.play hi),h.f,
      a.raised_free T.pi (U.play hi),a.f_free T.pi (U.play hi)]
  · intro i hi j ψ
    simp only [mark_f _ _ _ _ hi]
    exact (h.clock a (U.play hi) _).nc (fun j => (k i hi j).1) (fun j => (k i hi j).2) j ψ
  · intro i hi
    rw [mark_u _ _ _ _ hi]
    have p' := U.play hi
    refine Wings.add (fun j ψ => ?_) (fun j ψ =>
      ((a.clasp p' ψ).alongside ((h.plume i).clasp j ψ) (T.parity i)).wing)
    have force := ((a.click_clasp p' z.geo ψ).sub (h.source a p' [] ψ)).sub
      (a.target_clasp p' (h.return_f i) [] j ψ)
    exact (((a.clasp p' ψ).across force (T.parity i)).sub
      (a.diagonal_clasp p' ψ ((h.tangent a p').clasp j ψ))).wing
  · intro i hi j
    rw [mark_f _ _ _ _ hi,mean_nc]

end Tray.Room

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Principal
