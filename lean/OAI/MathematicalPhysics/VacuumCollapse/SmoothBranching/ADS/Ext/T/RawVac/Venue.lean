module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.RawVac.Encore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Soft.World
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Geometry

/-!
# Ward recovery across space

ADS `ttorus`, “From transverse states to a vacuum metric”, and
`tprivate`, private Ward recovery.

Here we put together:

* recovery on one ring by spectral analysis (at the fixed point),
* gauge recovery estimates of the underlying stationary solve,
* the exact divergence identity for Einstein density.

We do so for the global and private solves. In the global case
with conserved auxiliary source we recover the exact equations.
In the private case we obtain a *criterion* in terms of divergence
and phase moment tests.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.RawVac

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc hiding box
open scoped Matrix ComplexConjugate Jazz
open Filter R Ricci Horn
open Ell Ell.Mer

variable [Request] [Design] [Block]

def average (F : Ward.Tensor) : ProfileM := fun Z => ∫ᶻ ψ, F Z ψ ∂unitZ

@[simp] lemma average_zero : average 0 = 0 := by
  funext Z
  simp [average]

lemma average_const {F : Ward.Tensor} {Z} {G} (h : F Z = fun _ => G) :
    average F Z = G := by
  simp [average,h,integralZ_const]

variable [Ridge]

def steady (j : Center) (g : ProfileM) : Ward.Tensor :=
  fun Z _ => Soft.here j g Z

def assign (j : Center) (p : ProfileM) (F : Ward.Tensor) :=
  Soft.assigned j p (average F)

lemma here_assign (j p F Z) :
    Soft.here j (assign j p F) Z = Soft.toDen (p Z) + average F Z := by
  simp [Soft.here,assign,Soft.assigned]

@[simp] lemma assign_zero (j p) : assign j p 0 = Soft.source j p := by
  simp [assign, Soft.assigned]

variable [Radii.Spec]

lemma fill_steady (j δ g φ) : fill j δ (steady j g) φ = Soft.spread g := by
  funext v
  simp [fill, steady, Soft.here, Soft.spread]

lemma steady_leak (j δ zone g b Z ψ) :
    (space j δ zone).divDen (steady j g) (steady j b) Z ψ =
      Soft.leak j g b Z := by
  rw [Ward.Space.divDen, view_space, view_space, fill_steady, fill_steady]
  rfl

lemma steady_miss (j δ zone g b Z ψ) :
    ((space j δ zone).density (steady j g) - steady j b) Z ψ =
      Soft.miss j g b Z := by
  rw [Pi.sub_apply,Pi.sub_apply,Ward.Space.density,view_space,fill_steady]
  rfl

omit [Ridge] [Radii.Spec] in
lemma collar_buffer : collar ⊆ Soft.buffer := fun _ h i =>
  (Zone.small h i).le.trans (by norm_num)

structure Floor (w : ℝ) (zone : Set (KV 2)) : Prop where
  width : rVal + s 250 ≤ w
  small : ∀ Z, Price 0 Z → Z ∈ zone
  pad : ∀ Z ∈ zone, disc (w-rVal) Z ⊆ zone
  outer : zone ⊆ Soft.halo

section
open scoped Tempo
omit [Ridge] [Radii.Spec]
variable {w zone}

lemma Floor.collar (f : Floor w zone) : collar ⊆ zone :=
  fun _ h => f.small _ (Zone.price h)

lemma Floor.buffer (f : Floor w zone) : Soft.buffer ⊆ zone :=
  fun _ h => f.small _ (Soft.price_buffer h)

lemma Floor.halo (hw : rVal + s 250 ≤ w) : Floor w Soft.halo :=
  ⟨hw,fun _ => Soft.mem_halo,
    fun _ h => Soft.halo_disc h ((by tune_time : DVal ≤ rVal+s 250).trans hw),
    Set.Subset.rfl⟩

lemma Floor.area [Soft.CupTheory] {c : Soft.Cup}
    (hc : c.Good (w-DVal)) (hw : rVal + s 250 ≤ w) : Floor w (c.area w) :=
  ⟨hw,fun _ => hc.mem_area,fun _ => Soft.Cup.area_disc,hc.area_halo⟩

end

/-! ## Off the collar -/

structure Outer (j : Center) (δ : KV 2) (w : ℝ) (zone : Set (KV 2)) (g p : ProfileM)
    (F : Ward.Tensor) : Prop where
  floor : Floor w zone
  state : Soft.Local j w zone g
  packet : Soft.Packet p
  page : Ward.Page (space j δ zone) w F

def Offstage (j : Center) (g : ProfileM) (A : Ward.Tensor) :=
  ∀ Z ∉ collar, A Z = steady j g Z

namespace Outer
open EE.Spot

variable {j δ w zone g p F} (o : Outer j δ w zone g p F) {A : Ward.Tensor}
local notation "C" => space j δ zone
local notation "Zof" => Ward.Space.ring (C)
local notation "B" => assign j p F

include o

private lemma frozen {Z} (hz : Z ∈ zone) (z : Z ∉ collar) (ψ) :
    F Z ψ = F Z 0 :=
  o.page.reg.soft hz (mt Zone.ring_in z) ψ

private lemma silent {Z} (hz : Z ∈ zone) (z : Z ∉ collar) :
    F Z = steady j B Z := by
  have hp : p Z = 0 := not_ne_iff.mp fun n => z (Zone.ring_in (o.packet.ring n))
  funext ψ
  rw [steady,here_assign,hp,Soft.toDen_zero,zero_add,
      average_const (funext (o.frozen hz z))]
  exact o.frozen hz z ψ

variable {x : KV 4}

omit o in
private lemma at_Z : HolAt Zof x := by
  let L : KV 4 →ₗ[K] KV 2 :=
    ⟨⟨bot2,fun _ _ => ext2 rfl rfl⟩,fun _ _ => ext2 rfl rfl⟩
  exact (HolAt.const _).smul ((HolAt.id.linear L).sub (.const _))

variable [ArcTheory]

private lemma stable (hx : Zof x ∈ zone) :
    ∀ᶠ y in nhdsZ x, Zof y ∈ zone :=
  ((at_Z (j:=j) (δ:=δ) (zone:=zone)).contAtZ.tendsto.eventually (eventually_high_nhdsZ (w-rVal))).mono
    fun _ h => o.floor.pad _ hx h

omit o in
private lemma outside (hx : Zof x ∉ collar) :
    ∀ᶠ y in nhdsZ x, Zof y ∉ collar :=
  ((at_Z (j:=j) (δ:=δ) (zone:=zone)).contAtZ.tendsto.eventually (eventually_high_nhdsZ τVal)).mono
    fun _ h u => hx (Zone.thick u (by simpa using h.price.neg))

private lemma proper_soft (hx : Zof x ∈ zone) (φ) :
    IsMetricAt ((C).view (steady j g) φ) x where
  nice :=
    have h : HolAt (Soft.here j g) (Zof x) := ⟨_,o.state.hol _ hx⟩
    Cal.niceM_zoom.mpr (h.comp at_Z)
  eventually_isSymm := (o.stable hx).mono fun _ h => o.state.symm _ h
  det_ne := (o.state.det _ hx).ne_zero

omit o in
private lemma same (off : Offstage j g A)
    (z : Zof x ∉ collar) (φ) :
    (C).view (steady j g) φ =ᶠ[Cal.hood x] (C).view A φ :=
  (outside z).mono fun _ h => congrFun (off _ h).symm _

variable [Cal.ZoomTheory]

lemma proper (off : Offstage j g A)
    (hx : Zof x ∈ zone) (z : Zof x ∉ collar) (φ) :
    IsMetricAt ((C).view A φ) x :=
  (o.proper_soft hx φ).congr (same off z φ)

lemma err (off : Offstage j g A) {Z} (hz : Z ∈ zone) (z : Z ∉ collar) (ψ) :
    ((C).density A - F) Z ψ = Soft.miss j g B Z := by
  let y := (C).atlas Z 0
  have l : Zof y ∈ zone := by rwa [Ward.Space.ring_atlas]
  have e := same off (by rwa [Ward.Space.ring_atlas] : Zof y ∉ collar) ψ
  have h := (o.proper_soft l ψ).nice
  rw [← steady_miss j δ zone _ _ _ ψ]
  simp only [Pi.sub_apply, Ward.Space.density]
  rw [o.silent hz z]
  unfold density EE.Spot.vol
  rw [Cal.hood_self e,dm_congr h e,ddm_congr h e]

lemma div [EE.Theory] (off : Offstage j g A) {Z} (hz : Z ∈ zone) (z : Z ∉ collar) (ψ) :
    (C).divDen A ((C).density A - F) Z ψ = - Soft.leak j g B Z := by
  let y := (C).atlas Z 0
  have l : Zof y ∈ zone := by rwa [Ward.Space.ring_atlas]
  have s : Zof y ∉ collar := by rwa [Ward.Space.ring_atlas]
  have m := o.proper off l s ψ
  have hf : Cal.niceM ((C).view F ψ) y := by
    rw [Cal.niceM_zoom]
    have h : HolAt (fun X => F X 0) (Zof y) := ⟨_,o.page.width l 0⟩
    exact (h.comp at_Z).congr (((o.stable l).and (outside s)).mono
      fun _ t => (o.frozen t.1 t.2 _).symm)
  rw [← steady_leak j δ zone _ _ _ ψ, Ward.Space.divDen, Ward.Space.divDen,
      show (C).view ((C).density A - F) ψ = _ from funext fun u =>
        congrArg (· - (C).view F ψ u) ((C).view_density A ψ u)]
  rw [(divDen_linear _).sub (m.nice_density 0 m.nice_vol) hf,
      m.divDen_density 0 m.isVolumeAt, zero_sub]
  have e := (same off s ψ).symm
  have t : (C).view F ψ =ᶠ[Cal.hood y] (C).view (steady j B) ψ :=
    ((o.stable l).and (outside s)).mono fun _ u => congrFun (o.silent u.1 u.2) _
  unfold divDen EE.Spot.christ
  rw [dm_congr m.nice e,dm_congr hf t,Cal.hood_self e,Cal.hood_self t]

end Outer

/-! ## At one ring -/

variable [Arts] [FourierTheory] [ArcTheory] [IntegrationTheory] [ElemTheory]

/-- The inner fixed-point conditions, and the dictionary for the
global or private use of the solution at one ring. -/
structure Room {j : Center} (S : Session j) (g p : ProfileM)
    (A F : Ward.Tensor) : Prop where
  good : S.Good
  fp : S.strum = S.strings
  audible : S.tune.Audible S.song
  soft : Broadcast 0 S.field (steady j g)
  metric : Broadcast 0 S.metric A
  force : Broadcast 2 S.forcing F
  packet : Broadcast 0 S.target (fun Z _ => p Z)
  off : Offstage j g A

abbrev levelVal (q : ℝ) := q + (2:ℕ)*periodVal

structure Calm {j : Center} (S : Session j) (q : ℝ) : Prop where
  err : Price (levelVal q) S.gap
  div : Price (levelVal q + loudVal) ((main j S.δ).divDen S.metric S.gap)
  phase : S.Rev ∨ Price (levelVal q + 3*hVal) S.claps

namespace Room
open scoped Band

variable {j} {S : Session j} {g p A F}
    (r : Room S g p A F) {q : ℝ}

local notation "C" z:arg => space j S.δ z
local notation "B" => assign j p F

include r

private lemma hol {Z} (z : Z ∈ collar) (ψ) : HolAt (A Z) ψ := by
  refine Cal.niceM_zoom.mp fun a b => ?_
  apply HolAt.congr (((S.metric a b).at_raw _).comp
    ((HolAt.const Z).pair HolAt.id) |>.linear KC.reₗ)
  exact Eventually.of_forall fun y =>
    (congrArg KC.re (r.metric.plain z y a b)).trans (by simp)

private lemma steady_off (Z) (z : Z ∉ collar) : A Z = fun _ => A Z 0 := by
  rw [r.off _ z]; rfl

private lemma staff : Broadcast 2 S.staff (steady j B) :=
  (r.packet.source.add r.force.mean).congr (fun Z _ => funext fun _ => (here_assign j p F Z).symm)

variable [Ridge.Valid]

lemma gap (zone) : Broadcast 2 S.gap ((C zone).density A - F) :=
  (r.metric.density _ _ r.good.proper _).sub r.force

private lemma gap0 (zone) :
    Broadcast 2 (band 0 S.gap) ((C zone).density (steady j g) - steady j B) := by
  rw [r.good.soft_gap]
  exact (r.soft.density _ _ r.good.slow.toGood _).sub r.staff

lemma leak [EE.Theory] (h : Calm S q) :
    ∀ Z ∈ collar, Price (q - s 330) (Soft.leak j g B Z) := by
  have d := r.good.staff_div h.err h.div
  have t := r.soft.div j S.δ r.good.slow.toPoise r.staff collar
  intro Z z
  rw [← steady_leak j S.δ collar _ _ _ 0]
  exact (Broadcast.costV t).mp (d.mono (by price [])) Z z 0

lemma improve [Soft.LogTheory] (h : Calm S q)
    (m : ∀ Z ∈ collar, Price (q+1) (Soft.miss j g B Z)) :
    Price (levelVal (q+1)) S.gap := by
  rw [show levelVal (q+1) = levelVal q + 1 by unfold levelVal; ring]
  apply r.good.encore r.fp h.err h.div r.audible h.phase
  rw [show levelVal q + 1 = levelVal (q+1) by unfold levelVal; ring]
  exact (r.gap0 collar).cost.mpr (fun Z z ψ => by rw [steady_miss]; exact m Z z)

lemma calm {zone} (sub : collar ⊆ zone)
    (e : (C zone).Cost q ((C zone).density A - F))
    (d : (C zone).Cost (q+s 510) ((C zone).divDen A ((C zone).density A - F)))
    (m : ∀ i, Price (q+s 510) (Ward.moment A ((C zone).density A - F) i)) :
    Calm S q where
  err := (r.gap zone).cost.mpr fun _ z => e (sub z)
  div :=
    ((Broadcast.costV (r.metric.div _ _ r.good.proper.toPoise (r.gap zone) zone)).mpr
      (fun _ z => d (sub z))).mono (by price [])
  phase := .inr fun i => by
    rw [Session.claps, r.metric.moment (r.gap zone) (fun _ => r.hol) r.steady_off]
    tune_price [m]; price []

variable {w zone} (o : Outer j S.δ w zone g p F)
include o

lemma det {Z} (hz : Z ∈ zone) (ψ) : ExactPrice 0 (A Z ψ).det := by
  by_cases z : Z ∈ collar
  · exact r.metric.exact_det r.good.proper.toPoise z ψ
  rw [r.off _ z]
  exact o.state.det _ hz

variable [Cal.ZoomTheory]

lemma proper {x} (hx : pinpoint j (bot2 x) ∈ zone) (φ) :
    EE.Spot.IsMetricAt (fill j S.δ A φ) x := by
  by_cases z : pinpoint j (bot2 x) ∈ collar
  · exact r.metric.proper _ _ _ r.good.proper z
  exact o.proper r.off hx z φ

theorem recover [Soft.LogTheory] [EE.Theory]
    (gain : ∀ ⦃q⦄, (∀ Z ∈ zone, Price q (Soft.leak j g B Z)) →
                     ∀ Z ∈ zone, Price (q+0.45*hVal) (Soft.miss j g B Z)) :
    Ward.Recover (C zone) A ((C zone).density A - F) := by
  intro q _ e d m
  have h := r.calm o.floor.collar e d m
  have leak : ∀ Z ∈ zone, Price (q-s 330) (Soft.leak j g B Z) := by
    intro Z hz
    by_cases z : Z ∈ collar
    · exact r.leak h Z z
    rw [← neg_neg (Soft.leak j g B Z), ← o.div r.off hz z 0]
    exact (d hz 0).neg.mono (by price [])
  have miss (Z) hz : Price (q+1) (Soft.miss j g B Z) :=
    (gain leak Z hz).mono (by price [])
  have imp := r.improve h fun Z z => miss Z (o.floor.collar z)

  refine ⟨q+1,lt_add_one q,fun Z hz ψ => ?_⟩
  by_cases z : Z ∈ collar
  · exact (r.gap zone).cost.mp imp Z z ψ
  rw [o.err r.off hz z ψ]
  exact miss Z hz

end Room

/-! ## Global -/

variable [Ridge.Valid]

namespace Room

variable {j} {S : Session j} {g p A} (r : Room S g p A 0)

include r

lemma vacuum [Cal.ZoomTheory] {w zone} (o : Outer j S.δ w zone g p 0)
    (e : S.gap = 0) {Z} (hz : Z ∈ zone)
    (m : Soft.miss j g (Soft.source j p) Z = 0) (ψ) :
    (space j S.δ zone).density A Z ψ = 0 := by
  by_cases z : Z ∈ collar
  · have b := r.gap zone
    rw [sub_zero,e] at b
    exact zero_of_price fun _ => b.cost.mp .zero Z z ψ
  simpa only [sub_zero, assign_zero,m] using o.err r.off hz z ψ

private lemma calm_global [EE.Theory] (rev : S.Rev)
    {q} (h : Price (levelVal q) S.gap) : Calm S q := by
  have z : S.forcing = 0 := by
    apply zero_of_price
    intro a
    simpa only [sub_add_cancel] using
      (r.force.cost (p:=a - (2:ℕ)*periodVal)).mpr (fun _ _ _ => Price.zero)
  exact ⟨h, by rw [r.good.unforced_div z]; exact .zero, .inl rev⟩

end Room

structure Curtain (S : ∀ j, Session j) (p : Center → ProfileM) (H : KFieldV)
    (g : KFieldM) : Prop where
  gap (j) : (S j).gap = 0
  miss (j) : ∀ Z ∈ Soft.buffer, Soft.miss j (pullG g) (Soft.source j (p j)) Z = 0
  core : Set.EqOn (EE.Spot.divDen g (Soft.payload p)) 0 kBelt
  gauge : Set.EqOn (DeT.w g refG) H kBelt

theorem curtain [EE.Theory] [Soft.LogTheory]
    {S : ∀ j, Session j} {A : Center → Ward.Tensor} {w p B H g}
    (report : Soft.Report w p B H g)
    (room : ∀ j, Room (S j) (pullG g) (p j) (A j) 0)
    (rev : ∀ j, (S j).Rev)
    (cons : Set.EqOn (EE.Spot.divDen g B) 0 kBelt) :
    Curtain S p H g := by
  let x := fun j => (S j).gap
  have gain {q} (h : Price (levelVal q) x) :
      Soft.GaugeGain p H g (q-s 330) := by
    apply report.gain cons
    intro j Z z
    have c := (room j).calm_global (rev j) (h.apply j)
    simpa only [assign_zero] using (room j).leak c Z (Zone.ring_in z)
  have zero : x = 0 := by
    by_contra n
    obtain ⟨v,t⟩ := exists_exact n
    obtain ⟨q,rfl⟩ : ∃ q, levelVal q = v := ⟨_,sub_add_cancel v _⟩
    have h := t.price
    have e : Price (levelVal (q+1)) x := by
      intro j
      apply (room j).improve ((room j).calm_global (rev j) (h.apply j))
      intro Z z
      rw [assign_zero]
      exact ((gain h).local_error j Z (collar_buffer z)).mono (by price [])
    exact (not_le.mpr (show levelVal q < levelVal (q+1) by price [])) (t.price_iff.mp e)
  have all (q) : Soft.GaugeGain p H g q := by
    simpa only [add_sub_cancel_right] using
      gain (q:=q+s 330) (by rw [zero]; exact Price.zero)
  exact {
    gap := congrFun zero
    miss := fun j Z z => zero_of_price fun q =>
      ((all q).local_error j Z z).mono (by price [])
    core := fun y h => zero_of_price fun q => (all q).divergence y h
    gauge := fun y h => eq_of_price fun q => ((all q).gauge y h).mono (by price [])
  }

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.RawVac
