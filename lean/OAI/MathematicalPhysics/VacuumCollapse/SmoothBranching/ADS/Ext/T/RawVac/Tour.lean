module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.RawVac.Afterparty

/-!
# The global response

Aggregate the single-ring solver over centers. Use the power-trim system
for balance, apply the mean field report, solve the full slot system
by fixed point. Prove all the global claims of `RawVac.World`.

Companion to ADS `ttorus`, “From transverse states to a vacuum metric”,
also `tprivate` for the private-disk solve.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.RawVac

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
open scoped Tempo

open ZoomCalc hiding box
open scoped Matrix ComplexConjugate Jazz
open Filter R Ricci Horn
open Ell Ell.Mer

variable [Request] [Design] [Block] [Ridge]

structure Tour where
  θ : KV 2
  S : KFieldM
  H : KFieldV

namespace Tour

structure Wide (t : Tour) (w : ℝ) : Prop extends Soft.Seam w t.S t.H where
  tune : Price (s 275) t.θ
  lower : (s 471 : ℝ) ≤ w
  upper : w ≤ s 474

lemma shore_buffer (j) {Z} (z : Z ∈ Soft.buffer) :
    point (place j Z) ∈ shore :=
  Set.mem_iUnion.mpr ⟨j,Z,z,rfl⟩

lemma wide {w θ S H} (h : Valid w θ S H) : Wide ⟨θ,S,H⟩ w where
  tune := h.tune.price
  lower := h.lower
  upper := h.upper
  width := by price [h.lower]
  sourceS := h.sourceS
  sourceH := h.sourceH
  priceS := fun a => (h.priceS a).mono (by price [h.upper])
  priceH := fun a => (h.priceH a).mono (by price [h.upper])
  zeroS j _ z := h.shoreS (shore_buffer j z)
  zeroH j _ z := h.shoreH (shore_buffer j z)

lemma Wide.floor {t w} (h : Wide t w) : Floor w Soft.halo :=
  Floor.halo (by price [h.lower])

lemma Wide.high {t w} (h : Wide t w) : High 0 t.θ :=
  h.tune.high (by tune_time)

variable [Radii.Spec]

abbrev Band := Center → Rig

def publicRig (x : Band) := ∀ j, Rig.Public (x j)

def club := unitBall publicRig

omit [Ridge] in
lemma choir [Arts] [FourierTheory] : Choir publicRig :=
  Choir.pi fun _ => Rig.public_choir

structure Good (t : Tour) (x : Band) (w : ℝ) : Prop where
  wide : t.Wide w
  mem : x ∈ club

section
variable [Arts] [FourierTheory] [Vortex.Book] [KRespond] [IntegrationTheory] [ArcTheory] [ElemTheory]
variable (t : Tour) (x : Band)

def knob (j) := Lyrics.trim (x j).1 0
def table := Round.run t.θ (knob x)
def pitch (j) := Soft.gradient (t.table x) j 0
def gig (j) : Gig j := ⟨t.table x j,x j⟩

def pack (j) := (t.gig x j).pack
def f (j) := (t.gig x j).tune.shapes
def J (j) := (t.gig x j).tune.currents j

def g := Soft.globalSolve (t.pack x) t.S t.H
def m := pullG (t.g x)
def session (j) := (t.gig x j).session (t.m x) 0

def step : Band := fun j => (t.gig x j).step (t.m x) 0

def flock : Flock where
  core := Soft.payload (t.pack x)
  hard j := (t.session x j).showpiece
  detune j := (t.session x j).δ

def best : Band := fixedZ t.step club

def finale := t.flock t.best

end

variable {t : Tour} {x : Band} {w : ℝ}

/-! ## Setup of gigs -/

lemma Good.rev (h : t.Good x w) (j) : (t.gig x j).Rev := (h.mem.1 j).2

lemma Good.knob_price (h : t.Good x w) : Price loadVal (Tour.knob x) :=
  fun j => Lyrics.price_trim (h.mem.2 j).1 0

variable [Ridge.Valid] [TransferTheory]

lemma Good.bal (h : t.Good x w) (j) :
    load (t.table x j) (t.pitch x j) = (t.gig x j).trim := by
  have b : balance Round.offset (t.table x) = knob x :=
    Round.run_balance h.wide.high.shadows ((h.knob_price.high (by tune_time)).shadows)
  apply ext2
  · simpa [load,pitch,Soft.gradient,balance,Fin.sum_univ_two] using! congrFun b j
  rw [(h.rev j).trim]
  simp [load,pitch,Soft.gradient,Fin.sum_univ_two]

variable [ArcTheory]

lemma Good.goal (h : t.Good x w) :
    Price loadVal (t.table x - Round.goal t.θ) :=
  Round.run_price h.wide.high (by tune_time) h.knob_price

lemma Good.gig_ok (h : t.Good x w) (j) : (t.gig x j).Good where
  drum := (h.mem.1 j).1
  size := h.mem.2 j
  power := by
    change Price (s 275) (t.table x j - Round.S j)
    rw [← sub_add_sub_cancel _ (Round.goal t.θ j)]
    exact ((h.goal j).mono (by tune_time)).add
      (Round.goal_price (by tune_time) h.wide.tune j)

lemma Good.pitch_price (h : t.Good x w) (j) :
    Price 0 (t.pitch x j) := by
  intro i
  rw [pitch,Soft.gradient,Pi.zero_apply,zero_sub]
  have v : Price 0 (incident offsetZ (t.table x) j i) := by
    refine (Price.real _).sub (.sum fun k _ => ?_)
    by_cases e : j = k
    · rw [e,sub_self,div_zero]; exact .zero
    simpa using! (((h.gig_ok k).power.exact i).div (offsetZ_exact e)).price
  exact Price.neg fun a => by fin_cases a; exact v; exact .zero

variable [Arts] [FourierTheory] [Vortex.Book] [IntegrationTheory] [Soft.LogTheory]

lemma Good.batch (h : t.Good x w) : Soft.Batch (t.pack x) :=
  ⟨fun j => (h.gig_ok j).packet,fun j => (h.rev j).reversed⟩

lemma Good.mass (h : t.Good x w) : Soft.mass ∘ t.f x = t.table x :=
  funext fun j => (h.gig_ok j).mass

variable [KRespond] [Soft.World]

lemma Good.report (h : t.Good x w) :
    Soft.Report w (t.pack x) t.S t.H (t.g x) :=
  h.batch.report h.wide.toSeam

lemma Good.sharp (h : t.Good x w) :
    Soft.SharpReport w (t.pack x) t.S t.H (t.g x) (t.f x) (t.J x) :=
  h.report.sharp (fun j => (h.gig_ok j).sharp)

lemma Good.live (h : t.Good x w) (j) :
    (t.gig x j).Live w Soft.halo (t.pitch x j) (t.m x) 0 where
  good := h.gig_ok j
  balance := h.bal j
  beat := {
    floor := h.wide.floor
    state := h.report.state j
    tune := (h.gig_ok j).tune
    pitch := h.pitch_price j
    reading := h.sharp.size.center j
    sig := by
      have e := h.sharp.signature j
      rw [h.mass] at e
      exact e
  }
  feed := Feed.zero

variable [Atlas.Geometry]

lemma Good.reverse (h : t.Good x w) (j) : (t.session x j).Rev := by
  refine (h.live j).session_rev (h.rev j) rfl fun Z z => ?_
  have e : place j (swap Z) = swap (place j Z) := by
    apply ext2 <;> simp [swap,place,loc]
  unfold Soft.here
  rw [e]
  exact h.report.patch.rev _ (Soft.halo_thin j (h.wide.floor.collar z))

variable [ElemTheory]

/-! ## Output properties -/

lemma Good.step_size (h : t.Good x w) :
    publicRig (t.step x) ∧ Price 1 (t.step x) :=
  ⟨fun j => ⟨(h.live j).out,(h.live j).rev (h.rev j) (h.reverse j)⟩,
    fun j => (h.live j).gain⟩

lemma Good.quality (h : t.Good x w) :
    Quality (t.flock x) w t.θ t.S t.H where
  source := h.report.cargo.reg
  support := fun _ => h.report.cargo.support
  core := h.sharp.source_bound
  sharp := ⟨t.pack x,t.f x,t.J x,rfl,h.batch.packet,h.batch.rev,
    fun j => (h.gig_ok j).sharp, fun j => by
      change Price _ ((Soft.mass ∘ t.f x) j - _)
      rw [h.mass]
      exact h.goal j⟩
  light := h.report.light
  detune j := (h.live j).beat.on.size
  hard j := (h.live j).feature.cable.page _ _
  symm j _ := (h.live j).feature.cable.sym (Set.mem_univ _)
  vanishes j := (h.live j).feature.ring
  peak j := (h.live j).feature.peak

  rev j := (h.live j).session.show_reverse (h.reverse j)
  active j := (h.live j).cable.page _ _
  mean j := (h.live j).feature.mean
  mixed j := (h.live j).feature.mixed

/-! ## Recovery at a fixed point -/

section

variable (h : t.Good x w) (fp : t.step x = x)
include h fp

lemma Good.room (j) :
    Room (t.session x j) (t.m x) (t.pack x j) ((t.session x j).act (t.m x)) 0 :=
  (h.live j).room (congrFun fp j)

variable [GenericTheory] [EE.Theory] [Cal.ZoomTheory] [Soft.CupTheory]
variable (r : Curtain (t.session x) (t.pack x) t.H (t.g x))
include r

local notation "bill" => (s 477 : ℝ)

lemma Good.private_disk {j c} (solo : Soft.Solo t.S j c bill) :
    Ward.Ready (space j (t.session x j).δ (disk c)) bill
      ((t.session x j).act (t.m x)) := by
  have bill_ok : w ≤ bill := by price [h.wide.upper]
  have d : Floor bill (disk c) := Floor.area solo.good (by tune_time)
  have l := h.live j
  have u := h.room fp j
  have a := l.cable.mono bill_ok d.outer
  refine ⟨a.page _ _,fun _ z => a.sym z,fun _ z => l.cost (d.outer z),
    fun z ψ => (u.det l.outer (d.outer z) ψ).low, ?_, ?_⟩
  · exact fun {Z} z => u.vacuum l.outer (r.gap j) (d.outer z)
      (h.report.exact_disk solo r.gauge Z z)
  obtain ⟨solve,o⟩ := h.sharp.privilege bill_ok solo r.gauge
  rw [h.mass] at o
  let q : Party j := ⟨t.gig x j,t.m x,t.table x,solve⟩
  have k : q.Good bill (disk c) :=
    ⟨⟨_,_,l⟩,congrFun fp j,d,o⟩
  exact k.series.restorable (by tune_time)

omit r in
lemma Good.recovery (c : Conserving (t.flock x) t.S t.H) :
    Recovery (t.flock x) t.S t.H := by
  have r := curtain h.report (h.room fp) h.reverse c
  refine ⟨r.core,r.gauge,?_,?_⟩
  · intro j φ p hp
    have z : pinpoint j (bot2 p) ∈ Soft.buffer :=
      fun i => (hp i).trans (by norm_num)
    have e := Soft.buffer_halo z
    have u := h.room fp j
    have o := (h.live j).outer
    refine ⟨u.proper o e _,?_⟩
    rw [← view_space (D:=Soft.halo),← Ward.Space.view_density,view_space,fill]
    exact u.vacuum o (r.gap j) e (r.miss j _ z) _
  · intro j cup fits vanish
    exact h.private_disk fp r ⟨fits.1,fits.2,fun Z z => vanish ⟨Z,z,rfl⟩⟩

end

/-! ## Fixed point and continuous tuning -/

variable [LightTheory] [PatchTheory]

structure Move (d : K → Tour) (w : ℝ) : Prop where
  wide : ∀ u ∈ delta, (d u).Wide w
  tune : Arc (fun u => (d u).θ)
  source (a) : Arc (fun u => (d u).S a)
  gauge (a) : Arc (fun u => (d u).H a)

lemma Move.ride {d} (h : Move d w) {y : K → Band}
    (a : Arc y) (m : ∀ u ∈ delta, y u ∈ club) :
    Arc (fun u => (d u).step (y u)) ∧ Flying (fun u => (d u).flock (y u)) := by
  have b u hu : (d u).Good (y u) w := ⟨h.wide u hu,m u hu⟩

  have k : Arc (fun u => knob (y u)) :=
    arc_pi_iff.mpr (fun j => arc_pi_iff.mp (Lyrics.arc_trim (a j).1) 0)
  have tab : Arc (fun u => (d u).table (y u)) := by
    refine Round.run_hol (h.tune.pair k) (fun u hu => ?_)
    simpa [disc] using (h.wide u hu).high.pair ((b u hu).knob_price.high (by tune_time : 0 < loadVal))
  have g (j) : Gig.Moves (fun u => (d u).gig (y u) j) :=
    ⟨fun u hu => (b u hu).gig_ok j,tab j,a j⟩
  have pa j := (g j).pack
  have field := Soft.arc_globalSolve (fun u hu => (b u hu).batch)
    (fun u hu => (h.wide u hu).toSeam) pa h.source h.gauge
  have jam (j) : Gig.Jam _ _ _ _ _ _ := {
    live := fun u hu => (b u hu).live j
    moves := g j
    soft := by
      intro Z z
      have v : point (place j Z) ∈ kBelt :=
        PatchTheory.tube_belt (Atlas.Geometry.chart_maps (by
          change bot2 (atX (place j Z)) ∈ Mer.thin
          simpa [atX] using Soft.halo_thin j z))
      exact ((Arc.const _).mul (field _ v)).mul (.const _)
    feed := fun _ _ _ => Arc.const _
  }
  exact ⟨arc_pi_iff.mpr (fun j => (jam j).step),
    Soft.arc_payload pa,fun j => (jam j).session.show_arc,
    fun j => (jam j).session.detune⟩

lemma Wide.basin (h : t.Wide w) : BasinZ t.step club :=
  have k : Move (fun _ => t) w :=
    ⟨fun _ _ => h,Arc.const _,fun _ => Arc.const _,fun _ => Arc.const _⟩
  haveI : PriceComplete Band := instPriceCompleteForallOfPriceGroup
  choir.basin zero_lt_one (fun _ a => Good.step_size ⟨h,a⟩) (fun _ a m => (k.ride a m).1)

lemma Wide.good (h : t.Wide w) : t.Good t.best w :=
  ⟨h,h.basin.mem⟩

lemma Move.flying {d} (h : Move d w) : Flying (fun u => (d u).finale) := by
  have : ArcLimitZ Band := Audio.arcLimit
  have a : Arc (fun u => (d u).best) :=
    arc_fixedZ (fun u hu => (h.wide u hu).basin)
      ⟨_,Arc.const 0,fun _ _ => choir.mem⟩
      (fun _ r m => (h.ride r m).1)
  exact (h.ride a (fun u hu => (h.wide u hu).basin.mem)).2

/-! ## Edit -/

lemma Wide.edit {S H} (h : t.Wide w) (k : Wide ⟨t.θ,S,H⟩ w)
    (e : Set.EqOn (t.finale.soft S H) (t.finale.soft t.S t.H) shore) :
    finale ⟨t.θ,S,H⟩ = t.finale := by
  let u : Tour := ⟨t.θ,S,H⟩
  have a : u.Good t.best w := ⟨k,h.good.mem⟩
  change Set.EqOn (u.g t.best) (t.g t.best) shore at e
  have s (j) : u.session t.best j = t.session t.best j := by
    refine (a.live j).same (h.good.live j) (fun Z z => ?_) (fun _ _ => rfl)
    unfold Soft.here m pullG
    rw [e (shore_buffer j z)]
  have b : u.best = t.best := by
    apply k.basin.eq a.mem
    exact (show u.step t.best = t.step t.best from
      funext fun j => Gig.step_congr (s j)).trans h.basin.fixed
  change u.flock u.best = _
  rw [b,finale,flock,flock,funext s]
  rfl

end Tour

/-! ## Lipschitz -/

namespace Tour
variable {w : ℝ}
section
omit [Ridge]

private lemma stick {A : Type} [AddCommGroup A] [Module K A] {f g : KV 4 → A}
    (h : Function.support f ⊆ kSourceAnn) (k : Function.support g ⊆ kSourceAnn) (c : K) :
    Function.support (c • (f-g) + g) ⊆ kSourceAnn := by
  intro x hx
  by_contra n
  have a : f x = 0 := not_ne_iff.mp fun z => n (h z)
  have b : g x = 0 := not_ne_iff.mp fun z => n (k z)
  exact hx (by simp [a,b])

private lemma lineM {f g} (h : KSourceM w f) (k : KSourceM w g) (c : K) :
    KSourceM w (c • (f-g) + g) where
  support := stick h.support k.support c
  lifts := ((LiftsOn.const c).smul (h.lifts.sub k.lifts)).add k.lifts
  hol a := ((Hol.const c).smul ((h.hol a).sub (k.hol a))).add (k.hol a)
  symm a := (((h.symm a).sub (k.symm a)).smul c).add (k.symm a)
  toric a := ⟨fun z => by simp [(h.toric a).time z,(k.toric a).time z],
    fun z => by simp [(h.toric a).axial z,(k.toric a).axial z,mul_add,add_mul,mul_sub,sub_mul]⟩
  rev a := by
    have v := h.rev a
    have u := k.rev a
    unfold AxK.ReversibleAt at *
    simp [v,u,mul_add,add_mul,mul_sub,sub_mul]

private lemma lineV {f g} (h : KSourceV w f) (k : KSourceV w g) (c : K) :
    KSourceV w (c • (f-g) + g) where
  support := stick h.support k.support c
  lifts := ((LiftsOn.const c).smul (h.lifts.sub k.lifts)).add k.lifts
  hol a := ((Hol.const c).smul ((h.hol a).sub (k.hol a))).add (k.hol a)
  time a z := by simp [h.time a z,k.time a z]
  axial z a := by simp [h.axial,k.axial,Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_sub]
  rev a := by simp [h.rev,k.rev,Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_sub]

end

def line (t u : Tour) (c : K) : Tour :=
  ⟨t.θ,c • (t.S-u.S)+u.S,c • (t.H-u.H)+u.H⟩

variable {t u : Tour} {p : ℝ}

private lemma line_moves (h : Wide t w) (k : Wide u w)
    (d : Price p (t.S-u.S)) (e : Price p (t.H-u.H)) :
    Move (fun z => line t u (z * (mon (p-10*w))⁻¹)) w where
  tune := .const _
  source _ := ((Arc.id.mul (.const _)).smul (.const _)).add (.const _)
  gauge _ := ((Arc.id.mul (.const _)).smul (.const _)).add (.const _)
  wide z hz :=
    have c := (show High 0 z from hz).price.mul (ExactPrice.mon (p-10*w)).inv.price
    have r : 10*w ≤ 0 + -(p-10*w)+p := by price []
    { h with
      sourceS := lineM h.sourceS k.sourceS _
      sourceH := lineV h.sourceH k.sourceH _

      priceS := ((c.smul d).mono r).add k.priceS
      priceH := ((c.smul e).mono r).add k.priceH
      zeroS := fun j Z y => by simp [line,h.zeroS j Z y,k.zeroS j Z y]
      zeroH := fun j Z y => by simp [line,h.zeroH j Z y,k.zeroH j Z y] }

variable [Atlas.Geometry] [PatchTheory] [Radii.Spec] [KRespond]

private lemma low_core {x : Flock} (h : Quality x w t.θ t.S t.H) (a : KV 4) :
    Price (-hVal) (x.core a) := by
  by_cases e : x.core a = 0
  · rw [e]; exact .zero
  have z := (h.support e).1
  have m := PatchTheory.tube_belt z
  obtain ⟨q,_,d⟩ := PatchTheory.depth (Atlas.Geometry.project_maps z)
  exact (h.core a m _ (PatchTheory.project_depth z d)).mono
    (by price [min_le_right q (0.9*hVal)])

variable [Arts] [FourierTheory] [Vortex.Book] [ArcTheory] [TransferTheory] [ElemTheory]
variable [IntegrationTheory] [Soft.LogTheory] [Ridge.Valid] [LightTheory] [Soft.World]

lemma Wide.lip (h : Wide t w) (k : Wide u w) (θ : t.θ = u.θ)
    (d : Price p (t.S-u.S)) (e : Price p (t.H-u.H)) :
    Close (p - s 475) t.finale u.finale := by
  let a := mon (p-10*w)
  have r : ExactPrice (p-10*w) a := .mon _
  let l z := line t u (z * a⁻¹)
  have m : Move l w := line_moves h k d e
  have fee {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
      (f : Flock → A)
      (b : ∀ v : Tour, Wide v w → Price (-hVal) (f v.finale))
      (c : Arc (fun z => f (l z).finale)) :
      Price (p - s 475) (f t.finale - f u.finale) := by
    by_cases n : 0 < p-10*w
    · have v := c.price_sub (fun z y => b _ (m.wide z y)) (r.high_iff.mpr n) zero_mem_delta
        (by simpa using r.price : Price (p-10*w) (a-0))
      rw [show l a = t by simp [l,line,r.ne_zero],show l 0 = u by simp [l,line,θ]] at v
      exact v.mono (by price [h.upper])
    exact ((b t h).sub (b u k)).mono (by price [h.upper,le_of_not_gt n])
  exact {
    core := fun y => fee (fun x => x.core y)
      (fun _ g => low_core g.good.quality y) (m.flying.core y)
    hard := fun j Z ψ => fee (fun x => x.hard j Z ψ)
      (fun _ g => (g.good.quality.peak j Z ψ).mono (by tune_time)) (m.flying.hard j Z ψ)
    detune := fun j => fee (fun x => x.detune j)
      (fun _ g => (g.good.quality.detune j).mono (by tune_time)) (m.flying.detune j)
  }

end Tour

/-! ## Assembly -/

variable [Radii.Spec] [Arts] [FourierTheory] [Vortex.Book] [KRespond]
variable [IntegrationTheory] [ArcTheory] [ElemTheory]

@[instance_reducible] def family : RawFamily where
  solve θ S H := Tour.finale ⟨θ,S,H⟩

attribute [local instance] family

variable [Ridge.Valid] [TransferTheory] [Soft.LogTheory] [Soft.World]
variable [LightTheory] [PatchTheory] [Atlas.Geometry]

open Tour

theorem island : Island where
  shoal h j _ z ψ := ((Tour.wide h).good.live j).shoal z ψ

theorem theory [GenericTheory] [Cal.ZoomTheory] [EE.Theory] [Soft.CupTheory] :
    Theory where
  quality h := (Tour.wide h).good.quality
  recovery h c := (Tour.wide h).good.recovery (Tour.wide h).basin.fixed c
  edit h k := (Tour.wide h).edit (Tour.wide k)
  lip h k := (Tour.wide h).lip (Tour.wide k) rfl
  arc {w θ S H} h a b c :=
    (show Move (fun u => ⟨θ u,S u,H u⟩) w from
      ⟨fun u z => Tour.wide (h u z),a,b,c⟩).flying

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.T.RawVac.family
  SmoothBranching.ADS.Ext.T.RawVac.island SmoothBranching.ADS.Ext.T.RawVac.theory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.RawVac
