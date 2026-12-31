module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Dawnfold.LaunchPass
public import OAI.NumberTheory.Langlands.Spec

/-!
# An interpolation pontoon: far crossing and near tether
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Dawnfold

open scoped Ac
open LatticeModifications Slot FieldSetup Filter

variable [GenericKit.{0}] [VelocityKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {I : Type} {U : UFrame I} {B : Backdrop} {o : Outpost B}
  {l : S.Scope o.p} {a : S.QuakeShape} {f : Supply.Face}
local notation "T" => Terrain l (fun _ => a)

variable {W X : I → WireSys B.N}

variable (W o l a) in
structure Pontoon where
  site : I → ℤ → Terrain l (fun _ => a)
  showAt : ∀ i, ℤ → (W i).Spec o.sys
  crossing : ∀ i, (W i).Junction (fun _ : ℤ => o.sys)

namespace Pontoon

variable (c : Pontoon (W := W) (o := o) (l := l) (a := a))

abbrev far : Mission.Run W o l (fun _ => a) :=
  fun i => ⟨ℤ,Night,c.site i,c.crossing i⟩

abbrev base : I → Terrain l (fun _ => a) := fun i => c.site i 0

structure Floats (i : I) : Prop where
  valid : (c.far i).Valid
  shows {V} (x : (W i).pred V) : (c.crossing i).rel x (fun k => (c.showAt i k).sp x)

/-- Display exactly at zero over the whole near angle. -/
structure Docked (tie : ∀ i, (W i).Spec (X i))
    (r : Mission.Run X o l (fun _ => a)) (i : I) : Prop where
  valid : (r i).Valid
  site : (r i).terrain = fun _ => c.base i
  shows {V} (x : (W i).pred V) :
    (r i).crossing.rel ((tie i).sp x) (fun _ => (c.showAt i 0).sp x)

/-- Slot launchpad at lagged targets of arbitrary cuts. Local in the era,
so in particular we can use it inside epochs too. -/
def Raises (U : UFrame I) (dc : ℝ) : Prop :=
  ∃ r d, Slot.Supply.{0} r l a ∧ r.admits o.vox d ∧
    ∀ᶠ i in U.f, ∀ {V} (x : (W i).pred V),
      Launch d (c.site i) (X := o.cast V) (fun k => (c.showAt i k).sp x) dc

variable {c} {dc : ℝ}

lemma Raises.launches (h : c.Raises U dc) {V : I → B.N} (x : ∀ i, (W i).pred (V i)) :
    Launches o.vox U c.site (X := fun i => o.cast (V i))
      (fun i k => (c.showAt i k).sp (x i)) dc := by
  obtain ⟨r,d,s,p,a⟩ := h
  exact ⟨r,d,s,p,a.mono fun i hi => hi (x i)⟩

lemma Raises.epoch (h : c.Raises U dc) (E : U.Epoch) :
    ∀ᶠ i in U.f, c.Raises (E.inn i) dc := by
  obtain ⟨r,d,s,p,a⟩ := h
  exact (E.eventually_iff.mp a).mono fun i hi => ⟨r,d,s,p,hi⟩

omit [VelocityKit] in
lemma climate {p : Mission.Run X o l (fun _ => a)} {t₀ : T}
    (e : ∀ᶠ i in U.f, (p i).terrain = fun _ => c.base i)
    (h : Terrain.Climate U f c.base t₀) :
    Terrain.Climate (p.during U) f p.site t₀ where
  toLegal := h.toLegal
  venue s hs x k := by
    change ∀ᶠ i in U.f, ∀ᶠ j in (p i).U.f, _
    filter_upwards [e,h.venue s hs x k] with i eq v
    simp only [Mission.Run.site,eq]
    exact Eventually.of_forall fun _ => v
  side s hs := by
    change ∀ᶠ i in U.f, ∀ᶠ j in (p i).U.f, _
    filter_upwards [e,h.side s hs] with i eq v
    simp only [Mission.Run.site,eq]
    exact Eventually.of_forall fun _ => v
  colors s hs m hm := by
    change ∀ᶠ i in U.f, ∀ᶠ j in (p i).U.f, _
    filter_upwards [e,h.colors s hs hm] with i eq v
    simp only [Set.mem_preimage,Mission.Run.site,eq]
    exact Eventually.of_forall fun _ => v

variable {r : Mission.Run X o l (fun _ => a)} {tie : ∀ i, (W i).Spec (X i)}
  {A : Badges} {z : I → Badge → ℕ}

/-- Unary pullback through the tie in the given era. -/
lemma pullback {t₀ t₁ : T}
    (flo : ∀ᶠ i in U.f, c.Floats i)
    (doc : ∀ᶠ i in U.f, c.Docked tie r i)
    (hot : c.Raises U 0)
    (pre : Terrain.Climate U f c.base t₀)
    (post : Terrain.Climate (c.far.during U) f c.far.site t₁)
    (rate : Tender.Rate U f A z)
    {x : Bid S W (Tender.lot A z)}
    (passes : Tender.Pass (Tender.hike c.far) U A z x) :
    Tender.Pass (Tender.hike r) U A z (fun i => (tie i).sp (x i)) := by
  have rf : r.Works U := doc.mono fun i hi => hi.valid
  have ff : c.far.Works U := flo.mono fun i hi => hi.valid
  have rn := rf.live (climate (doc.mono fun i hi => hi.site) pre) rate.toOn
  have fn := ff.live post rate.toOn

  let y : ∀ i, ℤ → o.Cuts S (A.withZoom (z i)) := fun i k => (c.showAt i k).sp (x i)
  have tf : c.far.Takes U x (fun j => y j.1 j.2) := flo.mono fun i hi => hi.shows (x i)
  have pf := (Terrain.pass_iff _ fn.valid _).mpr ((fn.wins tf).mp ((fn.pass_iff _).mp passes))
  have rk (i k) : rk (y i k) = rk (y i 0) :=
    ((c.showAt i k).rk_sp _).trans ((c.showAt i 0).rk_sp _).symm
  have pn := Launches.pass (x := y) (hot.launches x) rk pre rate pf
  have tn : r.Takes U (fun i => (tie i).sp (x i)) (fun j => y j.1 0) :=
    doc.mono fun i hi => hi.shows (x i)
  refine (rn.pass_iff _).mpr ((rn.wins tn).mpr ((Terrain.pass_iff _ rn.valid _).mp ?_))
  intro n
  change ∀ᶠ i in U.f, ∀ᶠ j in (r i).U.f, _
  filter_upwards [pn n,doc] with i pn hi
  simp only [Mission.Run.site,hi.site]
  exact Eventually.of_forall fun _ => pn

end Pontoon
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Dawnfold
