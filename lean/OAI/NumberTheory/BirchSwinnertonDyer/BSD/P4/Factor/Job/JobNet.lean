module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Net.Sunrise
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Arms
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.CanSend.Send
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Factor.Job.Summons

/-!
# Test net for insertion

The diagrams tested are further pulls, increases, and compatibility
with the letter operation and with any background operation.
-/

@[expose] public noncomputable section
universe u v w h

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Factor.Job
open _root_.CategoryTheory CategoryTheory P2 Log Short Net
open scoped NNReal
variable {α β γ I : Type} {R : Realization} [R.World] {Φ : Drapery.{u,v,w,h} R} {M : ModelPlan} {n : ℕ∞}
    {b : Budget α} (C : Catalog R M n)
    (j : Job R M n b I Φ) [Fintype I] [LinearOrder I]
    (L : ℝ≥0)


structure Walk {r : β → α} {s : γ → β} (d : OTb (b.comp r) I)
    (d' : OTb (b.comp (r ∘ s)) I) where
  climb : d.reindex s (.refl _) ≤ d'
  bg : BrushAll ∅ j.O j.O
  ring : Bool

def net : Net b where
  Test _ r := {d // (j.pull r).Wide d}
  Walk _ _ d d' := Walk j d.val d'.val

abbrev test (i : j.net.Pt) : {d // (j.pull i.r).Wide d} := i.test

abbrev walk (e : j.net.Link) : Walk j (s:=e.s) (j.test e.src).val (j.test e.tgt).val := e.walk


def start : j.net.Weft I :=
  ⟨fun i => higher (j.test i).val, fun e =>
    (Twist.reindexMap _ _).monotone (j.walk e).climb⟩

abbrev middle := j.start.up j.bump.Δ.val
abbrev last := j.start.up j.bump.π.val

def ears : Audience j.net := fun i =>
  PLift <| (j.pull i.r).Wide ((j.test i).val - ((j.pull i.r).X L).val)

def backdrop : j.net.Fabric I :=
  ⟨.bare j.bump.O, fun e _ => (j.walk e).bg _⟩

def carrier : j.net.Ferry where
  word := j.bump.unary
  fixed := ⟨j.a.ι,fun _ => rfl⟩
  baton := j.bump.baton
  ring e := (j.walk e).ring

section

omit [Fintype I] [LinearOrder I]

lemma send [Fintype I] [LinearOrder I] : CanSend b.bump.u (fun _ => j.a.neg) j.carrier.word :=
  CanSend.ins j.a j.bump.hc

abbrev active := j.carrier.withAt j.x j.backdrop

lemma active_word [Fintype I] [LinearOrder I] : j.active.word = j.bump.P := rfl

lemma ready [Fintype I] [LinearOrder I] : Ready C j.bump.A j.backdrop :=
  ⟨⟨j.bump.okA⟩⟩

lemma activeReady [Fintype I] [LinearOrder I] : Ready C j.bump.B j.active :=
  j.carrier.ready_withAt ⟨⟨j.bump.ok⟩⟩ _

abbrev charge := j.bump.ok.margin


lemma higher_dawn [Fintype I] [LinearOrder I] {d} (h : j.Wide d) :
    Dawn (rate₀ b) j.x (higher d) j.charge j.bump.delta := by
  have a : Air b.u d j.margin := ⟨h,fun i => (d.width i).controlled, fun i => (j.margin i).controlled⟩
  constructor
  suffices extra j.charge j.x j.bump.delta.val = j.bump.margin by
    rw [this]
    exact a.reindex _ _
  funext y
  rw [margin_apply,show j.bump.x = j.x from rfl]
  by_cases h : y = j.x
  · rw [h,extra_here,ite_eq_left rfl]
  · rw [extra_away _ _ h,ite_eq_right (Ne.symm h),zero_add]

lemma daylight [Fintype I] [LinearOrder I] (L : ℝ≥0) :
    Daylight (j.ears L) j.x j.charge j.start j.middle j.last j.bump.delta (j.bump.dur L) := by
  refine ⟨fun _ => rfl, ?_, fun i => higher_dawn _ (j.test i).2, fun i => higher_dawn _ (j.test i).2.half,
    fun i => higher_dawn _ (j.test i).2.shift, ?_⟩
  · intro i
    change _ + _ + i.pin j.bump.Δ.val = _ + i.pin j.bump.π.val
    rw [π_eq, add_assoc]
    rfl
  · intro i a
    suffices (j.pull i.r).Wide (((j.test i).val + (j.pull i.r).Δ.val) - ((j.pull i.r).X L).val) from higher_dawn _ this
    rw [add_sub_right_comm]
    exact a.down.half


lemma paid [Fintype I] [LinearOrder I] : PaidFor M j.backdrop j.charge :=
  Paid.bare (j.ok.valid.ctrl.comp Prod.fst)
    (fun i => (j.ok.margin i).controlled.comp Prod.fst)
    (fun _ _ => le_rfl)

abbrev fee := j.bump.hc.mult j.bump.g

lemma short [Fintype I] [LinearOrder I] (L : ℝ≥0) : Short.Small (rate₀ b) (j.bump.dur L).val :=
  (j.dur L).val.controlled.comp Prod.fst

lemma gap [Fintype I] [LinearOrder I] : UnitScale b.bump.u (j.bump.delta.val - j.fee : Amount b) := by
  change UnitScale _ (j.bump.hc.mult (j.bump.tag _) - j.bump.hc.mult _ : Amount b)
  rw [← map_sub,j.bump.tag_eq]
  exact (UnitScale.const _ (sub_pos.mpr j.bump.cost)).mul (UnitScale.exp j.bump.hc)

lemma rate [Fintype I] [LinearOrder I] : j.carrier.Rate j.fee := by
  refine ⟨WrdCtrl.ins _ (fun _ => ()) (j.hc.comp Prod.fst), fun i => ?_,
    (j.hc.mult j.g).controlled.comp Prod.fst⟩
  change safe (Wrd.ins j.a () (j.bump.c i)) () ≤ _
  simp [safe, fee]
  exact mul_le_mul_of_nonneg_right j.hg (Real.exp_pos _).le


lemma range [Fintype I] [LinearOrder I] (L : ℝ≥0) {r : Duration b.bump} {v}
    (hr : r ≤ j.bump.dur L)
    (h : Cycle.Time r j.fee (bell j.bump.delta (j.bump.dur L)) v) :
    Germ.Range (-j.bump.g) j.bump.g j.bump.c v r
      (bell j.bump.delta (j.bump.dur L)) (bell j.bump.delta (j.bump.dur L)+r) := by
  refine ⟨hr.trans (le_add_of_nonneg_left (add_nonneg j.bump.delta.2 j.bump.delta.2)),
    le_add_of_nonneg_right r.2, fun i => ?_, fun i => h.2 i, ?_⟩
  · rw [neg_mul, ← sub_eq_add_neg]
    exact le_sub_iff_add_le.mpr (h.1 i)
  · refine ⟨2*(j.bump.tag j.bump.a+L), fun i => ?_⟩
    have t : r.val i ≤ (j.bump.dur L).val i := hr i
    simp [bell, delta,dur] at t ⊢
    let k := (j.bump.tag j.bump.a)*Real.exp (j.bump.c i)
    change k+k+_+_ ≤ _
    unfold k
    linarith

lemma seeds [Fintype I] [LinearOrder I] (L : ℝ≥0) (h : j.Backing C) :
    NoonSeeds Φ C j.carrier j.bump.Z j.fee j.bump.delta (j.bump.dur L) := by
  intro v hv
  have b := j.carrier.boot C fun i => (j.bump.trio i).allowsZ
  exact ⟨b,h (.inr rfl) b (j.range L le_rfl hv)⟩

abbrev home := Tier.root j.net Φ j.bump.B

lemma manageable [Fintype I] [LinearOrder I] : Manageable j.home :=
  Bound.ExpLin.const _ (↑(1:ℕ))

end

abbrev markTime := bell j.bump.delta (j.bump.dur L)

structure Map where
  D : Walls α (Plus I)
  cabin : Cabin M j.bump.B j.bump.Y j.bump.A D
  E : Edge b.bump.u
  strand : Strand (j.ears L) C j.home cabin j.x j.backdrop j.charge j.carrier j.fee E
  k : Dogleg strand j.start j.middle j.last j.bump.delta (j.bump.dur L)
  time : Cycle.Time 0 j.fee (j.markTime L) (E.w + j.bump.delta.val)
  solved : k.Solved (j.markTime L)

namespace Map
variable {C j L} (m : Map C j L)

abbrev start := m.E.w + j.bump.delta.val
abbrev width := Cove.Height m.start

lemma range : Germ.Range (-j.bump.g) j.bump.g j.bump.c m.start 0 (j.markTime L) (j.markTime L) := by
  simpa only [add_zero] using j.range L (j.bump.dur L).2 m.time

end Map

lemma chart (h : j.Backing C) : Nonempty (Map C j L) := by
  obtain ⟨D,cab,space⟩ := cabin_trio j.bump.trio
  obtain ⟨E,g,k,time,solved⟩ := sunrise j.home cab (j.daylight L) space j.manageable
    (j.short _) (j.short L) j.gap (j.ready C) (Set.Subset.refl _) j.paid j.rate j.send
    (j.seeds C L h)
  exact ⟨⟨_,cab,E,g,k,time,solved⟩⟩

abbrev stamp (i : j.net.Pt) := (j.test i).val

abbrev point (r : β → α) {D} (d : (j.pull r).Wide D) : j.net.Pt := ⟨_,r,⟨D,d⟩⟩

abbrev here {D} (d : j.Wide D) := j.point id d

abbrev quiet : BrushAll ∅ j.O j.O := fun _ => .id _ _

def Rest (e : j.net.Link) := (j.walk e).ring = false ∧ (j.walk e).bg = j.quiet

abbrev knock (ring : Bool) (a : BrushAll ∅ j.O j.O) {D} (d : j.Wide D) : j.net.Link :=
  ⟨j.here d,_,id,⟨_,d⟩,⟨le_rfl,a,ring⟩⟩

abbrev hit {D} (d : j.Wide D) := j.knock true j.quiet d

abbrev tap (a : BrushAll ∅ j.O j.O) {D} (d : j.Wide D) := j.knock false a d

abbrev hike (r : β → α) (s : γ → β) {D D'}
    (d : (j.pull r).Wide D) (d' : (j.pull (r ∘ s)).Wide D') (h : D.reindex s (.refl _) ≤ D') :
    j.net.Link :=
  ⟨j.point r d,_,s,⟨_,d'⟩,⟨h,j.quiet,false⟩⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Factor.Job
