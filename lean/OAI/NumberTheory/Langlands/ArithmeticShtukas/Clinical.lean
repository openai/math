module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Stages
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.ArcRY.VPath
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Island.Mark
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch.Twin
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hanger
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Harbor

/-!
# Vertical chronology for trials

Month expansion may have any previous frames. To use this file, let
`U` denote the frame just before the VTraj angles. If `b` is the branch
from the old year frame to `U`, fix an old year `i` and use `D := b.over i`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas
open ArcRY Filter

namespace RX

open VTraj _root_.Topology

variable {O J : Type} [Fintype J] [DecidableEq J]
variable (p : Nat.Primes) (x y : J) (U : UFrame O) (ν c u : O → Multiplier)

section
variable {p y}

abbrev sigil (r : Stride p y) (e : Bool) : RX.Mark p where
  a := r.band.a
  z := ⟨r.band.z e, r.band.fits e⟩
  w := Cloud.normalize r.w.W
  h := r.w.h + r.w.step + r.w.step

open LatticeModifications FieldSetup Supply in
lemma mark_island {F : Type} [Field F] [NumberField F]
    (g : Config F) (l : g.setup.Scope p) (X : Col → g.clock.Color)
    {s : Stage g.d.N} {j : s.Packet}
    (r : Stride p j) (e) :
    (r.island g l X).mark e = sigil r e := rfl

end

abbrev markLong (e : Bool) (j) := sigil ((longTrip p x y U ν c).stride j) e
abbrev markThin (e : Bool) (j) := sigil ((thinTrip p x y U ν c u).stride j) e

variable (eq : ∀ o, (u o).val = (ν o).val * (c o).val)

local notation "b" => after p x U ν
local notation "n" => markThin p x y U ν c u
include eq

omit [DecidableEq J] in
private lemma span_core (f : Ix p J O → Mark p)
    (e : ∀ j, (f j).w = Cloud.normalize (W c j))
    (g : ∀ j, (f j).z.1 = z j) (o : O) :
    VSpan ((b).over o) x lag z f (u o).val := by
  refine ⟨(u o).property, Q ν, Q_pos ν, pace p x U ν o, ?_⟩
  have back : ∀ᶠ j in ((b).over o).f, root j = o := (b).back o
  filter_upwards [back] with j back
  refine ⟨?_, g j⟩
  rw [e, Cloud.normalize_pos (W_pos ..), ← back]
  exact W_eq c ν j (eq _)

lemma spanLong (o : O) :
    VSpan ((b).over o) x lag z (markLong p x y U ν c true) (u o).val :=
  span_core _ _ _ _ _ _ eq _ (fun _ => rfl) (fun _ => rfl) o

lemma spanThin (o : O) :
    VSpan ((b).over o) x lag z (n true) (u o).val :=
  span_core _ _ _ _ _ _ eq _ (fun _ => rfl) (fun _ => rfl) o

lemma hushThin (D : UFrame O)
    (small : Tendsto (fun o => (u o).val) D.f (𝓝[>] 0)) (e : Bool) :
    Mark.Hushed ((b).after D) (n e) := by
  let E := (b).after D
  have rootD : Tendsto root E.f D.f := (b).tendsto_after D
  have h := (tendsto_nhds_of_tendsto_nhdsWithin small).comp rootD
  have tiny : Tendsto (fun j => (n e j).h) E.f (𝓝 0) := by
    simpa only [Real.sqrt_zero, mul_zero, add_zero] using!
      ((h.sqrt.add (h.const_mul 3)).add (h.const_mul 3))
  have wide : ∀ᶠ j in E.f, (n e j).a.c ≤ (n e j).w := by
    apply (b).eventually_after_iff.mpr
    refine Eventually.of_forall fun o => ?_
    filter_upwards [(spanThin p x y U ν c u eq o).wide
      (fun k => Cyc.v (Cyc.base p (k x)))] with j h
    exact le_trans (le_of_lt (n false j).z.property.1) h
  intro ε ep
  filter_upwards [tiny.eventually (gt_mem_nhds ep), wide] with j h w
  change (n e j).h < ε at h
  exact ⟨h, (mul_lt_mul_of_pos_left h (n e j).a.pos).trans_le
    ((mul_comm _ _).trans_le (mul_le_mul_of_nonneg_left w ep.le))⟩

end RX

namespace Hanger

open scoped Ac
open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup Filter RX

variable {F : Type} [Field F] [NumberField F] {cfg : Config F}
variable [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
open Diagonal WireSys VTraj _root_.Topology
variable [Serre.Available.{0}] [Brew] [Blend] [Reamp.{0}]
variable (W : Hanger cfg)
variable (d : Donor W.T.K) (h : d.p ∉ cfg.S₀)
variable (S : Finset Nat.Primes) (hs : d.p ∉ S)
variable (s : Stage cfg.d.N)

abbrev ampule := Tempest.stockOf (W.gdress S s)
abbrev clinician := Tempest.radioConsole (W.gdress S s)

abbrev spritz (k : s.Packet → ℤ) : W.lagRx d h S s.Packet :=
  W.pspec S s (W.τ s) d h (d.frobs k)

omit [Reamp] in
theorem hits_spritz (k) :
    W.hitsLag d h S hs k (W.spritz d h S s k) := by
  intro j X x
  have turn : (W.mic d h S hs).r.turn 1 k j = Hall.extend (d.frobs k) j := by
    cases j with
    | none => rfl
    | some i =>
      change 1 * d.F ^ k i = d.F ^ k i
      exact one_mul _
  rw [turn]
  exact W.pspec_axis S s (W.τ s) d h _ j x

variable [RankQuotients.{0}] [W.Reception] [W.Installed]
variable [(W.T.levelLock S).CanFold]

variable {O : Type} (U D : UFrame O) (ν c u : O → Multiplier)
variable (eq : ∀ o, (u o).val = (ν o).val * (c o).val)

section Long

variable (x y : s.Packet)

local notation "B" => after d.p x U ν
local notation "m" => markLong d.p x y U ν c
local notation "g" => W.clinician S s
local notation:max "Test " e:max => W.Audition d h S hs (UFrame.Branch.after B D) (m e) y lag g
  (fun _ => ()) (Emb.id _) (Spec.id _)

include eq

theorem long_trial_false [W.T.SecantLaws] :
    Test false (fun i {_} a => W.answerH d h g (W.spritz d h S s (lag i)) (m false i).w a) := by
  apply W.audition_lag
  exact W.landing_span d h S hs (months B D) m lag (fun _ => rfl)
    (spanLong d.p x y U ν c u eq) y (fun _ => W.spritz d h S s)
    (fun _ => W.hits_spritz d h S hs s) (fun _ => rfl)

theorem long_trial_true
    {A : Stock W.bg.N.op W.store}
    {C : Cloud} {Z : TFun W.bg.N.op C.N}
    {w : Weather (W.ampule S s) A C Z}
    (forecast : W.Forecast d h S hs g w x y)
    (hw : w.Long)
    (large : Tendsto (fun o => (u o).val) D.f atTop) :
    Test true (fun i {_} a => W.answerV d h S hs g y (lag i) (z i) (m true i).w a) := by
  let : (W.ampule S s).Sound := (Tempest.yachtOf (W.gdress S s)).sound_hull
  exact W.audition_long d h S hs _ (m true) y lag g (months B D) _
    forecast hw large (Eventually.of_forall (spanLong d.p x y U ν c u eq))

end Long

section Thin

variable (ht : s.size < cfg.d.N)
variable (r : (W.gsys S (s.next ht)).Spec (W.gsys S s))

abbrev pleated : Tie (W.ampule S (s.next ht)) (W.ampule S s) :=
  (W.clinician S (s.next ht)).tie (W.clinician S s) r.op
    ((W.T.levelLock S).reindex (grow s)).op

variable [W.B.Valid] [W.T.Valid] [SecondCountableTopology W.T.K] [HaveDiagFlat]
variable (p : Pleat s r)
variable (small : Tendsto (fun o => (u o).val) D.f (𝓝[>] 0))
variable {Θ : Type} (age : O → Θ)

local notation "x" => s.tail.castSucc
local notation "y" => Fin.last s.size
local notation "k" => s.next ht
local notation "g" => W.clinician S k
local notation "j" => W.clinician S s
local notation "B" => after d.p x U ν
local notation "m" => markThin d.p x y U ν c u
local notation "qt" => W.pleated S s ht r
local notation:max "Test " e:max => W.Audition d h S hs (UFrame.Branch.after B D)
  (m e) y lag g (age ∘ root) (Tie.inc qt) (Tie.res qt)

omit [Reamp] [RankQuotients] [W.Reception] [W.toPalace.Installed]
  [W.B.Valid] [W.T.Valid] [SecondCountableTopology W.T.K] [HaveDiagFlat] in
private lemma month_root :
    ∀ᶠ o in D.f, ∃ θ, ∀ᶠ i in ((B).over o).f, (age ∘ root) i = θ :=
  Eventually.of_forall fun o =>
    ⟨age o, ((B).back o).mono fun _ h => congrArg age h⟩

include eq p small

theorem thin_trial_false [W.T.SecantLaws] :
    Test false (fun i {_} a =>
      W.answerH d h j (W.spritz d h S s (lag i ∘ Fin.castSucc)) (m false i).w a) := by
  have sp := spanThin d.p x y U ν c u eq
  have hit := W.touchdown_span d h S hs (months B D) m s lag (fun _ => rfl) sp
    (fun _ l => W.spritz d h S s (l ∘ Fin.castSucc))
    (fun _ _ => W.hits_spritz d h S hs s _) (fun _ => rfl)
  exact W.audition_touchdown d h S hs _ (m false) y lag g (months B D) j
    (age ∘ root) (month_root ..) (p.binds ..)
    (hushThin d.p x y U ν c u eq D small false) hit

theorem thin_trial_true
    {C : Cloud} {Z : TFun W.bg.N.op C.N}
    {w : Weather (W.ampule S k) (W.ampule S s) C Z}
    (forecast : W.Forecast d h S hs g w x y)
    (hw : w.Laws qt) :
    Test true (fun i {_} a =>
      W.answerV d h S hs g y (lag i) (z i) (m true i).w ((qt).inc a)) := by
  exact W.audition_short d h S hs _ (m true) y lag g (months B D) _ j
    (age ∘ root) (month_root ..) (p.binds ..) (hushThin d.p x y U ν c u eq D small true)
    forecast hw small (Eventually.of_forall (spanThin d.p x y U ν c u eq))

end Thin

section Lag

variable [W.T.SecantLaws]
variable {I J : Type} {R : UFrame I} {V : UFrame J} (t : Ketch.Twin s R V)

theorem lag_trial (good : t.Good) (i : I) (e : Bool)
    (n : Draw.Ix J → Mark d.p)
    (width : ∀ j, (n j).w = Cloud.normalize (t.W j))
    (base : ∀ j, (n j).z.1.1 = Cyc.base d.p (t.k e j.1 t.y)) :
    W.Audition d h S hs (t.leg.over i) n t.y (fun j => t.k false j.1)
      (W.clinician S s) (fun _ => ()) (Emb.id _) (Spec.id _)
      (fun j {_} a => W.answerH d h (W.clinician S s)
        (W.spritz d h S s (t.k e j.1)) (n j).w a) := by
  apply W.audition_lag
  refine ⟨fun j => t.k e j.1, fun _ => W.hits_spritz d h S hs s _,
    ⟨?_, ?_⟩, Eventually.of_forall (fun j p hn => ?_), Eventually.of_forall base⟩
  · exact (good.fresh e i).reindex ⟨_, (Draw.after V).tendsto_after (t.b.over i)⟩
  · intro price
    apply (Draw.after V).eventually_after_iff.mpr
    refine Eventually.of_forall fun j => ?_
    filter_upwards [tendsto_atTop.mp (Draw.tendsto V (t.c ∘ t.b.base) j)
      (price (W.spritz d h S s (t.k e j))), (Draw.after V).back j] with r hr he
    change r.1 = j at he
    rw [width, Cloud.normalize_pos (Draw.width_pos _ _), he]
    exact hr
  · cases e
    · rfl
    · exact good.agree _ hn

end Lag

end Hanger
end OAI.NumberTheory.Langlands.ArithmeticShtukas
