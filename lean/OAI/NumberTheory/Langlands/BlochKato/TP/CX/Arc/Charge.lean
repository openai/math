module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc.Collect
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc.OpenSupplyAPI
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc.Highwire
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc.Paid
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc.Certificate
import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc.Lacis
import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Asphalt

/-!
# Charging issues at the theater

* Match using Across (acrobat); post to goal.
* Via Collect: read even after erasing everything coming from
  ambiguity of VC lifts; recovery from Concert.supply.
* Board selection courtesy of Asphalt.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology ENNReal Classical
open TP
open Studio Scale
open scoped DC
open Twist
open Local Fabric

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc

open ENV Gazette

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
  {p : ℕ} [Fact p.Prime]

variable {s : Theater K p}
  {I : Type} [Fintype I] [DecidableEq I] {S : Shader p I}
  {x y z : ℕ}

open FIN CMP

variable (b : Band s S) (J : Finset ℕ) (B : Board) (D : NNReal)

local notation "Q" => b.bench J B D

abbrev windBack (D' : NNReal) (le : D ≤ D') :=
  s.T.lin fun n => backCut (Q) D' le (height p n)

variable {b J B D}

theorem Acrobatic.print {m : ℕ} {e : FIN.Edge J} {u v} (h : Acrobatic b J B D m e u v) :
    Prints (Q).rawTest m e u v := by
  obtain ⟨a,b,α,β,ha,hb,ea,eb,da,db,hm,hc⟩ := Welt.Across.matching h
  exact ⟨_,_,_,_,ha,hb,ea,eb,da,db,hm,hc⟩

namespace Concert
variable {ρ : AbsGal ℚ →* Matrix I I ℤ_[p]}
  {v : s.g.Medium I} {t : s.g.Medium MonoT}
  (h : Concert b ρ v t)
include h

omit h in
private theorem clear {R X Y Z : Type} [Ring R]
    [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y] [AddCommGroup Z] [Module R Z]
    {f : X →ₗ[R] Y} {g : Y →ₗ[R] Z} {x} (h : f x = 0) : (g.comp f) x = 0 := by
  rw [LinearMap.comp_apply,h,map_zero]

theorem mist (hz : z ∉ J) {σ} (m : s.g.Mist s.T J z t σ) :
    bill b J B D σ = 0 := by
  unfold bill
  apply clear
  exact funext fun i => h.vanished i σ hz B.C (m _ i.property)

theorem bill_down (D' : NNReal) (le : D ≤ D') (σ : s.g.Issue s.T I) :
    windBack b J B D D' le (bill b J B D' σ) = bill b J B D σ := by
  have he : (Q).cold ≤ (b.bench J B D').cold := deeper_cold (Q) D' le
  exact compare_merge s.T
    (fun i => guests b J B D' i σ)
    (fun i => guests b J B D i σ)
    (fun n i => ((((Q).vx i).up he).slot.f (height p n)).H 1)
    (fun i => h.exiting_any (B := B) (D := D') B.C i he (coldFare b J B D i) σ)

theorem seat_out (c : Cue b J B D) (σ : s.g.Issue s.T I) (i : ↥J) :
    ∀ᶠ ω in s.T.env,
      ((playOut b J B D i).slot.f (height p (s.T.idx ω))).H 1
        (s.T.rep (seats b J B D i σ) ω) =
      s.T.rep (bill b J B D σ) ω i := by
  filter_upwards [h.finale c i σ, rep_merge s.T (fun j => guests b J B D j σ)]
    with _ f m
  exact f.trans (congrFun m.symm i)

/-- Descended billing has inlaid projection credentials. -/
theorem inlaid (cue : ∀ᶠ D in atTop, Cue b J B D) (hz : z ∉ J)
    {Δ Y U W : Type} [AddCommGroup Y] [Module s.T.target.R Y]
    [AddCommGroup U] [Module s.T.target.R U] [AddCommGroup W] [Module s.T.target.R W]
    {q : Y →ₗ[s.T.target.R] U} {σ : Δ → Bool → Y →ₗ[s.T.target.R] s.g.Issue s.T I}
    {mute : ℕ → U → Prop} {coin : ℕ → ℕ → Seam K → U → Prop}
    (unit : W →ₗ[s.T.target.R] U)
    (surj : Function.Surjective q)
    (matchup : ∀ i j d, ∀ x ∈ J, ∀ y ∈ J, x ≠ y → ∀ a, Postcard a → coin x y a (q d) →
      s.g.Matched s.T z v t (σ i j d) x y a)
    (mist : ∀ i j d, ∀ x ∈ J, (q d = 0 ∨ mute x (q d)) →
      ∀ k, s.g.Faint s.T t x z ∅ (σ i j d x k))
    {peek : ℕ → ℝ → U → Prop}
    (check : ∀ x ∈ J, ∀ᶠ d in atTop, ∀ D : ℝ, d < D →
      ∀ y, (∀ i j, s.g.intake s.T x D D (σ i j y) = 0) → peek x d (q y))
    {α : ∀ D, U →ₗ[s.T.target.R] Δ → Bool →
      s.T.Obj (fun n => (b.bench J B D).Warm (height p n))}
    (eq : ∀ D d, α D (q d) = fun i j => bill b J B D (σ i j d)) :
    Nonempty <| Inlay s.T (b.bench J B 0)
      (fun x => peek x.val)
      (fun x => mute x.val)
      (fun e => coin e.x.val e.y.val (B.ribbon K e))
      unit (fun D => (α D).comp unit) := by
  have killed D (x : ↥J) (i j d) (m : q d = 0 ∨ mute x (q d)) :
      lace b J B D x (σ i j d) = 0 :=
    h.vanished x _ hz 0 (mist i j d _ x.property m)
  choose φ shift using fun D x =>
    descent surj σ (lace b J B D x) (fun i j d zero => killed D x i j d (.inl zero))
  have kill D (x : ↥J) u (m : mute x u) : φ D x u = 0 := by
    obtain ⟨d,rfl⟩ := surj u
    rw [shift]
    exact funext fun i => funext fun j => killed D x i j d (.inr m)
  refine ⟨⟨φ,kill,?_,?_,?_⟩⟩
  · intro D D' le x u i j
    obtain ⟨d,rfl⟩ := surj u
    erw [shift D' x d, shift D x d]
    exact h.lace_short x _ le _
  · intro x
    obtain ⟨_,c⟩ := cue.exists
    filter_upwards [check x x.property] with r hr D gt u z
    obtain ⟨d,rfl⟩ := surj u
    erw [shift D x d] at z
    exact hr D gt d (fun i j => h.lace_read (c.nn.trans c.low) (z i j))
  filter_upwards [cue] with D c
  have pull x d i j :
      riseFamily s.T (b.bench J B D) x (φ D x) (q d) i j = seats b J B D x (σ i j d) := by
    change vcClimb s.T (b.bench J B D) x (φ D x (q d) i j) = _
    rw [shift D x d]
    exact h.lace_climb c.nn _ _
  constructor
  · intro e u co i j
    obtain ⟨d,rfl⟩ := surj u
    erw [pull e.x d, pull e.y d]
    have m := matchup i j d _ e.x.property _ e.y.property e.val_ne _ (c.card e) co
    exact (h.acrobat c hz e m).mono fun _ w => w.print
  · intro x w i j
    obtain ⟨d,hd⟩ := surj (unit w)
    rw [LinearMap.comp_apply,← hd]
    erw [eq D d, pull x d]
    exact h.seat_out c _ x

theorem redeems [ForestTheorem]
    (cue : ∀ᶠ D in atTop, Cue b J B D) (hC : 1024 ≤ B.C)
    (hz : z ∉ J) :
    s.g.OpenRedeems s.T (b.bench J B 0)
      (fun x => x ∈ J ∧ ∃ y ∈ J, x ≠ y ∧ s.A.b y = 1) z v t := by
  rintro Δ U _ _ _ ι X _ _ pick read peek mute coin good
    ⟨Y,_,_,q,σ,surj,matchup,mist,check,recover⟩ W _ _ unit holds
  choose α eq using fun D =>
    descent surj σ (bill b J B D) (fun i j d zero =>
      h.mist hz (fun x hx => mist i j d x hx (.inl zero)))
  have vc := h.inlaid cue hz unit surj matchup mist check eq
  have incidence (e : FIN.Edge J) :
      Postcard (B.ribbon K e) ∧ ∀ w, coin e.x.val e.y.val (B.ribbon K e) (unit w) := by
    obtain ⟨D,c⟩ := cue.exists
    exact ⟨c.card e, holds _ e.x.property _ e.y.property e.val_ne _ (c.card e)⟩
  -- First compare with test results even through the haze quotient;
  -- this gives the resolving estimate. Refining back to the peeled
  -- view gives the ordinary comparison, in particular the recovery
  -- upgrade in case of Sharp (for the ordinary peel).
  suffices pmt : ∀ M, Adequate (b.bench J B 0) M →
      Compares s.T.target Δ (fun δ => (read δ).comp unit)
        (fun D => s.T.submodule fun n => (b.bench J B D).rawTest.goal (height p n))
        (fun D => detect s.T (b.bench J B D) M)
        (fun D => windBack b J B D) (fun D => (α D).comp unit) from
    ⟨_, Compares.refine (fun D => defog s.T (b.bench J B D) univ)
      (pmt _ (adequate_univ _)), incidence, vc, fun M h => (pmt M h).2.2.1⟩
  intro M ok
  refine Gazette.compares (J := J) (z := z) (v := v) (t := t)
    (bill b J B) (fun _ => h.bill_down) ?_ α surj ?_ recover eq ?_
  · intro δ
    obtain ⟨hx,hy⟩ := good δ
    obtain ⟨y,hy',ne,width,ym⟩ := ok _ hx hy
    exact h.receipts ⟨hx,hy',ne,hz,width⟩ ym hC
  · rintro i j d ⟨w,hw⟩ x hx y hy ne a ha
    refine matchup i j d x hx y hy ne a ha ?_
    rw [← hw]
    exact holds x hx y hy ne a ha w
  · filter_upwards [vc.some.witnesses] with D project
    intro w i j
    exact project.mem w (fun e => (incidence e).2 w) i j

end Concert

theorem Band.Plays.cue {ρ} (h : b.Plays ρ) (four : J.card = 4) :
    ∀ᶠ B in boards, 1024 ≤ B.C ∧ ∀ᶠ D in atTop, Cue b J B D := by
  have sturdy : FIN.Sturdy b.staff := by
    intro x a c m
    obtain ⟨_,rep⟩ := h.repair x a c
    exact ⟨h.chord x a c m,_,rep.loom m⟩
  filter_upwards [Board.nimble p] with B n
  have ready := n.toReady
  refine ⟨ready.cLarge,?_⟩
  filter_upwards [n.asphalt b.coat four h.arch sturdy] with D acc
  exact ⟨ready.aPos.le,ready.a_lt_C.le,ready.c_lt_B.le,n.airmail K four,
    fun e => ⟨_,_,_,acc.cold e⟩⟩


end OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc
