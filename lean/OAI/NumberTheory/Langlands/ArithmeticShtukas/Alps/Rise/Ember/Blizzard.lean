module

public import OAI.NumberTheory.Langlands.Sleet
public import OAI.NumberTheory.Langlands.Icicles
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Rise.Status.Marks
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Charter
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Principal

/-! To compare the two volumes on a tested width it suffices to
have plain rank match. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Rise

noncomputable section

namespace Ember

open Timbral DayRights

open Filter
open scoped _root_.Topology Ac
open LatticeModifications Place Supply

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type} {U : UFrame I}
variable {m : Actual B p} {t : Timbral m} {x : Rise l y I}
variable {f : Face} {d : Deck U} {r : x.Forms t} {e : Bool} {n : x.Pages m}


open Flares Yard Lander
variable [QLinear B.N] {g : Foundry B S} {s : g.Shop} {H : Fleet B.rates p}
variable (R : t.DayRights s l y H)


open Dust

omit [Wires.ExtensionKit] [Serre.Available] [Brew] [Blend] [GenericKit] [VelocityKit] in
private lemma to_plain {f : Face} {K : Kit} {Y : Tokens} {μ} {c : ℝ} (t : TestWord f K c Y μ) :
    ∃ Z : Tokens, Z.widthR = Y.widthR ∧ TestWord f K c Z μ ∧ Z.Plain := by
  obtain ⟨Z,s,pl,w,marks⟩ := Tokens.has_principal t.nonneg
  have eq : Z.widthR = Y.widthR := by ext; simp [Tokens.widthR,w]
  refine ⟨Z,eq, ⟨⟨s.trans t.valid, t.fits.mono s, w ▸ t.supp, w ▸ t.nonneg, eq ▸ t.bound⟩,
      t.marked.mono s (fun _ g => ?_), t.slots⟩, pl⟩
  obtain ⟨_,_,rfl⟩ := Marker.mem_word.mp g
  exact marks _ (t.marked.subset g) _ _ rfl

structure Airs (U : UFrame I) (f : Face) (r : x.Forms t) (n : x.Pages m)
    (d a : (Col → ℝ) → ℝ) : Prop where
  vapors (c : ℝ) {ε : ℝ} : 0 < ε →
    ∀ᶠ (v : x.Rows) in (x.burst U).f,
      (t.issuer (x.host v.1)).Vapors s (r v.1) (baseFee x v.1) f d c ε ∧
      (localA R).Vapors s (n v) (baseFee x v.1) f a c ε

variable (wide : x.Wide U) (h : x.Status t f d r) (k : x.PageOK m e d n)
include wide h k

lemma airs [SundayKit] :
    ∃ d a, Airs R U f r n d a := by
  obtain ⟨d,dd⟩ := (h.age R wide).bright
  obtain ⟨a,aa⟩ := (k.age R wide h.toArea).bright
  refine ⟨d,a,⟨fun c _ pos => ?_⟩⟩
  obtain ⟨_,_,_,d⟩ := dd.checks c _ _ pos one_pos
  obtain ⟨_,_,_,a⟩ := aa.checks c _ _ pos one_pos
  filter_upwards [(x.cabin.fstBurst U).tendsto.eventually d,a] with v d a
  exact ⟨⟨_,_,_,d⟩,⟨_,_,_,a⟩⟩

omit h k [Wires.ExtensionKit] [Serre.Available] [Brew] [Blend] [GenericKit] [VelocityKit] in
lemma span : ∀ᶠ i in U.f, 1 ≤ x.W i := by
  filter_upwards [wide] with i hi
  change 1 ≤ (Cloud.normalize (x.W₀ i)).val
  rw [Cloud.normalize_pos (one_pos.trans_le hi)]
  exact hi
variable [SprintKit] [ChartKit]
variable (P : Tug m) (o : x.Orbit)
include P o

lemma Airs.near {D A} (q : Airs R U f r n D A)
    (c : ℝ) {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ i in U.f, ∀ Y μ, TestWord f (r.tray i).kit c Y μ → Y.Plain →
      |A Y.widthR - D Y.widthR| ≤ ε := by
  refine U.eventually_forall.mpr fun Y => U.eventually_forall.mpr fun μ => ?_
  refine Ultrafilter.eventually_imp.mpr fun test => Ultrafilter.eventually_imp.mpr fun pl => ?_
  have good : ∀ᶠ i in U.f, Tagged f r Y μ i := test.mono fun _ t => ⟨_, t⟩
  have j := plain_value R h k P o (span wide) good pl
  have pp : 0 < ε / 3 := by positivity
  apply (x.cabin.fstBurst U).eventually_iff.mp
  filter_upwards [j.abs.eventually (gt_mem_nhds (by rwa [abs_zero] : |(0:ℝ)| < ε/3)),
    (x.cabin.fstBurst U).tendsto.eventually test,h.charge k,q.vapors c pp]
    with v b tv charge vap
  have nd : (r.tray v.1).Names := h.tray v.1 ▸ h.valid.tray_names _
  have na : (n.tray v).Names := h.tray_ep k v ▸ nd
  have tv' : TestWord f (n.tray v).kit c (Y v.1) (μ v.1) := h.tray_ep k v ▸ tv
  have fee : (n v).scale.unit (μ v.1) = (r v.1).scale.unit (μ v.1) :=
    charge _ (tv.marked.subset.trans tv.valid)
  have cd := vap.1.rank (t.charter _ R.mood.charter) (h.sound _) nd tv
  have ca := vap.2.rank R.mood.charter (k.sound _) na tv'
  rw [fee,abs_sub_comm] at ca
  change |(_-_)/_| < _ at b
  rw [sub_div] at b
  refine (abs_sub_le _ _ _).trans ((add_le_add ca
    ((abs_sub_le _ _ _).trans (add_le_add b.le cd))).trans ?_)
  linarith only

variable [SundayKit]

lemma blizzard : Joint R U f r n := by
  obtain ⟨D,A,q⟩ := airs R wide h k
  intro c ε pos
  filter_upwards [q.vapors c pos,(x.cabin.fstBurst U).tendsto.eventually
    (q.near R wide h k P o c pos)] with v vap near
  refine ⟨D,A,vap.1,vap.2,fun Y μ tv => ?_⟩
  obtain ⟨Z,eq,tv,pl⟩ := to_plain tv
  rw [← eq]
  exact near Z μ tv pl

variable [CableKit] [Vacuum.SlimKit]

lemma saturated : Saturated R U f r n :=
  Humid.saturated ⟨blizzard R wide h k P o,sleet R wide h.toArea k⟩ h k

end Ember
end
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Rise
