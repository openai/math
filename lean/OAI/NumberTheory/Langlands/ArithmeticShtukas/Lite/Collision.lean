module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lite.Ledger
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lite.Sky
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry.Cross
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pickup
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Berths
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lite.Wages
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry.Pickup
import OAI.NumberTheory.Langlands.ArithmeticShtukas.RUp.Relax
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.RShelf.RShelfWalk
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Expansion
import OAI.NumberTheory.Langlands.LatticeModifications.ClockBasic

/-!
# Lab silence from the unary Pickup

The simpler weaker trajectory (the chamber supporting just the one
wage appointment) suffices to apply Pickup on the unary spectrum.
To compare with the measured wage at the full station, stretch
palettes over this weak patch and in the upgrading foyer.
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Lite
noncomputable section

section
open _root_.CategoryTheory
open LatticeModifications Supply Emission Filter Topology
open scoped Ac

variable {Λ : Type}
variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {c : Seal.Mode}
variable {I J : Type} {S : Theme I} {T : Theme J} {U : UFrame I} {V : UFrame J}
variable {x : Years K S} {y : Years K T} {b : U.Branch V} {k : Shift x b y}
variable {p : x.Buttons} {q : y.Buttons} {s : ℕ → ℕ}
variable {g : Face} {m : S.Records} {n : T.Records} {r : ℝ}

open Travel

variable [Theme.GrowLaw] [CableKit] [BareLaw]
variable {β : TempoBand U} {γ : TempoBand V}
variable {A A₀ : S.Patch} {B B₀ W : T.Patch} {F : Face}
variable {i a : S.Pad U} {j d : T.Pad V}
variable {ρ σ : Face → ℝ}

abbrev give (c : Seal.Mode) (k : Shift x b y) (B : T.Patch) (g F : Face)
    (i : S.Pad U) (j : T.Pad V) :
    (Room x U c g i.data).C ⟶ (Room y V c g j.data).C :=
  (bareDepot K c).dispatch k B g F i j

theorem pickup_square
    (src : x.Stretch β p s A₀ A g g F)
    (tgt : y.Stretch γ q s B₀ W g g F)
    (ease : y.Stretch γ q s B W g F F)
    (unary : k.Crossing β γ p q s A₀ B₀ g g ρ)
    (pair : k.Crossing β γ p q s A W g F σ)
    (ui : OnRamp b β γ A g F i)
    (bd : k.Boarded W i n) (ul : B.Fits γ g F (i.roll b n))
    (hj : B.Fits γ g F j) (t : i.tempo.roll b ≤ j.tempo)
    (ha : A₀.Fits β g g a) (ea : a.tempo = i.tempo)
    (hd : B₀.Fits γ g g d) (ed : d.tempo = j.tempo)
    {v : Wages y V c g j.data} {w : Wages y V c g d.data}
    (hv : IsCharge v) (r : v ∘ (shuttle c y W g F d j).obj = w)
    (z : w ∘ (give c k B₀ g g a d).obj = 0) :
    (v ∘ (shuttle c y B g F (i.roll b n) j).obj) ∘ (airMap k c g i.data n).obj = 0 := by
  rw [← comp_fee hv]
  have l := bareLaw K c
  have ua : OnRamp b β γ A₀ g g a := ⟨ha, ea.symm ▸ ui.time⟩
  have ua' : OnRamp b β γ A g F a := ⟨src.fits ha, ua.time⟩
  have hi := (src.right.tracks l.toBasicLaw).iso ua'.fits ui.fits ea
  have fj := ease.fits hj
  have del := unary.delivers ua hd (by rw [ea, ed]; exact t)
  apply silent_square (shuttle c x A g F a i) _ _ _ hv r z
  unfold shuttle give airMap
  rw [ease.walk l.toBasicLaw ul hj t, ← (pair.delivers ui fj t).eq l bd,
    (pair.channel l.toBasicLaw).src ua' ui ea.le fj t]
  exact (del.stretch l (pair.delivers ua' fj (ea.symm ▸ t)) tgt ua.time hd fj ed.le).symm
end

open _root_.CategoryTheory LatticeModifications Filter Topology Telemetry Supply

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {s : Stage g.d.N} {q p : Donor K} {b : Spark g} {S : Finset Nat.Primes}
variable {I J : Type} {U : UFrame I} {V : UFrame J} {w : Wave g s q p I}
open Emission
variable {L : Ac.{0}} [Tensor L]
section
variable {G : GGov g L} {R : RGov g K L} [Serre.Available.{0}] {u : Traffic R G s} {q₀ : Fuel}

section
omit [Serre.Available]

lemma dawn_pad {T : Theme I} {x : Years L T} {a d A H} (hx : x.Dawn U a d A H)
    {t : Tempo U} (ht : t.Valid) : ∃ i : T.Pad U, A.Apt H H i ∧ i.tempo = t := by
  -- as in Telemetry.Fast
  have hd : ({⟨t, H, 0⟩} : Deck U).Under H := {
    valid := Deck.valid_singleton _ ht
    nonempty := Finset.singleton_nonempty _
    shape := by rintro _ e; rw [Finset.mem_singleton.mp e]; exact hx.nonempty
    sub := by rintro _ e; rw [Finset.mem_singleton.mp e]
  }
  exact ⟨⟨H, t, 0, _⟩, Theme.Patch.fits (β := ⊤) ⟨le_rfl, le_rfl⟩ ht
    (Theme.Patch.ok_button hd.valid (hx.can hd)), rfl⟩

private lemma all_back (x : Ramp g.clock I) (F : Face) {P}
    (hy : ({x with shape := F} : Ramp g.clock I).All P) (sub : x.shape ⊆ F) : x.All P :=
  fun _ ha => hy _ (sub ha)

lemma single_var (s : Stage g.d.N) (U : UFrame I) (hb : b.Short) :
    g.Variegated s U (b.ramp I) := by
  have h : g.Variegated s U (b.both I) := Sked.variegated hb
  exact ⟨b.nonempty, all_back (b.ramp I) b.union h.all b.sub_union⟩

lemma foyer_expand (hg : GUp G q₀ s) (hb : b.Short) (U : UFrame I) :
    G.Stretch U (G.gPatch (b.ramp I)) (G.gPatch (b.both I)) b.face b.face b.union :=
  (hg.noon U).stretch (single_var s U hb) (Sked.variegated hb) b.le_both b.nonempty le_rfl

lemma unary_reg (hw : w.OK U) (hb : b.Short) :
    (County.long w.one).Eligible U (w.unary U b) where
  ok := hw.one
  nonempty := b.nonempty
  all := all_back (w.unary U b) b.union (hw.one_eligible hb).all b.sub_union

@[expose] public section
abbrev gentle (R : RGov g K L) (w : Wave g s q p I) (b : Spark g) :=
  R.rPatch (.long w.one) (w.sked.pal b)
abbrev solid (R : RGov g K L) (w : Wave g s q p I) (b : Spark g) :=
  R.rPatch (.long w.pair) (w.sked.pal b)
end
abbrev slim (R : RGov g K L) (w : Wave g s q p I) (b : Spark g) (U : UFrame I) :=
  R.rPatch (.long w.one) (w.unary U b)

lemma gentle_expand (hr : RUp R q₀) (hw : w.OK U) (hb : b.Short) :
    R.Stretch U (slim R w b U) (gentle R w b) b.face b.face b.union :=
  (hr.noon (c := .long w.one) (U := U) hw.one).stretch (unary_reg hw hb).toVariegated (hw.one_eligible hb).toVariegated
    (b.le_bothSpin ..) b.nonempty le_rfl

lemma gentle_ease (hr : RUp R q₀) (hw : w.OK U) (hb : b.Short) :
    R.Stretch U (solid R w b) (gentle R w b) b.face b.union b.union :=
  hr.stretch (hw.pair_eligible hb) b.nonempty b.sub_union
    (.lng rfl (.cons _ (List.Sublist.refl _)) (List.cons_ne_nil _ _))
end

lemma green_slim (hr : RUp R q₀) (hg : GUp G q₀ s) (hu : u.Open S) (hp : p.p ∉ S)
    {f : V.Branch U} (hw : w.Ready f) (hb : b.Short) :
    Green (u.fly f w.sked.wind) (G.coupon J) (R.coupon I) g.dimensions
      (G.gPatch (b.ramp J)) (slim R w b U) b.face where
  left := hg.dawn (single_var s V hb)
  right := hr.dawn (unary_reg hw.ok hb)
  ignited := (hw.green_one hu hr hg hb hp).ignited
  goes := by
    have h := hu.fly (hw.one_flight hp) (hw.sked.twine_one b) hw.ok.sked.drift
      (single_var _ _ hb) (unary_reg hw.ok hb)
    have e : slotScale (g.clock.vol 0) = fun _ => 1 := by
      funext; simp [slotScale_one]
    rw [e] at h
    exact h

variable {D : Street g K L} {E : Estate D} (h : Summer E)
variable [Theme.GrowLaw] [CableKit] [Lab.BookLaw] [Price.InitialAPI]

abbrev thinPay (E : Estate D) (hp : p.p ∉ g.S₀) (w : Wave g s q p I) (b : Spark g)
    (μ : I → Multiplier) (i : D.R.Pad U) :=
  (D.Q p hp).toll (D.r p hp) (E.a p hp) μ b.face (w.unary U b) w.y.visit i

include h

lemma slide (hp : p.p ∉ g.S₀) (hw : w.OK U) (hb : b.Short)
    (μ : I → Multiplier) {i j : D.R.Pad U}
    (hi : (slim D.R w b U).Apt b.face b.face i)
    (hj : (gentle D.R w b).Apt b.face b.union j) (t : i.tempo ≤ j.tempo) :
    (D.D.walk (D.R.years I) (gentle D.R w b) b.face b.union i j).pull
      (wages E hp w b μ j) = thinPay E hp w b μ i := by
  have hi' := (gentle_expand h.sunny.rUp hw hb).fits hi
  have berth : (County.long w.one).LitBerth U (w.unary U b) w.y.visit 0 :=
    .of_long (unary_reg hw hb) List.mem_cons_self hw.lag
  have spot : SpotLit U b.face (w.unary U b) :=
    SpotLit.full (x := w.unary U b) (b.spin_stars U w.x.lag) b.slots
  have thin := (h.sunny.rOvation p hp).lagShelf (h.sunny.theta ..) (h.comfort p hp)
    berth rfl spot μ
  have thick := (h.sunny.rOvation p hp).lagShelf (h.sunny.theta ..) (h.comfort p hp)
    (berthOne hw hb) rfl (spotPair ..) μ
  exact (thick.walk h.sunny.law hi' hj t).trans
    (thick.expand h.sunny.law (z := w.unary U b) rfl thin hi' hi).symm
end

@[expose] public section

variable [Serre.Available.{0}]
open Emission Lab
open scoped Ac
variable {D : Street g K L} {o : Seal.Mode}

/-- No thin tip on the larger upgrade, tested only on unary. -/
def Offline (E : Estate (straight D o)) (b : Spark g) (s : Stage g.d.N)
    (hS : g.S₀ ⊆ S) (p : Donor K) (hp : p.p ∉ S) (c : Multiplier) : Prop :=
  let hp₀ := at_base hS hp
  ∀ i : (D.G S s).Pad mainU, (D.G S s).GApt (b.ramp _) i → i.tempo = mainTempo →
    ((D.Q p hp₀).tips p (D.h S s p hp₀) (E.a p hp₀)).read (fun _ => c) b i = 0

def Chauffeur (E : Estate (straight D o)) (s : Stage g.d.N)
    (hS : g.S₀ ⊆ S) (p : Donor K) (hp : p.p ∉ S) :=
  let hp₀ := at_base hS hp
  Service.Pickup S (D.traffic S s) p (D.Q p hp₀) (D.r p hp₀) (D.h S s p hp₀) (E.a p hp₀)

abbrev fromLab (E : Estate (straight D o)) (hp : p.p ∉ g.S₀)
    (w : Wave g s q p I) (b : Spark g) (c : Multiplier) (U : UFrame I)
    (i : D.R.Pad (labF U)) :=
  labPay E hp w b c U ∘ (shuttle o (D.R.years _) (solid D.R w.lab b) b.face b.union i
    (w.labFast D.R U b)).obj

variable {E : Estate (straight D o)} {hS : g.S₀ ⊆ S} {hp : p.p ∉ S} {c : Multiplier}
    {i : (D.G S s).Pad mainU} {j : D.R.Pad (labF U)}
variable [StandardLaw] [BareLaw] [Theme.GrowLaw] [CableKit] [Price.InitialAPI] [BookLaw]

lemma collision
    (h : Summer E) (driver : Chauffeur E s hS p hp)
    (tips : Offline E b s hS p hp c)
    (hw : w.OK U) (hb : b.Short) (hf : w.Fits b)
    (leg : Telemetry.Leg (w.labShift U (D.traffic S s))
      ((D.G S s).coupon _) (D.R.coupon _) g.dimensions
      ((D.G S s).gPatch (b.both _)) (gentle D.R w.lab b) b.union i j)
    (strong : (solid D.R w.lab b).Apt b.union b.union j)
    (t : i.tempo = mainTempo) :
    fromLab E (at_base hS hp) w b c U j ∘
      (airMap (w.labShift U (D.traffic S s)) o b.face i.data j.data).obj = 0 := by
  have hr : RUp D.R D.q := h.sunny.rUp
  have hg : GUp (D.G S s) D.q s := (h.sunny.gen hS s).gUp
  have hu : (D.traffic S s).Open S := (h.sunny.gen hS s).air
  have strong' := partial_pad strong
  have hpitch := green_slim hr hg hu hp hw.lab hb
  obtain ⟨a, ha, ea⟩ := dawn_pad hpitch.left StandardLaw.main_valid
  obtain ⟨d, hd, ed⟩ := dawn_pad hpitch.right (labTempo_valid U)
  have ease := gentle_ease hr hw.lab.ok hb
  have hi := partial_pad leg.departs
  have hj := partial_pad (hw.labFast hf hr)
  have charge := (lab_through (at_base hS hp) c h hw hb hf).isCharge
  rw [leg.roll] at strong' ⊢
  have tv : i.tempo.Valid := hi.in_time
  refine pickup_square (foyer_expand hg hb mainU) (gentle_expand hr hw.lab.ok hb) ease
    (hpitch.crossing b.nonempty le_rfl)
    (leg.toGreen.crossing b.nonempty b.sub_union)
    ⟨hi, tv.play _⟩ leg.boarded strong' hj (by rw [t]; exact roll_le_lab U)
    ha (ea.trans t.symm) hd ed charge
    (w := thinPay E (at_base hS hp) w.lab b (fun _ => c) d)
    (slide h (at_base hS hp) hw.lab.ok hb (fun _ => c) hd (ease.fits hj) ed.le)
    ?_
  exact (Wave.pickup_lab driver hp hw hb (fun _ => c) ha hd ea ed).trans (tips _ ha ea)
