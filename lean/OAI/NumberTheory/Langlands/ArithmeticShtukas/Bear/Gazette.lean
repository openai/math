module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear.Circulation
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.UV.Confetti
public import OAI.NumberTheory.Langlands.LatticeModifications.Oasis.Gate
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Charge
import OAI.NumberTheory.Langlands.LatticeModifications.Oasis.Projection
import OAI.NumberTheory.Langlands.ArithmeticShtukas.UV.Origin.Clear

/-! The daily run of poses, via negative exposure. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear

open LatticeModifications PIT Supply Cuisine Emission

open _root_.Filter _root_.Topology Stereo Tide UV Origin Anchor Oasis

-- Fold through projection aliases.
set_option backward.isDefEq.lazyProjDelta false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {B : Backdrop} {G : Foundry B S} {s : G.Shop}
  [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}]
  {I : Type} {U : UFrame I} {o : Outpost B} {l : S.Scope o.p} {a : S.QuakeShape}
  {D : Daylight S} {R : Rig s o l} {x : Slab o l a U} {g : Dial l a} {W : I → ℝ}
  {j : ℕ} {axis : Face} {σ : Bay axis} {c : Chart R.plate x W j} {ρ : ℝ}

abbrev issueAt {p : Nat.Primes} {l : S.Scope p} (g : Dial l a) (ρ : ℝ) : Origin l a :=
  ⟨g.n, ρ, g.j, g.w⟩

theorem gazette [RenewLaw] [Coast]
    (gate : Gate D R g) (lic : x.Licensed D R.ask g) (run : Running U W)
    (side : Side g axis) (lane : Ruby.Lane g j σ)
    (lock : (issueAt g ρ).Locked U j (fun i => (x.T i).venue))
    (pay : Chart.Valid R.tag g σ c) :
    (issueAt g ρ).Daily (R.career x g W) x.T j σ (confetti (issueAt g ρ) c) := by
  have fest := (gate.opens lic).festival run
  have primed : Primed U (R.button W) (fun _ => S.clock.totalDim) axis x.m := by
    rcases side with rfl | rfl | rfl
    · exact fest.ready.xy
    · exact fest.ready.l
    · exact fest.ready.r
  let jewel := poseRuby (issueAt g ρ) (fun i => (x.T i).venue) j
  have credits f (hf : (issueAt g ρ).Valid f) : Ruby.Wins R.tag x σ (jewel f) (c (jewel f)) := by
    have fee : 0 < (f.price : ℝ) ∧ (f.price : ℝ) < g.j := hf.fare
    have fee' : 0 < f.price ∧ f.price < g.j := by exact_mod_cast fee
    exact pay _ ⟨hf.first_light lock, rfl, fee'.1, fee'.2⟩
  refine circulation (K := R.career x g W) (d := x.d) primed (fun f => c (jewel f))
    (fun f hf => (credits f hf).cents) ?_ ?_ ?_
  · intro f hf
    apply RenewLaw.ready primed lane.sound
    rw [Face.light, lane.slots, Finset.sum_singleton]
    exact (credits f hf).toOK
  · intro t v w f hf p hp
    exact (credits f hf).pre w v.focal.toOrdMark p hp
  · intro t v w
    obtain ⟨r, _, rate⟩ := Buoy.Valid.swell v primed
    have bill : Billable (R.crew x axis W) t r := gate.hw.price.mpr rate
    have lit := (fest.crew side).accepts v bill
    refine ⟨W, _, ⟨1, one_pos, run⟩, ⟨r, lit⟩, ⟨r, bill.congr' ?_⟩, ?_⟩
    · exact .of_forall fun i => mul_comm _ _
    have flash := gate.pavilion.flash lic j axis lane.sub lane.slots t.toSticker v.focal
      ⟨σ.hub, lane.sound.mem, lt_of_le_of_lt lane.bound w.2⟩
    refine Origin.Sunshine.clear gate.hw.lights ⟨lock, ?_⟩
    filter_upwards [flash] with i e
    obtain ⟨A, stamp, _, onA, ⟨t', cl, fit⟩, day⟩ := e
    exact ⟨t', x.zoom, A, ⟨fit.mono onA.face, day t' cl fit⟩, stamp.mono fun _ h => h.symm⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear
