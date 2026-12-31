module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Glitter
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Choral
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Vesper.Flexible

public section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral

open Display LatticeModifications Supply
variable {F : Type} [Field F] [NumberField F]
variable {S : FieldSetup F} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {B : Backdrop} {d : Place.Actual B p} (t : Timbral d)
open _root_.Filter _root_.Topology
open scoped Ac
open EN Compression
variable [ShellAPI] [PlayedAPI] [SpliceAPI] [FiniteAPI] [ThermalNaturalAPI]
variable [ActAPI] [Digit.ShellAPI] [Fr.API p] [BT.AptAPI.{0}] [HaveTrajectory]

lemma Choral.gloss {t : Timbral d} (h : t.Choral)
    {H : Fleet B.rates p} (feedback : H.Feedback) (mem : H.has d.outpost.vox) :
    t.Gloss l y := by
  intro I U f v fits z A bal on n ε hε
  have ok : ∀ᶠ i in U.f, ∀ b ∈ A, (v i).Smooth (b,z i b) n ∧
      d.outpost.vox.OnAir S.chassis b.chip (needle (b,z i b)) := by
    apply (eventually_all_finset A).mpr
    intro b hb
    have big : BigMicro U (fun i => needle (b,z i b)) := on.flight.big b hb
    apply (bal.smooth (on.face (Finset.mem_image_of_mem _ hb)) big n).and
    exact ((tendsto_comap_iff.mpr big).eventually
      (feedback S.chassis b.chip)).mono (fun i hi => hi mem)
  filter_upwards [ok,(Vesper.rindSum_tendsto on).eventually (ge_mem_nhds hε)] with i hi small
  have bill := (v i).bill_le (z i) A
  have all (b) (hzoom : b ∈ A.withZoom (z i)) :
      (v i).Smooth b n ∧ d.outpost.vox.OnAir S.chassis b.1.chip (needle b) ∧ b.1.slot ∈ A.slots := by
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hzoom
    exact ⟨(hi b hb).1,(hi b hb).2,Finset.mem_image_of_mem _ hb⟩
  refine {
    fle := (v i).flexible
    tunes := ?_
    retag := Vesper.admits _ _ _ _ l.kinematics h.valid
      (fun b hb => ⟨(all b hb).2.2,(all b hb).1.ok⟩)
      (fun b hb j r => ((all b hb).2.1.ripe j r).valid)
    slots := by simp
    issued := fun _ b hb => h.bright (all b hb).1 (all b hb).2.1
    err := mul_le_mul small bill ((v i).bill_pos _).le hε.le
    bound := bill }
  intro s hs
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hs
  exact (hi b hb).1.ok.1

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral
