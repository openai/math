module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal.Block
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal.Operation

/-!
# Joint offers → blocks → reward coverage by reserve
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

namespace Literal

variable {lens : Unit} [Observer lens]

open Thin Desk Filter NumberField
open scoped Topology
open Real (log exp)

set_option autoImplicit false

open scoped Classical

variable [VerticalSystem] {V : Venue} {F : File V}
  {E : Finset Nat.Primes} {I : Type} [Finite I] {r : I → Request}
  {P : File V → Prop} {rigid : Bool} {ok : Reflects V}

lemma Warrant.page {ρ} (w : Warrant F ρ) (p : F.Point) :
    p.bundle.page ρ = focus w.stack (Dial.clock ρ p.rod.y) := by
  funext σ
  simp [focus,Raster.vert,plate,Warrant.stack,w.cover.home,Bundle.page,File.pad]

def Offer.actor {s} (f : Offer F s) (j : s.J) : Actor F.L :=
  ⟨⟨Dial.clock F.A.pick (f.pts j).rod.y,s.pole j⟩,(f.pts j).rod.code,s.entropy j⟩

set_option backward.isDefEq.respectTransparency.types false in
lemma to_block (w : Warrant F F.A.pick)
    {s} (m : s ∈ (auction ok E r P rigid).rules) (f : Offer F s) :
    ∃ d : Block w.stack E r,
      roll d.actor = roll f.actor ∧ d.a.reward d.e = s.reward := by
  obtain ⟨a,e,rfl⟩ := m
  choose y eq k using (show ∀ j : a.Member,
    (f.pts j).bundle.Registers (work j.1) (a.lanes j.1) from f.accepts)

  let d : Block w.stack E r :=
    ⟨a,e,Dial.clock F.A.pick f.atSite,y,fun j i => by
      simpa only [w.page, f.placed] using k j _ F.A.realizes_pick i⟩
  have he : d.actor = f.actor := by
    funext j
    unfold Block.actor Offer.actor
    rw [f.placed]
    dsimp only [d]
    rw [← eq]
    rfl
  exact ⟨d,by rw [he]; rfl,rfl⟩

lemma auction_valid [SaveAPI] (funds : ∀ F, Generated P F → Funded F) :
    (auction ok E r P rigid).Valid := by
  intro F gen b le behind
  obtain ⟨w⟩ := funds _ gen _ F.A.realizes_pick
  let x : CastList F (Σ g : b.G, (b.rule g).J) := {
    rod := fun t => ((b.offer t.1).pts t.2).rod
    o := fun t => (b.rule t.1).pole t.2
    e := fun t => (b.rule t.1).entropy t.2
    core := F.q - b.rods
    eq := by simpa [Law.Batch.rods, File.rods, roll_singletons, roll_sigma] using
      tsub_add_cancel_of_le le
    response := fun t => (b.offer t.1).response t.2
    back := fun t => ⟨(behind t.1 t.2).1, by simp⟩ }
  choose D cast cost using fun g => to_block w (b.mem g) (b.offer g)
  let := Fintype.ofFinite I
  let := Fintype.ofFinite b.G
  rw [w.phi,Law.Batch.reward,finsum_eq_sum_of_fintype]
  simp_rw [← cost]
  refine le_of_forall_pos_le_add fun _ he =>
    Block.afford D ?_ (Ordinary.potential_budget w.badge he)
  have h := x.ready w F.A.realizes_pick
  rw [roll_sigma] at h
  rw [roll_sigma]
  change Ready w.stack (∑ᶠ g, roll (D g).actor)
  simp_rw [cast]
  exact h

end Literal

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
