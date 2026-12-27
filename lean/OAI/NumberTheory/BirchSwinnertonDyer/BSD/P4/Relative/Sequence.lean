module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Twist
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort.Lanyard
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.BlochAction.TwistImpl


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Relative

open _root_.CategoryTheory CategoryTheory Limits Common P3 Paired Vol Depth SharedCat OpenPort

variable {D : Type*} [Category* D] [Abelian D]


section
variable {S : Set Nat.Primes}
  (A : AV ℚ) [A.BlochSetup]
  (ha : Entry S A.toGS.primary) (hg : Entry S A.G.primary)

variable {C : Type*} [Category* C] [Preadditive C] [Linear ℂ C]

theorem les_general
    (F : Entries S ⥤ Pair C ℤ) [F.Additive]
    (R : C ⥤ D) [R.Additive] (hf : Halyard F R) :
    let H := fun i => F ⋙ readH R i
    Nonempty (LES (fun i => biproduct.desc fun j =>
        (H i).map (entryMap (Entry.gm _) hg (A.torG j)))
      (fun i => (H i).map (entryMap hg ha A.projG))) := by
  intro H
  have ht := BlochAction.tor_entry S A.rank
  let f := entryMap ht hg A.inclG
  let g := entryMap hg ha A.projG
  have e : Nonempty (LES (fun i => (H i).map f) (fun i => (H i).map g)) :=
    hf.les _ _ (BlochAction.designated A)
  obtain ⟨l⟩ := e
  choose e he using fun i => BlochAction.tor_split (H i) A hg (Entry.gm _) ht
  exact ⟨l.ofIso e (fun _ => .refl _) (fun _ => .refl _)
    (fun i => by simpa using he i) (fun _ => by simp [g])⟩

end

/-- Realized Bloch LES, with `H i` the degree i cohomology functor
on entries after realization via R. -/
theorem les_analytic
    (B : Basin) (A : AV ℚ) [A.BlochSetup] {S : Finset Nat.Primes} (hs : Guarded S)
    (ha : Entry S A.toGS.primary) (hg : Entry S A.G.primary)
    (R : EntCat (Ban ℂ B.R.P.up) ⥤ D) [R.Additive] :
    let H := fun i => analytic B S hs ⋙ readH R i
    Nonempty (LES (fun i => biproduct.desc fun j =>
        (H i).map (entryMap (Entry.gm _) hg (A.torG j)))
      (fun i => (H i).map (entryMap hg ha A.projG))) :=
  les_general A ha hg _ R (analytic_halyard B S hs R)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Relative
