module

public import OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal.Ink.Album
public import OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal.Mount
public import OAI.NumberTheory.Langlands.Recording.Layers
import OAI.NumberTheory.Langlands.Ctx.Coherence
import OAI.NumberTheory.Langlands.AbelSbBasic

/-!
Sum of formatted sectors after aligning the tags. Injective tags avoid
any ambiguity about reindexings.

`Prints.pile` is the main span lemma. It works solely at the level of
expressibility (Can): e.g. no exactness of the span is needed here.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal

open scoped Ac

open Var

variable {N : Ac.{0}} [Tensor N] {K : Type}

namespace Ink

variable {slot : Noise → N}
variable {a b c d : Ctx K}
variable {X Y Z W : (K → Noise) → N}

variable {I : Type} [Finite I]

def booth (A : Ctx K) (slot : Noise → N) (x : K → Noise) : AF N N :=
  tLeft (A.eval (slot ∘ x))

def pile {X : I → (K → Noise) → N} (A : ∀ i, Ink slot a (X i)) :
    Ink slot a (fun x => bipro (fun i => X i x)) where
  tail := bipro fun i => (A i).tail
  enter x := Mount.heap (booth a slot x) fun i => (A i).enter x

variable {A : Ink slot a X} {B : Ink slot a Y}

theorem Paints.of_fits {f : ∀ x, Mor (X x) (Y x)} {u : Mor A.tail B.tail}
    (h : ∀ x, Mount.Fits (booth a slot x) (A.enter x) (B.enter x) (f x) u) :
    A.Paints B f := by
  refine ⟨.refl _, u, fun x => ?_⟩
  rw [Ctx.Iso.coh_refl]
  exact h x

theorem Paints.fits {f : ∀ x, Mor (X x) (Y x)}
    (hinj : Function.Injective a.lab) (h : A.Paints B f) :
    ∃ u : Mor A.tail B.tail,
      ∀ x, Mount.Fits (booth a slot x) (A.enter x) (B.enter x) (f x) u := by
  obtain ⟨e,u,h⟩ := h
  have : e = .refl _ := Ctx.Iso.ext fun i => hinj (e.lab i)
  subst e
  simp_rw [Ctx.Iso.coh_refl] at h
  exact ⟨u,h⟩

section Pile

variable {X Y : I → (K → Noise) → N}
variable {A : ∀ i, Ink slot a (X i)} {B : ∀ i, Ink slot a (Y i)} {D : Ink slot a W}

theorem Paints.incl (A : ∀ i, Ink slot a (X i)) (i : I) :
    (A i).Paints (pile A) (fun x => bipro.incl (fun j => X j x) i) :=
  .of_fits (fun _ => Mount.Fits.incl _ _ i)

theorem Paints.desc (hinj : Function.Injective a.lab)
    {f : ∀ i x, Mor (X i x) (W x)} (h : ∀ i, (A i).Paints D (f i)) :
    (pile A).Paints D (fun x => bipro.desc fun i => f i x) := by
  choose u hu using fun i => (h i).fits hinj
  exact .of_fits fun x => Mount.Fits.desc (fun i => hu i x)

theorem Paints.map (hinj : Function.Injective a.lab)
    {f : ∀ i x, Mor (X i x) (Y i x)} (h : ∀ i, (A i).Paints (B i) (f i)) :
    (pile A).Paints (pile B) (fun x => bipro.map fun i => f i x) := by
  choose u hu using fun i => (h i).fits hinj
  exact .of_fits fun x => Mount.Fits.map (fun i => hu i x)

theorem Monic.pile [Abel N] (h : ∀ i, (A i).Monic) : (pile A).Monic :=
  fun x => Mount.monic_heap (fun i => h i x)

end Pile

variable [Abel N]
variable {M : ModeAlg} {C : Ac.{0}} [Abel C] [Tensor C]
variable {S : Stage M N C} {O : Oracle S}

variable {Y : I → (K → Noise) → N} {A : Ink O.slot a X}

theorem Can.desc_range (ho : O.Playbook)
    {f : ∀ i x, Mor (Y i x) (X x)} (h : ∀ i, A.Can (fun x => (f i x).range)) :
    A.Can (fun x => (bipro.desc fun i => f i x).range) := by
  let := Fintype.ofFinite I
  simp_rw [Mount.desc_range]
  exact .finite ho h _

theorem Honest.pile (ho : O.Playbook)
    {B : ∀ i, Ink O.slot a (Y i)} (h : ∀ i, (B i).Honest) :
    (pile B).Honest := by
  refine ⟨.pile (fun i => (h i).mono), ?_⟩
  have q := Can.desc_range ho (fun i => Can.range ho (.incl B i) (h i))
  have eq (x) : bipro.desc (bipro.incl fun j => Y j x) = aid _ :=
    bipro.ext_out (by simp)
  simp_rw [eq] at q
  simpa using q

/-- Transport via incidence span to a biproduct. -/
theorem Prints.pile (ho : O.Playbook)
    (hinj : Function.Injective a.lab) (ha : A.Honest)
    {Z : I → (K → Noise) → N} {D : I → Fee K}
    {g : ∀ i x, Mor (Y i x) (X x)} {r : ∀ i x, Mor (Y i x) (Z i x)}
    (h : ∀ i, A.Prints (D i) (g i) (r i)) :
    ∃ C : ∀ i, Ink O.slot a (Z i),
      (∀ i, (C i).Album (D i)) ∧
      ∀ U, A.Can U →
        (pile C).Can (fun x =>
          (bipro.map fun i => r i x).push
            ((bipro.desc fun i => g i x).pull (U x))) := by
  choose B C hB hC hg hr using h
  refine ⟨C, hC, fun U hU => ?_⟩
  exact .push ho (.map hinj hr)
    (.pull ho (.desc hinj hg) (.pile ho hB) ha.mono hU)

theorem Can.span (ho : O.Playbook) (P : ∀ x, Recording.Layers (X x) I)
    (h : ∀ i, A.Can (fun x => ((P x).inc i).range)) (s : Set I) :
    A.Can (fun x => (P x).span s) :=
  .finite ho h _

end Ink
end OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal
