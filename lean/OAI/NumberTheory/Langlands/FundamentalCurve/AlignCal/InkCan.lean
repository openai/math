module

public import OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal.Ink
public import OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal.Oracle
public import OAI.CategoryTheory.Langlands.BiexactTensor
import OAI.NumberTheory.Langlands.Ctx.Coherence
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.TensorIsomorphisms
import OAI.NumberTheory.Langlands.AbelSbBasic
import OAI.NumberTheory.Langlands.TensorSbBasic

/-!
The predicate `Ink.Can` and portable closure under the lattice, tensor
and passive operations, for the Record-PP step of Calibration.

A useful feature: mere format-preservation (`Paints`) often suffices;
the reindex and passive maps can stay internal. We ask tag simplicity
(injectivity) only for certain biproduct operations later.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal

open scoped Ac

open Var

variable {N : Ac.{0}} [Tensor N] {K : Type}

variable [Abel N]

theorem Families.reindex_apply {slot : Noise → N} {w w' : Ctx Noise} {E : N}
    (p : Families slot w.shape E) (e : w.Iso w') :
    p.reindex e.equiv w'.lab = ((e.coh slot).hom ▷ₐ E).push (p w.lab) := by
  rcases w with ⟨s,x⟩
  rcases w' with ⟨t,y⟩
  rcases e with ⟨e,h⟩
  change s.pos ≃ t.pos at e
  have : y ∘ e = x := funext h
  subst x
  rfl

theorem Families.reindex_apply_lab {slot : Noise → N} {a b : Ctx K} {E : N}
    (p : Families slot a.shape E) (e : a.Iso b) (x : K → Noise) :
    p.reindex e.equiv (x ∘ b.lab) =
      ((e.coh (slot ∘ x)).hom ▷ₐ E).push (p (x ∘ a.lab)) := by
  have h := Families.reindex_apply p (e.relabel x)
  rw [Ctx.Iso.coh_relabel] at h
  exact h

namespace Ink

open CategoryTheory.Langlands

variable {slot : Noise → N}
variable {a b c d : Ctx K}
variable {X Y Z W : (K → Noise) → N}

namespace Monic

theorem dry (P : N) : (dry (K := K) slot P).Monic := fun _ => (tLUnit _).inv_monic

theorem wet (k : K) : (wet slot k).Monic := fun _ => (tRUnit _).inv_monic

theorem tensor [TensorExact N] {A : Ink slot a X} {B : Ink slot b Y}
    (h : A.Monic) (h' : B.Monic) : (A.tensor B).Monic :=
  fun x => ((h x).tensor (h' x)).seq (tInterchange ..).hom_monic

theorem rename {A : Ink slot a X} (h : A.Monic) (e : a.Iso b) : (A.rename e).Monic :=
  fun x => (h x).seq ((e.coh _).tensor (.refl _)).hom_monic

end Monic

variable {M : ModeAlg} {C : Ac.{0}} [Abel C] [Tensor C]
variable {S : Stage M N C} {O : Oracle S}

/-- The cut can be played in the formatter. -/
def Can (A : Ink O.slot a X) (U : ∀ x, Sb (X x)) : Prop :=
  ∃ p P, O.Plays a.shape A.tail p P ∧
    ∀ x, (A.enter x).push (U x) = p (x ∘ a.lab)

structure Honest (A : Ink O.slot a X) : Prop where
  mono : A.Monic
  can : A.Can (fun _ => ⊤)

variable {A : Ink O.slot a X} {B : Ink O.slot b Y}
variable {U U' : ∀ x, Sb (X x)} {V : ∀ x, Sb (Y x)}

namespace Can

theorem bot (ho : O.Playbook) (A : Ink O.slot a X) : A.Can (fun _ => ⊥) :=
  ⟨_, _, ho.bot .., fun _ => Mor.push_bot _⟩

theorem sup (ho : O.Playbook) (h : A.Can U) (h' : A.Can U') :
    A.Can (fun x => U x ⊔ U' x) := by
  obtain ⟨_, _, hp, ep⟩ := h
  obtain ⟨_, _, hq, eq⟩ := h'
  refine ⟨_, _, ho.sup hp hq, fun x => ?_⟩
  rw [Mor.push_sup, ep, eq]; rfl

theorem inf (ho : O.Playbook) (mono : A.Monic) (h : A.Can U) (h' : A.Can U') :
    A.Can (fun x => U x ⊓ U' x) := by
  obtain ⟨_, _, hp, ep⟩ := h
  obtain ⟨_, _, hq, eq⟩ := h'
  refine ⟨_, _, ho.meet hp hq, fun x => ?_⟩
  rw [(mono x).push_inf, ep, eq]; rfl

theorem finite (ho : O.Playbook) {ι : Type} {W : ∀ _ : ι, ∀ x, Sb (X x)}
    (h : ∀ i, A.Can (W i)) (s : Finset ι) :
    A.Can (fun x => s.sup fun i => W i x) := by
  classical
  induction s using Finset.induction with
  | empty => simp_rw [Finset.sup_empty]; exact .bot ho _
  | @insert i s hi ih => simp_rw [Finset.sup_insert]; exact .sup ho (h i) ih

theorem tensor [TensorRightExact N] (ho : O.Playbook)
    (h : A.Can U) (h' : B.Can V) : (A.tensor B).Can (fun x => (U x).tensor (V x)) := by
  obtain ⟨_, _, hp, ep⟩ := h
  obtain ⟨_, _, hq, eq⟩ := h'
  refine ⟨_, _, ho.join hp hq, fun x => ?_⟩
  dsimp only [Ink.tensor]
  rw [Mor.seq_push, Sb.push_tensor, ep, eq]; rfl

theorem push (ho : O.Playbook) {f : ∀ x, Mor (X x) (Y x)} (hf : A.Paints B f)
    (h : A.Can U) : B.Can (fun x => (f x).push (U x)) := by
  obtain ⟨e,g,hg⟩ := hf
  obtain ⟨_, _, hp, ep⟩ := h
  refine ⟨_, _, ho.push g (ho.reindex e.equiv hp), fun x => ?_⟩
  rw [← Mor.seq_push, hg, Mor.seq_push, ep,
    Families.push, Families.reindex_apply_lab,
    ← wr_seq_wl, Mor.seq_push]
  rfl

private theorem pull_eq {f : ∀ x, Mor (X x) (Y x)} (e : a.Iso b) (g : Mor A.tail B.tail)
    (x : K → Noise)
    (hf : f x ≫ₐ B.enter x = A.enter x ≫ₐ (e.coh (O.slot ∘ x)).hom ⊗ₐ g)
    (hb : B.Monic) (T : Sb (Y x)) :
    (A.enter x).push ((f x).pull T) =
      ((e.symm.coh (O.slot ∘ x)).hom ▷ₐ A.tail).push
        ((_ ◁ₐ g).pull ((B.enter x).push T)) ⊓ (A.enter x).push ⊤ := by
  rw [Mor.push_top, Ctx.Iso.coh_symm]
  let k := (e.coh (O.slot ∘ x)).tensor (.refl A.tail)
  change _ = (k.symm.hom.push _) ⊓ _
  rw [k.symm.push_eq_pull, ← Mor.push_pull, ← Mor.seq_pull, ← Mor.seq_pull]
  dsimp only [k]
  rw [Mor.seq_assoc, IsoA.symm_inv, IsoA.tensor_hom, IsoA.refl_hom]
  rw [wr_seq_wl, ← hf, Mor.seq_pull, (hb x).pull_push]

theorem pull (ho : O.Playbook) {f : ∀ x, Mor (X x) (Y x)} (hf : A.Paints B f)
    (ha : A.Honest) (hb : B.Monic) (h : B.Can V) :
    A.Can (fun x => (f x).pull (V x)) := by
  obtain ⟨e,g,hg⟩ := hf
  obtain ⟨p, _, hp, ep⟩ := h
  obtain ⟨q, _, hq, eq⟩ := ha.can
  refine ⟨_, _, ho.meet (ho.reindex e.symm.equiv (ho.pull g hp)) hq, fun x => ?_⟩
  change _ = Families.reindex _ _ (x ∘ a.lab) ⊓ _
  rw [pull_eq e g x (hg x) hb, Families.reindex_apply_lab,
    Families.pull, ep, eq]
  rfl

theorem rename (ho : O.Playbook) (h : A.Can U) (e : a.Iso b) :
    (A.rename e).Can U := by
  simpa using h.push ho (Mirrors.rename A e).hom

end Can

namespace Honest

theorem dry (ho : O.Playbook) (P : N) : (dry (K := K) O.slot P).Honest := by
  refine ⟨.dry _, _, _, ho.top .., fun _ => ?_⟩
  rw [Mor.push_top]
  exact (tLUnit _).inv_epic.range

theorem wet (ho : O.Playbook) (k : K) : (wet O.slot k).Honest := by
  refine ⟨.wet _, _, _, ho.top .., fun _ => ?_⟩
  rw [Mor.push_top]
  exact (tRUnit _).inv_epic.range

theorem tensor [TensorExact N] (ho : O.Playbook)
    (ha : A.Honest) (hb : B.Honest) : (A.tensor B).Honest := by
  refine ⟨ha.mono.tensor hb.mono, ?_⟩
  simpa only [Sb.top_tensor_top] using ha.can.tensor ho hb.can

theorem rename (ho : O.Playbook) (ha : A.Honest) (e : a.Iso b) :
    (A.rename e).Honest :=
  ⟨ha.mono.rename e, ha.can.rename ho e⟩

theorem array [TensorExact N] (ho : O.Playbook) (s : Shape)
    {a : s.pos → Ctx K} {X : s.pos → (K → Noise) → N}
    {A : ∀ i, Ink O.slot (a i) (X i)}
    (h : ∀ i, (A i).Honest) : (array s A).Honest := by
  induction s with
  | one => exact .dry ho _
  | leaf => exact h ()
  | pair s t l r => exact .tensor ho (l (fun i => h (.inl i))) (r (fun i => h (.inr i)))

end Honest

theorem Can.dry (ho : O.Playbook) {P : N} (U : Sb P) :
    (dry (K := K) O.slot P).Can (fun _ => U) := by
  simpa using (Honest.dry (K := K) ho _).can.push ho (.dry U.incl)

theorem Can.array_range [TensorExact N] (ho : O.Playbook) (s : Shape)
    {a : s.pos → Ctx K} {X Y : s.pos → (K → Noise) → N}
    {A : ∀ i, Ink O.slot (a i) (X i)}
    {f : ∀ i x, Mor (Y i x) (X i x)}
    (h : ∀ i, (A i).Can (fun x => (f i x).range)) :
    (array s A).Can (fun x => (s.map fun i => f i x).range) := by
  induction s with
  | one => exact .dry ho (aid (tUnit N)).range
  | leaf => exact h ()
  | pair s t l r =>
    simp_rw [Shape.map_pair, Mor.range_tensor]
    exact .tensor ho (l (fun i => h (.inl i))) (r (fun i => h (.inr i)))

theorem Can.range (ho : O.Playbook)
    {f : ∀ x, Mor (X x) (Y x)}
    (hf : A.Paints B f) (ha : A.Honest) :
    B.Can (fun x => (f x).range) := by
  simpa using ha.can.push ho hf

theorem Can.continuous [Measured N] [Measured C]
    (ho : O.Valid) (mono : A.Monic) (h : A.Can U) :
    Continuous (fun x => (len N).sb (U x)) := by
  obtain ⟨p, P, hp, e⟩ := h
  have cr : Continuous (fun x : K → Noise => x ∘ a.lab) :=
    continuous_pi (fun _ => continuous_apply _)
  refine ((ho.continuous hp).comp cr).congr (fun x => ?_)
  change (len N).sb (p (x ∘ a.lab)) = _
  rw [← e]
  exact (len N).sb_push_monic (mono x) _

end Ink
end OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal
