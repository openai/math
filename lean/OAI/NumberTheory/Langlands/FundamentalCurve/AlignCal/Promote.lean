module

public import OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal.Ink.InkSum
public import OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal.Ward
public import OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal.Roots
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
Bridge from PP plays in a hall to a single realized stage.
`Ink.promote` derives promotion of grades by actual matching rosters,
using the stage's PP oracle.

Thus, at any fixed noise point, flags are related by a `Ward`, which
is strong enough for metric transfer. But the play goes beyond this
single point; we can also pay for rank growth as the noise moves, by
Dini charging degree in the promoted stage.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal

open scoped Ac

open Var

variable {N : Ac.{0}} [Tensor N] {K : Type}

variable [Abel N]
variable {M : ModeAlg} {C : Ac.{0}} [Abel C] [Tensor C]
variable {S : Stage M N C} {O : Oracle S}

/-- The stage amplifier with all active slots in scope. -/
def exhibit (S : Stage M N C) (w : Ctx Noise) : AF N C :=
  S.amp.toAF.seq (tLeft (w.eval S.slot))

namespace Ink

variable [Measured N] [Measured C]

def point (ho : O.Valid) (a : Ctx K) (x : K → Noise) :
    Ward (booth a O.slot x) (exhibit S (a.relabel x)) where
  Sync E U V := ∃ p P, O.Plays a.shape E p P ∧ U = p (x ∘ a.lab) ∧ V = P (x ∘ a.lab)
  rank h := by
    obtain ⟨_,_,h,rfl,rfl⟩ := h
    exact ho.rank h _
  bot E := ⟨_,_,ho.bot ..,rfl,rfl⟩
  inf h h' := by
    obtain ⟨_,_,h,rfl,rfl⟩ := h
    obtain ⟨_,_,h',rfl,rfl⟩ := h'
    exact ⟨_,_,ho.meet h h',rfl,rfl⟩
  sup h h' := by
    obtain ⟨_,_,h,rfl,rfl⟩ := h
    obtain ⟨_,_,h',rfl,rfl⟩ := h'
    exact ⟨_,_,ho.sup h h',rfl,rfl⟩
  push f h := by
    obtain ⟨_,_,h,rfl,rfl⟩ := h
    exact ⟨_,_,ho.push f h,rfl,rfl⟩

variable (ho : O.Valid) {a : Ctx K} (x : K → Noise)

theorem Album.promote {X : (K → Noise) → N} {A : Ink O.slot a X} {d : Fee K}
    (h : A.Album d) :
    ∃ (m : Matching (a.relabel x)) (Y : C) (enter : Mor Y (S.room (a.relabel x) A.tail)),
      enter.Monic ∧ enter.range = (S.matched m).tensor ⊤ ∧
      (point ho a x).Sync A.tail (A.enter x).range enter.range ∧
      ∀ z : K → ℝ, Pivot.invoice M m (z ∘ a.lab) = d x z := by
  obtain ⟨_,p,P,hp,ep,h⟩ := h
  obtain ⟨m,e,mv⟩ := h x
  refine ⟨m, _, (P (x ∘ a.lab)).incl, Sb.incl_monic _, ?_⟩
  erw [Sb.range_incl]
  exact ⟨e, ⟨p,P,hp,ep _,rfl⟩, mv⟩

open Ward.Link

/-- Promotion from passive through simultaneous plays on all cuts.
The carriers do not depend on the cut. -/
theorem promote {σ : Type} [Finite σ]
    {X : σ → (K → Noise) → N} {A : ∀ i, Ink O.slot a (X i)} {d : σ → Fee K}
    (h : ∀ i, (A i).Album (d i)) :
    ∃ (Y : σ → C) (r : Roots S (a.relabel x) Y)
      (L : ∀ i, (point ho a x).Link (X i x) (Y i)),
      r.Valid ∧
      (∀ i (z : K → ℝ), Pivot.invoice M (r.mat i) (z ∘ a.lab) = d i x z) ∧
      ∀ U, (pile A).Can U → ∃ V,
        (family L).Like (U x) V ∧ r.Regular V ∧
        ∀ (path : ℝ → K → Noise) (v : a.pos → ℝ), path 0 = x → (∀ i, 0 < v i) →
          (∀ i, HasDerivAt (fun t => (path t (a.lab i)).val) (-v i) 0) →
          Dini (fun t => (len N).sb (U (path t))) (M.eval (r.g V) (Oracle.diag M v)) := by
  choose m Y enter mono range hsync mv using (fun i => Album.promote ho x (h i))

  let r : Roots S (a.relabel x) Y := ⟨fun i => (A i).tail, m, enter⟩
  let L : ∀ i, (point ho a x).Link (X i x) (Y i) :=
    fun i => ⟨_, (A i).enter x, enter i, (h i).1 x, mono i, hsync i⟩
  refine ⟨Y,r,L,⟨mono,range⟩,mv,?_⟩
  rintro U ⟨p,P,hp,ep⟩
  obtain ⟨V,hV,eV⟩ :=
    bring (L := family L) (U := U x) (T := P (x ∘ a.lab))
      ⟨p,P,hp,ep x,rfl⟩
  change r.map.push V = _ at eV
  refine ⟨V,hV,?_,?_⟩
  · rw [Roots.Regular, eV]
    exact ho.regular hp (x ∘ a.lab)
  intro path v hpath hv dx
  subst x
  rw [Roots.g, eV]
  have ht (t) :
      (len N).sb (U (path t)) = (len N).sb (p (path t ∘ a.lab)) := by
    erw [← ep]
    exact ((len N).sb_push_monic (Monic.pile (fun i => (h i).1) (path t)) _).symm
  simp_rw [ht]
  exact ho.dini hp (fun t => path t ∘ a.lab) v hv dx
end Ink
end OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal
