module

public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.ChartExtension
public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.Request

/-!
# ChosenParameters selection

Choosing parameter slots for growing a root.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates

open Nonstandard Set
open OAI.NumberTheory.Transcendence.Groups (FI)

section slots
variable {ι : Type}

structure Slots (ι : Type) where
  σ : FI
  idx : σ → ι
  inj : Function.Injective idx

def Slots.empty (ι : Type) : Slots ι :=
  ⟨FI.of Empty, Empty.elim, Function.injective_of_subsingleton _⟩

theorem Slots.empty_avoids (x : ι → ℂ) (d h : ℝ) :
    Avoids d h (x ∘ (Slots.empty ι).idx) := by
  have hi : AlgebraicIndependent ℤ (x ∘ (Slots.empty ι).idx : Empty → ℂ) :=
    algebraicIndependent_empty_type_iff.mpr Int.cast_injective
  exact fun p _ => algebraicIndependent_iff.mp hi p

def Slots.more (s : Slots ι) (j : ι) (hj : j ∉ range s.idx) : Slots ι where
  σ := FI.of (Option s.σ)
  idx t := Option.elim t j s.idx
  inj := by
    rintro (_|m) (_|n) e
    · rfl
    · exact (hj ⟨n,e.symm⟩).elim
    · exact (hj ⟨m,e⟩).elim
    · exact congrArg some (s.inj e)

def Root.slots (r : Root ι) : Slots ι := ⟨r.σ,r.idx,r.inj⟩

end slots

abbrev ChosenParameters [M : World] (i : Ix) := ★(Slots i.α)

section defs
variable [M : World] {i : Ix}

def Loose (l : Tier) (x : Space i) (s : ChosenParameters i) : Prop :=
  ∀ d h, l.wide d → l.high h → ☆(Avoids d h (x ∘ s.idx))

abbrev ChosenParameters.card (s : ChosenParameters i) : ★ ℕ := ☆(Fintype.card s.σ)

abbrev ChosenParameters.Before (s t : ChosenParameters i) : Prop := ☆(Set.range s.idx ⊆ Set.range t.idx)

def Full (l : Tier) (x : Space i) (s : ChosenParameters i) : Prop :=
  ∀ t : ChosenParameters i, Loose l x t → s.Before t → t.card ≤ s.card

end defs

theorem free_iff :
    ∀ᵂ M, ∀ {i : Ix} {l : Tier} {x : Space i}, FreeAt l x ↔
      ∀ d h, l.wide d → l.high h → ☆(Avoids d h x) := by
  eventually M =>
  intro i l x
  constructor
  · intro hx d h hd hh
    have H (p : ZPoly i) (hp : ☆(OAI.NumberTheory.Transcendence.Arith.IntMvSize d h p)) :
        ☆(MvPolynomial.aeval x p ≠ 0 ∨ p = 0) :=
      hx p ⟨_,_,hd,hh,hp⟩
    transfer [H]
    exact fun p hp hz => (H p hp).resolve_left (not_not.mpr hz)
  · rintro hx p ⟨d,h,hd,hh,hp⟩
    specialize hx _ _ hd hh
    transfer [hx,hp]
    exact or_iff_not_imp_left.mpr fun hz => hx p hp (not_not.mp hz)

theorem any_loose :
    ∀ᵂ M, ∀ {i : Ix} (l : Tier) (x : Space i), ∃ s, Loose l x s := by
  eventually M =>
  intro i l x
  obtain ⟨s,e⟩ : ∃ s : ChosenParameters i, ☆(s = Slots.empty i.α) := by transfer; simp
  refine ⟨s, fun d h _ _ => ?_⟩
  transfer [e]; rw [e]; exact Slots.empty_avoids _ _ _

/-- Also used with predicate existential over graph samples. -/
theorem seat_max :
    ∀ᵂ M, ∀ {i : Ix}, StdArity i → ∀ P : ChosenParameters i → Prop,
      (∃ s, P s) → ∃ s, P s ∧ ∀ t, P t → t.card ≤ s.card := by
  eventually M =>
  rintro i hi P ⟨s,hs⟩
  have hf : (ChosenParameters.card '' {s | P s}).Finite := by
    apply hi.finite_Iic.subset
    rintro _ ⟨t,_,rfl⟩
    apply mem_Iic.mpr
    transfer; exact Fintype.card_le_of_injective _ t.inj
  obtain ⟨_,⟨u,hu,rfl⟩,hm⟩ := hf.exists_maximalFor id _ ⟨_, s, hs, rfl⟩
  exact ⟨u, hu, fun t ht => le_of_not_gt fun h => h.not_ge (hm ⟨t,ht,rfl⟩ h.le)⟩

private theorem lacks :
    ∀ᵂ M, ∀ {i : Ix}, StdArity i → ∀ {l : Tier}, Sound l →
      ∀ {x : Space i} {s : ChosenParameters i}, Full l x s →
        Request l fun d h =>
          ☆(∀ j ∉ Set.range s.idx, ¬ Avoids d h
            (fun k => Option.elim k (x j) (x ∘ s.idx))) := by
  eventually M =>
  have := ‡indexWorld
  intro i hi l gl x s hf
  have := Ix.finite hi
  have each (j : i.E) : Request l fun d h =>
      ☆(j ∉ Set.range s.idx →
        ¬ Avoids d h (fun k => Option.elim k (x j) (x ∘ s.idx))) := by
    by_cases hj : ☆(j ∈ Set.range s.idx)
    · refine ⟨_,_,gl.wide.one,gl.high.one,?_⟩
      transfer [hj]; simp [hj]
    obtain ⟨t,ht,c,e⟩ : ∃ t : ChosenParameters i, s.Before t ∧ s.card < t.card ∧
        ∀ d h : ★ ℝ, ☆(Avoids d h (fun k => Option.elim k (x j) (x ∘ s.idx)) →
          Avoids d h (x ∘ t.idx)) := by
      transfer [hj]
      refine ⟨s.more j hj, ?_, ?_, ?_⟩
      · rintro _ ⟨k,rfl⟩; exact ⟨some k,rfl⟩
      · change _ < Fintype.card (Option s.σ); simp
      · intro d h h1
        convert! h1 using 1
        funext k; cases k <;> rfl
    have no : ¬ Loose l x t := fun h => c.not_ge (hf _ h ht)
    unfold Loose at no
    push Not at no
    obtain ⟨d,h,hd,hh,hv⟩ := no
    refine ⟨_,_,hd,hh,?_⟩
    transfer [e,hv]
    exact fun _ _ le ge _ a => hv ((e _ _ a).mono le ge)
  refine (Request.all gl each).mono ?_
  transfer; exact fun _ _ h => h

theorem slot_captures :
    ∀ᵂ M, ∀ {i : Ix}, StdArity i → ∀ {l : Tier}, Strong l →
      ∀ {x : Space i} {s : ChosenParameters i}, Loose l x s → Full l x s →
        ∃ r : Chart i, Captures l r x ∧ ☆(r.slots = s) := by
  eventually M =>
  intro i hi l gl x s loose full
  have b := gl.wide.max (gl.wide.ofNat 10) (gl.wide.standard hi)
  obtain ⟨d,h,hd,hh,h1,dh,no,hb⟩ :=
    ((‡lacks hi gl.toSound full).and (Request.degree gl.toSound b)).get gl
  have h0 := zero_le_one.trans h1
  have ha := loose _ _ (gl.pow hd h0 4) (gl.mix (gl.pow hd h0 10) hh (by positivity))
  obtain ⟨r,hx,size,e⟩ : ∃ r : Chart i, ☆(x ∈ r.base) ∧
      ☆(r.Size d ⬡(d^3*h)) ∧ ☆(r.slots = s) := by
    transfer [ha,no,hb,dh]
    simp only [Nat.cast_ofNat, max_le_iff] at hb
    obtain ⟨_,_,hx,size⟩ := grow _ _ s.inj hb.1 dh hb.2 ha no
    exact ⟨_,hx,size,rfl⟩
  refine ⟨r, ⟨hx, ⟨_,_,hd,gl.mix (gl.pow hd h0 3) hh (by positivity),size⟩, ?_⟩, e⟩
  apply (‡free_iff).mpr
  intro q k hq hk
  have h := loose _ _ hq hk
  transfer [e,h]
  subst s; exact h

theorem slot_extend :
    ∀ᵂ M, ∀ {i : Ix}, StdArity i → ∀ {l : Tier}, Strong l →
      ∀ {x : Space i} {s : ChosenParameters i}, Loose l x s →
        ∃ r : Chart i, Captures l r x ∧ ☆(Set.range s.idx ⊆ Set.range r.idx) := by
  eventually M =>
  intro i hi l gl x s loose
  obtain ⟨t,⟨ht,le⟩,hm⟩ := ‡seat_max hi (fun t => Loose l x t ∧ s.Before t)
    ⟨s, loose, by transfer; exact Subset.rfl⟩
  have full : Full l x t := by
    intro u hu tu
    exact hm u ⟨hu, by transfer [le,tu]; exact le.trans tu⟩
  obtain ⟨r,hr,e⟩ := ‡slot_captures hi gl ht full
  refine ⟨r,hr,?_⟩
  transfer [le,e]
  subst t; exact le

/-- Existence. -/
theorem captures :
    ∀ᵂ M, ∀ {i : Ix}, StdArity i → ∀ {l : Tier}, Strong l →
      ∀ x : Space i, ∃ r : Chart i, Captures l r x := by
  eventually M =>
  intro i hi l gl x
  obtain ⟨s,h⟩ := ‡any_loose l x
  obtain ⟨r,h,-⟩ := ‡slot_extend hi gl h
  exact ⟨r,h⟩

end OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates
