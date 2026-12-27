module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Boundary.Valid
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Boundary.Plaque
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Mono

/-!
# Logarithmic monomials on plaques

* `p.mono s`: a frame monomial indexed by subset of coordinate indices.
* `p.log J`: an ordered wedge of boundary logarithmic factors,
  indexed by subset of cuts (given a linear order on cuts).

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory AlgebraicGeometry Filter Topology
open BSD.Common

namespace BSD.Plate

open scoped BSD.Common.Analytic

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
variable {X Y Z : QP R}


section

variable {ι : Type*} [LinearOrder ι] (s : Finset ι) {a b : ι → X.Raw}

lemma QP.pword_apply (a : ι → X.Raw) (x : X.space.All) :
    pword a s x = pword (fun i => a i x) s :=
  map_pword (Pi.evalRingHom _ x) a s

lemma QP.deg_pword (h : ∀ i ∈ s, X.Deg 1 (a i)) : X.Deg s.card (pword a s) := by
  simpa using X.tint.deg_pword (d := fun _ => 1) h

lemma QP.Match.word {l : Filter X.space.All} (h : ∀ i ∈ s, X.Match l (a i) (b i)) :
    X.Match l (pword a s) (pword b s) := by
  filter_upwards [(eventually_all_finset s).mpr h] with x hx
  rw [QP.pword_apply, QP.pword_apply]
  exact pword_congr hx

namespace Boundary

variable {D : Boundary X} {v : View R} {x : v.site X}

lemma Weighs.word {m : ι → ℤ} (h : ∀ i ∈ s, D.Weighs v x (m i) (a i)) :
    D.Weighs v x (∑ i ∈ s, m i) (pword a s) := by
  induction s using Finset.induction_on_min with
  | empty =>
    rw [pword_empty, Finset.sum_empty]; exact .one le_rfl
  | insert i s hi ih =>
    simp only [Finset.forall_mem_insert] at h
    rw [pword_insert _ hi, Finset.sum_insert (fun k => lt_irrefl _ (hi _ k))]
    exact h.1.mul (ih h.2)

lemma Valid.word (h : ∀ i ∈ s, D.Valid v (a i) x) : D.Valid v (pword a s) x := by
  induction s using Finset.induction_on_min with
  | empty => rw [pword_empty]; exact .one
  | insert i s hi ih =>
    simp only [Finset.forall_mem_insert] at h
    rw [pword_insert _ hi]
    exact h.1.mul (ih h.2)

lemma d_word_zero (h : ∀ i ∈ s, D.Valid v (a i) x)
    (k : ∀ i ∈ s, X.Match (D.punct v x) (X.d (a i)) 0) :
    X.Match (D.punct v x) (X.d (pword a s)) 0 := by
  induction s using Finset.induction_on_min with
  | empty => rw [pword_empty, X.d_one]; exact .rfl
  | insert i s hi ih =>
    simp only [Finset.forall_mem_insert] at h k
    rw [pword_insert _ hi]
    refine (h.1.d_mul_closed k.1 (Valid.word s h.2)).trans ?_
    simpa only [mul_zero] using (QP.Match.refl (X.odd (a i))).mul (ih h.2 k.2)

end Boundary
end

namespace Boundary.Plaque

variable {D : Boundary X} (p : D.Plaque)
variable {v : View R} {x : v.site X}

open scoped Classical in
/-- Logarithmic generator of the frame. -/
def atom (i : p.ι) : X.Raw :=
  if i ∈ Set.range p.slot then X.dLog (p.coordFn i) else X.df (p.coordFn i)

/-- Logarithmic monomial of the frame. -/
def mono (s : Finset p.ι) : X.Raw := pword p.atom s

lemma atom_slot (i : p.active) :
    p.atom (p.slot i) = X.dLog (p.eqn i) := by
  rw [atom, _root_.ite_eq_left (Set.mem_range_self _), p.eqn_slot]

lemma atom_free {i : p.ι} (h : i ∉ Set.range p.slot) :
    p.atom i = X.df (p.coordFn i) := _root_.ite_eq_right h

lemma deg_atom (i : p.ι) : X.Deg 1 (p.atom i) := by
  rw [atom]; split
  · exact X.deg_dLog _
  · exact X.deg_df _

lemma deg_mono (s : Finset p.ι) : X.Deg s.card (p.mono s) :=
  QP.deg_pword s fun _ _ => p.deg_atom _

lemma mono_empty : p.mono ∅ = 1 := pword_empty _

lemma mono_singleton (i : p.ι) : p.mono {i} = p.atom i := pword_singleton _ _

lemma mono_insert {s : Finset p.ι} {i : p.ι} (hi : ∀ j ∈ s, i < j) :
    p.mono (insert i s) = p.atom i * p.mono s :=
  pword_insert _ hi

lemma mono_apply (s : Finset p.ι) (x : X.space.All) :
    p.mono s x = pword (fun i => p.atom i x) s :=
  QP.pword_apply ..

section
variable (hx : v.atPt x ∈ p.c.region)
include hx

lemma valid_atom (i : p.ι) : D.Valid v (p.atom i) x := by
  by_cases h : i ∈ Set.range p.slot
  · obtain ⟨i,rfl⟩ := h
    rw [atom_slot]; exact .dLog (p.clears hx _)
  · rw [p.atom_free h]; exact .df (.of_algAt (p.coord_algAt hx _))

lemma d_atom (i : p.ι) : X.Match (D.punct v x) (X.d (p.atom i)) 0 := by
  by_cases h : i ∈ Set.range p.slot
  · obtain ⟨i,rfl⟩ := h
    rw [atom_slot]; exact (p.clears hx _).d_dLog
  · rw [p.atom_free h]; exact d_df (.of_algAt (p.coord_algAt hx _))

lemma valid_mono (s : Finset p.ι) : D.Valid v (p.mono s) x :=
  .word s fun _ _ => p.valid_atom hx _

lemma d_mono (s : Finset p.ι) : X.Match (D.punct v x) (X.d (p.mono s)) 0 :=
  d_word_zero s (fun _ _ => p.valid_atom hx _) (fun _ _ => p.d_atom hx _)

end

lemma atom_bc (a : R →+* S) (i : p.ι) :
    (p.bc a).atom i = X.rawBC a (p.atom i) := by
  by_cases h : i ∈ Set.range p.slot
  · obtain ⟨i,rfl⟩ := h
    rw [p.atom_slot, QP.rawBC_dLog]
    exact ((p.bc a).atom_slot i).trans (congrArg _ (p.bc_eqn _ _))
  · rw [p.atom_free h, QP.rawBC_df, (p.bc a).atom_free h, bc_coordFn]

lemma mono_bc (a : R →+* S) (s : Finset p.ι) :
    (p.bc a).mono s = X.rawBC a (p.mono s) := by
  rw [mono, mono, map_pword]
  exact pword_congr fun _ _ => p.atom_bc _ _

section Shrink
variable {c : X.space.AffChart} (h : c ≤ p.c)
variable {z : X.space.All} (hz : z ∈ c.region)
include hz

lemma atom_shrink (i : p.ι) : (p.shrink h).atom i z = p.atom i z := by
  have e : (p.shrink h).coordFn i =ᶠ[X.thread z] p.coordFn i := by
    filter_upwards [(c.region_mem hz).filter_mono (X.thread_le .alg z)]
      with _ hz' using p.shrink_coordFn h i hz'
  by_cases hi : i ∈ Set.range p.slot
  · have hi' : i ∈ Set.range (p.shrink h).slot := hi
    rw [atom, atom, _root_.ite_eq_left hi', _root_.ite_eq_left hi]
    exact X.dLog_congr e
  · rw [(p.shrink h).atom_free hi, p.atom_free hi]
    exact X.df_congr e

lemma mono_shrink (s : Finset p.ι) : (p.shrink h).mono s z = p.mono s z := by
  rw [mono_apply, mono_apply]
  exact pword_congr fun _ _ => p.atom_shrink h hz _

end Shrink

section
variable [LinearOrder D.I]

/-- Product of logarithmic factors in order of boundary indices. -/
def log (J : Finset D.I) : X.Raw :=
  pword (fun i => X.dLog (p.eqn i)) J

lemma deg_log (J : Finset D.I) : X.Deg J.card (p.log J) :=
  QP.deg_pword J fun _ _ => X.deg_dLog _

lemma log_empty : p.log ∅ = 1 := pword_empty _

lemma log_singleton (i : D.I) : p.log {i} = X.dLog (p.eqn i) := pword_singleton _ _

lemma log_insert {J : Finset D.I} {i : D.I} (hi : ∀ j ∈ J, i < j) :
    p.log (insert i J) = X.dLog (p.eqn i) * p.log J :=
  pword_insert _ hi

lemma log_apply (J : Finset D.I) (x : X.space.All) :
    p.log J x = pword (fun i => X.dLog (p.eqn i) x) J :=
  QP.pword_apply ..

variable (hx : v.atPt x ∈ p.c.region)
include hx

lemma valid_log (J : Finset D.I) : D.Valid v (p.log J) x :=
  .word J fun _ _ => .dLog (p.clears hx _)

lemma weighs_log (J : Finset D.I) : D.Weighs v x J.card (p.log J) := by
  simpa only [(p.deg_log J).eq] using (p.valid_log hx J).part_weighs J.card

lemma d_log (J : Finset D.I) : X.Match (D.punct v x) (X.d (p.log J)) 0 :=
  d_word_zero J (fun _ _ => .dLog (p.clears hx _))
    (fun _ _ => (p.clears hx _).d_dLog)

end

lemma dLog_eqn_zero {i : D.I} (hi : i ∉ p.active) :
    X.dLog (p.eqn i) = 0 := by
  funext x
  by_cases hx : x ∈ p.c.region
  · have e : p.eqn i =ᶠ[X.thread x] 1 := by
      filter_upwards [(p.c.region_mem hx).filter_mono (X.thread_le .alg x)]
        with _ k using p.eqn_one k hi
    rw [X.dLog_congr e, X.dLog_one]
  · have e : p.eqn i x = 0 := p.c.value_out hx _
    change (p.eqn i x)⁻¹ • X.df (p.eqn i) x = 0
    rw [e, inv_zero, zero_smul]

lemma log_zero [LinearOrder D.I] {J : Finset D.I} {i : D.I}
    (hi : i ∉ p.active) (hJ : i ∈ J) : p.log J = 0 := by
  induction J using Finset.induction_on_min with
  | empty => simp at hJ
  | insert j J hj ih =>
    rw [p.log_insert hj]
    rcases Finset.mem_insert.mp hJ with rfl|h
    · rw [p.dLog_eqn_zero hi, zero_mul]
    · rw [ih h, mul_zero]

open scoped Classical in
/-- Denominator of a logarithmic generator. -/
def denom (i : p.ι) : X.space.All → ℂ :=
  if i ∈ Set.range p.slot then p.coordFn i else 1

lemma denom_slot (i : p.active) : p.denom (p.slot i) = p.eqn i := by
  rw [denom, _root_.ite_eq_left (Set.mem_range_self _), eqn_slot]

lemma denom_free {i : p.ι} (h : i ∉ Set.range p.slot) : p.denom i = 1 := _root_.ite_eq_right h

lemma clears_denom {x : X.space.All} (hx : x ∈ p.c.region) (i : p.ι) :
    D.Clears (p.denom i) x := by
  by_cases h : i ∈ Set.range p.slot
  · obtain ⟨j,rfl⟩ := h
    rw [denom_slot]; exact p.clears hx _
  · rw [p.denom_free h]; exact .one

lemma atom_eq (i : p.ι) :
    p.atom i = (p.denom i)⁻¹ • X.df (p.coordFn i) := by
  by_cases h : i ∈ Set.range p.slot
  · rw [atom, denom, _root_.ite_eq_left h, _root_.ite_eq_left h]; rfl
  · rw [p.atom_free h, p.denom_free h, inv_one, one_smul]

lemma denom_ne {x : X.space.All} (hx : x ∈ p.c.region) (h : x ∈ D.Inner)
    (i : p.ι) : p.denom i x ≠ 0 :=
  (p.clears_denom hx i).ne h

lemma smul_atom {x : X.space.All} (hx : x ∈ p.c.region) (h : x ∈ D.Inner)
    (i : p.ι) : p.denom i x • p.atom i x = X.df (p.coordFn i) x := by
  rw [atom_eq]
  exact smul_inv_smul₀ (p.denom_ne hx h i) _

lemma match_atom (hx : v.atPt x ∈ p.c.region) (i : p.ι) :
    X.Match (D.punct v x) (p.denom i • p.atom i) (X.df (p.coordFn i)) := by
  filter_upwards [D.punct_inner v x, (p.c.region_mem hx).filter_mono (D.punct_le v x)]
    with _ h k using p.smul_atom k h i

end Boundary.Plaque
end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
