module
public import OAI.NumberTheory.Langlands.SbFactor

public import OAI.NumberTheory.Langlands.DG.Slice
public import OAI.CategoryTheory.Langlands.CatRat
public import OAI.NumberTheory.Langlands.AbelBipro

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG


namespace cpx
open _root_.CategoryTheory Limits
open scoped Ac

variable {C : Ac.{0}}

private theorem range_epi [Abel C] {X Y Z : C} (f : Mor X Z) (g : Mor Y Z) :
    f.range ≤ g.range ↔
    ∃ P, ∃ t : Mor P X, Epi t.cat ∧ ∃ s : Mor P Y, s ≫ₐ g = t ≫ₐ f := by
  constructor
  · intro h
    let r := g.range.lift f h
    have : Epi g.factor.cat :=
      Mor.epi_cat.mpr (Mor.cancelLeft_iff.mpr g.factor_epic)
    let t : Mor _ _ := pullback.snd g.factor.cat r.cat
    let s : Mor _ _ := pullback.fst g.factor.cat r.cat
    refine ⟨_,t,inferInstanceAs (Epi (pullback.snd g.factor.cat r.cat)),s,?_⟩
    have hc : s ≫ₐ g.factor = t ≫ₐ r :=
      pullback.condition (f := g.factor.cat) (g := r.cat)
    simpa [r] using congrArg (fun x => x ≫ₐ g.range.incl) hc
  · rintro ⟨P,t,e,s,h⟩
    have e' := Mor.cancelLeft_iff.mp (Mor.epi_cat.mp e)
    rw [← e'.range_seq,← h]
    exact Mor.range_seq_le ..

variable [QLinear C] (A : (cpx C).Obj)
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
variable (s : I → A.idx) (t : J → A.idx)
variable {x : C}

@[instance_reducible]
def block : Mor (bipro fun i => A.cell (s i)) (bipro fun j => A.cell (t j)) :=
  bipro.matrix fun j i => A.d (s i) (t j)


@[instance_reducible]
def part (f : ∀ i, x ⟶ A.cell i) :
    Mor x (bipro fun i => A.cell (s i)) :=
  bipro.lift fun i => f (s i)

variable {s t A}
variable {f g : ∀ i, x ⟶ A.cell i} {n : ℤ}

lemma Enumerates.exists_part (hs : Enumerates A n s)
    (z : Mor x (bipro fun i => A.cell (s i))) :
    ∃ f, Focus A n f ∧ part A s f = z := by
  obtain ⟨f,h,w⟩ := hs.expand (fun i => z ≫ₐ bipro.proj _ i)
  exact ⟨f,h,bipro.ext_in (fun i => (bipro.lift_proj _ i).trans (w i))⟩

lemma Focus.sum_block (hf : Focus A n f) (hg : Focus A (n-1) g)
    (hs : Enumerates A n s) (ht : Enumerates A (n-1) t) :
    (∀ j, ∑ i, f i ≫ A.d i j = g j) ↔
    part A s f ≫ₐ block A s t = part A t g := by
  rw [hf.eqn hg hs ht]
  constructor
  · intro h
    refine bipro.ext_in (fun j => ?_)
    rw [part, block, part, Mor.seq_assoc,bipro.matrix_proj,bipro.lift_desc,bipro.lift_proj]
    exact h j
  · intro h j
    have := congrArg (fun z => z ≫ₐ bipro.proj _ j) h
    simp only [part,block,Mor.seq_assoc,bipro.matrix_proj,bipro.lift_desc,bipro.lift_proj] at this
    exact this


lemma Focus.cycle_block (hf : Focus A n f)
    (hs : Enumerates A n s) (ht : Enumerates A (n-1) t) :
    Cycle A n x f ↔ part A s f ≫ₐ block A s t = 0 := by
  have : part A t (x := x) (fun _ => 0) = 0 :=
    bipro.ext_in (fun i => (bipro.lift_proj _ i).trans (Mor.zero_seq _ _).symm)
  rw [← this, ← hf.sum_block (fun _ _ => rfl) hs ht]
  exact ⟨Cycle.sum, fun e => ⟨hf,e⟩⟩

lemma Focus.boundary_block (hf : Focus A n f)
    (hs : Enumerates A (n+1) s) (ht : Enumerates A n t) :
    Boundary A n x f ↔ ∃ y, y ≫ₐ block A s t = part A t f := by
  have h₁ : Focus A (n+1-1) f := by simpa
  have h₂ : Enumerates A (n+1-1) t := by simpa
  constructor
  · rintro ⟨g,hg,w⟩
    exact ⟨_,(Focus.sum_block hg h₁ hs h₂).mp w⟩
  · rintro ⟨y,w⟩
    obtain ⟨g,hg,rfl⟩ := hs.exists_part y
    exact ⟨g,hg,(hg.sum_block h₁ hs h₂).mpr w⟩

variable [Abel C]

lemma Focus.efface_block (hf : Focus A n f)
    (hs : Enumerates A (n+1) s) (ht : Enumerates A n t) :
    (∃ (P : C) (a : P ⟶ x), Epi a ∧ Boundary A n P (fun i => a ≫ f i)) ↔
    (part A t f).range ≤ (block A s t).range := by

  rw [range_epi]
  refine exists_congr (fun P => exists_congr (fun a => and_congr_right' ?_))
  have e : Focus A n (fun i => a ≫ f i) := fun i h => by beta_reduce; rw [hf i h,comp_zero]
  rw [e.boundary_block hs ht]
  refine exists_congr fun y => ?_
  have z : (Mor.ofCat a) ≫ₐ part A t f = part A t (fun i => a ≫ f i) :=
    bipro.seq_lift ..
  rw [← z]

variable {u : K → A.idx}

lemma eff_iff_block_le (hs : Enumerates A (n+1) s) (ht : Enumerates A n t)
    (hu : Enumerates A (n-1) u) :
    Eff A n ↔ (block A t u).ker ≤ (block A s t).range := by
  rw [eff_iff]
  constructor
  · intro h
    obtain ⟨f,hf,e⟩ := ht.exists_part (block A t u).ker.incl
    rw [← (block A t u).ker.range_incl, ← e]
    refine (hf.efface_block hs ht).mp (h _ f ((hf.cycle_block ht hu).mpr ?_))
    rw [← Mor.range_le_ker_iff,e,Sb.range_incl]
  · intro h x f c
    have hf : Focus A n f := c.zero
    exact (hf.efface_block hs ht).mpr
      ((Mor.range_le_ker_iff.mpr ((hf.cycle_block ht hu).mp c)).trans h)


lemma eff_iff_block (hs : Enumerates A (n+1) s) (ht : Enumerates A n t)
    (hu : Enumerates A (n-1) u) :
    Eff A n ↔ (block A s t).range = (block A t u).ker := by
  rw [eff_iff_block_le hs ht hu]
  refine ⟨le_antisymm ?_, Eq.ge⟩
  rw [Mor.range_le_ker_iff]
  refine bipro.ext (fun k i => ?_)
  simp only [block,bipro.entry_seq,bipro.entry_matrix,bipro.entry_zero]
  refine (ht.sum (fun j => A.d (s i) j ≫ A.d j (u k)) ?_).trans (A.d_sq _ _)
  intro j h
  rw [A.d_zero _ _ (by have := hs.shift i; omega), zero_comp]

end cpx
end OAI.NumberTheory.Langlands.DG
