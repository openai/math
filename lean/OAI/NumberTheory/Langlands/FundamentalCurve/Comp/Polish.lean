module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.MDS

/-! Dyadic persistence and monicity. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open ArithmeticIntersections Toric Shutter

/-- Dyadic torsion stations and infinity. -/
def Dot (P : Site) := P = .infinity ∨ P ∈ Set.range Site.ofDyad

lemma dot_inf : Dot .infinity := Or.inl rfl

lemma dot_root (ζ) : Dot (.ofDyad ζ) := .inr ⟨_,rfl⟩

lemma Dot.partner {P} (h : Dot P) : ∃ Q, Dot Q ∧ P ≠ Q := by
  rcases h with rfl | ⟨ζ,rfl⟩
  · exact ⟨_,dot_root 1, by simp [Site.ofDyad]⟩
  · exact ⟨_,dot_inf, by simp [Site.ofDyad]⟩

variable {C D : Ac} [Abel C] [Measured C] [LengthComplete C] [Abel D]
  {X : C} {Y : D} [Ranked (Sb Y)]

def MDS.Polished (a : MDS X) (u : RankMono (Sb X) (Sb Y)) : Prop :=
  ∀ ⦃ι : Type⦄ [Fintype ι] (s : Stencil a.w ι), (∀ i, Dot (s.pt i)) →
    (a.tiles s).Persists u

lemma MDS.Polished.flip {a : MDS X} {u : RankMono (Sb X) (Sb Y)}
    (k : a.Polished u) {P Q} (n : P ≠ Q) (p : Dot P) (q : Dot Q) (x) :
    (a.flip n x).Persists u := by
  rw [flip_eq]
  refine k _ (fun i => ?_) _
  cases i
  · exact p
  · exact q

lemma MDS.polished_id (a : MDS X) : a.Polished (.id _) :=
  fun _ _ _ _ _ => (Shutter.split _)

variable {X' : C} {Y' : D} [Ranked (Sb Y')]
  {u : RankMono (Sb X) (Sb Y)} {v : RankMono (Sb X') (Sb Y')}

omit [LengthComplete C] in
/-- Reflection across a monic, when both generic inclusions lift. -/
lemma reflects {f : Mor Y Y'} (m : f.Monic)
    (b : Shutter X') (p : b.Persists v)
    (a : Shutter X)
    (l : f.push (u a.lit) ≤ v b.lit)
    (d : f.push (u a.dim) ≤ v b.dim) :
    a.Persists u ∧ f.pull (v b.lit) = u a.lit := by
  have k : a.Persists u := by
    apply persists_of_inf
    rw [←le_bot_iff,←m.push_le_push,m.push_inf,Mor.push_bot]
    exact (inf_le_inf l d).trans p.disjoint.eq_bot.le
  rw [Mor.push_le_iff] at l
  refine ⟨k,le_antisymm ?_ l⟩
  have i : f.pull (v b.lit) ⊓ u a.dim = ⊥ := by
    rw [←le_bot_iff,←m.push_le_push,m.push_inf,Mor.push_bot]
    exact (inf_le_inf (Mor.push_le_iff.mpr le_rfl) d).trans p.disjoint.eq_bot.le
  nth_rw 1 [← inf_top_eq (f.pull _)]
  rw [←k.codisjoint.eq_top,sup_comm, ←inf_sup_assoc_of_le _ l,i,bot_sup_eq]

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp
