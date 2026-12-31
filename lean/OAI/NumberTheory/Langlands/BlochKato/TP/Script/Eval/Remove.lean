module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval.March
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval.Decompose

/-!
# Removing priors: rank of the mixed matrix
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval

open ED ED.Torsion
variable {d e : Type} [Fintype d] [Fintype e]

variable [Division] [TorsionData] [TorsionLaws] [Division.Laws]

open scoped Ac
open bipro

variable {C : Ac} [Abel C] [Measured C] {I J : Type} [Finite I] [Finite J]

omit [Division] [TorsionData] [TorsionLaws] [Division.Laws] in
lemma rate_sub {X Y : C} {I' J' : Type} [Finite I'] [Finite J']
    (m : J → I → Mor X Y) (p : I' → I) (q : J' → J) (s : Sb X) (t : Sb Y) :
    rate (fun j i => m (q j) (p i)) s t ≤ rate m s t := by
  let f := desc fun i => incl (fun _ => X) (p i)
  let g := lift fun j => proj (fun _ => Y) (q j)
  have hf : f.push (rep I' s) ≤ rep I s := by
    rw [Mor.push_le_iff]
    refine Sb.prodPi_le_iff.mpr fun i x hx => ?_
    change f (incl (fun _ => X) i x) ∈ rep I s
    unfold f
    rw [ desc_incl_apply]
    exact Sb.incl_mem_prodPi.mpr hx
  have hg : rep J t ≤ g.pull (rep J' t) := by
    intro y hy
    exact mem_rep.mpr (by simpa [g] using fun j => mem_rep.mp hy (q j))
  have e : matrix (fun j i => m (q j) (p i)) = f ≫ₐ matrix m ≫ₐ g := by
    apply bipro.ext
    intro j i
    simp [f, g, entry, matrix_proj]
  unfold rate
  rw [e, Mor.seq_push, Mor.seq_push, g.gap_gc]
  exact (gap_anti_right hg _).trans (gap_mono_left ((matrix m).push_mono hf) _)

variable {S : Type} {X : S → C} {w : S → Width (d ⊕ e)}

/-- Mixed matrix along rows v,z. -/
def Ray.mix (a : Ray w X) (v : Vect d) (z : Vect e) (p : I → P → K0)
    (q : J → P → K0) (s t : S) : J → I → Mor (X s) (X t) :=
  fun j i => a.go s t (mixFn v z (p i) (q j))

lemma remove (a : Ray w X) (v : Vect d) (z : Vect e)
    (good : S → Prop) (next : S → S)
    (bed : ∀ s, Sb (X s))
    (step : ∀ s, good s → good (next s) ∧ w (next s) - w s = (quad v).sum (quad z))
    (send : ∀ s, good s → ∀ f ∈ gamma ((quad v).sum (quad z)),
      (a.go s (next s) f).Sends (bed s) (bed (next s)))
    (detect : ∀ s, good s → ∀ x, (∀ i j,
      a.go s (next s) (crossFn (rowPair (rot v) i) (rowPair (rot z) j)) x ∈ bed (next s)) →
      x ∈ bed s)
    {s : S} (hs : good s) (Z : Sb (X (next s))) (hz : Z ≤ bed (next s)) {L : ℝ}
    (master : ∀ (A : Type) [Finite A] (p : A → P → K0),
      (∀ i, p i ∈ unary 2) → (∀ i, Pattern.col i ∈ Set.range p) →
      rate (a.mix v z p p s (next s)) ⊤ Z ≤ L)
    {p : I → P → K0} (hp : ∀ i, p i ∈ unary 2) {q : J → P → K0} (hq : ∀ j, q j ∈ unary 2) :
    rate (a.mix v z p q s (next s)) (bed s) Z + gap ⊤ (bed s) ≤ L := by
  choose B hB f g hf hg he using expand_pair v z
  let A := (I ⊕ J) ⊕ Bool ⊕ (Σ i, Σ j, B i j ⊕ B i j)
  let r : A → P → K0 := Sum.elim (Sum.elim p q) (Sum.elim Pattern.col
    (fun ⟨i,j,k⟩ => Sum.elim (f i j) (g i j) k))
  have hr : ∀ i, r i ∈ unary 2 := Sum.rec (Sum.rec hp hq)
    (Sum.rec col_mem fun ⟨i,j,k⟩ => by
      cases k
      · exact hf ..
      · exact hg ..)
  let m s := a.mix v z r r s (next s)
  have send' {s} (hs : good s) : ∀ j i, (m s j i).Sends _ _ :=
    fun j i => send s hs _ (mixFn_mem v z (hr i) (hr j))
  let walk : March C A A := {
    State := {s // good s}
    next := fun s => ⟨_,(step s s.property).1⟩
    X := fun s => X s
    bed := fun s => bed s
    m := fun s => m s
    send := fun s => send' s.property
    detect := by
      rintro ⟨s,hs⟩ x hx
      apply detect s hs
      intro i j
      rw [he, map_sum, Mor.sum_apply]
      exact Sb.sum_mem _ (fun k _ =>
        hx (.inr (.inr ⟨i,j,.inr k⟩)) (.inr (.inr ⟨i,j,.inl k⟩)))
    comm := by
      rintro ⟨s,hs⟩ j i j' i'
      have e := (step _ (step s hs).1).2.trans (step s hs).2.symm
      have ok i j : mixFn v z (r i) (r j) ∈ gamma (w (next s) - w s) := by
        rw [(step _ hs).2]
        exact mixFn_mem v z (hr i) (hr j)
      exact a.comm e (ok i j) (ok i' j')
  }
  let := Fintype.ofFinite A
  exact le_trans (add_le_add
    (rate_sub (m s) (.inl <| .inl ·) (.inl <| .inr ·) (bed s) Z)
    (walk.cost ⟨s,hs⟩))
    ((rate_split (m s) hz (send' hs)).trans
      (master A r hr (fun i => ⟨.inr (.inl i), rfl⟩)))

end OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval
