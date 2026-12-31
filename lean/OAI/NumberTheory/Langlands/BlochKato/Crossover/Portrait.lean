module

public import OAI.NumberTheory.Langlands.BlochKato.Crossover.Tickets

/-!
# Portrait of a product of two chains regular on two axes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Crossover

variable {n m p : ℕ} {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]

abbrev Shape (n m : ℕ) := Finset (Fin n × Fin m)

def Down (d : Shape n m) : Prop := ∀ ⦃x y⦄, x ≤ y → y ∈ d → x ∈ d

structure Ready (d : Shape n m) (x : Fin n × Fin m) : Prop where
  down : Down d
  out : x ∉ d
  lower ⦃y⦄ : y < x → y ∈ d

def window (A : FlagChain L n) (B : FlagChain L m) (d : Shape n m) :=
  d.sup (fun y => A.hi y.1 ⊓ B.hi y.2)

variable (D : Bool → Degree L) (A : FlagChain L n) (B : FlagChain L m)

omit [Ranked L] [CutOK L] in
lemma window_mono : Monotone (window A B) :=
  fun _ _ => Finset.sup_mono

def bill (j : Bool) (x : Fin n × Fin m) :=
  B.mass x.2 * ((D j).slice' (A.le x.1)).total +
    A.mass x.1 * ((D j).slice' (B.le x.2)).total

def blend (i j : Bool) (x : Fin n × Fin m) :=
  B.mass x.2 * (slope (D i) A x.1).pair (slope (D j) A x.1) +
    A.mass x.1 * (slope (D i) B x.2).pair (slope (D j) B x.2) +
    ((D i).slice' (A.le x.1)).total * ((D j).slice' (B.le x.2)).total +
    ((D j).slice' (A.le x.1)).total * ((D i).slice' (B.le x.2)).total

abbrev micro {a b : L} (h : a ≤ b) (i) := ((D i).slice' h).hn

/-- One product cell read through endpoints a ≤ b of a step. -/
structure Pixel (x : Fin n × Fin m) {a b : L} (h : a ≤ b) : Prop where
  regular i : (D i).Regular a ∧ (D i).Regular b
  mass : rk b - rk a = A.mass x.1 * B.mass x.2
  total i : ((D i).slice' h).total = bill D A B i x
  law i : (micro D h i).law =
    ((slope (D i) A x.1).law.prod (slope (D i) B x.2).law).map (fun p => p.1+p.2)
  joint i j : (micro D h i).pairLaw (micro D h j) =
    (((slope (D i) A x.1).pairLaw (slope (D j) A x.1)).prod
      ((slope (D i) B x.2).pairLaw (slope (D j) B x.2))).map (fun p => p.1+p.2)
  mix i j : (micro D h i).pair (micro D h j) = blend D A B i j x

/-- Read the full product, one step at a time, from any product downset.
`blend i i x` is the squared HN norm of cell x (Pixel.mix);
`energy` sums the same over an input filtration. -/
structure Portrait : Prop where
  regular (d) : Down d → ∀ i, (D i).Regular (window A B d)
  area (d) : Down d → rk (window A B d) = ∑ x ∈ d, A.mass x.1 * B.mass x.2
  cost (d) : Down d → ∀ i, (D i (window A B d)).toReal = ∑ x ∈ d, bill D A B i x
  step (d x) : Ready d x → Pixel D A B x (window_mono A B (Finset.subset_insert x d))
  energy (i) : ∑ x, blend D A B i i x = energy (D i) A + energy (D i) B
  sup_win (d e) : window A B (d ∪ e) = window A B d ⊔ window A B e
  inf_win (d e) : Down d → Down e → window A B (d ∩ e) = window A B d ⊓ window A B e
  full : window A B Finset.univ = ⊤

lemma Down.induction {Q : Shape n m → Prop} (zero : Q ∅)
    (next : ∀ d x, Ready d x → Q d → Q (insert x d)) (d) (h : Down d) : Q d := by
  induction d using Finset.strongInductionOn with
  | _ d ih =>
    rcases d.eq_empty_or_nonempty with hd|hd
    · exact hd ▸ zero
    obtain ⟨x,hx,hmax⟩ := d.exists_maximalFor id hd
    have dl : Down (d.erase x) := by
      intro a b ab hb0
      obtain ⟨ne, hb⟩ := Finset.mem_erase.mp hb0
      refine Finset.mem_erase.mpr ⟨?_, h ab hb⟩
      rintro rfl
      exact ne (le_antisymm (hmax hb ab) ab)
    rw [← Finset.insert_erase hx]
    exact next _ _ ⟨dl, Finset.notMem_erase _ _, fun _ lt =>
      Finset.mem_erase.mpr ⟨lt.ne,h lt.le hx⟩⟩ (ih _ (Finset.erase_ssubset hx) dl)

omit [Ranked L] [CutOK L] in
lemma window_union (d e) : window A B (d ∪ e) = window A B d ⊔ window A B e :=
  Finset.sup_union

end OAI.NumberTheory.Langlands.BlochKato.Crossover
