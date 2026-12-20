module
public import OAI.NumberTheory.BSD.RADCOM.C09.Chart.ColumnBox

/-!
# A criterion for vertical charts

Degrees on a column chart restrict to a thinner notion of regularity.
Using a subcategory containing column injections and projections gives
an easy criterion for lawfulness and boxes on this restriction.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Chart
open Sheet Ob Arr

variable {G : Sheet} {X : G.Ob}

structure Limited (c d : Chart X.columnShell ℝ) (R : X.Col → X.Col → G.Arr → Prop) :
    Prop where
  larger : d.Law
  full (A : X.Col) : c.Reg A A.total.full
  law_degree (A) : (c.D A).Law
  reg {A U} : c.Reg A U → d.Reg A U
  deg {A U} : c.Reg A U → c.deg A U = d.deg A U
  integral_larger {A B f} : R A B f → d.Integral A B f
  map {A B f U} : R A B f → c.Reg A U → c.Reg B (f.map U)
  comap {A B f U} : R A B f → c.Reg B U → c.Reg A (f.comap U)
  id (A) : R A A A.total.id
  zero (A B) : R A B (A.total.zero B.total)
  add {A B f g} : R A B f → R A B g → R A B (f + g)
  comp {A B C f g} : R B C g → R A B f → R A C (g ⊚ f)
  inc (A i) : R X.oneCol A (A.inc i)
  pr (A i) : R A X.oneCol (A.pr i)

namespace Limited

theorem sumAll_closed {Y : G.Ob} (R : G.Arr → Prop) (zero : R (X.zero Y))
    (add : ∀ ⦃f g⦄, R f → R g → R (f+g))
    {ι : Type} [Finite ι] {f : ι → G.Arr} (hon : ∀ i, f i :ₒ X ⟶ Y)
    (h : ∀ i, R (f i)) : R (X.sumAll Y f) := by
  classical
  have step (s) : R (X.sum Y s f) := by
    induction s using Finset.induction with
    | empty => rwa [sum_empty]
    | @insert i _ hi ih => rw [sum_insert hi (hon i)]; exact add (h i) ih
  exact step _

variable {c d : Chart X.columnShell ℝ} {R} (h : Limited c d R)
  {A B C : X.Col} {f g : G.Arr}

include h

theorem on (hf : R A B f) : f :ₒ A.total ⟶ B.total := (h.integral_larger hf).on

private theorem sumAllR {ι : Type} [Finite ι] {f : ι → G.Arr} (hf : ∀ i, R A B (f i)) :
    R A B (A.total.sumAll B.total f) :=
  sumAll_closed _ (h.zero ..) (fun _ _ => h.add) (fun i => h.on (hf i)) hf

private theorem of_inc (hon : f :ₒ A.total ⟶ B.total)
    (hf : ∀ i, R X.oneCol B (f ⊚ A.inc i)) : R A B f := by
  rw [← comp_id hon.src, ← A.stack.sum_inc_pr, comp_sumAll _ hon]
  apply h.sumAllR; intro i
  rw [← comp_assoc]
  exact h.comp (hf i) (h.pr ..)

private theorem of_pr (hon : f :ₒ A.total ⟶ B.total)
    (hf : ∀ i, R A X.oneCol (B.pr i ⊚ f)) : R A B f := by
  rw [← id_comp hon.tgt, ← B.stack.sum_inc_pr, sumAll_comp _ hon]
  apply h.sumAllR; intro i
  rw [comp_assoc]
  exact h.comp (h.inc ..) (hf i)

theorem inl (A B : X.Col) : R A (A.plus B) (A.total.inl B.total) :=
  h.of_inc ⟨rfl,rfl⟩ fun i => h.inc (A.plus B) (Sum.inl i)

theorem inr (A B : X.Col) : R B (A.plus B) (A.total.inr B.total) :=
  h.of_inc ⟨rfl,rfl⟩ fun i => h.inc (A.plus B) (Sum.inr i)

theorem fst (A B : X.Col) : R (A.plus B) A (A.total.fst B.total) :=
  h.of_pr ⟨rfl,rfl⟩ fun i => h.pr (A.plus B) (Sum.inl i)

theorem snd (A B : X.Col) : R (A.plus B) B (A.total.snd B.total) :=
  h.of_pr ⟨rfl,rfl⟩ fun i => h.pr (A.plus B) (Sum.inr i)

theorem pair (hf : R A B f) (hg : R A C g) : R A (B.plus C) (f.pair g) := by
  unfold Arr.pair
  rw [(h.on hf).tgt, (h.on hg).tgt]
  exact h.add (h.comp (h.inl ..) hf) (h.comp (h.inr ..) hg)

theorem plus {D} (hf : R A B f) (hg : R C D g) : R (A.plus C) (B.plus D) (f ⊞ g) := by
  change R _ _ ((f ⊚ f.src.fst g.src).pair (g ⊚ f.src.snd g.src))
  rw [(h.on hf).src, (h.on hg).src]
  exact h.pair (h.comp hf (h.fst ..)) (h.comp hg (h.snd ..))

theorem integral (hf : R A B f) : c.Integral A B f := by
  have reg : c.Reg (X.columnShell.plus A B) f.graph := by
    rw [graph, (h.on hf).src, Arr.im, src_pair, src_id]
    exact h.map (h.pair (h.id A) hf) (h.full A)
  refine ⟨⟨trivial,trivial,h.on hf,reg⟩, ?_⟩
  rw [pole, Chart.d, h.deg reg, h.deg (h.full A)]
  exact (h.integral_larger hf).pole_eq

theorem columns : c.Columns where
  inc A i := h.integral (h.inc A i)
  pr A i := h.integral (h.pr A i)

theorem matches_of (hf : R A B f) (k : d.Match A B f) : c.Match A B f where
  ok_src := trivial
  ok_tgt := trivial
  on := k.on
  iso := k.iso
  iff {U} hu := ⟨h.map hf, fun hv =>
    (k.iso.mono.comap_map (k.on.src.symm ▸ hu)) ▸ h.comap hf hv⟩
  eq {U} hu := by rw [h.deg (h.map hf hu), h.deg hu, k.eq (h.reg hu)]

theorem reg_box {U V} (hu : c.Reg A U) (hv : c.Reg B V) :
    c.Reg (A.plus B) (A.total.box B.total U V) :=
  (h.law_degree _).sup (h.map (h.inl ..) hu) (h.map (h.inr ..) hv)

theorem swap (A B : X.Col) : R (A.plus B) (B.plus A) (A.total.plusSwap B.total) :=
  h.pair (h.snd ..) (h.fst ..)

theorem law : c.Law where
  ok _ := trivial
  le hu := h.larger.le (h.reg hu)
  full _ := h.full _
  law _ := h.law_degree _
  reg_box_iff {A B U V} _ _ hu hv := by
    refine ⟨fun huv => ?_, fun q => h.reg_box q.1 q.2⟩
    have f := h.map (h.fst A B) huv
    have g := h.map (h.snd A B) huv
    rw [map_fst_box, inf_of_le_left hu] at f
    rw [map_snd_box, inf_of_le_left hv] at g
    exact ⟨f,g⟩
  deg_box hu hv := by
    rw [h.deg (h.reg_box hu hv), h.deg hu, h.deg hv]
    exact h.larger.deg_box (h.reg hu) (h.reg hv)
  match_swap a b := h.matches_of (h.swap ..) (h.larger.match_swap a b)
  match_swap23 a b c := h.matches_of (h.plus (h.id _) (h.swap ..)) (h.larger.match_swap23 a b c)
  match_assoc {A B C} a b c := h.matches_of (h.pair (h.comp (h.fst A B) (h.fst _ C))
    (h.pair (h.comp (h.snd A B) (h.fst _ C)) (h.snd _ C))) (h.larger.match_assoc a b c)
  integral_id _ := h.integral (h.id _)

/-- Transfer tensor compatibility. -/
theorem boxed [G.Length] [G.Tensor] [G.Rectangle] {Y Z : G.Ob}
    {c₁ d₁ : Chart Y.columnShell ℝ} {c₂ d₂ : Chart Z.columnShell ℝ} {R₁ R₂}
    {P : Y.columnShell.Box Z.columnShell X.columnShell}
    (h₁ : Limited c₁ d₁ R₁) (h₂ : Limited c₂ d₂ R₂) (big : d₁.Boxed d₂ d P)
    (reg : ∀ {A B U V}, c₁.Reg A U → c₂.Reg B V → c.Reg (P.box A B) (U * V))
    (mark : ∀ {A B A' B' f g}, R₁ A A' f → R₂ B B' g → R (P.box A B) (P.box A' B') (f * g)) :
    c₁.Boxed c₂ c P where
  reg_mul := reg
  deg_mul hu hv := by rw [h.deg (reg hu hv), h₁.deg hu, h₂.deg hv, big.deg_mul (h₁.reg hu) (h₂.reg hv)]
  strips hu' hu eu hv' hv ev := by
    rw [h.deg (reg hu' hv'), h.deg ((h.law_degree _).sup (reg hu' hv) (reg hu hv')),
      h.deg (reg hu' hv), h.deg (reg hu hv')]
    exact big.strips (h₁.reg hu') (h₁.reg hu) eu (h₂.reg hv') (h₂.reg hv) ev
  plusMul {A B C} a b c := h.matches_of
    (h.pair (mark (h₁.fst A B) (h₂.id C)) (mark (h₁.snd A B) (h₂.id C))) (big.plusMul a b c)
  mulPlus {A B C} a b c := h.matches_of
    (h.pair (mark (h₁.id A) (h₂.fst B C)) (mark (h₁.id A) (h₂.snd B C))) (big.mulPlus a b c)

end Limited
end OAI.NumberTheory.BSD.RADCOM.Chart
