module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.XTide.Recall
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.WeightBasic

/-! # Classes on through-depth windows: coherence -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.XTide

open CategoryTheory BSD.Bound Wide BSD.Depth DSeq BSD.P3.Vol

variable {V : Type} [Nontrivial V] {v : V}
variable {C : Type*} [Category* C] [Preadditive C] [CostCat C]

variable {I : Type} {h : V → ℝ} {c : ℝ}
variable {u q r : I → ℝ} {X : I → XTide v C} {D : ∀ i, Playback (X i)}

section

variable {X : XTide v C} {q r : ℝ}

abbrev Span.grow (s : Span X q r) {b} (l : s.b ≤ b) : Span X q r :=
  ⟨s.a,b,s.lo,s.hi.mono l,s.le.trans l⟩

/-- Width missing to read depth y through exclusive input depth n.
If `n > y`, increasing a pole of origin ≥ n by this width
leaves origin ≥ y+1. -/
abbrev gap (y n : ℝ) := max (n - y - 1) 0

abbrev Page.window (a : Page (.one r) X) (q : ℝ) (y n : ℤ) : Span X q r :=
  Span.shoot _ _ _ a.high (gap y n) (le_max_right ..)

lemma gap_fee {x y n r c : ℝ} (h : gap y n ≤ x) :
    fee c r x ≤ Read.decay y (budget c r) n + 1 := by
  rw [fee, Read.decay, ← sub_le_iff_le_add', ← sub_div,
    div_le_iff₀ (budget_pos ..)]
  have h₁ := (le_max_left ..).trans h
  have h₂ := (le_max_right ..).trans h
  rcases max_choice (n-y) 0 with h|h <;> linarith [budget_one c r]

end

namespace Round

variable (p : Round h c u D q r)

abbrev etch (i : I) (s : Span (X i) (q i) (r i)) (y : ℤ) :=
  p.mark i v s y ()

abbrev printAt (i : I) (y n : ℤ) (a : Page (.one (r i)) (X i)) :=
  p.etch i (a.window (q i) y n) y

lemma etch_eq (i) (s : Span (X i) (q i) (r i)) (y : ℤ) :
    p.etch i s y =
      s.divide (p.d.regular i) (p.e i) ≫ (D i).expand s.hi y () :=
  PropCat.comp_core_apply ..

variable {y n : I → ℤ} (my : Moderate u fun i => y i)
  {s t : ∀ i, Span (X i) (q i) (r i)}

abbrev scale (c : ℝ) (r : I → ℝ) (y n : I → ℤ) (i) :=
  Read.decay (y i) (budget c (r i)) (n i)

include my

private lemma grow (ms : Span.Small h u s)
    (width : ∀ i, gap (y i) (n i) ≤ (s i).length)
    {b} (mb : SmallPole h u b) (l : ∀ i, (s i).b ≤ b i) :
    Accord u (scale c r y n)
      (fun i => p.etch i (s i) (y i))
      (fun i => p.etch i ((s i).grow (l i)) (y i)) := by
  have op := (p.openAt p.mq v mb fun i => (s i).hi.mono (l i)).entry
    (x := fun _ => ()) (y := y) (.const _ (0:ℤ)) my
  refine (((p.d.transport p.mq p.mr p.e ms mb l).post op).weight.of_le_add
    (Poly.const _ 1) (fun i => gap_fee (width i))).congr fun i => ?_
  have op := ent_congr (((D i).atQ _).inc_expand v (s i).hi (l i)) (y i) ()
  rw [coreMap_comp_apply] at op
  beta_reduce
  rw [etch_eq, etch_eq, Category.assoc, ← op]
  rfl

/-- Comparison for different through-depths, or any different
choices of spans, by transporting both to a common pole-vector. -/
lemma compare (ms : Span.Small h u s) (mt : Span.Small h u t)
    (ws : ∀ i, gap (y i) (n i) ≤ (s i).length)
    (wt : ∀ i, gap (y i) (n i) ≤ (t i).length)
    (l : ∀ i, (s i).a ≤ (t i).a) :
    Accord u (scale c r y n)
      (fun i => p.etch i (s i) (y i))
      (fun i => ((X i).X _).inc (s i).lo (l i) ≫ p.etch i (t i) (y i)) := by
  have mb := ms.b.sup mt.b
  have w := (p.d.tame.here.frame p.mr).obj.inc ms.a mt.a (fun i => (s i).lo) l
  refine (p.grow my ms ws mb (fun _ => le_sup_left)).trans ?_
  refine ((p.grow my mt wt mb (fun _ => le_sup_right)).symm.pre w.weight).weight.congr
    fun i => ?_
  congr 1
  beta_reduce
  rw [etch_eq, etch_eq]
  simp only [Span.divide,Category.assoc,Data.inc_inc_assoc]

include p in
lemma window (mn : Moderate u fun i => n i)
    (a : ∀ i, Page (.one (r i)) (X i)) (ma : SmallPole h u fun i => (a i).a) :
    Span.Small h u fun i => (a i).window (q i) (y i) (n i) :=
  p.d.shoot p.mq ma _ (((mn.sub my).sub (.const ..)).max (.const ..)) _

private lemma late (mn : Moderate u fun i => n i)
    (a : ∀ i, Page (.one (r i)) (X i)) (ma : SmallPole h u fun i => (a i).a)
    (l : ∀ i, (n i : ℝ) ≤ -(a i).a v) :
    Weight u (scale c r y n) (fun i => p.printAt i (y i) (n i) (a i)) := by
  have ms := p.window my mn a ma
  refine ScaledWeight.cases (fun i => y i < n i) ?_ ?_
  · refine ScaledWeight.zero.congr ?_
    rintro ⟨i,hi⟩
    let s := (a i).window (q i) (y i) (n i)
    have width : s.b v - (a i).a v = gap (y i) (n i) := Span.shoot_length ..
    have hn : (y i : ℝ) + 1 ≤ n i := by exact_mod_cast hi
    have l' : ((y i + 1 : ℤ) : ℝ) ≤ -s.b v := by
      rw [gap,max_eq_left (by linarith)] at width
      push_cast
      linarith [l i]
    have z := (((D i).atQ _).expand_allows v s.hi l').eq_zero (y := y i) (x := ())
      le_rfl (show y i < _ from by omega)
    change 0 = p.etch i s (y i)
    rw [etch_eq, Playback.expand,z,Limits.comp_zero]
  · refine (((p.markPrice ms v).entry (x := fun _ => ()) (y := y) (.const _ (0:ℤ)) my).reindex
      Subtype.val).of_le ?_
    rintro ⟨i,hi⟩
    exact (Read.decay_of_le (Int.cast_le.mpr (le_of_not_gt hi))).ge

lemma gradated : Read.Gradated (weightSys C) u (fun i => y i) (fun i => budget c (r i))
    (fun i => ((D i).table (r i)).book h) (fun i => p.printAt i (y i)) := by
  refine Table.gradated (fun i => (D i).table (r i)) _ p.d.tame ?_ ?_
  · intro J w e me n m mn mm l a b ma mb le
    have P := p.test e me
    have my := (my.comp e).mono me
    have ms := P.window my mm _ (Page.ht_poly.mp ma).2
    have mt := P.window my mn _ (Page.ht_poly.mp mb).2
    simp only [Page.move, Tide.alpha_refl, Category.comp_id]
    refine P.compare my ms mt ?_ (fun _ => (Span.shoot_length ..).ge) (fun i => (le i).pole)
    intro i
    refine le_trans ?_ (Span.shoot_length ..).ge
    unfold gap
    gcongr; exact l _
  · intro J w e me n mn a ma l
    exact (p.test e me).late ((my.comp e).mono me) mn _ (Page.ht_poly.mp ma).2 l

end Round
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.XTide
