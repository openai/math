module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.XTide.Press
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.MixedDetect
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Tactic.Tactic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.WeightBasic

/-! # Checking classes on Laurent matrices using expansion columns -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.XTide

open CategoryTheory BSD.Bound Wide BSD.Depth DSeq BSD.P3.Vol

variable {V : Type} [Nontrivial V] {v : V}
variable {C : Type*} [Category* C] [Preadditive C] [CostCat C]

variable {I : Type} {h : V → ℝ} {c : ℝ}
variable {u q r : I → ℝ} {X : I → XTide v C} {D : ∀ i, Playback (X i)}

abbrev Playback.table {X : XTide v C} (D : Playback X) (r : ℝ) :
    Table (.one r) X (X.L r v) where
  col p j := D.expand p.high j ()
  compat e j := by
    rw [← coreMap_comp_apply (u := ())]
    exact ent_congr ((D.lStack r (.one r)).compat e) j ()
  exact p := (D.lStack r (.one r)).exact p

lemma Playback.Good.rich (m : Good h u D) (mr : Poly u r) :
    Read.Rich (weightSys C) u (fun i => ((D i).table (r i)).book h) :=
  (m.lStack mr (fun i => .one (r i))).rich (fun _ _ => trivial)

/-- Vanishes if all precisions give zero. -/
lemma fee_zero {A B : C} {g : A ⟶ B} {c r : ℝ}
    (h : Weight (fun n : ℕ => ell n) (fun n => fee c r n) (fun _ => g)) :
    g = 0 := by
  refine tendsto_nhds_unique tendsto_const_nhds
    (Read.tendsto_decay (S := weightSys.{0} C) (r := 0) (budget_pos c r) ?_)
  refine (h.reindex Prod.snd).of_le fun _ => ?_
  rw [Read.decay_of_ge (Nat.cast_nonneg _),zero_sub]

namespace Round

variable (p : Round h c u D q r)

variable {t : I → ℝ} (mt : Poly u t)
    {f : ∀ i, ((X i).L (t i) v).prop ⟶ ((X i).L (t i) v).prop}
    (mf : PWt u (fun i => label c (r i)) 0 (fun i => (f i).mat))

include p mt mf

/-- To compute a window at precision `n/L`, lift basis columns through input depth
`y+n` to read output at depth `y`. -/
lemma via_entry {n : I → ℕ} (mn : Moderate u fun i => n i)
    (zero : ∀ {a}, SmallPole h u a → ∀ ha : High X t a,
      Costing u (fun i => fee c (r i) (n i)) (fun i => (p.m i).openAt v (ha i) ≫ f i))
    {x y : ∀ i, ((X i).L (t i) v).ι}
    (mx : Moderate u fun i => ((X i).L (t i) v).d (x i))
    (my : Moderate u fun i => ((X i).L (t i) v).d (y i)) :
    Weight u (fun i => fee c (r i) (n i)) (fun i => f i (y i) (x i)) := by
  let d i := ((X i).L (t i) v).d
  let k i := d i (y i) + (n i : ℤ)
  have row : Read.RowWt (weightSys C) u (fun i => d i (y i)) (fun i => budget c (r i))
      (fun i => (f i).mat (y i)) := by
    unfold Read.RowWt
    let e : (Σ i, ((X i).L (t i) v).ι) → I := Sigma.fst
    let w j := |u (e j)| + ell (d _ j.2)
    have me : Poly w (fun j => u (e j)) := by unfold w; growth_bound
    have md : Moderate w (fun j => d (e j) j.2) := by unfold w; growth_bound
    have a := ((mf.reindex e).mono me).entry _ _ ((my.comp e).mono me) md
    simp only [Pi.zero_apply,zero_add,Label.phi_decay] at a
    simp only [label,Label.s_single,Label.single_K,neg_zero, Real.exp_zero, one_mul] at a
    exact a
  have mk : Moderate u fun i => k i := by
    simp only [k, Int.cast_add, Int.cast_natCast]
    exact my.add mn
  have mb : Moderate u fun i => (k i).natAbs := by
    simp only [Nat.cast_natAbs, Int.cast_abs]; exact mk.abs
  have rich := p.good.rich mt
  obtain ⟨s,g,ms,mg,l⟩ := rich.lift_entry id (.refl _) _ mb _ mx
  let c₀ i := (p.m i).openAt v (s i).high
  have est := row.difference rich.format (budget_rate p.mr my c)
    (.basis x) ((rich.col id (.refl _) s ms).pre mg) mk
    (fun i => ((l i).mono (by omega)).symm)
    (fun i => Read.pairing_basis _ _)
    (fun i => Read.Pairing.pre _ ((c₀ i).hasSum (f i) (y i) ()))
  have ok := (zero (Page.ht_poly.mp ms).2 (fun i => (s i).high)).entry
    (x := fun _ => ()) (.const _ (0:ℤ)) my
  refine ((est.weight.of_le ?_).add
    ((mg.weight.comp ok).of_le (fun _ => (zero_add _).le))).congr (fun _ => sub_add_cancel ..)
  intro i
  simp [k,d, Read.decay, fee]

lemma recall
    (z : ∀ {J : Type} {w : J → ℝ} (e : J → I) (_ : Poly w fun j => u (e j))
      (n : J → ℕ), (Moderate w fun j => n j) →
      ∀ {a}, SmallPole h w a →
      ∀ ha : High (fun j => X (e j)) (fun j => t (e j)) a,
      Approximates w (fun j => fee c (r (e j)) (n j))
        (fun j => (p.m (e j)).openAt v (ha j) ≫ f (e j))
        (fun j => (p.m (e j)).openAt v (ha j))) :
    ∀ i, f i = 𝟙 _ := by
  let g i := f i - 𝟙 _
  have mg : PWt u (fun i => label c (r i)) 0 (fun i => (g i).mat) :=
    mf.sub ((DWt.id mf.source).weaken mf.regular
      (fun i => ⟨le_rfl,le_rfl,budget_one ..⟩))
  let L i := (X i).L (t i) v
  -- Hence at every precision the difference is zero.
  have price {J : Type} {w : J → ℝ} (e : J → I) (me : Poly w fun j => u (e j))
      (n : J → ℕ) (mn : Moderate w fun j => n j)
      (x y : ∀ j, (L (e j)).ι)
      (mx : Moderate w fun j => (L (e j)).d (x j))
      (my : Moderate w fun j => (L (e j)).d (y j)) :
      Weight w (fun j => fee c (r (e j)) (n j)) (fun j => g (e j) (y j) (x j)) :=
    (p.test e me).via_entry (me.trans (mt.comp _)) ((mg.reindex e).mono me)
      (f := fun j => g (e j)) mn
      (fun ma ha => (z e me n mn ma ha).cost.congr fun _ => by simp [g]) mx my
  intro i
  rw [← sub_eq_zero]
  ext y x
  exact fee_zero (price (fun _ => i) (.const ..) (fun n => n) (by growth_bound)
    (fun _ => x) (fun _ => y) (.const ..) (.const ..))

end Round
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.XTide
