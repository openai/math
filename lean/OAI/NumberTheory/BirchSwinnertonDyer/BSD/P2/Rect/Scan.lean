module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect.Ink
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect.Recovery

/-!
Controlled recovery geometry: runs, shadows, choice of error precision.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P2.Rect

open Log Arc SharedCat
attribute [local instance 2000] Preorder.smallCategory

open Stage _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound
variable {A R : Type*} [Ring R] {r : Pole} {L : Plot R} {M : Support A R}
variable {I J ι : Type} [Finite I] [Finite J] {b : Budget ι} {d e : Stage}

theorem finite_expLin {u : ι → ℝ} {f : I → ι → ℝ} (h : ∀ i, ExpLin u (f i)) :
    ExpLin u (fun j => ∏ᶠ i, f i j) := by
  classical
  cases nonempty_fintype I
  simp only [finprod_eq_prod_of_fintype]
  induction (Finset.univ : Finset I) using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using ExpLin.const u 1
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i).mul ih

/-- Error estimate for product volumes. -/
theorem swell {v : I → ℝ} (hv : ∀ i, 0 ≤ v i) {ε : ℝ} (l : 0 ≤ ε) (u : ε ≤ 1) :
    (∏ᶠ i, (v i + ε)) ≤ (∏ᶠ i, v i) + ε * (∏ᶠ i, (v i+1)) := by
  classical
  cases nonempty_fintype I
  simp only [finprod_eq_prod_of_fintype]
  induction (Finset.univ : Finset I) using Finset.induction_on with
  | empty => simpa
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi, add_mul]
    have e : (∏ j ∈ s, (v j + ε)) ≤ ∏ j ∈ s, (v j + 1) :=
      Finset.prod_le_prod₀ (fun j _ => add_nonneg (hv j) l) fun _ _ => by gcongr
    refine (add_le_add (mul_le_mul_of_nonneg_left ih (hv i))
      (mul_le_mul_of_nonneg_left e l)).trans ?_
    exact le_of_eq (by ring)

variable (m : I → Wv b)

def target (j) := ∏ᶠ i, (m i j)⁺
def swollen (j) := ∏ᶠ i, ((m i j)⁺+1)

theorem swollen_one (j) : 1 ≤ swollen m j := by
  cases nonempty_fintype I
  rw [swollen,finprod_eq_prod_of_fintype]
  exact Finset.one_le_prod₀ (fun _ _ => le_add_of_nonneg_left (posPart_nonneg _))

theorem swollen_pos (j) : 0 < swollen m j := zero_lt_one.trans_le (swollen_one m j)

theorem swollen_expLin : ExpLin b.u (swollen m) :=
  finite_expLin (f := fun i j => (m i j)⁺ + 1) fun i =>
    ExpLin.add ((m i)⁺.controlled) (.const ..)

def speckFn (j) := Real.exp (- b.u j) / swollen m j

theorem speck_pos (j) : 0 < speckFn m j :=
  div_pos (Real.exp_pos _) (swollen_pos m j)

theorem speck_one (j) : speckFn m j ≤ 1 :=
  div_le_one_of_le₀ ((Real.exp_le_one_iff.mpr (neg_nonpos.mpr (b.u_pos j).le)).trans
    (swollen_one m j)) (swollen_pos m j).le

def speck : Wv b :=
  ⟨speckFn m,(ExpLin.const b.u 1).of_le' fun j =>
    (abs_of_pos (speck_pos m j)).trans_le (speck_one m j)⟩

theorem speck_nonneg : 0 ≤ speck m := fun j => (speck_pos m j).le

theorem speck_expLin : ExpLin b.u (fun j => (speckFn m j)⁻¹) := by
  simp only [speckFn,Real.exp_neg,inv_div,div_inv_eq_mul]
  exact (swollen_expLin m).mul (Lin.refl _).exp

theorem speck_bound (j) :
    (∏ᶠ i, ((m i j)⁺ + speck m j)) ≤ target m j + Real.exp (- b.u j) := by
  apply (swell _ (speck_nonneg m j) (speck_one m j)).trans
  · exact add_le_add le_rfl (div_mul_cancel₀ _ (swollen_pos m j).ne').le
  · exact fun _ => posPart_nonneg _

/-- Full reading sizes for upper row. `m` are prescribed lower widths,
`s` the seam difference. -/
def fullW (s : Sv I b) (j) (i) := m i j + rent s i j

/-- Enlarged short readings. -/
def large (i) := (m i)⁺ + speck m

theorem large_nonneg (i) : 0 ≤ large m i :=
  add_nonneg (posPart_nonneg _) (speck_nonneg m)

theorem shortSize_eq (s : Sv I b) (j) (i) :
    shortSize (atSeam j s) (fullW m s j) (speck m j) i = large m i j := by
  rw [shortSize,fullW,rent_at,add_sub_cancel_right]; rfl

/-- Controlled reconstructions. Shape only depends on width data. -/
structure Scan (s : Sv I b) (T : Wv b) where
  scene (j) : Recon (atSeam j s) (fullW m s j) (speck m j) (T j)
  ctrl : ShadowRuns.WithControl b.u scene

theorem scan_exists {s : Sv I b} (hs : 0 ≤ s) (T) :
    Nonempty (Scan m s T) := by
  have he : ExpLin b.u (fun j => (smallErr I (speckFn m j))⁻¹) := by
    simp only [smallErr,inv_div]
    simpa only [← div_eq_mul_inv] using
      (ExpLin.const _ (Nat.card I + 1 : ℝ)).mul (speck_expLin m)
  have hM (i) : ExpLin b.u (fun j =>
      runSizes (atSeam j s) (fullW m s j) (speck m j) i) := by
    rcases i with ⟨i,_|_⟩
    · simp only [runSizes,Bool.cond_false,shortSize_eq]
      exact (large m i).controlled
    · exact (m i + rent s i).controlled
  obtain ⟨g,hg⟩ := exists_shadowRuns_controlled
    (p := fun j (ii : I × I) => s ii.1 ii.2 j)
    (fun j ii => hs ii.1 ii.2 j) (fun ii => (s ii.1 ii.2).controlled)
    (fun j => smallErr_pos I (speck_pos m j)) he T.controlled hM
  exact ⟨⟨g,hg⟩⟩

namespace Scan
variable {m} {s : Sv I b} {T : Wv b} (g : Scan m s T)

def inc (σ : I → Bool) (i : I) : Pv b :=
  ⟨fun j => (g.scene j).inc σ i,(g.ctrl.run (fun _ => (i,σ i))).pole⟩

theorem inc_nonneg (σ) : 0 ≤ g.inc σ := fun i j => (g.scene j).inc_nonneg σ i

abbrev short := g.inc (fun _ => false)
abbrev full := g.inc (fun _ => true)

theorem short_nonneg : 0 ≤ g.short := g.inc_nonneg _
theorem full_nonneg : 0 ≤ g.full := g.inc_nonneg _

theorem mass_short (i) : mass (g.short i) = large m i :=
  Ctrl.ext (funext fun j => ((g.scene j).mass_short (speck_pos m j) i).trans (shortSize_eq ..))

theorem mass_full (i) : mass (g.full i) = (m i + rent s i)⁺ :=
  Ctrl.ext (funext fun j => (g.scene j).mass_full i)

variable (i : I) (σ : I → Bool)

def Step (a b' : I → Pv b) : Prop :=
  ∀ j, (g.scene j).Step i σ (atPole j a) (atPole j b')

theorem step : g.Step i σ (g.inc (put i σ false)) (g.inc (put i σ true)) :=
  fun j => (g.scene j).step (speck_pos m j) i σ

abbrev Pick (j : ι) := (g.scene j).Pick i σ

theorem pick_card : ExpLin b.u (fun j => Nat.card (g.Pick i σ j)) := by
  cases nonempty_fintype (Others i)
  simp only [Pick,Recon.Pick,Nat.card_pi,Nat.card_fin,Nat.cast_prod]
  rw [show (fun j => _) = (fun j =>
      ∏ᶠ l : Others i, (((g.scene j).run (l.val,σ l)).n : ℝ)) from
    funext fun j => (finprod_eq_prod_of_fintype _).symm]
  exact finite_expLin (f := fun (l : Others i) j => ((g.scene j).run (l.val,σ l)).n)
    (fun l => (g.ctrl.run _).card)

abbrev pad := LensChange.reindex b (Sigma.fst (β := g.Pick i σ))

def share (b' : I → Pv b) (l : I) : Pv (b.comp (Sigma.fst (β := g.Pick i σ))) :=
  ⟨fun t => (g.scene t.1).share (atPole t.1 b') t.2 l, by
    by_cases h : l = i
    · subst l; simp only [Recon.share_here]
      exact ((g.pad i σ).pole (b' i)).controlled
    · exact ((g.ctrl.comp (g.pad i σ).index).run (fun _ => (l,σ l))).tick (fun t => t.2 ⟨l,h⟩)
        |>.congr (fun t => ((g.scene _).share_away _ _ ⟨l,h⟩).symm)⟩

def shade : Pv (b.comp (Sigma.fst (β := g.Pick i σ))) :=
  ⟨fun t => (g.scene t.1).shadeSum t.2, by
    cases nonempty_fintype (Others i)
    simp only [Recon.shadeSum,shadowTotal,finsum_eq_sum_of_fintype]
    exact Controlled.sum _ (f := fun l (t : Sigma (g.Pick i σ)) => (g.scene t.1).shade t.2 l)
      fun l _ => (g.ctrl.comp (g.pad i σ).index).shadow
        (fun _ => (l.val,σ l)) (fun t => t.2 l) (fun _ => (i,l.val))⟩

theorem share_nonneg {b'} (hb : 0 ≤ b') : 0 ≤ g.share i σ b' :=
  fun l t => (g.scene t.1).share_nonneg (atPole_mono t.1 hb) t.2 l

variable {i σ}
theorem step_prep (p : Pv b) (hp : 0 ≤ p) (e : mass p = large m i)
    (off : ∀ j, ∀ q : Pole, q.After (T j) → apart (p j) q) :
    g.Step i (fun _ => false) (put i g.short p) g.short := by
  intro j
  apply (g.scene j).step_special
  · exact atPole_mono j (le_put_of g.short_nonneg hp)
  · intro l h; simp only [atPole,put_ne _ _ _ h]; rfl
  · rw [shortSize_eq]; simp only [atPole,put_self,← e]; rfl
  · simpa only [atPole, put_self] using off j

namespace Step
variable {g} {a b' : I → Pv b} (h : g.Step i σ a b')
include h

theorem sp (l) (ne : l ≠ i) :
    (g.pad i σ).box a l = (g.pad i σ).box b' l :=
  Ctrl.ext (funext fun t => (h t.1).sp l ne)

theorem part (hb : 0 ≤ b') :
    Part (g.share i σ b') ((g.pad i σ).box b') :=
  funext fun l => Ctrl.ext (funext fun t =>
    (((h t.1).dissect (atPole_mono t.1 hb)).part t.2).coord l)

theorem off (ha : 0 ≤ a) :
    Off ((g.pad i σ).box a i) (g.shade i σ) :=
  Ctrl.ext (funext fun t => (h t.1).avoids (atPole_mono t.1 ha) t.2)

theorem w :
    (g.pad i σ).wid (m i + rent s i) ≤ mass ((g.pad i σ).box a i) + mass (g.shade i σ) :=
  fun t => (h t.1).width (speck_pos m t.1) t.2

end Step
end Scan

/-- Controlled reading pattern for recovery. -/
structure Tape (s : Sv I b) where
  T : Wv b
  scan : Scan m s T
  fat : I → Pv b
  main : I → Pv b
  nn : 0 ≤ main
  size : ∀ i, mass (main i) = (m i)⁺
  sub : main ≤ fat
  big : ∀ i, mass (fat i) = large m i
  change : fat = scan.short ∨ ∃ i σ, scan.Step i σ fat scan.short

theorem can_trim {a : I → Pv b} (ha : 0 ≤ a) (h : ∀ i, mass (a i) = large m i) :
    ∃ d, 0 ≤ d ∧ (∀ i, mass (d i) = (m i)⁺) ∧ d ≤ a := by
  choose d nn size le using fun i =>
    Fine.cut (a i) (ha i) _ (posPart_nonneg (m i))
      (by rw [h]; exact le_add_of_nonneg_right (speck_nonneg m))
  exact ⟨d,nn,size,le⟩

theorem tape_exists {s : Sv I b} (hs : 0 ≤ s) : Nonempty (Tape m s) := by
  obtain ⟨g⟩ := scan_exists m hs 0
  obtain ⟨d,h,e,l⟩ := can_trim m g.short_nonneg g.mass_short
  exact ⟨⟨_,g,g.short,d,h,e,l,g.mass_short,Or.inl rfl⟩⟩

theorem tape_special {s : Sv I b} (hs : 0 ≤ s)
    (i) (p : Pv b) (hp : 0 ≤ p) (e : mass p = (m i)⁺) :
    ∃ g : Tape m s, g.main i = p := by
  obtain ⟨q,n,w,-⟩ := Flexible.fresh p hp _ (speck_nonneg m)
  have e' : mass (p+q) = large m i := by rw [map_add,e,w]; rfl
  obtain ⟨T,t⟩ := RefinesPole.after (p+q)
  obtain ⟨g⟩ := scan_exists m hs T
  obtain ⟨d,h,w,l⟩ := can_trim m g.short_nonneg g.mass_short
  refine ⟨⟨_,g,put i g.short (p+q),put i d p,
    le_put_of h hp,fun j => ?_,put_le _ l (le_add_of_nonneg_right n),
    fun j => ?_,Or.inr ⟨_,_,g.step_prep _ (add_nonneg hp n) e' t⟩⟩,put_self ..⟩
  · by_cases zj : j = i
    · rw [zj,put_self,e]
    · rw [put_ne _ _ _ zj,w]
  · by_cases zj : j = i
    · rw [zj,put_self,e']
    · rw [put_ne _ _ _ zj,g.mass_short]

theorem target_widths (s : Sv I b) (B) (j) :
    target (widths s B) j = vol (atSeam j s).offset (atPole j B) := rfl

variable {m}

theorem bulk_target {I ι : Type} [Finite I] {b : Budget ι} {m : I → Wv b}
    {a : I → Pv b} (e : ∀ i, mass (a i) = (m i)⁺) (j) :
    bulk (atPole j a) = target m j :=
  finprod_congr (fun i => show (mass (a i)) j = _ by rw [e]; rfl)

namespace Tape
variable {s : Sv I b} (g : Tape m s)

theorem nn_fat : 0 ≤ g.fat := g.nn.trans g.sub

theorem cost (j) :
    bulk (atPole j g.fat) ≤ target m j + Real.exp (- b.u j) := by
  apply le_trans _ (speck_bound m j)
  exact (finprod_congr (fun i => show (mass (g.fat i)) j = _ by rw [g.big]; rfl)).le

end Tape
end BSD.P2.Rect

end OAI.NumberTheory.BirchSwinnertonDyer
