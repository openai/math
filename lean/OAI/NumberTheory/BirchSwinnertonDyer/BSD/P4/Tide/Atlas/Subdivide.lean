module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Tide.Layer

/-!
# Full additive decomposition of step layers

An atlas already determines all projections. The elementary binary
decomposition holds, hence every subinterval has a canonical
inclusion. Compatibility is automatic. These facts let one pass
freely between finite slab coordinates and a single merged interval.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Tide.Atlas

open CategoryTheory CategoryTheory.Preadditive Wide

universe v u
variable {V : Type} [Nontrivial V] {C : Type u} [Category.{v} C] [Preadditive C]
  {T : Tide V C} {q r p s x y : ℝ}

variable (A : T.Atlas)

/-- Readings are zero below the interval. -/
@[reassoc]
theorem read_below (h : q ≤ r) {t : ℝ} (htq : t ≤ q) {a} (ht : (T.X t).High a) :
    (A.read h).atE t ht = 0 := by
  obtain ⟨_, hq, hle⟩ := (T.X q).exists_high_ge a
  rw [← Form.inc_atE _ t ht hle, ← Form.alpha_atE _ htq (ht.mono hle) hq, Step.read_lo]
  simp

theorem empty (q : ℝ) : Limits.IsZero (A.K (le_refl q)) := by
  rw [Limits.IsZero.iff_id_eq_zero]
  obtain ⟨a,ha,_⟩ := (T.X q).exists_high_ge 0
  have := ((A.step le_rfl).splits ha ha).ses.epi
  rw [← cancel_epi ((A.read le_rfl).atE q ha), Category.comp_id, Limits.comp_zero,
    Step.read_lo]


theorem proj_ext (hq : q ≤ p) (hr : p ≤ r) {Z} {f g : Z ⟶ A.K (hq.trans hr)}
    (h₁ : f ≫ A.proj (hq.trans hr) hq le_rfl hr = g ≫ A.proj (hq.trans hr) hq le_rfl hr)
    (h₂ : f ≫ A.proj (hq.trans hr) hr hq le_rfl = g ≫ A.proj (hq.trans hr) hr hq le_rfl) :
    f = g := by
  rw [← sub_eq_zero]
  exact A.proj_joint hq hr (by simp [sub_comp,h₁]) (by simp [sub_comp,h₂])

theorem proj_ext₃ (h : q ≤ r) (l : p ≤ s) (hq : q ≤ p) (hr : s ≤ r) {Z}
    {f g : Z ⟶ A.K h}
    (h₁ : f ≫ A.proj h hq le_rfl (l.trans hr) = g ≫ A.proj h hq le_rfl (l.trans hr))
    (h₂ : f ≫ A.proj h l hq hr = g ≫ A.proj h l hq hr)
    (h₃ : f ≫ A.proj h hr (hq.trans l) le_rfl = g ≫ A.proj h hr (hq.trans l) le_rfl) :
    f = g :=
  A.proj_ext hq (l.trans hr) h₁
    (A.proj_ext l hr (by simpa only [Category.assoc, proj_proj])
      (by simpa only [Category.assoc, proj_proj]))

section

variable (h : q ≤ r) (l : p ≤ s) (hq : q ≤ p) (hr : s ≤ r)


theorem formula_spec {a b} (hp : (T.X p).High a) (hs : (T.X s).High b)
    (i : SplitEpi ((A.read hq).atE p hp)) (j : SplitEpi ((A.read l).atE s hs)) :
    let x := j.section_ ≫ (A.read h).atE s hs
    let f := x - x ≫ A.proj h hq le_rfl (l.trans hr) ≫ i.section_ ≫ (A.read h).atE p hp
    f ≫ A.proj h hq le_rfl (l.trans hr) = 0 ∧
    f ≫ A.proj h l hq hr = 𝟙 _ ∧
    f ≫ A.proj h hr (hq.trans l) le_rfl = 0 :=
  ⟨by simp [sub_comp], by simp [sub_comp], by simp [sub_comp, A.read_below hr l hp]⟩

theorem exists_inject :
    ∃ f : A.K l ⟶ A.K h,
      f ≫ A.proj h hq le_rfl (l.trans hr) = 0 ∧
      f ≫ A.proj h l hq hr = 𝟙 _ ∧
      f ≫ A.proj h hr (hq.trans l) le_rfl = 0 := by
  obtain ⟨a,aq,_⟩ := (T.X q).exists_high_ge 0
  obtain ⟨b,bp,ab⟩ := (T.X p).exists_high_ge a
  obtain ⟨c,cs,bc⟩ := (T.X s).exists_high_ge b
  let i := ((A.step hq).splits (aq.mono ab) bp).some
  let j := ((A.step l).splits (bp.mono bc) cs).some
  exact ⟨_, A.formula_spec h l hq hr bp cs ⟨i.s,i.s_p⟩ ⟨j.s,j.s_p⟩⟩


def inject : A.K l ⟶ A.K h := (A.exists_inject h l hq hr).choose

@[reassoc (attr := simp)]
theorem inject_left : A.inject h l hq hr ≫ A.proj h hq le_rfl (l.trans hr) = 0 :=
  (A.exists_inject h l hq hr).choose_spec.1

@[reassoc (attr := simp)]
theorem inject_proj : A.inject h l hq hr ≫ A.proj h l hq hr = 𝟙 _ :=
  (A.exists_inject h l hq hr).choose_spec.2.1

@[reassoc (attr := simp)]
theorem inject_right : A.inject h l hq hr ≫ A.proj h hr (hq.trans l) le_rfl = 0 :=
  (A.exists_inject h l hq hr).choose_spec.2.2

theorem inject_eq {a b} (hp : (T.X p).High a) (hs : (T.X s).High b)
    (i : SplitEpi ((A.read hq).atE p hp)) (j : SplitEpi ((A.read l).atE s hs)) :
    let x := j.section_ ≫ (A.read h).atE s hs
    A.inject h l hq hr = x - x ≫ A.proj h hq le_rfl (l.trans hr) ≫
      i.section_ ≫ (A.read h).atE p hp := by
  obtain ⟨hu,hv,hw⟩ := A.formula_spec h l hq hr hp hs i j
  intro _
  exact A.proj_ext₃ h l hq hr
    ((A.inject_left ..).trans hu.symm) ((A.inject_proj ..).trans hv.symm)
    ((A.inject_right ..).trans hw.symm)


@[simp]
theorem inject_self : A.inject h h le_rfl le_rfl = 𝟙 _ := by
  simpa using A.inject_proj h h le_rfl le_rfl

variable (k : x ≤ y) (hx : q ≤ x) (hy : y ≤ r)

@[reassoc]
theorem inject_below (d : y ≤ p) :
    A.inject h l hq hr ≫ A.proj h k hx hy = 0 := by
  rw [← A.proj_proj h hq k le_rfl (l.trans hr) hx d, inject_left_assoc, Limits.zero_comp]

@[reassoc]
theorem inject_above (d : s ≤ x) :
    A.inject h l hq hr ≫ A.proj h k hx hy = 0 := by
  rw [← A.proj_proj h hr k (hq.trans l) le_rfl d hy, inject_right_assoc, Limits.zero_comp]

@[reassoc]
theorem inject_proj_inner (i : p ≤ x) (j : y ≤ s) :
    A.inject h l hq hr ≫ A.proj h k hx hy = A.proj l k i j := by
  rw [← A.proj_proj h l k hq hr i j, inject_proj_assoc]

@[reassoc]
theorem inject_proj_outer (i : x ≤ p) (j : s ≤ y) :
    A.inject h l hq hr ≫ A.proj h k hx hy = A.inject k l i j :=
  A.proj_ext₃ k l i j
    (by rw [Category.assoc, proj_proj, inject_below, inject_left]; exact le_rfl)
    (by simp)
    (by rw [Category.assoc, proj_proj, inject_above, inject_right]; exact le_rfl)

@[reassoc (attr := simp)]
theorem inject_inject (i : p ≤ x) (j : y ≤ s) :
    A.inject l k i j ≫ A.inject h l hq hr = A.inject h k (hq.trans i) (j.trans hr) :=
  A.proj_ext₃ h l hq hr
    (by simp [A.inject_below _ _ _ _ _ _ _ i])

    (by rw [Category.assoc, inject_proj, Category.comp_id, A.inject_proj_outer _ _ _ _ _ _ _ i j])
    (by simp [A.inject_above _ _ _ _ _ _ _ j])

end


/-- Binary decomposition. -/
def subdivision (l : q ≤ p) (r' : p ≤ r) :
    Splitting (A.inject (l.trans r') l le_rfl r') (A.proj (l.trans r') r' l le_rfl) where
  r := A.proj _ _ le_rfl r'
  s := A.inject _ _ l le_rfl
  zero := A.inject_right (l.trans r') l le_rfl r'
  i_r := A.inject_proj ..
  s_p := A.inject_proj ..
  total := A.proj_ext l r' (by simp [add_comp]) (by simp [add_comp])

@[reassoc]
theorem read_prefix (l : q ≤ p) (r' : p ≤ r)
    {t} (ht : t ≤ p) {a} (ha : (T.X t).High a) :
    (A.read l).atE t ha ≫ A.inject (l.trans r') l le_rfl r' =
      (A.read (l.trans r')).atE t ha :=
  A.proj_ext l r' (by simp) (by simp [A.read_below r' ht])

variable {A} {U : Tide V C} {B : U.Atlas} {f : T ⟶ U}

@[reassoc]
theorem Respects.map_inject (hf : A.Respects B f)
    (h : q ≤ r) (l : p ≤ s) (hq : q ≤ p) (hr : s ≤ r) :
    (hf l).map ≫ B.inject h l hq hr = A.inject h l hq hr ≫ (hf h).map :=
  B.proj_ext₃ h l hq hr
    (by simp [Respects.map_proj])
    (by simp [Respects.map_proj])
    (by simp [Respects.map_proj])

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Tide.Atlas
