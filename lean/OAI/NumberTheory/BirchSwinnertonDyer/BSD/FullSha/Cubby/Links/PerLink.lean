module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Links
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Coprm

/-!
# Two link rules for the gain comparison

On two-branch links the mixed age score climbs.
Also images of separated boxes compose independently across links.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open P2 P2.H SharedCat
open Classical

variable {k : Knob} {s : Stage k} {K₀ K L : Level}
variable {h : K₀ ≤ K} {h' : K ≤ L}
variable {A : Arith} [Shifts A]

namespace Cubby

variable {c : Cubby s h} {T : Tape A}

namespace Links

variable (q : c.Links T h') (l : Link h h')

section age

open P2.SimpleScore

private lemma budget {κ : ℝ} (hle : resource K l.place ≤ κ)
    (δ : unitInterval) :
    2*(s.arcRate * (δ.val * l.dur s) / (8*κ) - s.arcErr) ≤
      (δ.val - s.arcErr) / s.P := by
  have hk := l.pos.trans_le hle
  have hr : s.arcRate ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos s.one_lt_P.le (by
    unfold Knob.a; simp)
  have h₁ : s.arcRate * (δ.val * l.dur s) ≤ δ.val * (4/s.P * κ) := by
    refine (mul_le_of_le_one_left (mul_nonneg δ.property.1 (l.dur_pos s).le) hr).trans ?_
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle (by positivity)) δ.property.1

  have h₂ : 2 * (s.arcRate * (δ.val * l.dur s) / (8 * κ)) ≤ δ.val / s.P := by
    refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h₁
      (show 0 ≤ 8 * κ by positivity)) (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
    field_simp
    ring
  rw [mul_sub, sub_div]
  exact sub_le_sub h₂ ((div_le_self s.arcErr_pos.le s.one_lt_P.le).trans
    (le_mul_of_one_le_left s.arcErr_pos.le (by norm_num)))

variable [T.Base] (σ τ : Branch h)
variable [Epi (q.arrow l σ)] [Epi (q.arrow l τ)]

def echo : SimpleScore (Subobject (q.obj l)) :=
  ((c.dawnB T σ).sat (c.rational_dawnB T σ)).push (q.arrow l σ)

lemma level_echo (x) :
    (q.echo l σ).level x = c.tailIn T (q.arrow l σ) (s.dawnRatio x) := rfl

private lemma step_echo (hne : σ ≠ τ) (he : l.cell = {σ,τ}) (δ : unitInterval) (x) :
    let w := q.echo l σ + q.echo l τ
    (l.shift A (δ.val * l.dur s)).onSub (w.level x) ≤
      w.level (x + (δ.val - s.arcErr)/s.P) := by
  intro w
  set d := l.shift A (δ.val * l.dur s)
  set r := (δ.val - s.arcErr)/s.P
  by_cases hn : r ≤ 0
  · exact (d.onSub_le _).trans (w.antitone (by linarith only [hn]))

  have hg (y) : s.dawnRatio y ≤ s.dawnRatio (y+r) :=
    s.dawnRatio_mono (by linarith only [not_le.mp hn])
  apply level_add_induction (fun C => d.onSub C ≤ w.level (x+r))
  · simp
  · intro a b ha hb
    rw [Depth.onSub_sup]
    exact sup_le ha hb
  · intro a b h
    refine (q.speed l σ τ hne he δ _ _ _ _ (hg a) (hg b)
      (s.dawnRatio_advance a δ.property.1) (s.dawnRatio_advance b δ.property.1)).trans ?_
    apply sup_le
    · exact inf_le_level_add (f := q.echo l σ) (g := q.echo l τ)
        (show x+r ≤ (a+r) + b by linarith only [h])
    · exact inf_le_level_add (f := q.echo l σ) (g := q.echo l τ)
        (show x+r ≤ a + (b+r) by linarith only [h])

lemma climbs_mid (hne : σ ≠ τ) (he : l.cell = {σ,τ}) {κ : ℝ}
    (hle : resource K l.place ≤ κ) :
    Climbs s (l.shift A) κ (l.dur s) ((q.echo l σ).mid (q.echo l τ)) := by
  intro t ht x
  rw [mid, level_scale _ (by norm_num), level_scale _ (by norm_num)]
  have hex : ∃ δ : unitInterval, δ.val * l.dur s = t :=
    ⟨⟨_, div_nonneg ht.1 (l.dur_pos s).le, (div_le_one (l.dur_pos s)).mpr ht.2.le⟩,
      div_mul_cancel₀ _ (l.dur_pos s).ne'⟩
  obtain ⟨δ,rfl⟩ := hex
  exact (q.step_echo l σ τ hne he δ _).trans
    ((q.echo l σ + q.echo l τ).antitone (by linarith only [budget (s := s) l hle δ]))

end age

section stack

open MonoidalCategory

/-- Entrance into the total index after arbitrary tensoring. -/
def mouth (c : Cubby s h) (T : Tape A) (Z : A.C) (σ : Branch h) :
    c.branch T σ ⊗ Z ⟶ c.total T ⊗ Z :=
  ((c.part T).ι σ ≫ c.vent T) ▷ Z

lemma mouth_π (Z : A.C) (σ : Branch h) :
    mouth c T Z σ ≫ (q.part.right Z).π l = q.arrow l σ ▷ Z := by
  rw [mouth,Parts.right_π, ← comp_whiskerRight, Category.assoc,arrow]

omit [Shifts A] in
private lemma axis {I : Type} {X : I → A.C} {B : A.C} (p : Parts X B) (i : I)
    (u : Subobject B) (h : ∀ j, i ≠ j → u.push (p.π j) = ⊥) :
    (u.push (p.π i)).push (p.ι i) = u := by
  rw [← Subobject.push_comp]
  have he : u.arrow ≫ p.π i ≫ p.ι i = u.arrow := by
    apply p.π_ext
    intro j
    by_cases hij : i = j
    · subst j
      simp
    · rw [Category.assoc,Category.assoc,p.ι_π_ne hij,comp_zero,comp_zero]
      exact (Subobject.image_eq_bot_iff.mp (h j hij)).symm
  simp [Subobject.push, he, imageSubobject_mono]

private lemma isolate {σ : Branch h} (hs : σ ∈ l.cell)
    {Z : A.C} (u : Subobject (c.branch T σ ⊗ Z)) :
    (u.push (q.arrow l σ ▷ Z)).push ((q.part.right Z).ι l) ≤ u.push (mouth c T Z σ) := by
  let D := Finset.univ.filter (fun m : Link h h' => l.place ≠ m.place)
  let d := ∑ m ∈ D, m.depth s A
  have hc : (l.depth s A).Coprm d :=
    Depth.coprm_sum_right (fun m hm => A.shiftAt_coprm L (Finset.mem_filter.mp hm).2 _ _)
  have kill (m) (w : Subobject (q.obj m ⊗ Z)) :
      (m.depth s A).onSub w = ⊥ := by
    exact le_bot_iff.mp ((Depth.onSub_le_down _ _).trans_eq
      ((Depth.kills_iff_down _).mp ((q.kill m).tensor_right _)))
  let V := d.onSub (u.push (mouth c T Z σ))
  have proj (m) :
      V.push ((q.part.right Z).π m) = d.onSub (u.push (q.arrow m σ ▷ Z)) := by
    rw [← q.mouth_π, Subobject.push_comp,Depth.onSub_push]
  have poc : V.push ((q.part.right Z).π l) = u.push (q.arrow l σ ▷ Z) := by
    simpa only [proj, kill, bot_sup_eq] using hc.onSub_sup (u.push (q.arrow l σ ▷ Z))
  rw [← poc, axis]
  · exact d.onSub_le _
  · intro m hne
    rw [proj]
    by_cases he : l.place = m.place
    · have hn : σ ∉ m.cell := fun h => hne (l.eq m he hs h)
      simp [q.off m σ hn]
    · have hm : m ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩
      have hle : m.depth s A ≤ d :=
        Finset.single_le_sum (f := fun m => m.depth s A) (fun _ _ => Depth.nonneg _) hm
      exact le_bot_iff.mp ((Depth.onSub_anti hle _).trans_eq (kill m _))

lemma mouth_images {Z : A.C} (u : ∀ σ, Subobject (c.branch T σ ⊗ Z)) :
    Finset.univ.sup (fun σ => (u σ).push (mouth c T Z σ)) =
      (q.part.right Z).stack (fun l =>
        l.cell.sup (fun σ => (u σ).push (q.arrow l σ ▷ Z))) := by
  apply le_antisymm
  · rw [Finset.sup_le_iff]
    intro σ _
    rw [Parts.le_stack]
    intro l
    rw [← Subobject.push_comp,q.mouth_π]
    by_cases hs : σ ∈ l.cell
    · exact Finset.le_sup (f := fun σ => (u σ).push (q.arrow l σ ▷ Z)) hs
    · simp [q.off l σ hs]
  · rw [Parts.stack_le]
    intro l
    rw [Subobject.push_le_iff_le_pull, Finset.sup_le_iff]
    intro σ hs
    exact Subobject.push_le_iff_le_pull.mp ((q.isolate l hs (u σ)).trans
      (Finset.le_sup (f := fun σ => (u σ).push (mouth c T Z σ)) (Finset.mem_univ σ)))

lemma stack_images {I : Branch h → A.C} {B Z : A.C}
    (p : Parts I B) (f : B ⟶ c.total T ⊗ Z) (g : ∀ σ, I σ ⟶ c.branch T σ ⊗ Z)
    (hg : ∀ σ, p.ι σ ≫ f = g σ ≫ mouth c T Z σ) (u : ∀ σ, Subobject (I σ)) :
    (p.stack u).push f =
      (q.part.right Z).stack (fun l =>
        l.cell.sup (fun σ => (u σ).push (g σ ≫ (q.arrow l σ ▷ Z)))) := by
  simp only [Subobject.push_comp]
  rw [← q.mouth_images (fun σ => (u σ).push (g σ))]
  apply eq_of_forall_ge_iff
  intro v
  simp [p.push_stack_le,hg,Subobject.push_comp]

end stack
end Links
end Cubby
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha
