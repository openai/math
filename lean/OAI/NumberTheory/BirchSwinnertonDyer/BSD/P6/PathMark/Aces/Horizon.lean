module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Aces.Prism

/-!
# Horizontal homology on vertical homology

At horizontal degree k, `Deck` is the vertical homology of the category of
exact k-cubes. On the normalized part, `score` takes the alternating sum of
middle faces.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

noncomputable section

namespace BSD.P6.PathMark.Aces

open Paint

variable {C D : Type 1} [Category.{0} C] [Category.{0} D]
variable {A : Aces C} {B : Aces D}
variable {k : ℕ} {d : ℤ}

/-- First page before normalizing. -/
abbrev Deck (A : Aces C) (k d) := V (A.Tube k) d

def grooved (A : Aces C) : (k : ℕ) → (d : ℤ) → Submodule ℚ (Deck A k d)
  | 0, _ => Light _ _
  | _+1, _ => Light _ _ ⊓ ⨅ i, ⨅ a, ⨅ _ : a ≠ M, (run (A.face i a)).ker

theorem groove {x : Deck A (k+1) d} :
    x ∈ A.grooved _ _ ↔ x ∈ Light _ _ ∧
      ∀ i a, a ≠ M → run (A.face i a) x = 0 := by simp [grooved]

theorem groove0 {x : Deck A 0 d} : x ∈ A.grooved _ _ ↔ x ∈ Light _ _ := Iff.rfl

theorem groove_light {x : Deck A k d} (h : x ∈ A.grooved _ _) : x ∈ Light _ _ := by
  cases k; exact h; exact (groove.mp h).1

theorem groove_aug {x : Deck A k d} (h : x ∈ A.grooved _ _) : V.aug x = 0 :=
  (mem_light.mp (groove_light h)).1

theorem groove_mark (x : Cy (A.Tube k) d) (h : Nice d x.val) : mark x ∈ A.grooved _ _ := by
  cases k
  · exact light_mark x h.cured
  refine groove.mpr ⟨light_mark x h.cured,fun i a ha => ?_⟩
  rw [run_mark, mark_zero]
  exact ⟨0, At.zero, (map_zero _).trans (h.side i a ha).symm⟩


def score : Deck A (k+1) d →ₗ[ℚ] Deck A k d :=
  ∑ i, sgn i.val • run (A.face i M)

theorem score_apply (x : Deck A (k+1) d) :
    score x = ∑ i, sgn i.val • run (A.face i M) x := by simp [score, LinearMap.sum_apply]

theorem cut_cy (x : Cy (A.Tube (k+1)) d) : cut x.val ∈ Cy _ d := by
  rw [cut_apply]
  exact (Cy _ _).sum_mem fun _ _ => (Cy _ _).smul_mem _ (push_cy _ x.property)

theorem score_mark (x : Cy (A.Tube (k+1)) d) :
    score (mark x) = mark ⟨_,cut_cy x⟩ := by
  simp only [score_apply, run_mark, ← map_smul, ← map_sum]
  congr 1; apply Subtype.ext; simp [cut_apply]

theorem groove_score {x : Deck A (k+1) d} (h : x ∈ A.grooved _ _) :
    score x ∈ A.grooved _ _ := by
  have e : score x ∈ Light _ _ := by
    rw [score_apply]
    exact (Light _ _).sum_mem fun _ _ =>
      (Light _ _).smul_mem _ (light_run _ (groove_light h))
  cases k; exact e
  refine groove.mpr ⟨e,fun j a ha => ?_⟩
  rw [score_apply, map_sum]; apply Finset.sum_eq_zero; intro i _
  rw [map_smul, run_run, face_face, ← run_run, (groove.mp h).2 _ _ ha, map_zero, smul_zero]

def chord (A : Aces C) : (k : ℕ) → (d : ℤ) → Submodule ℚ (Deck A k d)
  | 0, d => A.grooved 0 d
  | k+1, d => A.grooved (k+1) d ⊓ score.ker

def noise (A : Aces C) (k d) := (A.grooved (k+1) d).map score

theorem chord_mem {x : Deck A (k+1) d} :
    x ∈ A.chord _ _ ↔ x ∈ A.grooved _ _ ∧ score x = 0 := Iff.rfl

theorem chord_le : A.chord k d ≤ A.grooved k d := by
  cases k; exact le_rfl; exact inf_le_left

theorem noise_le : A.noise k d ≤ A.chord k d := by
  rintro _ ⟨x,h,rfl⟩
  cases k; exact groove_score h
  refine chord_mem.mpr ⟨groove_score h,?_⟩
  obtain ⟨x,rfl⟩ := rep x
  rw [score_mark, score_mark, mark_zero]
  exact ⟨0,At.zero,(map_zero _).trans (cut_cut _).symm⟩

theorem OK.chord_run {F} (hf : A.OK B F) {x : Deck A k d} (h : x ∈ A.chord _ _) :
    run (hf.on _) x ∈ B.chord _ _ := by
  have e := light_run (hf.on _) (groove_light (chord_le h))
  cases k; exact e
  refine chord_mem.mpr ⟨groove.mpr ⟨e,fun i a ha => ?_⟩,?_⟩
  · rw [run_run, hf.on_face, ← run_run, (groove.mp (chord_le h)).2 _ _ ha, map_zero]
  · have := congrArg (run (hf.on _)) (chord_mem.mp h).2
    simpa [score_apply, run_run, hf.on_face] using this

namespace Braid

variable (b : Braid A B)

theorem score_box {x : Deck A k d} (h : x ∈ A.chord _ _) :
    score (run (b.box 0) x) = run ((b.ok M).on k) x := by
  rw [score_apply, Fin.sum_univ_succ, run_run, face_here]
  cases k
  · simp
  rename_i k
  have e := congrArg (run (b.box 0)) (chord_mem.mp h).2
  simp [score_apply,run_run] at e
  simp [run_run, face_succ,e]

theorem box_succ {x : Deck A k d} (h : x ∈ A.chord _ _) (i : Fin k) (a) (ha : a ≠ M) :
    run (B.face i.succ a) (run (b.box 0) x) = 0 := by
  cases k
  · exact Fin.elim0 i
  rw [run_run,face_succ,← run_run, (groove.mp (chord_le h)).2 _ _ ha,map_zero]

theorem chord_add (o : Null B) {x : Deck A k d} (h : x ∈ A.chord _ _) :
    run ((b.ok M).on k) x - (run ((b.ok L).on k) x + run ((b.ok R).on k) x)
      ∈ B.noise _ _ := by
  let l := o.left (b.ok L)
  let r := o.right (b.ok R)
  have e0 : run ((o.ok A).on k) x = 0 := run_const (o.tube k) (groove_aug (chord_le h))
  refine ⟨run (b.box 0) x - (run (l.box 0) x + run (r.box 0) x), ?_, ?_⟩
  · have hl := groove_light (chord_le h)
    refine groove.mpr ⟨(Light _ _).sub_mem (light_run _ hl)
      ((Light _ _).add_mem (light_run _ hl) (light_run _ hl)), fun i a ha => ?_⟩
    rw [map_sub,map_add]
    cases i using Fin.cases with
    | zero =>
      simp only [run_run, face_here]
      cases a
      · have e : run ((r.ok L).on k) x = 0 := e0
        rw [e,add_zero]; exact sub_self _
      · contradiction
      · have e : run ((l.ok R).on k) x = 0 := e0
        rw [e,zero_add]; exact sub_self _
    | succ i => simp [box_succ _ h i a ha]
  · rw [map_sub,map_add,b.score_box h,l.score_box h,r.score_box h]

end Braid

/-! ### Strict normalization on vertical chains -/

namespace Null

variable (o : Null A)

def step : Peg → Braid A A
  | L => o.left (ok_id _)
  | _ => o.right (ok_id _)

theorem step_self (a) :
    ((o.step a).ok a).on k = 𝟭 (A.Tube k) := by cases a <;> rfl

theorem step_other {a b} (ha : a ≠ M) (hb : b ≠ M) (hne : a ≠ b) :
    ((o.step a).ok b).on k = (Functor.const _).obj (o.tube k) := by
  cases a <;> cases b <;> first | contradiction | rfl

theorem remove (i : Fin (k+1)) (a : Peg) (ha : a ≠ M) {x}
    (hx : At d x) (hx0 : aug x = 0) (j) (b : Peg) (hb : b ≠ M)
    (h : (i=j ∧ a=b) ∨ push (A.face j b) x = 0) :
    push (A.face j b) (x - push (A.face i a ⋙ (o.step a).box i) x) = 0 := by
  rw [map_sub, ← push_push (A.face i a), push_push ((o.step a).box i)]
  cases j using i.succAboveCases
  · rw [Braid.face_here]
    by_cases e : a=b
    · subst b; rw [step_self,push_id,sub_self]
    · rw [step_other _ ha hb e, (hx.push _).push_const, aug_push, hx0, zero_smul, sub_zero]
      exact h.resolve_left (fun he => e he.2)
  · rename_i j
    have e := h.resolve_left (fun he => Fin.succAbove_ne i j he.1.symm)
    cases k; exact Fin.elim0 j
    rw [Braid.face_there, ← push_push, push_push (A.face i a), face_face, ← push_push,
      e, map_zero, map_zero, sub_zero]

theorem clear (P : Row (A.Tube (k+1)) → Prop)
    (hp : ∀ x, P x → ∀ i a, a ≠ M → P (x - push (A.face i a ⋙ (o.step a).box i) x))
    {x} (hx : At d x) (hx0 : Cured x) (px : P x) :
    ∃ y, Nice d y ∧ P y := by
  let S := Fin (k+1) × {a : Peg // a ≠ M}
  let := Fintype.ofFinite S
  have h (s : Finset S) : ∃ y, At d y ∧ Cured y ∧ P y ∧
      ∀ t ∈ s, push (A.face t.1 t.2) y = 0 := by
    classical
    induction s using Finset.induction_on with
    | empty => exact ⟨x,hx,hx0,px,by simp⟩
    | @insert t s _ ih =>
      obtain ⟨y,hy,h0,py,h⟩ := ih
      obtain ⟨i,⟨a,ha⟩⟩ := t
      refine ⟨_, hy.sub (hy.push _), h0.sub (h0.push _), hp _ py i a ha, fun t ht => ?_⟩
      · apply o.remove i a ha hy h0.1 _ _ t.2.property
        rcases Finset.mem_insert.mp ht with rfl|ht
        · exact .inl ⟨rfl,rfl⟩
        · exact .inr (h _ ht)
  obtain ⟨y,hy,h0,py,t⟩ := h Finset.univ
  exact ⟨y,⟨hy,h0,fun i a ha => t (i,⟨a,ha⟩) (Finset.mem_univ _)⟩,py⟩

include o

/-- Every groove element represented by strictly nice cycle. -/
theorem nice_rep {x : Deck A k d} (hx : x ∈ A.grooved _ _) :
    ∃ y : Cy (A.Tube k) d, Nice d y.val ∧ mark y = x := by
  obtain ⟨y,h0,ey⟩ := light_rep ⟨x,groove_light hx⟩
  have e : mark y = x := congrArg Subtype.val ey.symm
  cases k
  · exact ⟨y, ⟨at_cy y,h0,trivial⟩,e⟩
  · have h := o.clear (fun z => ∃ g, mark ⟨z,g⟩ = x) (by
      rintro z ⟨g,e⟩ i a ha
      let t : Cy _ d := ⟨z,g⟩
      have e' : mark t = x := e
      have : mark t - run (A.face i a ⋙ (o.step a).box i) (mark t) = x := by
        rw [e', ← run_run, (groove.mp hx).2 i a ha,map_zero,sub_zero]
      rw [run_mark _ t, ← map_sub] at this
      exact ⟨(Cy _ _).sub_mem g (push_cy _ g),this⟩)
      (at_cy y) h0 ⟨y.property,e⟩
    obtain ⟨z,hz,g,e⟩ := h
    exact ⟨⟨z,g⟩,hz,e⟩

/-- Vertical fill of strictly nice boundary can itself be strictly nice. -/
theorem nice_fill (x : Cy (A.Tube k) d) (hx : Nice d x.val) (e : mark x = 0) :
    ∃ y, Nice (d+1) y ∧ bd y = x.val := by
  obtain ⟨z,hz,hb⟩ := (mark_zero _).mp e
  let y := z - push ((Functor.const _).obj (o.tube k)) z
  have hy : At (d+1) y := hz.sub (hz.push _)
  have h0 : aug y = 0 := by simp [y]
  have hp : bd y = x.val := by
    unfold y
    rw [map_sub,← push_bd,hb,hx.grade.push_const,hx.cured.1,zero_smul,sub_zero]
  have cy := hy.cured_cure h0
  have cp : bd (cure y) = x.val := by rw [← cure_bd,hp,hx.cured.2]
  cases k; exact ⟨_,⟨hy.cure,cy,trivial⟩,cp⟩
  exact o.clear (fun t => bd t = x.val) (by
    intro t ht i a ha
    rw [map_sub, ← push_bd, ht, ← push_push,hx.side i a ha,map_zero,sub_zero]) hy.cure cy cp

end Null
end BSD.P6.PathMark.Aces

end
end OAI.NumberTheory.BirchSwinnertonDyer
