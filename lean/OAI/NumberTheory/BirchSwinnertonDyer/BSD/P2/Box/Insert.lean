module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Box.Net
public import Mathlib.Data.Set.Finite.Range

/-!
Extension and restriction of paths between a finite window and a box system.
Also checking binary on finite windows.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.P2.Box
attribute [local instance 2000] Preorder.smallCategory

variable {I J : Type} {P : Type*} [Finite I] [AddCommGroup P] [Lattice P] [Mass P ℝ]
  {r : P} (k : I ↪ J)

open scoped Classical in
def enter (u : Route I P) : Route J P :=
  let f j := if h : ∃ i, k i = j then u h.choose else []
  ⟨f, (Set.finite_range k).subset (fun j hj => by
    by_contra hc
    exact hj (_root_.dite_eq_right hc))⟩

lemma enter_hit (u : Route I P) (i) : enter k u (k i) = u i := by
  classical
  let h : ∃ a, k a = k i := ⟨_,rfl⟩
  simp only [enter,mk_apply,_root_.dite_eq_left h,k.injective h.choose_spec]

lemma enter_miss (u : Route I P) {j} (h : j ∉ Set.range k) :
    enter k u j = [] := _root_.dite_eq_right h

lemma enter_base : enter k (P := P) base = base := by
  ext j : 1
  by_cases h : j ∈ Set.range k
  · obtain ⟨_,rfl⟩ := h; exact enter_hit ..
  · exact enter_miss _ _ h

lemma enter_cons (i : I) (s : Node P) (u : Route I P) :
    enter k (step i s ++ u) = step (k i) s ++ enter k u := by
  ext j : 1
  by_cases h : j ∈ Set.range k
  · obtain ⟨l,rfl⟩ := h
    by_cases hi : l = i
    · simp [enter_hit,hi]
    · simp [enter_hit,hi,k.injective.ne hi]
  · simp [enter_miss _ _ h, show j ≠ k i from fun e => h ⟨i,e.symm⟩]

variable {D E F : Box I r} {i : I}

omit [Finite I] in
lemma Split.enter (h : Split i D E F) :
    Split (k i) (D.inflate k) (E.inflate k) (F.inflate k) := by
  refine ⟨by simpa using h.unary, ?_, ?_⟩
  all_goals
    intro j hj
    by_cases hj' : j ∈ Set.range k
    · obtain ⟨l,rfl⟩ := hj'
      have hl : l ≠ i := mt (congrArg k) hj
      simp [h.left_off _ hl,h.right_off _ hl]
    · simp [hj']

lemma Valid.enter {u} (h : Valid u D E) :
    Valid (enter k u) (D.inflate k) (E.inflate k) := by
  intro j
  by_cases hj : j ∈ Set.range k
  · obtain ⟨i,rfl⟩ := hj
    simpa [enter_hit] using h i
  · simp [enter_miss _ _ hj,hj]

variable {C : Type*} [Category* C] [Preadditive C] (W : Box J r ⥤ C)

section
variable [Binary W]

instance binary_enter : Binary (ofNet r (net W k)) where
  vanishes D i h := Binary.vanishes (V := W) (D.inflate k) (k i) (by simpa)
  split h := Binary.split (V := W) (h.enter k)

lemma Split.proj_enter (h : Split i D E F) :
    h.proj (ofNet r (net W k)) = (h.enter k).proj W := rfl

lemma Valid.eval_enter {u} (h : Valid u D E) :
    h.eval (ofNet r (net W k)) = (h.enter k).eval W := by
  induction u using route_induction generalizing D with
  | empty =>
      rw [eval_base]
      have hh : Valid base (D.inflate k) (E.inflate k) := enter_base (P := P) k ▸ h.enter k
      rw [eval_congr W _ hh (enter_base k), eval_base]
      rfl
  | cons i s u ih =>
      rw [eval_cons, ih, Split.proj_enter, ← Split.eval_node]
      let a := s.split.update D i
      let le := le_update_self.mpr (valid_cons.mp h).1
      change inc W ((inflate_le k _ _).mpr le) ≫ _ = _
      erw [eval_eval, inc_eval]
      apply eval_congr
      change step (k i) (a.enter k).node ++ _ = _
      have hn : (a.enter k).node = s := by ext <;> simp [Split.node]
      rw [hn,enter_cons]

lemma Valid.enter_loop {u} (h : IsLoop r u) : IsLoop r (Box.enter k u) := by
  simpa using h.enter k

@[reassoc]
lemma eval_loop {u} (h : IsLoop r u) :
    h.eval (ofNet r (net W k)) ≫ W.map (eqToHom (window_base k)) =
      W.map (eqToHom (window_base k)) ≫ (h.enter_loop k).eval W := by
  change _ ≫ inc W (inflate_base k).le = inc W _ ≫ _
  erw [h.eval_enter k W, Valid.eval_inc, Valid.inc_eval]

lemma exists_enter {u} (h : IsLoop r u) (hl : u.live ⊆ Set.range k) :
    ∃ v, IsLoop r v ∧ enter k v = u := by
  refine ⟨⟨fun i => u (k i),Set.toFinite _⟩,fun i => h (k i),?_⟩
  ext j : 1
  by_cases hj : j ∈ Set.range k
  · obtain ⟨i,rfl⟩ := hj; exact enter_hit ..
  · rw [enter_miss _ _ hj]; exact (by_contradiction (fun e => hj (hl e))).symm

end

lemma binary_local
    (h : ∀ {K : Type} [Finite K] (k : K ↪ J), Binary (ofNet r (net W k))) :
    Binary W where
  vanishes D i hi := by
    let s := insert i D.live
    let : Finite s := (D.finite_live.insert i).to_subtype
    let k : s ↪ J := .subtype _
    rw [← window_self k D (fun j hj => ⟨⟨j,Or.inr hj⟩,rfl⟩)]
    exact (h k).vanishes ⟨D.pole ∘ k,Set.toFinite _⟩ ⟨i,Or.inl rfl⟩ hi
  split {i D E F} e := by
    let s := insert i (D.live ∪ E.live ∪ F.live)
    let : Finite s :=
      (((D.finite_live.union E.finite_live).union F.finite_live).insert i).to_subtype
    let k : s ↪ J := .subtype _
    let i' : s := ⟨i,Or.inl rfl⟩
    let cut (X : Box J r) : Box s r := ⟨X.pole ∘ k,Set.toFinite _⟩
    have he : Split i' (cut D) (cut E) (cut F) :=
      ⟨e.unary,fun _ hj => e.left_off _ (k.injective.ne hj),
        fun _ hj => e.right_off _ (k.injective.ne hj)⟩
    have hl (X : Box J r) (hx : X.live ⊆ s) : (cut X).inflate k = X :=
      window_self k X (fun _ hj => ⟨⟨_,hx hj⟩,rfl⟩)
    suffices ∀ (X Y Z : Box J r) (_ : Y ≤ X) (_ : Z ≤ X),
        (cut D).inflate k = X → (cut E).inflate k = Y → (cut F).inflate k = Z →
          IsSum (inc W ‹Y ≤ X›) (inc W ‹Z ≤ X›) from
      this _ _ _ e.left e.right
        (hl D (fun _ t => Or.inr (Or.inl (Or.inl t))))
        (hl E (fun _ t => Or.inr (Or.inl (Or.inr t))))
        (hl F (fun _ t => Or.inr (Or.inr t)))
    rintro X Y Z hx hy rfl rfl rfl
    exact (h k).split he

end BSD.P2.Box

end OAI.NumberTheory.BirchSwinnertonDyer
