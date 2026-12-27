module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.VI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RankSlope.Slope
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Origins

Each word is an injection applied to a spanning word. All options for that
spanning word remain unchanged on postcomposing by another injection.
This lets us pick a canonical origin and gives a unique arrow from the
origin to the word.
The equality in `origin_push` identifies the two chosen origins
when we postcompose.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Crown.Bell

open Plate CategoryTheory RankSlope

variable {F : Type} [Field F] {a b c : VI F}

abbrev V (a : VI F) := Fin a.rank → F
abbrev W (a : VI F) := List (V a)

lemma dim (a : VI F) : Module.finrank F (V a) = a.rank := by simp [V]

def lin (f : a ⟶ b) : V a →ₗ[F] V b := Matrix.toLin' f.mat
lemma lin_id (a : VI F) : lin (𝟙 a) = LinearMap.id := Matrix.toLin'_one
lemma lin_comp (f : a ⟶ b) (g : b ⟶ c) :
    lin (f ≫ g) = (lin g).comp (lin f) := Matrix.toLin'_mul ..
lemma inject (f : a ⟶ b) : Function.Injective (lin f) := by
  obtain ⟨m,hm⟩ := f.split
  refine Function.LeftInverse.injective (g := Matrix.toLin' m) fun v => ?_
  rw [lin, ← LinearMap.comp_apply, ← Matrix.toLin'_mul, hm, Matrix.toLin'_one]
  rfl

lemma realized (t : V a →ₗ[F] V b) (ht : Function.Injective t) :
    ∃ f : a ⟶ b, lin f = t := by
  obtain ⟨s,hs⟩ := t.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr ht)
  exact ⟨⟨LinearMap.toMatrix' t, LinearMap.toMatrix' s,
      by rw [← LinearMap.toMatrix'_comp, hs, LinearMap.toMatrix'_id]⟩,
    Matrix.toLin'_toMatrix' t⟩

lemma post (f g : a ⟶ b) : ∃ e : V b ≃ₗ[F] V b, ∀ x, e (lin f x) = lin g x := by
  have split (f : a ⟶ b) : ∃ Q : Submodule F (V b), ∃ e : (V a × Q) ≃ₗ[F] V b,
      ∀ x, e (x, 0) = lin f x := by
    obtain ⟨Q,hQ⟩ := (lin f).range.exists_isCompl
    refine ⟨Q, ((LinearEquiv.ofInjective _ (inject f)).prodCongr (.refl ..)).trans
      ((lin f).range.prodEquivOfIsCompl Q hQ), fun x => ?_⟩
    exact add_zero _
  obtain ⟨Q,e,he⟩ := split f
  obtain ⟨R,e',he'⟩ := split g
  have h := e.finrank_eq.trans e'.finrank_eq.symm
  rw [Module.finrank_prod, Module.finrank_prod] at h
  let t := LinearEquiv.ofFinrankEq _ _ (add_left_cancel h)
  refine ⟨e.symm.trans (((LinearEquiv.refl ..).prodCongr t).trans e'), fun x => ?_⟩
  rw [← he, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  change e' (x, t 0) = _
  rw [map_zero, he']

def push (f : a ⟶ b) (w : W a) : W b := w.map (lin f)

lemma push_id (w : W a) : push (𝟙 _) w = w := by simp [push, lin_id]
lemma push_comp (f : a ⟶ b) (g : b ⟶ c) (w : W a) :
    push (f ≫ g) w = push g (push f w) := by
  simp [push, lin_comp]
lemma push_inj (f : a ⟶ b) : Function.Injective (push f) :=
  List.map_injective_iff.mpr (inject f)

def Len (k : ℕ) (w : W a) : Prop := (∀ x ∈ w, x ≠ 0) ∧ w.length = k

lemma len_push (k : ℕ) (f : a ⟶ b) (w : W a) :
    Len k (push f w) ↔ Len k w := by
  have h x : lin f x = 0 ↔ x = 0 := by rw [← map_zero (lin f), (inject f).eq_iff]
  simp [Len, push, h]

lemma Len.face {k : ℕ} {w u : W a} (hw : Len (k+1) w) (h : Face u w) :
    Len k u :=
  ⟨fun _ hx => hw.1 _ (h.subset hx), add_right_cancel (h.length.trans hw.2)⟩

lemma Len.cons {k : ℕ} {w : W a} {x : V a} (hw : Len k w) (h : x ≠ 0) :
    Len (k+1) (x :: w) :=
  ⟨List.forall_mem_cons.mpr ⟨h,hw.1⟩, by rw [List.length_cons, hw.2]⟩

def span (w : W a) : Submodule F (V a) := Submodule.span F {x | x ∈ w}

private lemma span_push (f : a ⟶ b) (w : W a) :
    span (push f w) = (span w).map (lin f) := by
  rw [span, span, Submodule.map_span]
  congr 1
  ext x
  exact List.mem_map

structure Source (F : Type) [Field F] where
  obj : VI F
  word : W obj
  full : span word = ⊤

def sources (w : W a) : Set (Source F) :=
  {s | ∃ f : s.obj ⟶ a, push f s.word = w}

lemma sources_nonempty (w : W a) : (sources w).Nonempty := by
  let b : VI F := ⟨Module.finrank F (span w)⟩
  let e : V b ≃ₗ[F] span w := LinearEquiv.ofFinrankEq _ _ (dim b)
  obtain ⟨f,hf⟩ := realized (a := b) (b := a)
    ((span w).subtype.comp e.toLinearMap) (Subtype.val_injective.comp e.injective)
  have he (x : V b) : lin f x = e x := by rw [hf]; rfl
  have hs : (⊤ : Submodule F (V b)).map (lin f) = span w := by
    apply le_antisymm
    · rintro x ⟨y,-,rfl⟩
      rw [he]; exact (e y).2
    · intro x hx
      exact ⟨e.symm ⟨x,hx⟩, trivial, by rw [he, LinearEquiv.apply_symm_apply]⟩
  obtain ⟨u,hu⟩ : ∃ u, push f u = w := by
    obtain ⟨t,ht⟩ := (lin f).exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.mpr (inject f))
    refine ⟨w.map t, ?_⟩
    rw [push, List.map_map]
    refine Eq.trans (List.map_inj_left.mpr ?_) (List.map_id w)
    intro x hx
    have h : x ∈ span w := Submodule.subset_span hx
    rw [← hs] at h
    obtain ⟨y,-,rfl⟩ := h
    rw [Function.comp_apply, ← LinearMap.comp_apply t, ht]
    rfl
  refine ⟨⟨b,u,?_⟩, f, hu⟩
  apply Submodule.map_injective_of_injective (inject f)
  rw [hs, ← span_push, hu]

lemma sources_push (f : a ⟶ b) (w : W a) :
    sources (push f w) = sources w := by
  apply Set.Subset.antisymm
  · rintro s ⟨g,hg⟩
    obtain ⟨t,ht⟩ := (lin f).exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.mpr (inject f))
    have hr := span_push g s.word
    rw [hg, span_push, s.full] at hr
    have e (x) : lin f ((t.comp (lin g)) x) = lin g x := by
      have h : lin g x ∈ (span w).map (lin f) := hr.symm ▸ ⟨x,trivial,rfl⟩
      obtain ⟨y,-,hy⟩ := h
      rw [LinearMap.comp_apply, ← hy, ← LinearMap.comp_apply t, ht]
      rfl
    obtain ⟨n,hn⟩ := realized (t.comp (lin g))
      (fun x y h => inject g (by rw [← e x, ← e y, h]))
    refine ⟨n, push_inj f ?_⟩
    rw [← hg, push, push, List.map_map, hn]
    exact List.map_inj_left.mpr (fun x _ => e x)
  · rintro s ⟨g,rfl⟩
    exact ⟨g ≫ f, push_comp ..⟩

lemma Source.unique (s : Source F) (f g : s.obj ⟶ a)
    (h : push f s.word = push g s.word) : f = g := by
  have : lin f = lin g := by
    refine LinearMap.ext fun x => ?_
    have hx : x ∈ span s.word := s.full.symm ▸ trivial
    exact LinearMap.eqOn_span (fun x hx => List.map_inj_left.mp h x hx) hx
  exact VI.Hom.ext (Matrix.toLin'.injective this)

def origin (w : W a) : Source F := (sources_nonempty w).choose
lemma origin_push (f : a ⟶ b) (w : W a) : origin (push f w) = origin w := by
  let pick (S : Set (Source F)) (h : S.Nonempty) := h.choose
  have h {S T} (e : S = T) hs ht : pick S hs = pick T ht := by cases e; rfl
  exact h (sources_push ..) _ _

def arrow (w : W a) : (origin w).obj ⟶ a := (sources_nonempty w).choose_spec.choose
lemma arrow_push (w : W a) : push (arrow w) (origin w).word = w :=
  (sources_nonempty w).choose_spec.choose_spec

lemma at_arrow (w : W a) (g : (s : Source F) → (s.obj ⟶ a) → ℚ)
    {s : Source F} (h : origin w = s) (f : s.obj ⟶ a) (hf : push f s.word = w) :
    g (origin w) (arrow w) = g s f := by
  cases h
  rw [Source.unique _ _ f ((arrow_push w).trans hf.symm)]

/-- Configuration bound, fixing one word length. -/
lemma low (k : ℕ) (hk : k < 2 * a.rank)
    (f : W a → ℚ)
    (hi : ∀ u : a ⟶ a, ∀ w, Len k w → f (push u w) = f w)
    (hd : ∀ w, Len (k+1) w → δ f w = 0) :
    ∃ g : W a → ℚ,
      (∀ {b} (u v : b ⟶ a) (w : W b), g (push u w) = g (push v w)) ∧
      ∀ w, Len k w → δ g w = f w := by
  classical
  let f' w := if Len k w then f w else 0
  obtain ⟨g,hg,hg'⟩ := slope (F := F) ⊥ k (by simpa [dim]) f'
    (by
      intro e _ w _
      obtain ⟨u,hu⟩ := realized e.toLinearMap e.injective
      change f' (w.map e.toLinearMap) = _
      rw [← hu]
      change f' (push u w) = _
      dsimp only [f']
      rw [len_push]
      split
      · exact hi u w ‹_›
      · rfl)
    (by
      intro w hw hl
      have h : Len (k+1) w := ⟨by simpa using hw, hl⟩
      exact (δ_congr (g := f) (fun u t => _root_.ite_eq_left (h.face t))).trans (hd w h))
  refine ⟨g,?_,?_⟩
  · intro b u v w
    obtain ⟨e,he⟩ := post v u
    rw [← hg e (by simp) (push v w)]
    congr 1
    rw [push, push, List.map_map]
    exact List.map_inj_left.mpr fun x _ => (he x).symm
  · exact fun w hw => (hg' w (by simpa using hw.1) hw.2).trans (_root_.ite_eq_left hw)

open scoped Classical in
noncomputable def insert (f : W a → ℚ) (w : W a) : ℚ :=
  if h : ∃ x : V a, x ≠ 0 then f (h.choose :: w) else 0

lemma contract {k : ℕ} (f : W a → ℚ) (ha : 0 < a.rank)
    (hf : ∀ w, Len (k+1) w → δ f w = 0) (w) (hw : Len k w) :
    δ (insert f) w = f w := by
  have h : ∃ x : V a, x ≠ 0 :=
    ⟨fun _ => 1, fun e => one_ne_zero (congrFun e ⟨0,ha⟩)⟩
  have g := hf _ (hw.cons h.choose_spec)
  rw [δ_cons, sub_eq_zero] at g
  exact (δ_congr (fun _ _ => _root_.dite_eq_left h)).trans g.symm

lemma Len.ne_zero {k : ℕ} {w : W a} (h : Len (k+1) w) : a.rank ≠ 0 := by
  intro hz
  cases w with
  | nil => simpa using h.2
  | cons x _ =>
    exact h.1 x List.mem_cons_self (funext fun i => (Nat.not_lt_zero _ (lt_of_lt_of_eq i.2 hz)).elim)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Crown.Bell
