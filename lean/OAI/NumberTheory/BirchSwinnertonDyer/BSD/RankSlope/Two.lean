module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RankSlope.Section
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.RankSlope

abbrev Two (X : Type) := List X → List X → ℚ

section
variable {X : Type}

/-- Total coboundary for red and blue words. -/
def tot (f : Two X) (w b : List X) : ℚ :=
  δ (fun u ↦ f u b) w + (-1)^w.length * δ (f w) b

variable (f g : Two X)

lemma tot_nil (w : List X) : tot f w [] = δ (fun u ↦ f u []) w := by simp [tot]

lemma tot_cons (x : X) (w b : List X) :
    tot f (x :: w) b = f w b - tot (fun u ↦ f (x :: u)) w b := by
  unfold tot
  rw [δ_cons, List.length_cons, pow_succ]; ring

lemma tot_sub (w b : List X) :
    tot (fun u v ↦ f u v - g u v) w b = tot f w b - tot g w b := by
  unfold tot; rw [δ_sub, δ_sub]; ring

lemma tot_tot (w b : List X) : tot (tot f) w b = 0 := by
  induction w generalizing f with
  | nil => unfold tot; simp
  | cons x w ih =>
    rw [tot_cons]
    have eq : (fun u ↦ tot f (x :: u)) = _ := funext fun u ↦ funext (tot_cons f x u)
    rw [eq, tot_sub, ih, sub_zero, sub_self]

/-- Homotopy from red to blue. -/
def prism (f : Two X) : List X → ℚ
  | [] => 0
  | x :: w => -f [x] (x :: w) - prism (fun u ↦ f (x :: u)) w

lemma prism_sub (w : List X) :
    prism (fun u v ↦ f u v - g u v) w = prism f w - prism g w := by
  induction w generalizing f g with
  | nil => simp [prism]
  | cons x w ih =>
    rw [prism, prism, prism, ih]
    ring

lemma prism_tot (w : List X) :
    δ (prism f) w + prism (tot f) w = f w [] - f [] w := by
  induction w generalizing f with
  | nil => simp [prism]
  | cons x w ih =>
    simp only [δ_cons, prism]
    have eq : (fun u ↦ tot f (x :: u)) = _ := funext fun u ↦ funext (tot_cons f x u)
    rw [eq, prism_sub, δ_sub, δ_neg, tot, δ_cons, δ_cons, δ_nil]
    rw [eq_sub_iff_add_eq'.mpr (ih (fun u ↦ f (x :: u)))]
    rw [List.length_singleton]; ring

lemma prism_map (e : X → X) (w : List X) :
    prism f (w.map e) = prism (fun u v ↦ f (u.map e) (v.map e)) w := by
  induction w generalizing f with
  | nil => simp [prism]
  | cons x w ih => rw [List.map_cons, prism, prism, ih]; rfl

lemma prism_zero (w : List X)
    (h : ∀ u v, u ⊆ w → v ⊆ w → u.length + v.length = w.length + 1 → f u v = 0) :
    prism f w = 0 := by
  induction w generalizing f with
  | nil => simp [prism]
  | cons x w ih =>
    rw [prism, h _ _ (by simp) (by simp) (by simp; omega), ih]
    · simp
    intro u v s t l
    exact h _ _ (List.cons_subset_cons _ s) (List.subset_cons_of_subset x t) (by simp; omega)

lemma Face.uncons {x : X} {w u : List X} (t : Face u (x :: w)) :
    u = w ∨ ∃ v, Face v w ∧ u = x :: v := by
  rcases t with ⟨(_|⟨y,l⟩),z,r,h,rfl⟩
  · cases h; exact Or.inl rfl
  · cases h; exact Or.inr ⟨_,Face.middle ..,rfl⟩
end

open Classical

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]
variable {A B C D : Submodule F V} {x y : V} {w u : List V} {e : V ≃ₗ[F] V}
variable {f g : Two V} {i r b : List V} {k : ℕ}

/-- Red spans, and deleting one red still gives joint span (no joint coloop). -/
structure Tight (A B : Submodule F V) (w b : List V) : Prop where
  full : B ≤ span A w
  faces : ∀ ⦃u⦄, Face u w → B ≤ span A u ⊔ span A b

lemma Dense.tight (h : Dense A B w) (b : List V) : Tight A B w b :=
  ⟨h.full, fun _ t ↦ (h.faces t).trans le_sup_left⟩

lemma Tight.perm (h : Tight A B w b) (p : w.Perm u) : Tight A B u b := by
  constructor
  · rw [← span_perm A p]; exact h.full
  · intro v t
    obtain ⟨_,t',q⟩ := t.perm p.symm
    rw [span_perm A q]
    exact h.faces t'

lemma Tight.red (h : Tight A B u b) (t : Face u w) : Tight A B w b := by
  obtain ⟨x,p⟩ := t.apart
  refine Tight.perm ?_ p.symm
  constructor
  · exact h.full.trans (span_mono le_rfl (Face.head ..).subset)
  · intro v tv
    rcases tv.uncons with rfl|⟨v,tv',rfl⟩
    · exact h.full.trans le_sup_left
    exact (h.faces tv').trans (sup_le_sup (span_mono le_rfl (Face.head ..).subset) le_rfl)

lemma Tight.blue (h : Tight A B w u) (t : Face u b) : Tight A B w b :=
  ⟨h.full, fun _ tv ↦ (h.faces tv).trans (sup_le_sup le_rfl (span_mono le_rfl t.subset))⟩

/-- Invariant, red alternating total cochain with tight support. -/
structure Small (A B : Submodule F V) (f : Two V) : Prop where
  inv : ∀ ⦃e : V ≃ₗ[F] V⦄, Fix e A → image e B = B →
    ∀ ⦃w b⦄, Valid A B w → Valid A B b → f (w.map e) (b.map e) = f w b
  alt : ∀ b, Altern (fun w ↦ f w b)
  support : ∀ ⦃w b⦄, Valid A B w → Valid A B b → f w b ≠ 0 → Tight A B w b

lemma Small.sub (h : Small A B f) (h' : Small A B g) :
    Small A B (fun w b ↦ f w b - g w b) := by
  constructor
  · exact fun _ he he' _ _ hw hb ↦ congrArg₂ _ (h.inv he he' hw hb) (h'.inv he he' hw hb)
  · exact fun b ↦ (h.alt b).sub (h'.alt b)
  intro w b hw hb n
  by_cases e : f w b = 0
  · exact h'.support hw hb (fun e' ↦ n (sub_eq_zero.mpr (e.trans e'.symm)))
  exact h.support hw hb e

lemma Small.cob (h : Small A B f) : Small A B (tot f) := by
  constructor
  · intro e he he' w b hw hb
    unfold tot
    rw [δ_map, δ_map, List.length_map]
    rw [δ_congr (fun _ t ↦ h.inv he he' (hw.face t) hb),
        δ_congr (fun _ t ↦ h.inv he he' hw (hb.face t))]
  · intro b
    refine (h.alt b).cob.add ?_
    intro l x y r
    have eq : f (l ++ x :: y :: r) = _ := funext fun v ↦ h.alt v l x y r
    dsimp only
    rw [eq, δ_neg]
    simp
  intro w b hw hb n
  by_contra t
  apply n
  rw [tot, δ_eq_zero, δ_eq_zero, mul_zero, add_zero]
  · intro v tv
    by_contra hv
    exact t ((h.support hw (hb.face tv) hv).blue tv)
  · intro v tv
    by_contra hv
    exact t ((h.support (hw.face tv) hb hv).red tv)

lemma Reduced.thicken {a : List V → ℚ} (h : Reduced A B a) :
    ∃ f, Small A B f ∧ ∀ w, f w [] = a w := by
  refine ⟨fun w b ↦ if b.length = 0 then a w else 0, ⟨?_, ?_, ?_⟩, by simp⟩
  · intro e he he' w b hw hb
    simp [h.inv he he' hw]
  · intro b
    by_cases e : b.length = 0
    · simpa only [_root_.ite_eq_left e] using h.alt
    · simpa only [_root_.ite_eq_right e] using (Altern.zero (X:=V))
  · intro w b hw hb n
    split at n
    · exact (h.support hw n).tight b
    · exact False.elim (n rfl)

/-- If we can extend a reduced cocycle to a tight total cocycle, it is exact. -/
lemma Small.finish (h : Small A B f) (hAB : A < B)
    (hc : ∀ ⦃w b⦄, Valid A B w → Valid A B b → w.length + b.length = k+1 → tot f w b = 0) :
    ∃ g, Invariant A B g ∧ At A B k (δ g) (fun w ↦ f w []) := by
  refine ⟨prism f, ?_, ?_⟩
  · intro e he he' w hw
    rw [prism_map, ← sub_eq_zero, ← prism_sub]
    exact prism_zero _ _ fun _ _ s t _ ↦ sub_eq_zero.mpr (h.inv he he' (hw.subset s) (hw.subset t))
  · intro w hw l
    have n : f [] w = 0 := by
      by_contra ne
      exact hAB.not_ge (by simpa using (h.support (valid_nil A B) hw ne).full)
    have eq := prism_tot f w
    rw [prism_zero, add_zero, n, sub_zero] at eq
    · exact eq
    · exact fun _ _ s t l' ↦ hc (hw.subset s) (hw.subset t) (l ▸ l')

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.RankSlope
