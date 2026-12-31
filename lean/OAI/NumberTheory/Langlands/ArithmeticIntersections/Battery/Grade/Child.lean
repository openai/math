module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Battery.Lex

/-!
# Stability of lex diagrams under binary grading

Children of a lex-minimal system inherit its optimal values, given
the weighted rank identity for grades and one-sided rules. Moreover
grading preserves rank on generated cuts.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Battery

variable {C : Ac.{0}} [Tensor C] {J : C → Type}

structure Grade (S T : Planted J) where
  g : {X : C} → S.pred X → T.pred X
  mono {X} : Monotone (g (X := X))
  top {X} : g (⊤ : S.pred X) = ⊤
  bot {X} : g (⊥ : S.pred X) = ⊥
  map {X Y} (f : Mor X Y) (p) : T.map f (g p) ≤ g (S.map f p)
  pre {X Y} (f : Mor X Y) (p) : g (S.pre f p) ≤ T.pre f (g p)
  seed {X} (i : J X) : g (S.seed i) = T.seed i
  cyl {X} (Y : C) (p : S.pred X) : g (S.ten.cyl Y p) = T.ten.cyl Y (g p)

namespace Grade

variable {S T : Planted J} (G : Grade S T)

/-- Agreement on a request. -/
def Agrees (r : Request J) : Prop :=
  G.g (val S r.t) = val T r.t ∧ diag T r = diag S r

def score (r : Request J) :=
  sign r.t * rk (G.g (val S r.t))

/-- Comparability of child and graded values, in direction suitable for
the score: child signed rank is at most that of the graded value. -/
def Compare (r : Request J) : Prop :=
  let p := val T r.t
  let q := G.g (val S r.t)
  sign r.t = 1 ∧ p ≤ q ∨ sign r.t = -1 ∧ q ≤ p

theorem compare (r : Request J) (ih : ∀ q < r, G.Agrees q) : G.Compare r := by
  rcases r with ⟨X, t⟩
  have h {Y} (s : Term J Y) (hs : s.height < t.height) :
      val T s = G.g (val S s) :=
    (ih ⟨_, s⟩ (Request.lt_of_height hs)).1.symm
  clear ih
  cases t with
  | var e => exact .inl ⟨rfl, (G.seed e).ge⟩
  | top => exact .inl ⟨rfl, G.top.ge⟩
  | bot => exact .inl ⟨rfl, G.bot.ge⟩
  | sup s t =>
    refine Or.inl ⟨rfl, ?_⟩
    change val T s ⊔ val T t ≤ G.g (val S s ⊔ val S t)
    rw [h s (by simp [Term.height]), h t (by simp [Term.height])]
    exact sup_le (G.mono le_sup_left) (G.mono le_sup_right)
  | inf s t =>
    refine Or.inr ⟨rfl, ?_⟩
    change G.g (val S s ⊓ val S t) ≤ val T s ⊓ val T t
    rw [h s (by simp [Term.height]), h t (by simp [Term.height])]
    exact le_inf (G.mono inf_le_left) (G.mono inf_le_right)
  | map f s =>
    refine Or.inl ⟨rfl, ?_⟩
    change T.map f (val T s) ≤ _
    rw [h s (by simp [Term.height])]
    exact G.map _ _
  | pre f s =>
    refine Or.inr ⟨rfl, ?_⟩
    change _ ≤ T.pre f (val T s)
    rw [h s (by simp [Term.height])]
    exact G.pre _ _
  | cyl Y s =>
    refine Or.inl ⟨rfl, ?_⟩
    change T.ten.cyl Y (val T s) ≤ _
    rw [h s (by simp [Term.height])]
    exact (G.cyl _ _).ge

variable {k : Set (Planted J)}

theorem step (h : Opt k S) (ht : T ∈ k) (r : Request J) (ih : ∀ q < r, G.Agrees q) :
    sign r.t * diag S r ≤ G.score r ∧
    (G.score r = sign r.t * diag S r → G.Agrees r) := by
  have hc := G.compare r ih
  have lo := h T ht r (fun q hq => (ih q hq).2)
  have hi : sign r.t * diag T r ≤ G.score r := by
    unfold score
    rcases hc with ⟨e, le⟩ | ⟨e, le⟩
    · rw [e, one_mul, one_mul]
      exact rk_mono le
    · rw [e, neg_one_mul, neg_one_mul, neg_le_neg_iff]
      exact rk_mono le
  refine ⟨lo.trans hi, fun he => ?_⟩
  have h1 := lo.antisymm (hi.trans he.le)
  have h2 : G.score r = sign r.t * diag T r := he.trans h1
  unfold score at h2
  refine ⟨?_, mul_left_cancel₀ (sign_ne r.t) h1.symm⟩
  have h3 := mul_left_cancel₀ (sign_ne r.t) h2
  rcases hc with ⟨-, le⟩ | ⟨-, le⟩
  · exact (eq_of_le_of_rk_ge le h3.le).symm
  · exact eq_of_le_of_rk_ge le h3.ge

private theorem weighted_tie {a b x y z : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx : z ≤ x) (hy : z ≤ y) (e : a*x + b*y = (a+b)*z) :
    x = z ∧ y = z := by
  rw [add_mul] at e
  constructor
  · by_contra h
    have lt : a*z + b*z < a*x + b*y :=
      add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (hx.lt_of_ne (Ne.symm h)) ha)
        (mul_le_mul_of_nonneg_left hy hb.le)
    exact lt.ne e.symm
  · by_contra h
    have lt : a*z + b*z < a*x + b*y :=
      add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hx ha.le)
        (mul_lt_mul_of_pos_left (hy.lt_of_ne (Ne.symm h)) hb)
    exact lt.ne e.symm

variable {T' : Planted J} (G' : Grade S T')

theorem tie (h : Opt k S) (ht : T ∈ k) (ht' : T' ∈ k)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (avg : ∀ {X} (p : S.pred X), a * rk (G.g p) + b * rk (G'.g p) = (a+b) * rk p)
    (r : Request J) :
    G.Agrees r ∧ G'.Agrees r := by
  induction r using WellFoundedLT.induction with
  | ind r ih =>
    obtain ⟨hl, hg⟩ := G.step h ht r (fun q hq => (ih q hq).1)
    obtain ⟨hl', hg'⟩ := G'.step h ht' r (fun q hq => (ih q hq).2)
    have avs : a * G.score r + b * G'.score r = (a+b) * (sign r.t * diag S r) := by
      unfold score diag
      rw [mul_left_comm a, mul_left_comm b, mul_left_comm (a+b), ← mul_add, avg]
    obtain ⟨he, he'⟩ := weighted_tie ha hb hl hl' avs
    exact ⟨hg he, hg' he'⟩

theorem rk_of_agrees (h : ∀ r, G.Agrees r) {X} {p : S.pred X}
    (hp : (generated S).mem p) :
    rk (G.g p) = rk p := by
  obtain ⟨t, rfl⟩ := hp
  obtain ⟨e, h'⟩ := h ⟨_, t⟩
  exact (congrArg rk e).trans h'

end Grade

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Battery
