module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Atlas.Wedge
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Atlas.PairBudget

/-!
Perturbing zone negotiations.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Atlas

open _root_.CategoryTheory DG DG.Brand Hall Carousel

open LatticeModifications Lab
set_option backward.isDefEq.lazyProjDelta false

variable {σ ι : Type} {A B : DGCat.{0}} [Stable A] [Stable B]

abbrev Range (ι : Type) := {z : ι → ℂ // ∀ i, 1 ≤ (z i).im}

def plus (z : Range ι) (x : ι → ℝ) : Range ι :=
  ⟨z.1 + rc x,fun i => by
    change 1 ≤ ((z.1 i) + Complex.ofReal (x i)).im
    rw [Complex.add_im,Complex.ofReal_im,add_zero]
    exact z.2 i⟩

lemma plus_zero (z : Range ι) : plus z 0 = z :=
  Subtype.ext (by change z.1 + rc 0 = _; rw [map_zero,add_zero])

lemma plus_plus (z : Range ι) (x y : ι → ℝ) :
    plus (plus z x) y = plus z (x+y) :=
  Subtype.ext (by change z.1 + rc x + rc y = _ + rc (x+y); rw [map_add,add_assoc])

lemma plus_neg (z : Range ι) (x : ι → ℝ) :
    plus (plus z (-x)) x = z := by rw [plus_plus,neg_add_cancel,plus_zero]


def Positive (q : σ → ℂ) := ∀ i, 0 < (q i).im

variable [Fintype σ] [Fintype ι]

lemma Range.lift (s : Stencil σ ι) (h : s.Covers (orthant ι)) (z : Range ι) :
    ∃ q, Positive q ∧ s.route q = z.val :=
  h (fun i => lt_of_lt_of_le zero_lt_one (z.2 i))

/-- Our threshold on the Slip. The input zone can slide a little farther
than required of the markers. -/
def Margin (p : Range ι → Price A.triCat) (δ : ℝ) : Prop :=
  ∀ (z : Range ι) (x : ι → ℝ), ‖x‖ < 2*δ → (p z).Disp (p (plus z x)) (1/2)

lemma margin (s : Stencil σ ι) (h : s.Covers (orthant ι))
    (p : Range ι → Price A.triCat)
    (r : (σ → ℂ) → Price B.triCat) (g : Enh A B)
    (ev : ∀ z q, Positive q → s.route q = z.val → (p z).Display (r q) g.h)
    (slip : ∀ c : ℝ, 0 < c → ∃ e : ℝ, 0 < e ∧ ∀ q : σ → ℂ, (∀ i, c ≤ (q i).im) →
      ∀ y : σ → ℝ, ‖y‖ < e → (r q).Disp (r (q + rc y)) (1/2)) :
    ∃ δ, 0 < δ ∧ Margin p δ := by
  obtain ⟨c,cp,lift⟩ := height_lift s h
  obtain ⟨e,ep,close⟩ := slip c cp
  obtain ⟨d,dp,real⟩ := horizontal_lift s h ep
  refine ⟨d/2,by positivity,?_⟩
  intro z x small
  obtain ⟨q,hq,eq⟩ := lift z.val z.2
  obtain ⟨y,hy,shift⟩ := real x (by linarith)
  have pos : Positive q := fun i => lt_of_lt_of_le cp (hq i)
  have pos' : Positive (q+rc y) := by
    intro i
    change 0 < ((q i) + Complex.ofReal (y i)).im
    rw [Complex.add_im,Complex.ofReal_im,add_zero]
    exact pos i
  exact (ev z q pos eq).disp (ev _ _ pos' (by rw [shift,eq]; rfl)) (close q hq y hy)

lemma Margin.pick {r T : Type} {p : Range ι → Price A.triCat} {q : T → Price B.triCat}
    {F : r → Enh A B} {δ : ℝ}
    (m : Margin p δ)
    (x : r → ι → ℝ) (tiny : ∀ s, ‖x s‖ < δ)
    (pay : ∀ (s s' : r) (z : Range ι) (ε : ℝ), 0 < ε →
      ∃ t a b, a+b ≤ ε ∧ Dash (p (plus z (x s))) (q t) (F s) a b ∧
        Dash (p (plus z (x s'))) (q t) (F s') a b) :
    Budgets p q F := by
  intro z s s' ε pos
  obtain ⟨t,a,b,w,u,v⟩ := pay s s' (plus z (-x s)) ε pos
  rw [plus_neg] at u
  rw [plus_plus] at v
  refine ⟨_,t,a,b,w,m z _ ?_,u,v⟩
  exact lt_of_le_of_lt (norm_add_le ..) (by rw [norm_neg]; linarith [tiny s,tiny s'])


/-- Use on the T branch. -/
lemma Margin.static {r : Type} {p : Range ι → Price A.triCat}
    {q : Range ι → Price B.triCat}
    {F : r → Enh A B} {δ : ℝ}
    (m : Margin p δ)
    (x : r → ι → ℝ) (tiny : ∀ s, ‖x s‖ < δ)
    (speed : ∀ (s : r) (z : Range ι), Dash (p (plus z (x s))) (q z) (F s) 0 0) :
    Budgets p q F := by
  apply m.pick x tiny
  intro s s' z ε pos
  exact ⟨z,0,0,by simpa using pos.le,speed s _,speed s' _⟩

variable {C : DGCat.{0}} [Stable C]

/-- Use on the S branch: a display up to probe price, then a narrow
displacement common to both billable passengers, with the same probe price. -/
lemma Margin.blend {r T : Type} {p : Range ι → Price A.triCat}
    {q : T → Price C.triCat}
    {F : r → Enh A C} {δ : ℝ}
    (m : Margin p δ)
    (x : r → ι → ℝ) (tiny : ∀ s, ‖x s‖ < δ)
    (g : r → Enh A B) (l : r → Enh B C)
    (factors : ∀ s, F s = (l s).comp (g s))
    (h : Stencil σ ι) (cover : h.Covers (orthant ι))
    (probe : (σ → ℂ) → Price B.triCat)
    (display : ∀ s z w, Positive w → h.route w = z.val →
      (p (plus z (x s))).Display (probe w) (g s).h)
    (narrow : ∀ (s s' : r) w, Positive w → ∀ ε : ℝ, 0 < ε →
      ∃ t a b, a+b ≤ ε ∧ Dash (probe w) (q t) (l s) a b ∧ Dash (probe w) (q t) (l s') a b) :
    Budgets p q F := by
  apply m.pick x tiny
  intro s s' z ε pos
  obtain ⟨w,hp,hw⟩ := Range.lift h cover z
  obtain ⟨t,a,b,c,d,d'⟩ := narrow s s' w hp ε pos
  rw [factors s, factors s']
  exact ⟨t,a,b,c,d.pre (.display (display _ z w hp hw)),d'.pre (.display (display _ z w hp hw))⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Atlas
