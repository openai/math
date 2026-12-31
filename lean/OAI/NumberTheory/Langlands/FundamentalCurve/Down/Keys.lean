module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Ink
public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Iris
import OAI.NumberTheory.Langlands.ED.RowLaws
import OAI.NumberTheory.Langlands.ED.Division.DivisionBasic

/-! Table and short equations persist under substitution. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down

open ED Matrix
open scoped Ac

set_option autoImplicit false

variable [Division] {d e : Type} [Fintype d] [Fintype e]
    {G : Ac} {A : Diagram e G}

private def leg (A : Diagram e G) (W u V)
    (h : W + twice u = V) : Mor (A W) (A V) :=
  A.map (Division.castArrow rfl h (Division.sqS W u))
private def leg' (A : Diagram e G) (W u V)
    (h : W + twice u = V) : Mor (A W) (A V) :=
  A.map (Division.castArrow rfl h (Division.sqT W u))
private def pinch (A : Diagram e G) (W u V h) :=
  bip.lift (leg A W u V h) (leg' A W u V h)
private def pour (A : Diagram e G) (W u V h) :=
  bip.desc (-(leg' A W u V h)) (leg A W u V h)

variable [Division.Laws] (M : Matrix d e GaussRat)

omit [Division] [Fintype e] [Division.Laws] in
private theorem twice_pull' (W : Width d) u :
    W.pull M + twice (u ᵥ* M) = (W + twice u).pull M := by rw [Width.add_pull,twice_pull]

private theorem i₀_pull (W u) :
    i₀ (A.subst M) W u = leg A (W.pull M) (u ᵥ* M) _ (twice_pull' M W u) := by
  change A.map (Division.pull M (Division.sqS W u)) = _
  rw [Division.pull_sqS]; rfl

private theorem i₁_pull (W u) :
    i₁ (A.subst M) W u = leg' A (W.pull M) (u ᵥ* M) _ (twice_pull' M W u) := by
  change A.map (Division.pull M (Division.sqT W u)) = _
  rw [Division.pull_sqT]; rfl

private theorem pinch_pull (W u) :
    pinc (A.subst M) W u = pinch A (W.pull M) (u ᵥ* M) _ (twice_pull' M W u) := by
  rw [pinc,i₀_pull,i₁_pull]
  rfl
private theorem pour_pull (W u) :
    pquo (A.subst M) W u = pour A (W.pull M) (u ᵥ* M) _ (twice_pull' M W u) := by
  rw [pquo,i₁_pull,i₀_pull]
  rfl

theorem pull_mask (W : Width d) (u)
    (h : (i₀ A (W.pull M) (u ᵥ* M)).IsIso) :
    (i₀ (A.subst M) W u).IsIso := by
  have aux (V k) : (leg A (W.pull M) (u ᵥ* M) V k).IsIso := by cases k; exact h
  rw [i₀_pull]
  exact aux ..

theorem Sketches.subst {T : Target G} (h : Sketches T A) :
    Sketches T (A.subst M) where
  id W := by simp [Diagram.subst,Division.pull_id,h.id]
  comp f g := by simp [Diagram.subst,Division.pull_comp,h.comp]
  add f g := by simp [Diagram.subst,Division.Laws.pull_add,h.add]
  scalar W a := by simp [Diagram.subst,Division.Laws.pull_smul,Division.pull_id,h.scalar]
  short W u := by
    have aux (W u V v U w) : T.short (pinch A W u V v) (pour A V u U w) := by
      cases v; cases w; exact h.short ..
    rw [pinch_pull,pour_pull]
    exact aux ..

def Atelier.Table.subst [Abel G] {J : Type} {S : Atelier G J} (t : S.Table A) :
    S.Table (A.subst M) where
  m W := t.m (W.pull M)
  sec f := t.sec (Division.pull M f)
  sub W u := by
    have aux (W u V h) :
        S.Sub S.tr (t.m W) (S.plus (t.m V) (t.m V)) (pinch A W u V h) := by
      cases h; exact t.sub ..
    rw [pinch_pull]; exact aux ..
  qu W u := by
    have aux (W u V h) :
        S.Qu S.tr (S.plus (t.m W) (t.m W)) (t.m V) (pour A W u V h) := by
      cases h; exact t.qu ..
    rw [pour_pull]; exact aux ..

end OAI.NumberTheory.Langlands.FundamentalCurve.Down

/-! Marked matrix and section arrows. -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down

open ED Spindle Var ArithmeticIntersections Arith Vistas
open scoped Ac Analysis.Langlands.Frobenius

set_option autoImplicit false

open Matrix Gram

variable {N J : Type} (i : Atlas.Index N) (μ : J ↪ N)

open scoped Classical in
def keys : Matrix J i.w.channel GaussRat :=
  Matrix.of (fun j => Pi.single (markAxis i μ j) 1)

private theorem sample (x : J → ℤ) (j) :
    draw (pad μ x ∘ i.e.symm) (markAxis i μ j) = x j := by
  simp [draw,RankUpper.bothRow,markAxis,pad_apply]

private theorem loud {x : J → ℤ} (hx : x ≠ 0) :
    draw (pad μ x ∘ i.e.symm) ≠ 0 := by
  intro e
  apply hx
  funext j
  rw [← sample i μ x j,e]
  rfl

variable [Fintype J]

private theorem chord (x : J → ℤ) :
    (fun j => (x j : GaussRat)) ᵥ* keys i μ =
      fun k => (draw (pad μ x ∘ i.e.symm) k : GaussRat) := by
  classical
  have inj : Function.Injective (markAxis i μ) := by
    intro j k he
    exact μ.injective (i.e.injective (congrArg Prod.fst he))
  funext k
  dsimp only [keys,vecMul,dotProduct,of_apply]
  by_cases hk : k ∈ Set.range (markAxis i μ)
  · obtain ⟨j,rfl⟩ := hk
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _), sample,
      Pi.single_eq_same,mul_one]
    intro l _ ne
    rw [Pi.single_eq_of_ne (inj.ne (Ne.symm ne)),mul_zero]
  rw [Finset.sum_eq_zero]
  · obtain ⟨n,b⟩ := k
    by_cases hb : b = 0
    · subst b
      have hn : i.e.symm n ∉ Set.range μ := by
        rintro ⟨l,hl⟩
        exact hk ⟨l,by simp [markAxis,hl]⟩
      simp [draw,RankUpper.bothRow,pad_zero μ x _ hn]
    · simp [draw,RankUpper.bothRow,hb]
  · intro j _
    rw [Pi.single_eq_of_ne (fun e => hk ⟨j,e.symm⟩),mul_zero]

theorem theta_pull_keys (q : ℚ) (x : J → ℤ) :
    (Spec.theta q x).pull (keys i μ) = q • wall (pad μ x ∘ i.e.symm) := by
  rw [Spec.theta,Width.smul_pull,Width.sq_pull,chord]
  rfl

/-- Mask pencil hypothesis. -/
def Sings [Division] {C : Ac} (A : Diagram i.w.channel C) : Prop :=
  ∀ x : Channel i.w, x ≠ 0 → ∀ W,
    (i₀ A W (fun j => (x j : GaussRat))).IsIso

theorem play_keys [Division] [Division.Laws] {C : Ac} {A : Diagram i.w.channel C}
    (h : Sings i A)
    (x : J → ℤ) (hx : x ≠ 0) (q : ℚ) (hq : q = -2 ∨ q = 2) :
    let W := Spec.theta q x
    let B := A.subst (keys i μ)
    (∃ f : Division.Arrow W 0, (B.map f).IsIso) ∨
      (∃ f : Division.Arrow 0 W, (B.map f).IsIso) := by
  have moves (U V) (e : U + Spec.theta 2 x = V) :
      ∃ f : Division.Arrow U V, ((A.subst (keys i μ)).map f).IsIso := by
    subst V
    refine ⟨Division.sqS U (fun j => x j),
      pull_mask (keys i μ) U (fun j => x j) ?_⟩
    rw [chord]
    exact h _ (loud i μ hx) _
  rcases hq with rfl|rfl
  · exact .inl (moves _ _ (by simp [Spec.theta,neg_smul]))
  · exact .inr (moves _ _ (zero_add _))

end OAI.NumberTheory.Langlands.FundamentalCurve.Down
