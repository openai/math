module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Radial.Price
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Radial.Exchange

/-!
# Comparing bounded systems of equations

We use padded square syntax. Operators on tuples are expressions in
projections, rewrites, and integer matrices. Compare the following questions
(`Query`) for an operator M and integer matrices P and N, with x and y
both supported in a given bounded zone:

  ∀ x, PMx = 0 → ∃ y, Mx = MNy.

Indeed an inclusion of solution groups with auxiliary variables amounts
to a question

  ∀ u, Au = 0 → ∃ v, Bu = Cv.

One may use a common larger bounded zone for all variables by masking the
columns (the variables here include the auxiliaries on the left). Use tuples
(u, v, …padding…) and M with active blocks [A 0; B C]. P selects the first
output block and N selects the v columns. Then requiring PMx=0 ⇒ Mx=MNy for
some y is exactly requiring Au=0 ⇒ Bu=Cv' for some v' (take y's second block
v+v'). Block placements are available since the alphabet includes matrix units
and zero, acting on the tuples. Negation is available via a matrix as well.
-/

@[expose] public section
noncomputable section
universe v u

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Radial
open scoped Classical
open Function

namespace Bed

variable {ι : Type} {V : Type*} [AddCommGroup V]

variable (R : Bed ι V)

def Query (s : Zone ι) (m p n : Op V) :=
  ∀ x, R.On s x → p (m x) = 0 → ∃ y, R.On s y ∧ m x = m (n y)

variable {V' : Type*} [AddCommGroup V'] (T : Bed ι V') (e : Edge ι) {z : ℝ} (h : 0 < z)

/-- Two operators related by an expression, with zones pulled back along
the exponent rescaling; the only rewrites used are on the pair being rescaled
and pairs disjoint from it. -/
inductive Echo (R : Bed ι V) (T : Bed ι V') (e : Edge ι) {z : ℝ} (h : 0 < z)
    (κ : Type) [Fintype κ] : Op (κ → V) → Op (κ → V') → Prop
| zone (s : Zone ι) :
    Echo R T e h κ ((R.power κ).P (s.pull (e.scale z))) ((T.power κ).P s)
| seam (d : Edge ι) (k : d = e ∨ d = e.rev) (I : Band) :
    Echo R T e h κ ((R.power κ).W d I) ((T.power κ).W d (I.scale h))
| apart (d) (k : e.Apart d) (I) :
    Echo R T e h κ ((R.power κ).W d I) ((T.power κ).W d I)
| mat (M) : Echo R T e h κ (act M) (act M)
| add {f g f' g'} (a : Echo R T e h κ f f') (b : Echo R T e h κ g g') :
    Echo R T e h κ (f+g) (f'+g')
| mul {f g f' g'} (a : Echo R T e h κ f f') (b : Echo R T e h κ g g') :
    Echo R T e h κ (f*g) (f'*g')

def SameTheory :=
  ∀ (κ : Type) [Fintype κ] (s : Zone ι), s.Bdd →
    ∀ m n, R.Echo T e h κ m n →
    ∀ P N, (R.power κ).Query (s.pull (e.scale z)) m (act P) (act N) ↔
      (T.power κ).Query s n (act P) (act N)

namespace Check

private def select (b : Bool) : Mat Bool := Matrix.of fun i j =>
  if i=b ∧ j=false then 1 else 0

private lemma sel (b : Bool) (x : Bool → V) (i : Bool) :
    act (select b) x i = if i=b then x false else 0 := by
  simp [act_apply, select, ite_smul]

private def split (R : Bed ι V) (e : Edge ι) (I : Band) (t : Zone ι)
    (f : Edge ι) (J : Band) (w : Zone ι) : Op (Bool → V) :=
  act (select false) * ((R.power Bool).P tᶜ * (R.power Bool).W e I) +
  act (select true) * ((R.power Bool).P wᶜ * (R.power Bool).W f J)

variable {R T e h} {s t w : Zone ι} {f : Edge ι} {I J : Band}

private lemma split₁ (x) :
    split R e I t f J w x false = 0 ↔ R.On t (R.W e I (x false)) := by
  simp only [split, op_add, op_mul, Pi.add_apply, sel, power_P, power_W]
  simp [R.compl, On, sub_eq_zero]
  exact eq_comm

private lemma split₂ (x) :
    split R e I t f J w x true = 0 ↔ R.On w (R.W f J (x false)) := by
  simp only [split, op_add, op_mul, Pi.add_apply, sel, power_P, power_W]
  simp [R.compl, On, sub_eq_zero]
  exact eq_comm

private lemma iff_query :
    R.Check s e I t f J w ↔
      (R.power Bool).Query s (split R e I t f J w) (act (select false)) (act 0) := by
  constructor
  · intro test x hx hz
    have k := congrFun hz false
    rw [sel, _root_.ite_eq_left rfl, Pi.zero_apply] at k
    have a := (split₁ _).mp k
    have b := test _ ((power_on R).mp hx _) a
    refine ⟨0, .zero, ?_⟩
    rw [map_zero, map_zero]
    funext i
    cases i
    · exact k
    · exact (split₂ _).mpr b
  · intro q x hx ok
    let y (_ : Bool) := x
    have k : act (select false) (split R e I t f J w y) = 0 := by
      funext i
      rw [sel]
      split
      · exact (split₁ _).mpr ok
      · rfl
    obtain ⟨v, _, eq⟩ := q y ((power_on R).mpr fun _ => hx) k
    rw [show act 0 v = 0 by ext; simp [act_apply], map_zero] at eq
    exact (split₂ _).mp (congrFun eq true)

lemma transfer (c : R.SameTheory T e h) (a : e.Apart f) (b : s.Bdd) :
    R.Check (s.pull (e.scale z)) e I (t.pull (e.scale z)) f J (w.pull (e.scale z)) ↔
      T.Check s e (I.scale h) t f J w := by
  rw [iff_query, iff_query]
  apply c _ _ b
  exact .add
    (.mul (.mat _) (.mul (.zone tᶜ) (.seam _ (.inl rfl) _)))
    (.mul (.mat _) (.mul (.zone wᶜ) (.apart _ a _)))

end Check

variable {R T e h}

/-- Extract just the tests needed for amplification. -/
lemma SameTheory.amplifies [Fintype ι] (c : R.SameTheory T e h) : R.Amplifies T e h := by
  intro s I t f J w a test x hx ht
  obtain ⟨u, b, k⟩ := R.bound x
  let u' := u.pull (e.scale z⁻¹)
  have b' : (s ⊓ u').Bdd :=
    (b.pull_scale e (inv_ne_zero h.ne')).mono inf_le_right
  have hx' : R.On ((s ⊓ u').pull (e.scale z)) x :=
    hx.inf (t := u'.pull (e.scale z)) (by rwa [show u'.pull (e.scale z) = u from Zone.pull_inv_scale _ _ h.ne'])
  have test' : T.Check (s ⊓ u') e (I.scale h) t f J w :=
    fun y hy => test y (hy.mono inf_le_left)
  exact (Check.transfer c a b').mpr test' x hx' ht

end Bed
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Radial
