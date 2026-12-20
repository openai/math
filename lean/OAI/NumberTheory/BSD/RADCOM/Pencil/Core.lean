module
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Defs

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Pen

open Sheet

/-- A covering column of sections in the sense used for lex
modules. Universally on such modules, the column is jointly
monic, and has image given by the Koszul equations `cᵢ yⱼ = cⱼ yᵢ`. -/
structure Cover (T : Tower) (S : Finset ℕ) (d : HMat ℕ)
    {ι : Type} (c : ι → T.A) : Prop where
  width : d.Width S
  nonneg : 0 ≤ d
  mem (i) : c i ∈ T.H d
  inj {C : Sheet} {F : Pen T C} {u v} :
    F.Lex → S ⊆ F.supp → u ∈ F.dom → v - u = d →
    ∀ x, x ∈ (F.obj u).full → (∀ i, F.map u v (c i) x = 0) → x = 0
  lift {C : Sheet} {F : Pen T C} {u v} :
    F.Lex → S ⊆ F.supp → u ∈ F.dom → v - u = d →
    ∀ y : ι → C.El, (∀ i, y i ∈ (F.obj v).full) →
    (∀ i j, F.map v (v+d) (c i) (y j) = F.map v (v+d) (c j) (y i)) →
    ∃ x ∈ (F.obj u).full, ∀ i, F.map u v (c i) x = y i

/-- Width-order ingredients for pencil extension.
PSD increments are sums of small rank-one steps. -/
class Steps : Prop where
  /-- Induction between comparable widths by small steps. -/
  walk {S : Finset ℕ} {a b : HMat ℕ} (ha : a.Width S) (hb : b.Width S)
      (h : a ≤ b) {q : ℚ} (hq : 0 < q) {P : HMat ℕ → Prop} (base : P a)
      (step : ∀ u d : HMat ℕ, u.Width S → d.On S → d.Step →
        d ≤ q • HMat.diagId S → a ≤ u → u+d ≤ b → P u → P (u+d)) : P b
  /-- Archimedean bound. -/
  bound {S : Finset ℕ} {a : HMat ℕ} (ha : a.On S) :
    ∃ q : ℚ, 0 < q ∧ a ≤ q • HMat.diagId S

/-- Core theorem assumptions for consumers, discharged separately.
These hold universally in Sheets, not postulates on the arithmetic
system. -/
class Laws : Prop extends Steps where
  /-- A covering column exists with uniform size. -/
  cover {T : Tower} [T.Laws] {S : Finset ℕ} {d : HMat ℕ}
      (hd : d.Width S) (h : 0 ≤ d) :
    ∃ c : Fin (2 ^ S.card) → T.A, Cover T S d c
  /-- Fill to a lex module; upper closure retains exactness. -/
  extension {T : Tower} [T.Laws] {C : Sheet} [C.Reg] {F : Pen T C} :
    F.RawLex →
    ∃ G : Pen T C, G.supp = F.supp ∧ G.dom = all F.supp ∧ G.EqOn F F.dom ∧
      G.Lex ∧ (F.RawEx → (G.over (hull F.supp F.dom)).Ex)
  /-- Extend transformations from a cofinal domain, into a lex module. -/
  hom {T : Tower} [T.Laws] {C : Sheet} {F G : Pen T C} {a D} :
    F.Act → G.Lex → F.HomOn G a D → D ⊆ F.dom ∩ G.dom → Cofinal G.supp D →
    ∃ b, F.Hom G b ∧ Set.EqOn b a D

/-! Chosen operations. Use API rather than unfolding. -/

variable {T : Tower} {C : Sheet}

/-- Predicate for extending a raw pencil module. -/
structure Fills (G F : Pen T C) : Prop extends G.EqOn F F.dom, G.Lex where
  supp : G.supp = F.supp
  dom : G.dom = all F.supp
  ex : F.RawEx → (G.over (hull F.supp F.dom)).Ex

open scoped Classical in
/-- Completion to all widths. -/
def fill (F : Pen T C) : Pen T C :=
  let G := if h : ∃ G, Fills G F then h.choose else F
  { G with supp := F.supp, dom := all F.supp }

/-- Completion to upper closure. Preferred if starting with a `RawEx`. -/
def up (F : Pen T C) : Pen T C := F.fill.over (hull F.supp F.dom)

@[simp] theorem fill_supp (F : Pen T C) : F.fill.supp = F.supp := rfl
@[simp] theorem fill_dom (F : Pen T C) : F.fill.dom = all F.supp := rfl
@[simp] theorem up_supp (F : Pen T C) : F.up.supp = F.supp := rfl
@[simp] theorem up_dom (F : Pen T C) : F.up.dom = hull F.supp F.dom := rfl

variable [Laws] [T.Laws]

lemma RawLex.fills [C.Reg] {F : Pen T C} (h : F.RawLex) : F.fill.Fills F := by
  obtain ⟨G, hS, hD, hEq, hL, hE⟩ := Laws.extension h
  have ex : ∃ G, Fills G F := ⟨G, { hEq, hL with supp := hS, dom := hD, ex := hE }⟩
  have eq : F.fill = ex.choose := by
    unfold fill
    rw [dite_eq_left ex]
    exact (show ∀ X : Pen T C, X.Fills F →
      { X with supp := F.supp, dom := all F.supp } = X from fun X hX => by
        rw [← hX.dom, ← hX.supp]) ex.choose ex.choose_spec
  exact eq.symm ▸ ex.choose_spec

open scoped Classical in
/-- A chosen homomorphism extending `a` on `D` if possible. -/
def extend (F G : Pen T C) (a : HMat ℕ → C.Arr) (D : Set (HMat ℕ)) :
    HMat ℕ → C.Arr :=
  if h : ∃ b, F.Hom G b ∧ Set.EqOn b a D then h.choose else a

lemma HomOn.extend {F G : Pen T C} {a : HMat ℕ → C.Arr} {D : Set (HMat ℕ)}
    (ha : F.HomOn G a D) (hF : F.Act) (hG : G.Lex)
    (hD : D ⊆ F.dom ∩ G.dom) (hc : Cofinal G.supp D) :
    F.Hom G (F.extend G a D) ∧ Set.EqOn (F.extend G a D) a D := by
  have h := Laws.hom hF hG ha hD hc
  rw [Pen.extend, dite_eq_left h]
  exact h.choose_spec

end OAI.NumberTheory.BSD.RADCOM.Pen
