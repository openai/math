module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Twist.Task
public import OAI.NumberTheory.Langlands.BlochKato.TP.Twist.Term

/-!
# Adding a marker
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Twist

namespace Extra

open MPoly MvPolynomial

variable {μ : Type}

def over : Poly μ →ₐ[K] Poly (Option μ) := rename some

lemma injective : Function.Injective (over (μ := μ)) :=
  rename_injective _ (Option.some_injective _)

@[simp] lemma over_C (a) : over (μ := μ) (C a) = C a := rename_C _ _
@[simp] lemma over_X (i : μ) : over (X i) = X (some i) := rename_X _ _

lemma nz {f : Poly μ} (h : f ≠ 0) : over f ≠ 0 :=
  fun z => h (injective (z.trans (map_zero _).symm))

lemma good {f : Poly μ} (h : Good f) : Good (over f) :=
  ⟨h.1.rename _, nz h.2⟩

lemma good_iff {f : Poly μ} : Good (over f) ↔ Good f := by
  refine ⟨fun h => ⟨fun i => ?_, fun z => h.2 (by rw [z, map_zero])⟩, good⟩
  rw [← coeff_rename_mapDomain some (Option.some_injective _)]
  exact h.1 _

@[simp] lemma height (f : Poly μ) : h (over f) = h f :=
  h_rename (Option.some_injective _) _

@[simp] lemma width_some (f : Poly μ) (i) : width (over f) (some i) = width f i :=
  width_rename (Option.some_injective _) _ _

@[simp] lemma width_none (f : Poly μ) : width (over f) none = 0 :=
  width_rename_fresh _ (by simp)

lemma plug_some (i : μ) (c) (f) : plug (some i) c (over f) = over (plug i c f) := by
  classical
  have h : (plug (some i) c).comp over = over.comp (plug i c) := by
    ext j
    by_cases e : j = i <;> simp [e, plug]
  exact DFunLike.congr_fun h _

lemma plug_none (c) (f : Poly μ) : plug none c (over f) = over f := by
  classical
  have h : (plug none c).comp (over (μ := μ)) = over := by
    ext j; simp [plug]
  exact DFunLike.congr_fun h _

def factor (a : Factor μ) : Factor (Option μ) :=
  ⟨_, _, good a.good, a.nonneg⟩

def raise : Tw μ →+ Tw (Option μ) where
  toFun := Multiset.map factor
  map_zero' := rfl
  map_add' := Multiset.map_add _

lemma raise_atom (f : Poly μ) (r : ℚ) : raise (atom f r) = atom (over f) r := by
  by_cases e : Good f ∧ 0 ≤ r
  · rw [atom_eq e.1 e.2, atom_eq (good e.1) e.2]; rfl
  · rw [atom, dite_eq_right e, map_zero, atom, dite_eq_right]
    rwa [good_iff]

lemma extend_zero : Base.extend (μ := μ) 0 0 = 0 :=
  Prod.ext rfl (funext fun i => by cases i <;> rfl)

def up : Base μ →+ Base (Option μ) where
  toFun p := p.extend 0
  map_zero' := extend_zero
  map_add' p q := by rw [← Base.extend_add, add_zero]

lemma up_mono : Monotone (up (μ := μ)) :=
  fun _ _ h => Base.extend_mono h le_rfl

lemma extend_add (p q : Base μ) (I) :
    (p + q).extend I = p.extend I + up q := by
  simpa using! p.extend_add q I 0

@[simp] lemma up_fst (p : Base μ) : (up p).1 = p.1 := rfl
@[simp] lemma up_some (p : Base μ) (i) : (up p).2 (some i) = p.2 i := rfl
@[simp] lemma up_none (p : Base μ) : (up p).2 none = 0 := rfl

lemma up_spot (p) : up (μ := μ) (Twist.spot p) = Twist.spot p :=
  Prod.ext rfl (funext fun i => by cases i <;> rfl)

lemma point_up (i : μ) (r) : up (point i r) = point (some i) r := by
  refine Prod.ext rfl (funext ?_)
  rintro (_|j)
  · rw [up_none, point_ne]; simp
  · by_cases e : j = i
    · simp [e]
    · rw [up_some, point_ne e, point_ne]; simpa

lemma up_charge (f : Poly μ) (r) : up (charge f r) = charge (over f) r := by
  simp only [charge, height]
  refine Prod.ext rfl (funext ?_)
  rintro (_|i) <;> simp [fee]
  rfl

lemma up_cell (w) (f g : Poly μ) (r a b) :
    up (chargeCell w f g r a b) = chargeCell w (over f) (over g) r a b := by
  simp only [chargeCell, height]
  refine Prod.ext rfl (funext ?_)
  rintro (_|i) <;> simp [fee]
  rfl

lemma cost_raise (t : Tw μ) : cost (raise t) = up (cost t) := by
  induction t using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    rw [← Multiset.singleton_add, ← atom_eq a.good a.nonneg, map_add,
      cost_add, cost_add, map_add, ih, raise_atom, cost_atom a.good a.nonneg,
      cost_atom (good a.good) a.nonneg, up_charge]

/-- Raise a stamp and insert a band. -/
def embed (I : ℝ × ℝ) (z : Stamp μ) : Stamp (Option μ) := (z.1.extend I, raise z.2)

def above : Stamp μ →+ Stamp (Option μ) :=
  up.prodMap raise

lemma embed_add (I) (z z' : Stamp μ) :
    embed I (z + z') = embed I z + above z' :=
  Prod.ext (extend_add ..) (map_add _ _ _)

end Extra
end OAI.NumberTheory.Langlands.BlochKato.TP.Twist
