module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Atlas
public import OAI.NumberTheory.Langlands.MGL.Concrete
public import OAI.NumberTheory.Langlands.SatakeDefs

/-!
# Bounded coefficients for one arc

`labels n F b` is bounded functions on the label space (using
`AutoSpace`, fixed by `levelK`). For nonempty words we use
coefficients fixed by `awayK`, smooth at p; no other regularity.
The representation is right translation (notation `g⁻¹ • x`
for the point after translation).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic

open MGL

variable {n : ℕ} {F : Type} [Field F] [NumberField F] {p : Nat.Primes}

def translate (g : MGL n (Adele F)) (φ : AutoSpace n F → ℂ) : AutoSpace n F → ℂ :=
  fun x => φ (g⁻¹ • x)

lemma translate_mul (g h : MGL n (Adele F)) (φ) :
    translate (g * h) φ = translate g (translate h φ) := by
  funext x; simp [translate, mul_smul]

lemma translate_zero (g : MGL n (Adele F)) : translate g 0 = 0 := rfl

lemma translate_one (φ : AutoSpace n F → ℂ) : translate 1 φ = φ := by
  funext x; simp [translate]

def fixedBounded (K : Subgroup (MGL n (Adele F))) :
    Submodule ℂ (AutoSpace n F → ℂ) where
  carrier := {φ | (∀ g ∈ K, translate g φ = φ) ∧ ∃ C : ℝ, ∀ x, ‖φ x‖ ≤ C}
  zero_mem' := ⟨fun _ _ => rfl, 0, fun _ => by simp⟩
  add_mem' := by
    rintro φ ψ ⟨f,C,h⟩ ⟨g,D,j⟩
    exact ⟨fun k hk => congrArg₂ (· + ·) (f k hk) (g k hk), C + D,
      fun x => (norm_add_le ..).trans (add_le_add (h x) (j x))⟩
  smul_mem' := by
    rintro c φ ⟨f,C,h⟩
    exact ⟨fun k hk => congrArg (c • ·) (f k hk), ‖c‖ * C,
      fun x => (norm_smul_le c _).trans (mul_le_mul_of_nonneg_left (h x) (norm_nonneg _))⟩

variable (n F) in
abbrev labels (b : ℕ) := fixedBounded (levelK n F b)

section
variable {b : ℕ}

open Classical in
/-- Minuscule spherical eigenrelations, normalized roots, right translation.
`Satake.Cell` enumerates input lattice choices (sublattices).
Here p does not divide b so `φ` is already spherical-level. -/
def Eigen (φ : labels n F b) (roots : AbovePrime F p → Fin n → ℂˣ) : Prop :=
  ∀ v r, r ≤ n →
    (∑ c : Satake.Cell n v.1.Comp r,
      translate (insertPrime (Pi.mulSingle v c.rep)) φ.val) =
    Satake.eigen n v.1.Comp (Finset.univ.val.map fun i => (roots v i : ℂ)) r • φ.val

variable (n F p b) in
/-- Coefficients on pre-descent labels. -/
def coeffSpace : Submodule ℂ (AutoSpace n F → ℂ) where
  carrier := {φ | φ ∈ fixedBounded (awayK n F p (levelK n F b)) ∧
    IsLocallyConstant (fun g : AtPrime n F p => translate (insertPrime g) φ)}
  zero_mem' := ⟨Submodule.zero_mem _, by
    rw [IsLocallyConstant.iff_eventually_eq]
    exact fun _ => Filter.Eventually.of_forall fun _ => (translate_zero _).trans (translate_zero _).symm⟩
  add_mem' h k := ⟨Submodule.add_mem _ h.1 k.1, h.2.add k.2⟩
  smul_mem' c _ h := ⟨Submodule.smul_mem _ _ h.1, h.2.comp (c • ·)⟩

lemma coeffSpace.stable (w : coeffSpace n F p b) (g : AtPrime n F p) :
    translate (insertPrime g) w.val ∈ coeffSpace n F p b := by
  obtain ⟨⟨f,C,h⟩,lc⟩ := w.prop
  refine ⟨⟨fun k hk => ?_, C, fun x => h _⟩, ?_⟩
  · rw [← translate_mul, ← (insertPrime_commute _ hk.2).eq, translate_mul, f k hk]
  · simpa only [Function.comp_def, Pi.mul_apply, map_mul, translate_mul] using
      lc.comp_continuous (continuous_id'.mul continuous_const (g := fun _ => g))

end

variable (l : Atlas F p n) (b : ℕ)

def message : l.J →* Module.End ℂ (coeffSpace n F p b) where
  toFun j :=
    { toFun := fun w => ⟨_, coeffSpace.stable w (l.rise.symm j)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := LinearMap.ext fun w => Subtype.ext (by
    change translate (insertPrime (l.rise.symm 1)) w.val = w.val
    rw [map_one, map_one, translate_one])
  map_mul' i j := LinearMap.ext fun w => Subtype.ext (by
    change translate (insertPrime (l.rise.symm (i * j))) w.val = _
    rw [map_mul, map_mul, translate_mul]
    rfl)

lemma message_at (j : l.J) (w : coeffSpace n F p b) :
    (message l b j w).val = translate (insertPrime (l.rise.symm j)) w.val := rfl

lemma message_lc (w : coeffSpace n F p b) : IsLocallyConstant (fun j => message l b j w) := by
  have h := w.prop.2.comp_continuous l.rise.symm.continuous
  rw [IsLocallyConstant.iff_eventually_eq] at *
  exact fun j => (h j).mono fun _ e => Subtype.ext e

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic
