module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sato.Stack
public import OAI.NumberTheory.BirchSwinnertonDyer.CoeffBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Fields
import Mathlib.Algebra.Category.Grp.Injective

/-!
# Common action on integral tensors
-/

@[expose] public section
noncomputable section

/-! ## Descending the commutant to the integers -/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSDSpec.Trace.Sato
open BSD _root_.Matrix Matrix Filter Module
open scoped Kronecker Topology

def View.choose (p : Nat.Primes) : View :=
  ⟨p, (Plate.padic_emb p).some.toAlgebra⟩

def little : View := View.choose ⟨2, Nat.prime_two⟩

variable {G : Type} [Group G] [TopologicalSpace G]
  {n : Type} [Fintype n] [DecidableEq n]

def SoftCentre (V : Stack G n) (t : Matrix n n ℂ) : Prop :=
  ∀ᶠ g in 𝓝 1, (V little g).val * t = t * (V little g).val

def Spread (V : Stack G n) : Prop :=
  ∀ ⦃t : Matrix n n ℂ⦄, SoftCentre V t →
    ∀ L : ℂ →ₗ[ℚ] ℂ, SoftCentre V (t.map L)

def Abroad (V : Stack G n) : Prop :=
  ∀ ⦃t : Matrix n n ℤ⦄, SoftCentre V (t.castInt ℂ) →
    ∀ g : G, ∃ u : Matrix n n ℤ, ∀ c,
      (V c g).val * t.castInt ℂ = u.castInt ℂ * (V c g).val

end BSDSpec.Trace.Sato

/-! ## Spanning by integral tensors -/

namespace BSDSpec.Trace.Sato
open BSD _root_.Matrix Matrix Filter Module
open scoped Kronecker Topology

/-- Integral pieces of a vector of complex numbers. -/
theorem peel {ι : Type} [Finite ι] (x : ι → ℂ) :
    ∃ (d : ℕ) (a : Fin d → ℂ) (L : Fin d → ℂ →ₗ[ℚ] ℂ),
      (∀ k i, ∃ z : ℤ, L k (x i) = z) ∧
      ∀ i, x i = ∑ k, a k * L k (x i) := by
  let S := Submodule.span ℤ (Set.range x)
  have : Module.Finite ℤ S :=
    Module.Finite.iff_fg.mpr (Submodule.fg_span (Set.finite_range _))
  let b := Module.finBasis ℤ S
  let y i : S := ⟨x i, Submodule.subset_span ⟨i, rfl⟩⟩
  have : Injective ℤ ℂ := (Baer.of_divisible ℂ).injective
  have ext k : ∃ L : ℂ →ₗ[ℚ] ℂ, ∀ i, L (x i) = b.coord k (y i) := by
    obtain ⟨L, hL⟩ := Injective.out S.subtype S.subtype_injective
      ((Algebra.linearMap ℤ ℂ).comp (b.coord k))
    exact ⟨L.toAddMonoidHom.toRatLinearMap, fun i => hL (y i)⟩
  choose L h using ext
  refine ⟨_, fun k => b k, L, fun k i => ⟨_, h k i⟩, fun i => ?_⟩
  simp_rw [h]
  change (y i).val = _
  simpa only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, zsmul_eq_mul,
    Basis.coord_apply, mul_comm] using congrArg Subtype.val (b.sum_repr (y i)).symm

variable {G : Type} [Group G] [TopologicalSpace G]
  {n : Type} [Fintype n] [DecidableEq n]

def Whole (x : Matrix n n ℂ) : Prop := ∃ z : Matrix n n ℤ, x = z.castInt ℂ

def shore (V : Stack G n) : Submodule ℂ (Matrix n n ℂ) where
  carrier := {t | SoftCentre V t}
  add_mem' h k := (h.and k).mono fun _ ⟨h, k⟩ => by rw [mul_add, h, k, add_mul]
  zero_mem' := Eventually.of_forall fun _ => by rw [mul_zero, zero_mul]
  smul_mem' c _ h := h.mono fun _ h => by rw [Matrix.mul_smul, h, Matrix.smul_mul]

omit [DecidableEq n] in
theorem spanning (L : Submodule ℂ (Matrix n n ℂ))
    (s : ∀ x ∈ L, ∀ f : Module.End ℚ ℂ, x.map f ∈ L)
    {t} (ht : t ∈ L) :
    t ∈ Submodule.span ℂ {x | Whole x ∧ x ∈ L} := by
  obtain ⟨d, a, l, hint, e⟩ := peel (Function.uncurry t)
  have eq : t = ∑ k, a k • t.map (l k) := by
    ext i j
    simpa [Matrix.sum_apply] using e (i, j)
  rw [eq]
  refine Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  choose z hz using hint k
  exact ⟨⟨of fun i j => z (i, j), Matrix.ext fun i j => hz (i, j)⟩, s _ ht _⟩

private def surf (V : Stack G n) (c : View) : G →* End ℂ (Matrix n n ℂ) where
  toFun g :=
    { toFun := fun x => (V c g).val * x * (V c g)⁻¹.val
      map_add' := by intros; simp [mul_add, add_mul]
      map_smul' := by intros; simp }
  map_one' := by ext; simp
  map_mul' := by intros; ext; simp [Matrix.mul_assoc]

omit [TopologicalSpace G] in
private theorem sails (V : Stack G n) (c : View) (g x y) :
    surf V c g x = y ↔ (V c g).val * x = y * (V c g).val := by
  rw [← (V c g).isUnit.mul_left_inj (b := surf V c g x)]
  simp [surf]

/-- Space of locally fixed tensors, spanned by the lattice.
`nice` will impose commutation with Hodge rotations. -/
structure Fleet (V : Stack G n) (nice : Matrix n n ℂ → Prop) : Prop where
  abroad : Abroad V
  spread : Spread V
  good {t} (w : Whole t) : SoftCentre V t ↔ nice t

variable {V : Stack G n} {nice : Matrix n n ℂ → Prop}

theorem Fleet.span (h : Fleet V nice) {t} (ht : SoftCentre V t) :
    t ∈ Submodule.span ℂ {x | Whole x ∧ nice x} := by
  refine Submodule.span_mono ?_ (spanning (shore V) (fun _ hx => h.spread hx) ht)
  exact fun _ ⟨w, hx⟩ => ⟨w, (h.good w).mp hx⟩

private theorem tide (x : Matrix n n ℂ) :
    SoftCentre V x ↔ ∀ᶠ g in 𝓝 1, surf V little g x = x := by
  simp only [sails]
  rfl

/-- Common action on integral tensors. -/
theorem Fleet.action [IsTopologicalGroup G] (h : Fleet V nice) {t} (w : Whole t) (ht : nice t)
    (g : G) :
    ∃ u, Whole u ∧ nice u ∧ ∀ c, (V c g).val * t = u * (V c g).val := by
  let ρ := surf V little
  have stable : ∀ ⦃x⦄, SoftCentre V x → SoftCentre V (ρ g x) := by
    intro x hx
    have : Tendsto (fun k => g⁻¹ * k * g) (𝓝 1) (𝓝 1) := by
      simpa [ContinuousAt] using (show Continuous (fun k => g⁻¹ * k * g) from by fun_prop).continuousAt
        (x := 1)
    rw [tide] at hx ⊢
    filter_upwards [this.eventually hx] with k e
    apply_fun (ρ g) at e
    rw [← End.mul_apply, ← map_mul, ← mul_assoc, mul_inv_cancel_left, map_mul] at e
    exact e
  have soft := (h.good w).mpr ht
  obtain ⟨_, rfl⟩ := w
  obtain ⟨u, hu⟩ := h.abroad soft g
  have uw : Whole (u.castInt ℂ) := ⟨_, rfl⟩
  exact ⟨_, uw, (h.good uw).mp (((sails ..).mpr (hu little)) ▸ stable soft), hu⟩

theorem Fleet.common [IsTopologicalGroup G] (h : Fleet V nice) {t} (ht : SoftCentre V t)
    (g) (fix : (V little g).val * t = t * (V little g).val) (c) :
    (V c g).val * t = t * (V c g).val := by
  rw [← sails] at fix ⊢
  refine Eq.trans ?_ fix
  clear fix
  have span := h.span ht
  clear ht
  induction span using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨_, _, _, eq⟩ := h.action ht.1 ht.2 g
    simp only [← sails] at eq
    exact (eq c).trans (eq little).symm
  | zero => simp
  | add _ _ _ _ a b => rw [map_add, map_add, a, b]
  | smul _ _ _ a => rw [map_smul, map_smul, a]

end BSDSpec.Trace.Sato

end OAI.NumberTheory.BirchSwinnertonDyer
