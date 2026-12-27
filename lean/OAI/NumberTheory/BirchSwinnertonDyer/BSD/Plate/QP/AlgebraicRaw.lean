module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.View
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Tangent
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Blade.Part
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.TangentBound
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Blade.Finite

/-!
# Raw fields of forms on schemes

Families of blades on vertical tangent spaces, at all complex points. Before
imposing any regularity conditions.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory AlgebraicGeometry Filter Topology
open BSD.Common

namespace BSD.Plate

open scoped BSD.Common.Analytic

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
variable {X Y Z : QP R}

namespace QP

/-- Raw field of differential forms. -/
abbrev Raw (X : QP R) :=
  ∀ x : X.space.All, Blade (X.space.Tangent x.pt)

variable (X)

/-- Bound on dimensions detected on all complex points. -/
def WithinDim (n : ℕ) : Prop :=
  ∀ x : X.space.All, Module.finrank ℂ (X.space.Tangent x.pt) ≤ n

variable {X} in
lemma Dim.within {n : ℕ} (h : X.Dim n) : X.WithinDim n :=
  fun x => (X.space.finrank_tangent n x.pt).le

lemma exists_withinDim : ∃ n, X.WithinDim n :=
  have ⟨n, hn⟩ := X.space.exists_bound_tangent
  ⟨n, fun x => hn x.pt⟩

variable {X} in
lemma WithinDim.bc {n : ℕ} (h : X.WithinDim n) (a : R →+* S) : (X.bc a).WithinDim n :=
  fun x => h (X.bcAll a x)

variable {X} in
lemma WithinDim.bound {n : ℕ} (h : X.WithinDim n) (x : X.space.All) :
    (Blade.total (E := X.space.Tangent x.pt)).Bound (Finset.Icc 0 (2 * n)) := by
  let := X.space.tangent_finite_local x.pt
  have := Module.Finite.trans (R := ℝ) (A := ℂ) (M := X.space.Tangent x.pt)
  apply Blade.total_bound
  rw [← Module.finrank_mul_finrank ℝ ℂ, Complex.finrank_real_complex]
  exact_mod_cast Nat.mul_le_mul_left 2 (h x)

def tint : Tint X.Raw :=
  Tint.pi (fun _ => Blade.total) (by
    obtain ⟨n, h⟩ := X.exists_withinDim
    exact ⟨_, h.bound⟩)

abbrev part (n : ℤ) : X.Raw →ₗ[ℂ] X.Raw := X.tint.part n

abbrev Deg (n : ℤ) (α : X.Raw) : Prop := X.tint.Deg n α

def odd : X.Raw →ₐ[ℂ] X.Raw :=
  AlgHom.pi fun x => Blade.odd.comp (Pi.evalAlgHom ℂ _ x)

def fn : (X.space.All → ℂ) →ₐ[ℂ] X.Raw :=
  AlgHom.pi fun x => (Algebra.ofId ℂ _).comp (Pi.evalAlgHom ℂ _ x)

lemma part_apply (n : ℤ) (α : X.Raw) (x) :
    X.part n α x = Blade.part n (α x) := rfl

lemma deg_iff {n : ℤ} {α : X.Raw} :
    X.Deg n α ↔ ∀ x, Blade.Deg n (α x) :=
  funext_iff

lemma odd_apply (α : X.Raw) (x) : X.odd α x = Blade.odd (α x) := rfl

lemma fn_apply (f : X.space.All → ℂ) (x) : X.fn f x = f x • 1 :=
  (Algebra.algebraMap_eq_smul_one (f x))

lemma deg_fn (f : X.space.All → ℂ) : X.Deg 0 (X.fn f) := by
  rw [deg_iff]
  intro x
  rw [fn_apply]
  exact Blade.deg_one.smul _

lemma fn_mul (f : X.space.All → ℂ) (α : X.Raw) :
    X.fn f * α = f • α := by
  funext x
  rw [Pi.mul_apply, fn_apply, smul_mul_assoc, one_mul]
  rfl

lemma mul_fn (f : X.space.All → ℂ) (α : X.Raw) :
    α * X.fn f = f • α := by
  funext x
  rw [Pi.mul_apply, fn_apply, mul_smul_comm, mul_one]
  rfl

variable {X} in
lemma WithinDim.tint_bound {n : ℕ} (h : X.WithinDim n) :
    X.tint.Bound (Finset.Icc 0 (2 * n)) :=
  fun _ hi _ => funext fun x => h.bound x _ hi _

lemma odd_part (n : ℤ) (α : X.Raw) :
    X.odd (X.part n α) = X.part n (X.odd α) :=
  funext fun _ => Blade.odd_part _ _

lemma odd_of_deg {n : ℤ} {α : X.Raw} (h : X.Deg n α) :
    X.odd α = (-1:ℂ)^n • α :=
  funext fun x => Blade.odd_of_deg ((X.deg_iff.mp h) x)

lemma odd_of_deg_one {α : X.Raw} (h : X.Deg 1 α) : X.odd α = -α := by
  rw [odd_of_deg _ h, zpow_one, neg_smul, one_smul]

lemma odd_fn (f : X.space.All → ℂ) : X.odd (X.fn f) = X.fn f := by
  rw [odd_of_deg _ (X.deg_fn f), zpow_zero, one_smul]

variable {X}

namespace Hom

variable (u : X ⟶ Y)

/-- Pullback of fields of forms. -/
def raw : Y.Raw →ₐ[ℂ] X.Raw :=
  AlgHom.pi fun x => (Blade.pull ((u.hom.tangent x.pt).restrictScalars ℝ)).comp
    (Pi.evalAlgHom ℂ _ (u.hom.allApp x))

lemma raw_apply (α : Y.Raw) (x : X.space.All) :
    u.raw α x = Blade.pull ((u.hom.tangent x.pt).restrictScalars ℝ) (α (u.hom.allApp x)) :=
  rfl

lemma id_raw (α : X.Raw) : Hom.raw (𝟙 X) α = α :=
  funext fun x => Blade.pull_id (α x)

lemma comp_raw (v : Y ⟶ Z) (α : Z.Raw) : (u ≫ v).raw α = u.raw (v.raw α) := by
  funext x
  exact (Blade.pull_pull ((u.hom.tangent x.pt).restrictScalars ℝ)
    ((v.hom.tangent (u.hom.allApp x).pt).restrictScalars ℝ)
    (α (v.hom.allApp (u.hom.allApp x)))).symm

lemma raw_part (n : ℤ) (α : Y.Raw) : u.raw (Y.part n α) = X.part n (u.raw α) :=
  funext fun _ => Blade.pull_part _ _ _

lemma raw_odd (α : Y.Raw) : u.raw (Y.odd α) = X.odd (u.raw α) :=
  funext fun _ => Blade.pull_odd _ _

lemma raw_fn (f : Y.space.All → ℂ) :
    u.raw (Y.fn f) = X.fn (f ∘ u.hom.allApp) := by
  funext x
  rw [raw_apply, fn_apply, fn_apply, Function.comp_apply, map_smul, map_one]

lemma raw_smul (f : Y.space.All → ℂ) (α : Y.Raw) :
    u.raw (f • α) = (f ∘ u.hom.allApp) • u.raw α := by
  rw [← fn_mul, map_mul, raw_fn, fn_mul]

end Hom

variable (X) (a : R →+* S)

/-- Base change of fields. -/
def rawBC : X.Raw →ₐ[ℂ] (X.bc a).Raw :=
  AlgHom.pi fun x => Pi.evalAlgHom ℂ _ (X.space.allProj a x)

lemma rawBC_apply (α : X.Raw) (x) :
    X.rawBC a α x = α (X.space.allProj a x) := rfl

lemma rawBC_id (α : X.Raw) : X.rawBC (.id R) α = α := rfl

lemma rawBC_comp (b : S →+* T) (α : X.Raw) :
    X.rawBC (b.comp a) α = (X.bc a).rawBC b (X.rawBC a α) := rfl

lemma rawBC_part (n : ℤ) (α : X.Raw) :
    X.rawBC a (X.part n α) = (X.bc a).part n (X.rawBC a α) := rfl

lemma rawBC_odd (α : X.Raw) :
    X.rawBC a (X.odd α) = (X.bc a).odd (X.rawBC a α) := rfl

lemma rawBC_fn (f : X.space.All → ℂ) :
    X.rawBC a (X.fn f) = (X.bc a).fn (f ∘ X.space.allProj a) := rfl

variable {X} in
lemma rawBC_raw (u : X ⟶ Y) (α : Y.Raw) :
    X.rawBC a (u.raw α) = (u.bc a).raw (Y.rawBC a α) := rfl

/-- Eventual equality of raw fields. -/
@[instance_reducible]
def Match (l : Filter X.space.All) (α β : X.Raw) : Prop :=
  ∀ᶠ x in l, α x = β x

namespace Match

variable {X} {l : Filter X.space.All} {α β γ δ : X.Raw}
  {f g : X.space.All → ℂ}

lemma eventual (h : X.Match l α β) : ∀ᶠ x in l, α x = β x := h

protected lemma rfl : X.Match l α α := Eventually.of_forall fun _ => rfl

lemma of_eq (h : α = β) : X.Match l α β := h ▸ Match.rfl

lemma refl (α : X.Raw) : X.Match l α α := Match.rfl

protected lemma symm (h : X.Match l α β) : X.Match l β α :=
  h.eventual.mono fun _ e => e.symm

protected lemma trans (h : X.Match l α β) (k : X.Match l β γ) : X.Match l α γ :=
  (h.eventual.and k).mono fun _ e => e.1.trans e.2

instance : Trans (X.Match l) (X.Match l) (X.Match l) := ⟨Match.trans⟩

lemma filter_mono {l'} (h : X.Match l α β) (hn : l' ≤ l) : X.Match l' α β :=
  h.eventual.filter_mono hn

lemma add (h : X.Match l α β) (k : X.Match l γ δ) : X.Match l (α + γ) (β + δ) :=
  (h.eventual.and k).mono fun _ e => congrArg₂ _ e.1 e.2

lemma mul (h : X.Match l α β) (k : X.Match l γ δ) : X.Match l (α * γ) (β * δ) :=
  (h.eventual.and k).mono fun _ e => congrArg₂ _ e.1 e.2

lemma neg (h : X.Match l α β) : X.Match l (-α) (-β) :=
  h.eventual.mono fun _ e => congrArg Neg.neg e

lemma sub (h : X.Match l α β) (k : X.Match l γ δ) : X.Match l (α - γ) (β - δ) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact h.add k.neg

lemma sub_zero : X.Match l (α - β) 0 ↔ X.Match l α β := by
  simp only [Match, Pi.sub_apply, Pi.zero_apply, sub_eq_zero]

lemma fn (h : f =ᶠ[l] g) : X.Match l (X.fn f) (X.fn g) :=
  h.mono fun x e => by rw [fn_apply, fn_apply, e]

lemma smul (h : X.Match l α β) (k : f =ᶠ[l] g) : X.Match l (f • α) (g • β) := by
  rw [← fn_mul, ← fn_mul]
  exact (fn k).mul h

lemma part (h : X.Match l α β) (n : ℤ) : X.Match l (X.part n α) (X.part n β) :=
  h.eventual.mono fun _ e => congrArg (Blade.part n) e

lemma odd (h : X.Match l α β) : X.Match l (X.odd α) (X.odd β) :=
  h.eventual.mono fun _ e => congrArg Blade.odd e

lemma sum {ι : Type*} {s : Finset ι} {a b : ι → X.Raw}
    (h : ∀ i ∈ s, X.Match l (a i) (b i)) :
    X.Match l (∑ i ∈ s, a i) (∑ i ∈ s, b i) := by
  filter_upwards [(eventually_all_finset s).mpr h] with x hx
  rw [Finset.sum_apply, Finset.sum_apply]
  exact Finset.sum_congr rfl hx

lemma raw {j : Filter Y.space.All} (h : X.Match l α β) (u : Y ⟶ X)
    (hu : Tendsto u.hom.allApp j l) :
    Y.Match j (u.raw α) (u.raw β) := by
  filter_upwards [hu.eventually h.eventual] with y hy
  rw [Hom.raw_apply, Hom.raw_apply, hy]

end Match
end QP
end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
