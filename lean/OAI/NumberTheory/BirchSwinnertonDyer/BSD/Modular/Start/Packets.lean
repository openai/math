module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Vectors
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Realize
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Start.PacketsImpl.PacketsImpl

/-!
# Semisimplicity and spectral support

The eigenpacket theorems transfer operations on a divisible subgroup
to vectors in characteristic zero, while still allowing pointwise
torsion tests on such vectors:

- `packets` is the spanning/induction principle.
- `support` is finite polynomial support; the converse `Occurs.eval_zero`
  also holds.
- `support_select` further localizes to the image of a selector.

We also give finite-dimensionality, spanning and packet trace finiteness
directly on `V`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular

namespace Start

open Auto Common B Filter Topology

variable {p q : Nat.Primes} (X : Start p)

theorem finite_v (W : Submodule (Cp p) X.V) (K : Level)
    (hK : ∀ x ∈ W, Fixed K x) :
    Module.Finite (Cp p) W := by
  exact PacketsImpl.finite_v X W K hK

theorem span_packets (W : Submodule (Cp p) X.V) (K : Level)
    (hK : ∀ x ∈ W, Fixed K x) (ht : ∀ g, ∀ x ∈ W, X.vt g x ∈ W) :
    W ≤ Submodule.span (Cp p) {x ∈ W | x ≠ 0 ∧ ∃ ρ, X.Lift ρ ∧ X.Eigen ρ x} := by
  exact PacketsImpl.span_packets hK ht

theorem Occurs.finite_tr {X : Start p} {S : Set X.H} {ρ : GRep Gℚ (Cp p)}
    (h : X.Occurs S ρ) :
    Module.Finite ℤ_[p] (Algebra.adjoin ℤ_[p] (Set.range ρ.tr)) := by
  obtain ⟨-,x,hx,he,-⟩ := h
  exact Spectral.finite_coeff hx _ (fun g => ⟨X.t g, fun u => by rw [← he, vt_apply]⟩)


variable (S : AddSubgroup X.H) (K : Level) (hK : ∀ x ∈ S, Fixed K x)
  (hd : ∀ x ∈ S, ∃ y ∈ S, p.val • y = x)
  (ht : ∀ g, ∀ x ∈ S, X.t g x ∈ S)

include hK hd

/-- Every element is hit by pointwise evaluation from char zero. -/
theorem hits (x : X.H) (hx : x ∈ S) :
    ∃ y : X.V, (∀ u, y u ∈ S) ∧ ∃ u, y u = x :=
  Spectral.hits S K hK X.primary hd x hx

include ht

/-- A finite list of eigenpackets spans by evaluation. -/
theorem packets_finite :
    ∃ Z : Finset (GRep Gℚ (Cp p)),
      (∀ ρ ∈ Z, X.Occurs S ρ) ∧
      ∀ P : X.H → Prop, P 0 → (∀ a ∈ S, ∀ b ∈ S, P a → P b → P (a+b)) →
        (∀ ρ ∈ Z, ∀ x : X.V, x ≠ 0 → X.Eigen ρ x → (∀ u, x u ∈ S) → ∀ u, P (x u)) →
        ∀ x ∈ S, P x := by
  let W := Spectral.onGroup S
  have hWK : ∀ x ∈ W, Fixed K x :=
    fun _ hx => Spectral.fixed_iff _ |>.mpr (fun u => hK _ (hx u))
  let A := {x ∈ W | x ≠ (0:X.V) ∧ ∃ ρ, X.Lift ρ ∧ X.Eigen ρ x}
  have hw : W = Submodule.span (Cp p) A := le_antisymm
    (X.span_packets W K hWK (fun g _ hx u => ht g _ (hx u)))
    (Submodule.span_le.mpr fun _ h => h.1)
  have fg := Module.Finite.iff_fg.mp (X.finite_v W K hWK)
  rw [hw, Submodule.fg_span_iff_fg_span_finset_subset] at fg
  obtain ⟨s,hs,hs'⟩ := fg
  choose ρ hl he using fun x : s => (hs x.property).2.2
  refine ⟨(Set.finite_range ρ).toFinset, ?_, ?_⟩
  · intro r hr
    obtain ⟨x,rfl⟩ := (Set.Finite.mem_toFinset _).mp hr
    exact ⟨hl x,x,(hs x.property).2.1,he x,(hs x.property).1⟩
  · intro P h₀ hadd hb
    let W' : Submodule (Cp p) X.V :=
      { carrier := {x ∈ W | ∀ u, P (x u)}
        zero_mem' := ⟨W.zero_mem, fun _ => h₀⟩
        add_mem' := fun hx hy => ⟨W.add_mem hx.1 hy.1,
          fun u => hadd _ (hx.1 u) _ (hy.1 u) (hx.2 u) (hy.2 u)⟩
        smul_mem' := fun _ _ hx => ⟨W.smul_mem _ hx.1, fun _ => hx.2 _⟩ }
    have h : W ≤ W' := by
      refine hw.le.trans (hs'.le.trans (Submodule.span_le.mpr fun x hx => ?_))
      exact ⟨(hs hx).1, hb _ ((Set.Finite.mem_toFinset _).mpr (Set.mem_range_self _))
        _ (hs hx).2.1 (he ⟨x,hx⟩) (hs hx).1⟩
    intro x hx
    obtain ⟨y,hy,u,rfl⟩ := X.hits S K hK hd x hx
    exact (h (show y ∈ W from hy)).2 u

/-- Induction on eigenpackets. -/
theorem packets (P : X.H → Prop) (zero : P 0)
    (add : ∀ a ∈ S, ∀ b ∈ S, P a → P b → P (a+b))
    (eigen : ∀ ρ, X.Lift ρ → ∀ x : X.V, x ≠ 0 → X.Eigen ρ x →
      (∀ u, x u ∈ S) → ∀ u, P (x u)) :
    ∀ x ∈ S, P x := by
  obtain ⟨Z,hZ,ind⟩ := X.packets_finite S K hK hd ht
  exact ind P zero add (fun ρ hr => eigen ρ (hZ ρ hr).lift)

/-- Finite polynomial support. -/
theorem support :
    ∃ Z : Finset (GRep Gℚ (Cp p)),
      (∀ ρ ∈ Z, X.Occurs S ρ) ∧
      ∀ P : Expr p Gℚ, (∀ ρ ∈ Z, P.eval ρ.tr = 0) → ∀ x ∈ S, P.op X.t x = 0 := by
  obtain ⟨Z,hZ,ind⟩ := X.packets_finite S K hK hd ht
  refine ⟨Z,hZ, fun P hv => ind _ (map_zero _) ?_ ?_⟩
  · intro a _ b _ ha hb
    rw [map_add, ha, hb, add_zero]
  · intro ρ hr x _ he _ u
    rw [← op_apply, he.op, hv ρ hr, zero_smul, Spectral.zero_apply]

/-- Select part of the support. -/
theorem support_select (F : Expr p Gℚ) :
    ∃ Z : Finset (GRep Gℚ (Cp p)),
      (∀ ρ ∈ Z, X.Occurs S ρ ∧ F.eval ρ.tr ≠ 0) ∧
      ∀ P : Expr p Gℚ, (∀ ρ ∈ Z, P.eval ρ.tr = 0) →
        ∀ x ∈ S, P.op X.t (F.op X.t x) = 0 := by
  classical
  obtain ⟨Z,hZ,supp⟩ := X.support S K hK hd ht
  refine ⟨Z.filter (fun ρ => F.eval ρ.tr ≠ 0), ?_, ?_⟩
  · intro ρ hr
    obtain ⟨h,h'⟩ := Finset.mem_filter.mp hr
    exact ⟨hZ ρ h,h'⟩
  · intro P hp x hx
    rw [← end_mul_apply, ← Expr.op_mul]
    refine supp (P*F) (fun ρ hr => ?_) _ hx
    rw [Expr.eval_mul, mul_eq_zero]
    exact or_iff_not_imp_right.mpr fun h => hp ρ (Finset.mem_filter.mpr ⟨hr,h⟩)

/-- A lit vector gives a lit eigenpacket. -/
theorem exists_occurs (F : Expr p Gℚ) {x : X.H} (hx : x ∈ S) (hne : F.op X.t x ≠ 0) :
    ∃ ρ, X.Occurs S ρ ∧ F.eval ρ.tr ≠ 0 := by
  obtain ⟨Z,hZ,supp⟩ := X.support S K hK hd ht
  by_contra! h
  exact hne (supp F (fun ρ hr => h ρ (hZ ρ hr)) x hx)

end Start
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular
