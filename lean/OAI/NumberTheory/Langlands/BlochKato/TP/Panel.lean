module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Orthogonal panels

Elementary real representation theory for choosing the marker lists.
We need Schur's lemma for invariant real quadratic seminorms.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Panel

open scoped RealInnerProductSpace
open Module Finset

variable {K V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def Stable (ρ : K → V →ₗ[ℝ] V) (P : Submodule ℝ V) : Prop :=
  ∀ (g : K) (x : V), x ∈ P → ρ g x ∈ P

structure Atom (ρ : K → V →ₗ[ℝ] V) (P : Submodule ℝ V) : Prop where
  ne : P ≠ ⊥
  stable : Stable ρ P
  minimal (S : Submodule ℝ V) : S ≠ ⊥ → Stable ρ S → S ≤ P → S = P

variable {ρ : K → V →ₗ[ℝ] V} [FiniteDimensional ℝ V]

private theorem atom_exists {P : Submodule ℝ V}
    (h : Stable ρ P) (ne : P ≠ ⊥) : ∃ Q ≤ P, Atom ρ Q := by
  classical
  have hex : ∃ n, ∃ Q ≤ P, Q ≠ ⊥ ∧ Stable ρ Q ∧ finrank ℝ Q = n :=
    ⟨_, P, le_rfl, ne, h, rfl⟩
  obtain ⟨Q, hQ, nz, hs, r⟩ := Nat.find_spec hex
  exact ⟨Q, hQ, nz, hs, fun S h0 h1 h2 =>
    Submodule.eq_of_le_of_finrank_le h2 (r ▸ Nat.find_min' hex ⟨S, h2.trans hQ, h0, h1, rfl⟩)⟩

structure Partition (ρ : K → V →ₗ[ℝ] V) (t : Finset (Submodule ℝ V)) : Prop where
  atom : ∀ P ∈ t, Atom ρ P
  orth : ∀ P ∈ t, ∀ Q ∈ t, P ≠ Q → P ≤ Qᗮ

private def cover (t : Finset (Submodule ℝ V)) := ⨆ P : t, P.val

omit [FiniteDimensional ℝ V] in
private theorem covered {t : Finset (Submodule ℝ V)} {P} (h : P ∈ t) : P ≤ cover t :=
  le_iSup (fun P : t => P.val) ⟨P, h⟩

/-- Orthogonal decomposition into irreducibles. -/
theorem partition_exists [Group K]
    (hi : ∀ g x y, ⟪ρ g x, y⟫ = ⟪x, ρ g⁻¹ y⟫) :
    ∃ t, Partition ρ t ∧ ⨆ P : t, P.val = ⊤ := by
  classical
  let D : Set (Submodule ℝ V) := {L | ∃ t, Partition ρ t ∧ cover t = L}
  obtain ⟨_, ⟨t, ht, rfl⟩, maximal⟩ := WellFounded.wellFounded_iff_has_min.mp wellFounded_gt D
    ⟨_, ∅, ⟨by simp, by simp⟩, rfl⟩
  refine ⟨t, ht, ?_⟩
  change cover t = ⊤
  by_contra ne
  have hs : Stable ρ (cover t)ᗮ := by
    intro g x hx
    rw [Submodule.mem_orthogonal'] at hx ⊢
    intro y hy
    rw [hi]
    apply hx
    refine Submodule.iSup_induction (fun P : t => P.val)
      (motive := fun y => ρ g⁻¹ y ∈ cover t) hy
      (fun P _ hy => covered P.property ((ht.atom _ P.property).stable g⁻¹ _ hy)) (by simp) ?_
    intro a b ha hb
    rw [map_add]
    exact (cover t).add_mem ha hb
  obtain ⟨P, hp, a⟩ := atom_exists hs (mt Submodule.orthogonal_eq_bot_iff.mp ne)
  have ht' : Partition ρ (insert P t) := by
    constructor
    · simpa only [forall_mem_insert] using And.intro a ht.atom
    · intro Q hQ R hR neq
      rcases mem_insert.mp hQ with rfl | q
      · have r := (mem_insert.mp hR).resolve_left (Ne.symm neq)
        exact hp.trans (Submodule.orthogonal_le <| covered r)
      rcases mem_insert.mp hR with rfl | r
      · exact fun x hx y hy => (Submodule.mem_orthogonal' _ _).mp (hp hy) _ (covered q hx)
      exact ht.orth _ q _ r neq
  apply maximal _ ⟨_, ht', rfl⟩
  apply lt_of_le_not_ge
  · exact iSup_le fun Q => covered (mem_insert_of_mem Q.property)
  · intro h
    have h' : P ≤ cover t := (covered (mem_insert_self P t)).trans h
    apply a.ne
    exact le_bot_iff.mp fun x hx => inner_self_eq_zero.mp <| hp hx _ (h' hx)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem Atom.schur {P : Submodule ℝ V} (a : Atom ρ P)
    (iso : ∀ g x, ‖ρ g x‖ = ‖x‖) {f : V →ₗ[ℝ] H}
    (hf : ∀ g x, ‖f (ρ g x)‖ = ‖f x‖)
    (e : P) (he : ‖e‖ = 1) {v : V} (hv : v ∈ P) :
    ‖f v‖ = ‖f e‖ * ‖v‖ := by
  -- Minimize on the unit sphere; the minimizing directions form a submodule.
  let φ (x : P) := ‖f x‖
  obtain ⟨m, hm, min⟩ := (isCompact_sphere (0 : P) 1).exists_isMinOn
    (f := φ) ⟨e, by simp [he]⟩
    ((f.comp P.subtype).continuous_of_finiteDimensional.norm.continuousOn)
  have one : ‖(m : V)‖ = 1 := by simpa using hm
  have ge (x : V) (hx : x ∈ P) : ‖f m‖ * ‖x‖ ≤ ‖f x‖ := by
    by_cases x0 : x = 0
    · simp [x0]
    have pos : 0 < ‖x‖ := norm_pos_iff.mpr x0
    let y : P := ⟨‖x‖⁻¹ • x, P.smul_mem _ hx⟩
    have le : φ m ≤ φ y := min (show y ∈ _ by
      simp only [Metric.mem_sphere, dist_zero_right]
      change ‖‖x‖⁻¹ • x‖ = 1
      simp [norm_smul, pos.ne'])
    change ‖f m‖ ≤ ‖f (‖x‖⁻¹ • x)‖ at le
    rw [map_smul, norm_smul] at le
    exact (le_div_iff₀ pos).mp (by simpa [div_eq_inv_mul] using le)
  let S : Submodule ℝ V :=
    { carrier := {x | x ∈ P ∧ ‖f x‖ = ‖f m‖ * ‖x‖}
      zero_mem' := ⟨P.zero_mem, by simp⟩
      add_mem' := by
        rintro x y ⟨hx, qx⟩ ⟨hy, qy⟩
        refine ⟨P.add_mem hx hy, ?_⟩
        apply le_antisymm _ (ge _ (P.add_mem hx hy))
        apply le_of_sq_le_sq _ (by positivity)
        have h := parallelogram_law_with_norm ℝ (f x) (f y)
        rw [← map_add, ← map_sub, qx, qy] at h
        linarith only [h, congrArg (‖f m‖ ^ 2 * ·) (parallelogram_law_with_norm ℝ x y),
          pow_le_pow_left₀ (by positivity) (ge _ (P.sub_mem hx hy)) 2]
      smul_mem' := by
        rintro r x ⟨hx, qx⟩
        exact ⟨P.smul_mem _ hx, by rw [map_smul, norm_smul, norm_smul, qx, mul_left_comm]⟩ }
  have nz : S ≠ ⊥ := by
    intro eq
    have m0 : (m : V) = 0 := (show S ≤ ⊥ from eq.le) ⟨m.property, by rw [one, mul_one]⟩
    simp [m0] at one
  have same : S = P := a.minimal S nz
    (fun g x hx => ⟨a.stable g x hx.1, by rw [hf, iso]; exact hx.2⟩) (fun _ hx => hx.1)
  have h : P ≤ S := same.ge
  have he' := (h e.property).2
  rw [he', show ‖(e : V)‖ = 1 from he, mul_one]
  exact (h hv).2

variable {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

/-- Allocate marker copies to panels given any finite dimensional family `F` of maps.
Typically `F` comes from intertwiners to an isometric representation.
For each panel the first marker across copies is orthonormal. -/
theorem allocate {t : Finset (Submodule ℝ V)} (ht : Partition ρ t)
    (hspan : ⨆ P : t, P.val = ⊤)
    (e : (P : t) → P.val) (he : ∀ P, ‖e P‖ = 1)
    (iso : ∀ g x, ‖ρ g x‖ = ‖x‖)
    (F : E →ₗ[ℝ] V →ₗ[ℝ] H) (inj : Function.Injective F)
    (hF : ∀ a g x, ‖F a (ρ g x)‖ = ‖F a x‖) :
    ∃ (c : t → ℕ) (pick : (P : t) → Fin (c P) → E),
      finrank ℝ E ≤ ∑ P, c P ∧
      (∀ P, Orthonormal ℝ (fun i => F (pick P i) (e P))) ∧
      ∀ (P : t) i x, x ∈ P.val → ‖F (pick P i) x‖ = ‖x‖ := by
  -- Joint evaluation on one vector in each panel detects a map in this space by Schur.
  let f (P : t) : E →ₗ[ℝ] H := F.flip (e P)
  let g : E →ₗ[ℝ] (P : t) → (f P).range :=
    LinearMap.pi fun P => (f P).rangeRestrict
  have hinj : Function.Injective g := by
    refine (injective_iff_map_eq_zero _).mpr ?_
    intro a ha
    apply inj
    rw [map_zero]
    have top : ⊤ ≤ (F a).ker := by
      rw [← hspan]
      refine iSup_le fun P x hx => LinearMap.mem_ker.mpr ?_
      have hf : F a (e P) = 0 := congrArg Subtype.val (congrFun ha P)
      rw [← norm_eq_zero, (ht.atom _ P.property).schur iso (hF a) (e P) (he P) hx,
        hf, norm_zero, zero_mul]
    ext x
    exact LinearMap.mem_ker.mp (top trivial)
  let b (P : t) := stdOrthonormalBasis ℝ (f P).range
  choose pick hp using fun P i => (b P i).property
  have ho (P : t) : Orthonormal ℝ (fun i => F (pick P i) (e P)) := by
    rw [show (fun i => F (pick P i) (e P)) = (fun i => (b P i).val) from funext (hp P)]
    rw [orthonormal_iff_ite]
    exact orthonormal_iff_ite.mp (b P).orthonormal
  refine ⟨_, pick, ?_, ho, fun P i x hx => ?_⟩
  · exact (LinearMap.finrank_le_finrank_of_injective hinj).trans (Module.finrank_pi_fintype ℝ).le
  · rw [(ht.atom _ P.property).schur iso (hF _) (e P) (he P) hx]
    exact (congrArg (· * ‖x‖) ((ho P).1 i)).trans (one_mul _)

end OAI.NumberTheory.Langlands.BlochKato.TP.Panel
