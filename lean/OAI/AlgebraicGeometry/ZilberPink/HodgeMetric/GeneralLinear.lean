module

public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.Exponential
public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.ExactOrbit

/-!
# General linear correspondences
-/

public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.HodgeMetric

namespace GermGeometry

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Matrix
open scoped Matrix.Norms.Elementwise

open Nonstandard

section
variable [M : World] [Arith M] {i : Ix}

abbrev Gc (i : Ix) := ★ (GL i ℂ)

structure GR (R : Link) (A B : Gc i) : Prop where
  val : MR R ☆A.val ☆B.val
  back : MR R ☆(A⁻¹.val) ☆(B⁻¹.val)
end

lemma g_mul : ∀ᵂ M, ∀ {i : Ix} [Finite i.E] {R : Link}, EntryCorrespondence R →
    ∀ {A B C D : Gc i}, GR R A B → GR R C D → GR R ☆(A*C) ☆(B*D) := by
  eventually M =>
  intro i _ R r A B C D h g
  constructor
  · exact byEnds (‡m_mul r h.val g.val)
  · exact byEnds (‡m_mul r g.back h.back)

lemma g_inv : ∀ᵂ M, ∀ {i : Ix} {R : Link} {A B : Gc i},
    GR R A B → GR R ☆(A⁻¹) ☆(B⁻¹) := by
  eventually M =>
  intro i R A B h
  exact ⟨byEnds h.back,byEnds h.val⟩

lemma g_conj : ∀ᵂ M, ∀ {i : Ix} {R : Link}, EntryCorrespondence R →
    ∀ {A B : Gc i}, GR R A B → GR R
      ☆(GeneralLinearGroup.map (starRingEnd ℂ) A) ☆(GeneralLinearGroup.map (starRingEnd ℂ) B) := by
  eventually M =>
  intro i R r A B h
  exact ⟨fun a b => byEnds (r.conj (h.val a b)), fun a b => byEnds (r.conj (h.back a b))⟩

private lemma s_exp : ∀ᵂ M, ∀ {i : Ix} [Finite i.E] {R : Link}, EntryCorrespondence R →
    ∀ {N : Mc i}, MR R N N → ☆(IsNilpotent N) → ∀ {x y : ★ ℂ}, R x y →
      MR R ☆(NormedSpace.exp (x • N)) ☆(NormedSpace.exp (y • N)) := by
  eventually M =>
  intro i _ R r N h n x y g
  have t : ∀ z : ★ ℂ, ☆(IsNilpotent (z • N)) := by transfer [n]; intro z; exact n.smul _
  refine byEnds (‡m_exp r (‡m_smul r g h) ?_ ?_)
  all_goals transfer [t]; exact t _

theorem g_line : ∀ᵂ M, ∀ {i : Ix} [Finite i.E] {R : Link}, EntryCorrespondence R → R cI cI →
    ∀ {N : Mc i}, MR R N N → ☆(IsNilpotent N) → ∀ {x y : ★ ℝ}, R x y →
      ∀ {A B : Gc i}, GR R A B → GR R ☆(line N A x) ☆(line N B y) := by
  eventually M =>
  intro i _ R r j N h n x y g A B m
  have s : GR R ☆(shift N x) ☆(shift N y) := by
    have u := r.ties g j
    constructor
    · exact byEnds (‡s_exp r h n u)
    · refine byEnds (‡s_exp r h n (r.neg u)) ?_
      transfer
      constructor <;> rw [neg_smul,Matrix.exp_neg,shift] <;> simp
  exact byEnds (‡g_mul r s m)

open OAI.NumberTheory.Transcendence.MumfordTate.Spec

lemma three : ∀ᵂ M, ∀ {R : Link}, EntryCorrespondence R → ∀ {z : ★ ℂ},
    ☆(z = 0 ∨ z = 1 ∨ z = -1) → R z z := by
  eventually M =>
  intro R r z t
  have s : z = 0 ∨ z = 1 ∨ z = -1 := by transfer [t]; exact t
  rcases s with rfl|rfl|rfl
  · exact r.zero
  · exact r.one
  · exact r.neg r.one

lemma m_gram : ∀ᵂ M, ∀ {i : Ix} [Finite i.E] {R : Link}, EntryCorrespondence R →
    ∀ {P : ★ (Pairing i)}, MR R ☆P.Q ☆P.Q →
      ∀ {A B : Gc i}, GR R A B → ∀ d : ★ (i → ℤ), ∀ j : ★ ℤ,
        MR R ☆((harp d A).gram P j) ☆((harp d B).gram P j) := by
  eventually M =>
  intro i _ R r P p A B h d j
  have t : MR R ☆(comb d j) ☆(comb d j) := by
    intro a b
    apply ‡three r
    transfer
    rw [comb,diagonal_apply]
    split_ifs <;> simp
  have u := ‡m_mul r h.val t
  have v := ‡m_sub r (‡m_one r) t
  exact byEnds (‡m_add r.toStrand
    (‡m_mul r (‡m_mul r (‡m_adj r u) p) u)
    (‡m_mul r (‡m_adj r v) v))

end GermGeometry
end OAI.AlgebraicGeometry.ZilberPink.HodgeMetric
