module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.DeligneAction
import OAI.NumberTheory.Transcendence.Groups.Hodge.Strict

/-!
# Triangularity criterion for weights and the mixed Hodge property

Use a max-weight argument: a color forbidden among the leading
colors must be absent altogether unless it can lie strictly below
an allowed one. In particular, if the complex conjugate of the Hodge
torus action differs from it in a constrained way (only adding
colors strictly lower on both indices) after interchanging the two
cocharacters, the color decomposition produces opposed filtrations
and is exactly the Deligne splitting. The latter uses
`OAI.NumberTheory.Transcendence.Groups.Hodge.Split`.

-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix DirectSum

attribute [local instance 100] LieRing.ofAssociativeRing

namespace DeligneAction

variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable (s : DeligneAction V)

/-- Strictly lower in both colors. -/
def below (i j : HodgeIndex) : Prop := i.1 < j.1 ∧ i.2 < j.2

def Dims (f : Module.End ℂ V) : Prop :=
  ∀ (j : HodgeIndex) (v : V), v ∈ s.piece j →
    f v ∈ part s.piece (fun k => below k j)

variable [FiniteDimensional ℂ V]

/-- Eigenvector for a perturbed action: supported at the character
and below. -/
lemma perturbed (i : HodgeIndex) (x : V)
    (hp : ∀ t, ∃ f : Module.End ℂ V, s.Dims f ∧
      s.act t (f x + x) = char i.1 i.2 t • x) :
    x ∈ s.piece i ⊔ part s.piece (fun k => below k i) := by
  rw [← DirectSum.part_eq s.piece i, part_sup, s.internal.mem_part]
  intro j hj
  by_contra hj'
  let bad := {k | ¬ (k = i ∨ below k i) ∧ s.proj k x ≠ 0}
  have hb : bad.Finite := s.finite.subset fun k hk =>
    (Submodule.ne_bot_iff _).mpr ⟨_, s.internal.proj_mem k x, hk.2⟩
  obtain ⟨k,⟨hk,hne⟩,hkmax⟩ := bad.exists_max_image (fun k => k.1+k.2) hb ⟨j,hj,hj'⟩
  have hx : x ∈ part s.piece (fun l => ¬ below k l) := by
    rw [s.internal.mem_part]
    intro l hl
    have hkl : below k l := not_not.mp hl
    by_contra hl'
    have : l.1+l.2 ≤ k.1+k.2 := hkmax l ⟨by
        rintro (rfl | hli)
        · exact hk (.inr hkl)
        · exact hk (.inr ⟨hkl.1.trans hli.1, hkl.2.trans hli.2⟩),
      hl'⟩
    exact (add_lt_add hkl.1 hkl.2).not_ge this
  refine hk (.inl (color_injective (MonoidHom.ext fun t => Units.ext ?_)))
  obtain ⟨f,hf,he⟩ := hp t
  have z : s.proj k (f x) = 0 :=
    part_induction hx
      (fun l hl v hv => s.internal.proj_eq_zero_of_mem_part (hf l v hv) hl)
      (by simp) (fun _ _ ha hb => by rw [map_add, map_add, ha, hb, zero_add])
  apply smul_left_injective ℂ hne
  dsimp only
  rw [color_val, color_val, ← map_smul _ (char i.1 i.2 t), ← he, s.proj_act, map_add, z, zero_add]

/-- An involution respecting the Hodge action up to triangular error. -/
structure Mirror (c : V →ₗ⋆[ℂ] V) : Prop where
  invol : Function.Involutive c
  compat (t) : ∃ f, s.Dims f ∧
    ∀ v, s.act t (f (c v) + c v) = c (s.act (twist cc t.swap) v)

namespace Mirror
variable {s}
variable {c : V →ₗ⋆[ℂ] V} (h : s.Mirror c)
include h

lemma map_le (i : HodgeIndex) :
    (s.piece i).map c ≤ s.piece i.swap ⊔ part s.piece (fun k => below k i.swap) := by
  rintro _ ⟨x,hx,rfl⟩
  refine s.perturbed _ _ (fun t => ?_)
  obtain ⟨f,hf,he⟩ := h.compat t
  refine ⟨f,hf,?_⟩
  rw [he,s.mem_piece.mp hx _, c.map_smulₛₗ]
  congr 1
  simp only [char, Prod.fst_swap, Prod.snd_swap]
  change star ((star (t.2 : ℂ)) ^ _ * (star (t.1 : ℂ)) ^ _) = _
  simp [mul_comm]

lemma map_W (n : ℤ) : (s.W n).map c = s.W n := by
  have le : (s.W n).map c ≤ s.W n := by
    unfold W
    rw [map_part]
    refine part_le fun i hi => (h.map_le i).trans (sup_le ?_ ?_)
    · exact le_part _ _ (by simpa [add_comm] using hi)
    · refine part_mono _ (fun k hk => ?_)
      have := add_lt_add hk.1 hk.2
      dsimp at this
      omega
  exact le_antisymm le fun _ hx => ⟨_,le ⟨_,hx,rfl⟩,h.invol _⟩

lemma splits :
    BiSplits s.W (fun p => (s.F p).map c) (fun i => (s.piece i).map c) := by
  simpa only [h.map_W] using
    s.splits.map h.invol.surjective (by
      rw [LinearMap.ker_eq_bot.mpr h.invol.injective]
      exact GradedSub.bot _)

lemma map_le_weight (p q : ℤ) :
    (s.piece (p,q)).map c ≤ s.piece (q,p) ⊔ s.W (p+q-1) :=
  (h.map_le _).trans (sup_le_sup le_rfl (part_mono _ (fun k hk => by
    have := add_lt_add hk.1 hk.2
    dsimp at this
    omega)))

lemma opposed :
    IsOpposed s.W s.F (fun p => (s.F p).map c) := by
  apply s.splits.opposed h.splits
  apply BiAligned.of_le
  · rintro _ p q rfl x hx
    have hy := Submodule.map_mono (f := c) (h.map_le_weight p q)
      (show x ∈ _ from ⟨_,⟨_,hx,rfl⟩,h.invol _⟩)
    rwa [Submodule.map_sup,h.map_W] at hy
  · rintro _ p q rfl
    exact h.map_le_weight ..

lemma deligne :
    delignePiece s.W s.F (fun p => (s.F p).map c) = s.piece := by
  refine (h.opposed.unique (J := fun i => (s.piece i).map c) s.exhaust
    (fun i => le_inf (s.splits.le_W i) (s.splits.le_F i))
    (fun i => le_inf (h.splits.le_W i) (h.splits.le_F i)) ?_).symm
  intro p q x hx
  have hy := Submodule.map_mono (f := c) (h.map_le (p,q))
    (show x ∈ _ from ⟨_,⟨_,hx,rfl⟩,h.invol _⟩)
  rw [Submodule.map_sup,map_part] at hy
  exact hy
