module

public import OAI.NumberTheory.BSD.C05.GeoMark.Generators
import OAI.NumberTheory.BSD.C04.Herm.Order
import OAI.NumberTheory.BSD.C05.TensorWall.Basic
import OAI.NumberTheory.BSD.C04.Herm.Reindex
import OAI.NumberTheory.BSD.C04.Herm.Block

/-!
# Coefficient object realization

Apply single-layer lemmas along the level filter to get an approach
to the auxiliary marked tensor wall. The coefficients will be taken
from the input tensor wall.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage Filter
open scoped Topology

namespace OAI.NumberTheory.BSD.C05.GeoMark

variable {C : Stage} [C.Tensor] {M : MarkAlg}

structure Setup (C : Stage) [C.Tensor] (M : MarkAlg) where
  c : Color
  k : C.KLin Kalg
  d : ℕ → VModel M
  good : VModel.Good c d
  b : ℕ → Coeff C
  vol (n : ℕ) (ι : Type) [Finite ι] :
    ((b n).B ι).vol = ((scale n : ℝ) ^ Nat.card ι)⁻¹

namespace Setup
variable (s : Setup C M)

def L (n : ℕ) : Layer C M :=
  ⟨s.c,s.d n,s.b n,s.k⟩

def frame (n : ℕ) := (s.L n).frame

def mark (n : ℕ) : (s.frame n).Mark M := (s.L n).mark

section
variable {ι κ : Type} [Finite ι] [Finite κ]
  {A : Herm ι ℚ} {B : Herm κ ℚ}

theorem inside (A : Herm ι ℚ) :
    ∀ᶠ n in atTop, (s.L n).In A := s.good.inside _

theorem shift {e : ι ≃ κ} (h : A.reindex e = B) :
    ∀ᶠ n in atTop, (s.L n).Shift e A B := h ▸ s.good.reindex e A

theorem pair {S : Herm (ι ⊕ κ) ℚ} (h : A.block B = S) :
    ∀ᶠ n in atTop, (s.L n).Pair A B S := h ▸ s.good.join A B

theorem wall {p : WallPos ι ℚ} {D : Herm ι ℚ} (h : A + p.weight = D) :
    ∀ᶠ n in atTop, (s.d n).Map ((s.d n).wall p) A D := h ▸ s.good.wall_map p A

theorem read {a : M.Lbl ι} {D : Herm ι ℚ} (h : A + a.wt.cast ℚ = D) :
    ∀ᶠ n in atTop, (s.d n).Map ((s.d n).read a) A D := by
  rw [Herm.cast_self] at h
  exact h ▸ s.good.read_map a A

theorem tendsto (A : Herm ι ℚ) :
    Tendsto (fun n => ((s.frame n).obj A).vol) atTop (𝓝 (algebraMap ℚ ℝ A.delta)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [s.good.vol A] with n h
  change (A.delta:ℝ) = ((s.L n).obj A).vol
  rw [Layer.vol]
  unfold L
  simp only [s.vol]
  have he : (Module.finrank Kalg ((s.d n).V A) : ℝ) =
      (scale n : ℝ) ^ Nat.card ι * (A.delta:ℝ) := by exact_mod_cast h
  have hp : (0 : ℝ) < scale n := by exact_mod_cast scale_pos n
  rw [he,mul_comm _ (A.delta:ℝ),mul_assoc,mul_inv_cancel₀ (by positivity),mul_one]

end

variable {l : Filter ℕ} (hl : l ≤ atTop)
include hl

private theorem shrink {P : ℕ → Prop} (h : ∀ᶠ n in atTop, P n) :
    ∀ᶠ n in l, P n := h.filter_mono hl

theorem triangle : TensorWall.ApproxTriangle l s.frame := by
  intro j u v hu hu' hv hv'
  apply shrink hl
  filter_upwards [s.good.triangle j u v hu hu' hv hv'] with n h
  simp only [Thick.cast_self]
  exact ⟨(s.L n).triangle h.1, (s.L n).triangle h.2⟩

theorem marked : TensorWall.MarkApproach l s.frame s.k.toScalars s.mark := by
  constructor
  · intro ι _ A
    exact .of_forall fun n => (s.L n).act_one A ((s.d n).read_one ι)
  · intro ι _ a b A B D hb ha
    apply shrink hl
    filter_upwards [s.read hb] with n h
    exact (s.L n).act_mul D ((s.d n).read_mul a b) h
  · intro ι _ a b d h A B ha
    exact .of_forall fun n => (s.L n).act_add A B ((s.d n).read_add h)
  · intro ι _ r A
    exact .of_forall fun n => (s.L n).act_scalar A ((s.d n).read_scalar ι r)
  · intro ι _ a p A B A' B' ha hb hp
    apply shrink hl
    filter_upwards [s.read ha,s.wall hp] with n h h'
    exact (s.L n).act_comm B' h h'
  · intro ι _ a b h A ha
    apply shrink hl
    erw [Herm.cast_self a.wt,Herm.cast_self b.wt] at ha
    filter_upwards [s.good.read_cover h A ha] with n h
    unfold TensorWall.Frame.Mark.image
    erw [Herm.cast_self a.wt,Herm.cast_self b.wt]
    exact (s.L n).cover h
  · intro ι κ _ _ e a A A' B B' he _ ha
    apply shrink hl
    filter_upwards [s.shift he, s.read ha,s.good.read_pad a e.toEmbedding] with n hr hm hp
    exact (s.L n).re_nat B' hr hm hp
  · intro ι κ _ _ a b A A' B B' S S' h _ ha hb
    apply shrink hl
    filter_upwards [s.pair h,s.read ha,s.read hb,s.good.read_pair a b] with n hj h₁ h₂ hp
    exact (s.L n).join_nat S' hj h₁ h₂ hp

theorem approach : TensorWall.Approach l s.frame := by
  constructor
  · intro ι _ A; exact (s.tendsto A).mono_left hl
  · intro ι _ A; apply shrink hl
    filter_upwards [s.good.wall_zero ι] with n h
    exact (s.L n).act_one A h
  · intro ι _ p q A B D hq hp; apply shrink hl
    filter_upwards [s.wall hq,s.good.wall_add p q] with n h h'
    exact (s.L n).act_mul D h' h
  · intro ι _ a b h u v A ha; apply shrink hl
    filter_upwards [s.good.wall_cover h u v A ha] with n h
    exact (s.L n).cover h

  · intro ι _ A _; apply shrink hl
    filter_upwards [s.inside A] with n h
    exact (s.L n).re_refl h
  · intro ι κ μ _ _ _ e f A B D he _ _; apply shrink hl
    filter_upwards [s.shift he] with n h
    exact (s.L n).re_trans f D h
  · intro ι κ _ _ e p A A' B B' he _ ha; apply shrink hl
    filter_upwards [s.shift he,s.wall ha,s.good.wall_pad p e.toEmbedding] with n hr hm hp
    exact (s.L n).re_nat B' hr hm hp

  · intro ι κ _ _ p q A A' B B' S S' h _ ha hb; apply shrink hl
    filter_upwards [s.pair h,s.wall ha,s.wall hb,s.good.wall_pair p q] with n hj h₁ h₂ hp
    exact (s.L n).join_nat S' hj h₁ h₂ hp
  · intro ι κ ι' κ' _ _ _ _ e f A B S A' B' S' h _ ha hb _; apply shrink hl
    filter_upwards [s.pair h,s.shift ha,s.shift hb] with n hj he hf
    exact (s.L n).sumCongr S' hj he hf

  · intro ι κ σ _ _ _ A B E AB BE L T h₁ h₂ hL _ _; apply shrink hl
    filter_upwards [s.pair h₁,s.pair h₂,s.pair hL] with n h₁ h₂ hL
    exact (s.L n).assoc T h₁ h₂ hL
  · intro ι κ _ _ A B S T h _ _; apply shrink hl
    filter_upwards [s.pair h] with n h
    exact (s.L n).braid T h
  · intro ι _ A S h _; apply shrink hl
    filter_upwards [s.pair h,s.good.one,s.inside A] with n h h1 ha
    exact (s.L n).unitLeft h h1 ha
  · intro ι _ A S h _; apply shrink hl
    filter_upwards [s.pair h,s.good.one,s.inside A] with n h h1 ha
    exact (s.L n).unitRight h h1 ha

  · rintro ι κ _ _ A B S rfl ha hb; apply shrink hl
    filter_upwards [s.good.kunneth ha hb] with n h
    exact (s.L n).join_surjective h
  · apply shrink hl
    have hd : (0 : Herm Empty ℚ).delta = 1 := by
      rw [show (0 : Herm Empty ℚ) = 1 from Subsingleton.elim .., Herm.delta_one]
    filter_upwards [s.good.one_span hd] with n h
    exact (s.L n).one_surjective h

end Setup
/-! ### Coherent coefficients -/

namespace Coeff
open ShaFiniteness.Stage.Obj
variable {ι κ : Type}

def thin (n : ℕ) (ι : Type) : Herm ι ℚ :=
  (scale n)⁻¹ • 1

theorem reindex (n : ℕ) (e : ι ≃ κ) : (thin n ι).reindex e = thin n κ := by
  rw [thin,Herm.reindex_smul,Herm.reindex_one,thin]

theorem block (n : ℕ) (ι κ : Type) :
    (thin n ι).block (thin n κ) = thin n (ι ⊕ κ) := by
  rw [thin,thin, ← Herm.smul_block,Herm.block_one,thin]

variable (Y : TensorWall ℚ C)

theorem thin_vol (n : ℕ) (ι : Type) [Finite ι] :
    (Y.obj (thin n ι)).vol = ((scale n : ℝ) ^ Nat.card ι)⁻¹ := by
  rw [Y.vol,thin,Herm.delta_smul (inv_pos.mpr (scale_pos n)).le,Herm.delta_one,
    mul_one,map_pow,map_inv₀,inv_pow]
  rfl

include Y in
theorem exists_of_wall (n : ℕ) :
    ∃ b : Coeff C, ∀ (ι : Type) [Finite ι],
      (b.B ι).vol = ((scale n : ℝ) ^ Nat.card ι)⁻¹ := by
  exact ⟨{
    B := fun ι _ => Y.obj (thin n ι)
    re := fun e => (Y.reindex e (reindex n e)).hom
    j := fun _ _ _ _ => (Y.join (block n _ _)).hom
    un := (Y.unitAt (thin n Empty)).symm.hom
    j_epi := fun _ _ _ _ => Iso.surjective _
    un_epi := Iso.surjective _
    refl := fun _ _ => Y.reindex_id _ (reindex n _)
    trans := fun e f => Y.reindex_trans e f (reindex n _) (reindex n _) (reindex n _)
    sumCongr := fun e f => Y.join_reindex e f (block n _ _) (block n _ _)
      (reindex n _) (reindex n _) (reindex n _)
    assoc := fun _ _ _ _ _ _ => Y.join_assoc (block n _ _) (block n _ _) (block n _ _)
      (block n _ _) (reindex n _)
    braid := fun _ _ _ _ => Y.join_braid (block n _ _) (block n _ _) (reindex n _)
    unitLeft := fun _ _ => Y.join_unitLeftAt (block n _ _) (reindex n _)
    unitRight := fun _ _ => Y.join_unitRightAt (block n _ _) (reindex n _)
  }, thin_vol Y n⟩

end Coeff

/-- Approach data for the marked wall in the given category.
The input wall is only used for coefficients. -/
theorem approaching (Y : TensorWall ℚ C) (k : C.KLin Kalg)
    {c : Color} {d : ℕ → VModel M} (good : VModel.Good c d)
    {l : Filter ℕ} (hl : l ≤ atTop) :
    ∃ (X : ℕ → TensorWall.Frame ℚ C) (m : ∀ n, (X n).Mark M),
      TensorWall.Approach l X ∧ TensorWall.ApproxTriangle l X ∧
        TensorWall.MarkApproach l X k.toScalars m := by
  choose b hb using Coeff.exists_of_wall Y
  let s : Setup C M := ⟨c,k,d,good,b,hb⟩
  exact ⟨s.frame,s.mark,s.approach hl,s.triangle hl,s.marked hl⟩

end OAI.NumberTheory.BSD.C05.GeoMark
