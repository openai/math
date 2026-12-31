module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Model.Board

/-! Scale output assuming affine chart covers. -/

@[expose] public section

noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Model

open CategoryTheory NumberTheory.Langlands.AG Space QC


open Laurent Laurent.Grid

variable {K : Type} [Field K] {d n : ℕ} {w : W d n}
  (a : Die (high K w))

lemma spins : ∃! ρ, Torque a.f (v a) ρ := by
  cases n
  · exact torque_empty (cube0 ..)
  · exact (still a).torque

def spin := (spins a).choose

lemma turns : Torque a.f (v a) (spin a) := (spins a).choose_spec.1

lemma records : Reads a.f (spin a) (support w) := by
  cases n
  · have e : support w = ∅ := Set.eq_empty_iff_forall_notMem.mpr
      (by rintro _ ⟨i,_⟩; exact i.elim0)
    rw [e]; exact empty_reads (cube0 ..) (turns a).comm (turns a).val
  · exact ((still a).panel (turns a)).reads

lemma accurate : Function.Injective (Forms.map _ (records a).allows) := by
  cases n
  · exact reads_inj (cube0 K w a) cubic (records a) (turns a).val
  · exact ((still a).panel (turns a)).inject

lemma spin_face {m} (α : Δ m n) (b : Die (high K (w ∘ α))) (x) :
    spin a (b.res a ((skin K d).face (scene K d).π α w) x) = spin b x := by
  suffices (spin a).comp (b.res a ((skin K d).face (scene K d).π α w)) = spin b from
    DFunLike.congr_fun this x
  refine (spins b).unique ⟨fun k => ?_,fun l => ?_⟩ (turns b)
  · rw [RingHom.comp_apply,b.over,(turns a).comm]
  · rw [RingHom.comp_apply]
    unfold Die.res v
    have r : ((skin K d).face (scene K d).π α w).left ≫ (goal K (w ∘ α)).left =
        (goal K w).left :=
      congrArg (·.left) ((skin K d).face_land (scene K d).π α w)
    erw [coords_res,r]
    exact (turns a).val _

def tag (b : Die (low K w)) : Ticket w (gap K w) :=
  ⟨a,b,spin a,records a,accurate a⟩

def origin (K : Type) [Field K] {d : ℕ} (w : W d 0) : Die (low K w) :=
  ⟨{ A := K
     x := 𝟙 (spec K)
     iso := inferInstanceAs (IsIso (𝟙 (spec K))) }⟩

lemma tag_base {w : W d 0} (a : Die (high K w)) :
    (tag a (origin K w)).Base where
  bij := Function.bijective_id
  vanish l := ⟨v a l,(turns a).val l,
    (coords_res a.toPlot (origin K w).toPlot (goal K w).left (gap K w).left l).trans rfl⟩

variable {w : W d (n+1)} (a : Die (high K w)) (b : Die (low K w))

lemma reaches :
    ((stamp K d).ideal.pull (toB K w)).Defines (gap K w).left :=
  (exceptional K d).pull ((skin K d).fam.pull_isPullback (j K d) w).flip

def lens : (tag a b).Lens where
  t := v a (who w)
  tor := (turns a).val _
  regular := ((still a).panel (turns a)).regular
  cut := by
    change Forms.Cut a.f (b.base (low K w).hom) (a.res b (gap K w)) (v a (who w))
    rw [← frame a, ← Over.w (gap K w)]
    exact Needle.cut (stamp K d) _ a.toPlot b.toPlot (window K w) reaches

structure Stage (K : Type) [Field K] (d : ℕ) : Prop where
  high_affine {n : ℕ} (w : W d n) : IsAffine (high K w).left

namespace Stage

variable (h : Stage K d)
include h

def upper {n} (w : W d n) : Die (high K w) := (Die.exists_of (h.high_affine w)).some
def lower : {n : ℕ} → (w : W d n) → Die (low K w)
  | 0, w => origin K w
  | _+1, w => (Die.exists_of
      (reaches.closedImm.affine.isAffine (h.high_affine w))).some

def scale : (scene K d).Scale (skin K d) where
  tag w := tag (h.upper w) (h.lower w)
  base _ := tag_base _
  lens _ := lens _ _
  natural α w := spin_face (h.upper w) α (h.upper _)

lemma focus : h.scale.Focus (frames K d) := fun w => (frame (h.upper w)).symm

lemma printed : (scene K d).Printed := h.scale.printed (deck K d).cover

lemma stair [Entree] [IsScheme (E K d)] (pos : 0 < d) :
    (ink K).Stair (HTheory.proj K d) (HTheory.projO K d) d := by
  have : IsScheme (scene K d).E.left := ‹IsScheme (E K d)›
  exact h.scale.stair _ (deck K d) pos h.focus

end Stage
end OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Model
