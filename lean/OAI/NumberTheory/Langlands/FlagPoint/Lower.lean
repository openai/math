module

public import OAI.NumberTheory.Langlands.FlagPoint.Grades
public import OAI.NumberTheory.Langlands.ShortSeq
import OAI.NumberTheory.Langlands.HasRankLinearMap
import OAI.NumberTheory.Langlands.QuotientPoint.Kernel

/-!
# Strictly lowering endomorphisms of a flag

Filter by vanishing on F v. Graded pieces Hom(Gr i, F i.succ).
Generation by boxes.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FlagPoint
open Submodule

variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
  {m : ℕ} {w : Fin m → ℕ} (x : FlagPoint R M w)
  (v : Fin (m+1)) (i : Fin m)

/-- Strictly lower endomorphisms killing F v. -/
def lowerTo : Submodule R (M →ₗ[R] M) where
  carrier := {t | (∀ i : Fin m, ∀ a ∈ x.F i.castSucc, t a ∈ x.F i.succ) ∧
    ∀ a ∈ x.F v, t a = 0}
  zero_mem' := ⟨fun i _ _ => (x.F i.succ).zero_mem, fun _ _ => rfl⟩
  add_mem' {t u} ht hu := ⟨fun i a ha => add_mem (ht.1 i a ha) (hu.1 i a ha),
    fun a ha => show t a + u a = 0 by rw [ht.2 a ha, hu.2 a ha, add_zero]⟩
  smul_mem' c t ht := ⟨fun i a ha => Submodule.smul_mem _ _ (ht.1 i a ha),
    fun a ha => show c • t a = 0 by rw [ht.2 a ha, smul_zero]⟩

/-- Strictly lower endomorphisms. -/
def lower := x.lowerTo (Fin.last m)

lemma mem_lower {t : M →ₗ[R] M} : t ∈ x.lower ↔
    ∀ i : Fin m, ∀ a ∈ x.F i.castSucc, t a ∈ x.F i.succ :=
  ⟨fun h => h.1, fun h => ⟨h, by rw [x.last]; simp⟩⟩

lemma lowerTo_zero : x.lowerTo 0 = ⊥ := by
  refine bot_unique (fun t ht => show t = 0 from LinearMap.ext ?_)
  exact fun a => ht.2 a (by rw [x.zero]; trivial)

lemma monotone_lowerTo : Monotone x.lowerTo :=
  fun _ _ h _ ht => ⟨ht.1, fun _ ha => ht.2 _ (x.anti h ha)⟩

lemma lowerTo_step : x.lowerTo i.castSucc ≤ x.lowerTo i.succ :=
  x.monotone_lowerTo Fin.castSucc_lt_succ.le

/-- The box from M/F v to F v. -/
def Box (t : M →ₗ[R] M) : Prop :=
  (∀ a, t a ∈ x.F v) ∧ ∀ a ∈ x.F v, t a = 0

lemma lowerTo_box {t : M →ₗ[R] M} (h : x.Box v t) : t ∈ x.lowerTo v := by
  refine ⟨fun i a ha => ?_, h.2⟩
  rcases le_or_gt v i.castSucc with hv | hv
  · rw [h.2 a (x.anti hv ha)]
    exact zero_mem _
  · exact x.anti (show i.succ ≤ v from hv) (h.1 a)

lemma lower_box {t : M →ₗ[R] M} (h : x.Box v t) : t ∈ x.lower :=
  x.monotone_lowerTo (Fin.le_last v) (x.lowerTo_box v h)

lemma leftSplit_F : LeftSplit (x.F v).subtype := by
  obtain ⟨l, hl⟩ := (x.project v).split
  exact ⟨l, DFunLike.congr_fun hl⟩

def lowerProj : x.lowerTo i.succ →ₗ[R] x.Gr i →ₗ[R] x.F i.succ where
  toFun t := (x.grade i).kernel.liftQ (t.val.restrict (t.property.1 i))
    (fun a ha => Subtype.ext (t.property.2 a ha))
  map_add' _ _ := LinearMap.ext (fun a => by
    obtain ⟨a, rfl⟩ := (x.grade i).kernel.mkQ_surjective a
    rfl)
  map_smul' _ _ := LinearMap.ext (fun a => by
    obtain ⟨a, rfl⟩ := (x.grade i).kernel.mkQ_surjective a
    rfl)

lemma lowerProj_apply (t : x.lowerTo i.succ) (a : x.F i.castSucc) :
    (x.lowerProj i t ((x.grade i).kernel.mkQ a) : M) = t.val a := rfl

lemma lowerProj_zero (t : x.lowerTo i.succ) :
    x.lowerProj i t = 0 ↔ t.val ∈ x.lowerTo i.castSucc := by
  constructor
  · intro h
    exact ⟨t.property.1, fun a ha => congrArg Subtype.val
      (DFunLike.congr_fun h ((x.grade i).kernel.mkQ ⟨a, ha⟩))⟩
  · intro h
    apply LinearMap.ext
    intro a
    obtain ⟨a, rfl⟩ := (x.grade i).kernel.mkQ_surjective a
    exact Subtype.ext (h.2 a a.property)

lemma exists_lowerProj (u : x.Gr i →ₗ[R] x.F i.succ) :
    ∃ t, x.lowerProj i t = u ∧ x.Box i.succ t.val := by
  obtain ⟨p, hp⟩ := x.leftSplit_F i.castSucc
  let q := (x.grade i).kernel.mkQ
  let t := (x.F i.succ).subtype.comp (u.comp (q.comp p))
  have h (a : x.F i.castSucc) : p a = a := hp a
  have ht : x.Box i.succ t := by
    refine ⟨fun a => (u (q (p a))).property, fun a ha => ?_⟩
    have hq : q (p a) = 0 := by
      rw [show p a = _ from h ⟨a, x.step i ha⟩]
      exact Quotient.mk_eq_zero _ |>.mpr ha
    change (u (q (p a))).val = 0
    rw [hq, map_zero]; rfl
  refine ⟨⟨t, x.lowerTo_box _ ht⟩, LinearMap.ext (fun a => ?_), ht⟩
  obtain ⟨a, rfl⟩ := (x.grade i).kernel.mkQ_surjective a
  change u (q (p a)) = _
  rw [h]

lemma short_lower : ShortSeq (inclusion (x.lowerTo_step i)) (x.lowerProj i) where
  inj := inclusion_injective _
  exact := by
    intro t
    rw [x.lowerProj_zero i]
    exact ⟨fun h => ⟨⟨_, h⟩, rfl⟩, by rintro ⟨s, rfl⟩; exact s.property⟩
  surj u := by
    obtain ⟨t, ht, -⟩ := x.exists_lowerProj i u
    exact ⟨t, ht⟩

lemma lower_le_box {P : Submodule R (M →ₗ[R] M)}
    (h : ∀ v t, x.Box v t → t ∈ P) : x.lower ≤ P := by
  suffices ∀ v, x.lowerTo v ≤ P by exact this _
  intro v
  induction v using Fin.induction with
  | zero => rw [x.lowerTo_zero]; exact bot_le
  | succ i ih =>
    intro t ht
    obtain ⟨s, hs, hs'⟩ := x.exists_lowerProj i (x.lowerProj i ⟨t, ht⟩)
    rw [← sub_add_cancel t s.val]
    refine add_mem (ih ?_) (h _ _ hs')
    refine (x.lowerProj_zero i (⟨t, ht⟩ - s)).mp ?_
    rw [map_sub, hs, sub_self]

open FlagShape

lemma hasRank_lowerProj : HasRank R (x.Gr i →ₗ[R] x.F i.succ) (w i * rem w i.succ) :=
  (x.grade i).hasRank.linearMap (x.hasRank_F i.succ)

lemma hasRank_lowerTo : HasRank R (x.lowerTo v)
    (Fin.partialSum (fun i => w i * rem w i.succ) v) := by
  induction v using Fin.induction with
  | zero =>
    rw [x.lowerTo_zero, Fin.partialSum_zero]
    simpa only [Nat.card_eq_fintype_card, Fintype.card_empty] using HasRank.of_basis
      (Module.Basis.empty (ι := Empty) (R := R) (M := (⊥ : Submodule R (M →ₗ[R] M))))
  | succ i ih =>
    rw [Fin.partialSum_succ]
    exact (x.short_lower i).hasRank ih (x.hasRank_lowerProj i)

lemma hasRank_lower : HasRank R x.lower (dim w) := by
  rw [dim, ← sum_last]
  exact x.hasRank_lowerTo _

lemma leftSplit_lowerTo : LeftSplit (x.lowerTo v).subtype := by
  induction v using Fin.induction with
  | zero =>
    rw [x.lowerTo_zero]
    exact LeftSplit.of_subsingleton
  | succ i ih =>
    obtain ⟨p, hp⟩ := x.leftSplit_F i.succ
    have := (x.grade i).hasRank.projective
    have := (x.hasRank_lowerProj i).projective
    obtain ⟨s, hs⟩ := Module.projective_lifting_property _ LinearMap.id
      (x.grade i).kernel.mkQ_surjective
    apply (x.short_lower i).leftSplit_middle ih
      ((LinearMap.lcomp R M ((x.F _).subtype.comp s)).compr₂ p)
    intro t
    refine LinearMap.ext (fun a => ?_)
    change p (t.val (s a)) = x.lowerProj i t a
    rw [← x.lowerProj_apply i,
      show (x.grade i).kernel.mkQ (s a) = a from DFunLike.congr_fun hs a]
    exact hp _

lemma leftSplit_lower : LeftSplit x.lower.subtype := x.leftSplit_lowerTo _

end OAI.NumberTheory.Langlands.FlagPoint
