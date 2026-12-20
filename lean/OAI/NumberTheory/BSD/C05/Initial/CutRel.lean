module

public import OAI.NumberTheory.ShaFiniteness.Flags.Canonical
public import OAI.NumberTheory.ShaFiniteness.Flags.Simple
public import OAI.NumberTheory.ShaFiniteness.Direct.Mix
import OAI.NumberTheory.ShaFiniteness.Direct.Step

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD

open HeckeWeil.AR ShaFiniteness

variable {L : Type*} {M : Type*} [RankLat L] [RankLat M]

/-- A common part of two rank lattices. -/
structure CutRel (L : Type*) (M : Type*) [RankLat L] [RankLat M] (c : ℝ) where
  Rel : L → M → Prop
  pos : 0 < c
  bot : Rel ⊥ ⊥
  top : Rel ⊤ ⊤
  inf {u v u' v'} : Rel u u' → Rel v v' → Rel (u ⊓ v) (u' ⊓ v')
  sup {u v u' v'} : Rel u u' → Rel v v' → Rel (u ⊔ v) (u' ⊔ v')
  len_eq {u u'} : Rel u u' → len u' = c * len u

namespace CutRel

open MeasureTheory

variable {c : ℝ} (r : CutRel L M c)

include r in
theorem total_eq : total M = c * total L := r.len_eq r.top

namespace Rel
variable {r} {u v : L} {u' v' : M}

theorem gap_scale (hu : r.Rel u u') (hv : r.Rel v v') :
    gap u' v' = c * gap u v := by
  rw [gap_eq, gap_eq, r.len_eq hu, r.len_eq (r.inf hu hv), mul_sub]

theorem le_iff (hu : r.Rel u u') (hv : r.Rel v v') :
    u' ≤ v' ↔ u ≤ v := by
  rw [← gap_eq_zero, hu.gap_scale hv]
  simp [ne_of_gt r.pos]

theorem eq_iff (hu : r.Rel u u') (hv : r.Rel v v') :
    u' = v' ↔ u = v := by
  rw [le_antisymm_iff, hu.le_iff hv, hv.le_iff hu, ← le_antisymm_iff]

theorem dist_scale (hu : r.Rel u u') (hv : r.Rel v v') :
    dist u' v' = c * dist u v := by
  simp only [dist_eq_d1, d1_eq, hu.gap_scale hv, hv.gap_scale hu, mul_add]

end Rel

theorem iSup {ι : Type*} [Finite ι] {u : ι → L} {v : ι → M} (h : ∀ i, r.Rel (u i) (v i)) :
    r.Rel (⨆ i, u i) (⨆ i, v i) := by
  classical
  have g (s : Finset ι) : r.Rel (s.sup u) (s.sup v) := by
    induction s using Finset.induction_on with
    | empty => simpa using r.bot
    | @insert i _ _ ih =>
      rw [Finset.sup_insert, Finset.sup_insert]
      exact r.sup (h i) ih
  let := Fintype.ofFinite ι
  simpa [Finset.sup_eq_iSup] using g Finset.univ

/-- Matching flags by matching their cuts. -/
def FlagsRel (x : F L) (y : F M) : Prop := ∀ t, r.Rel (cut x t) (cut y t)

theorem zero : r.FlagsRel 0 0 := by
  intro t
  rw [cut_zero, cut_zero]
  split
  · exact r.top
  · exact r.bot

theorem tailLen_eq {f : ℝ → L} {g : ℝ → M}
    (h : ∀ t, r.Rel (f t) (g t)) (t : ℝ) :
    tailLen g t = c * tailLen f t := by
  unfold tailLen
  rw [r.len_eq (h t), r.total_eq]
  split <;> ring

theorem exists_flag {x : F L} (h : ∀ t, ∃ v, r.Rel (cut x t) v) :
    ∃ y : F M, r.FlagsRel x y := by
  choose f hf using h
  have fil : IsFil f := by
    refine ⟨fun s t le => ((hf t).le_iff (hf s)).mpr ((isFil_cut x).anti le), ?_, ?_⟩
    · intro t
      apply tendsto_iff_dist_tendsto_zero.mpr
      simp_rw [fun a => (hf a).dist_scale (hf t)]
      simpa using (tendsto_iff_dist_tendsto_zero.mp ((isFil_cut x).left t)).const_mul c
    · have eq : (fun t => (1 + |t|) * tailLen f t) =
          fun t => c * ((1 + |t|) * tailLen (cut x) t) := by
        ext t
        rw [r.tailLen_eq hf]
        exact mul_left_comm ..
      rw [eq]
      exact (isFil_cut x).tail.const_mul _
  obtain ⟨y, hy⟩ := exists_cut (X := F M) f fil
  refine ⟨y, fun t => ?_⟩
  rw [hy]
  exact hf t

namespace FlagsRel

variable {r} {x z : F L} {y w : F M}

theorem shift_both (h : r.FlagsRel x y) (s : ℝ) :
    r.FlagsRel (shift x s) (shift y s) := by
  intro t
  rw [cut_shift, cut_shift]
  exact h _

theorem gap_scale (h : r.FlagsRel x y) (k : r.FlagsRel z w) :
    gap y w = c * gap x z := by
  rw [← integral_gap_cut, ← integral_gap_cut x]
  simp_rw [fun t => (h t).gap_scale (k t), integral_const_mul]

theorem call_scale (h : r.FlagsRel x y) (k : r.FlagsRel z w) (s : ℝ) :
    call y w s = c * call x z s :=
  k.gap_scale (h.shift_both s)

theorem dist_sq_scale (h : r.FlagsRel x y) (k : r.FlagsRel z w) :
    dist y w ^ 2 = c * dist x z ^ 2 := by
  rw [← area_bt, ← area_bt x]
  unfold area
  simp_rw [h.call_scale k, k.call_scale h, ← mul_add, integral_const_mul]
  ring

theorem size_sq_scale (h : r.FlagsRel x y) :
    size y ^ 2 = c * size x ^ 2 :=
  h.dist_sq_scale r.zero

theorem pair_scale (h : r.FlagsRel x y) (k : r.FlagsRel z w) :
    pair y w = c * pair x z := by
  rw [pair, h.size_sq_scale, k.size_sq_scale, h.dist_sq_scale k, pair]
  ring

theorem len_scale (h : r.FlagsRel x y) :
    len y = c * len x := by
  rw [len_eq_cut, len_eq_cut x, ← integral_const_mul]
  exact integral_congr_ae (.of_forall (r.tailLen_eq h))

theorem le_iff (h : r.FlagsRel x y) (k : r.FlagsRel z w) :
    y ≤ w ↔ x ≤ z := by
  rw [le_iff_cut, le_iff_cut (x := x)]
  exact forall_congr' fun t => (h t).le_iff (k t)

theorem eq_iff (h : r.FlagsRel x y) (k : r.FlagsRel z w) :
    y = w ↔ x = z := by
  rw [le_antisymm_iff, h.le_iff k, k.le_iff h, ← le_antisymm_iff]

theorem simple (h : r.FlagsRel x y) (hx : Simple x) : Simple y := by
  classical
  let f := Function.invFun (cut x)
  have back (t : ℝ) : cut y (f (cut x t)) = cut y t :=
    ((h _).eq_iff (h _)).mpr (Function.invFun_eq ⟨_, rfl⟩)
  refine (hx.finite.image (cut y ∘ f)).subset ?_
  rintro _ ⟨t, rfl⟩
  exact ⟨_, ⟨t,rfl⟩, back t⟩

end FlagsRel

variable {ι : Type} [Fintype ι]

def BlocksRel (a : ShaFiniteness.Blocks L ι) (b : ShaFiniteness.Blocks M ι) : Prop :=
  ∀ i, r.Rel (a.block i) (b.block i)

namespace BlocksRel
variable {r} {a : ShaFiniteness.Blocks L ι} {b : ShaFiniteness.Blocks M ι}

theorem glue (h : r.BlocksRel a b) {u : ι → L} {v : ι → M}
    (g : ∀ i, r.Rel (u i) (v i)) :
    r.Rel (a.glue u) (b.glue v) :=
  r.iSup fun i => r.inf (h i) (g i)

theorem mask (h : r.BlocksRel a b) (s : Set ι) :
    r.Rel (a.mask s) (b.mask s) := by
  classical
  rw [a.mask_eq_glue, b.mask_eq_glue]
  refine h.glue fun i => ?_
  split
  · exact r.top
  · exact r.bot

theorem coarsen (h : r.BlocksRel a b) {κ : Type} [Fintype κ] (p : ι → κ) :
    r.BlocksRel (a.coarsen p) (b.coarsen p) :=
  fun _ => h.mask _

theorem flag (h : r.BlocksRel a b) (s : ι → ℝ) :
    r.FlagsRel (a.flag s) (b.flag s) := by
  intro t
  rw [a.cut_flag, b.cut_flag]
  exact h.mask _

variable [LinearOrder ι]

theorem grade (h : r.BlocksRel a b) {u : L} {v : M} (g : r.Rel u v) :
    r.Rel (a.grade u) (b.grade v) :=
  h.glue fun _ => r.sup (h.mask _) g

theorem grF (h : r.BlocksRel a b) {x : F L} {y : F M} (g : r.FlagsRel x y) :
    r.FlagsRel (a.grF x) (b.grF y) := by
  intro t
  rw [a.cut_grF, b.cut_grF]
  exact h.grade (g _)

end BlocksRel
end CutRel
end OAI.NumberTheory.BSD
