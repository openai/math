module

public import OAI.NumberTheory.Langlands.DepthBasic
public import OAI.NumberTheory.Langlands.SbFactor
public import OAI.NumberTheory.Langlands.AbelSbBasic

/-!
# Depth images and kernels

Images and inverse images; behavior under depth addition.
-/

public section

namespace OAI.NumberTheory.Langlands.Depths

open scoped Ac

variable {C : Ac} [Abel C] [Depths C] {X Y Z : C} {s t : ℝ}

theorem sends_D (t : ℝ) (f : Mor X Y) : f.Sends (D t X) (D t Y) :=
  Mor.sends_iff_push.mpr (push_D_le t f)

theorem push_D (t : ℝ) {f : Mor X Y} (hf : f.Epic) :
    f.push (D t X) = D t Y :=
  le_antisymm (push_D_le t f) (le_push_D t hf)

@[simp] theorem D_zero (X : C) : D 0 X = ⊤ := D_nonpos le_rfl X

theorem D_anti (h : s ≤ t) (X : C) : D t X ≤ D s X := by
  rcases le_total s 0 with hs|hs
  · rw [D_nonpos hs]; exact le_top
  · conv_lhs => rw [← sub_add_cancel t s, D_add (sub_nonneg.mpr h) hs]
    exact ((D s X).incl.push_le_range _).trans (D s X).range_incl.le

/-- Depth quotient and annihilator are universal. -/
theorem range_le_K_iff {f : Mor X Y} :
    f.range ≤ K t Y ↔ D t X ≤ f.ker := by
  rw [le_K_iff, ← push_D _ f.factor_epic]
  rw [← le_bot_iff, Mor.push_le_iff, Mor.pull_bot, Mor.ker_factor]

theorem killed_iff : Killed t X ↔ K t X = ⊤ := by
  rw [← top_le_iff, ← Mor.range_aid X, range_le_K_iff, Mor.ker_aid, le_bot_iff]
  rfl

theorem killed_K (t : ℝ) (X : C) : Killed t (K t X).obj :=
  (le_K_iff _ _).mp le_rfl

theorem killed_T (t : ℝ) (X : C) : Killed t (T t X) := by
  rw [Killed, ← push_D _ (D t X).proj_epic]
  rw [← le_bot_iff, Mor.push_le_iff, Mor.pull_bot, Sb.ker_proj]

theorem K_nonpos (ht : t ≤ 0) (X : C) : K t X = ⊥ := by
  have : D t (K t X).obj ≤ (K t X).incl.ker :=
    range_le_K_iff.mp (K t X).range_incl.le
  rw [D_nonpos ht, ← Mor.pull_bot, ← Mor.push_le_iff, Mor.push_top, Sb.range_incl] at this
  exact bot_unique this

@[simp] theorem K_zero (X : C) : K 0 X = ⊥ := K_nonpos le_rfl X

namespace Killed

theorem mono (hs : Killed s X) (h : s ≤ t) : Killed t X :=
  bot_unique ((D_anti h X).trans (le_of_eq hs))

theorem K_eq (h : Killed t X) : K t X = ⊤ := killed_iff.mp h

theorem D_eq (h : Killed t X) : D t X = ⊥ := h

theorem range_le (h : Killed t X) (f : Mor X Y) : f.range ≤ K t Y :=
  range_le_K_iff.mpr (h.D_eq.le.trans bot_le)

theorem le_ker (h : Killed t Y) (f : Mor X Y) : D t X ≤ f.ker :=
  range_le_K_iff.mp (le_top.trans h.K_eq.ge)

theorem epic (h : Killed t X) {f : Mor X Y} (hf : f.Epic) : Killed t Y := by
  rw [Killed, ← push_D _ hf, h.D_eq, Mor.push_bot]

theorem monic (h : Killed t Y) {f : Mor X Y} (hf : f.Monic) : Killed t X :=
  bot_unique ((h.le_ker f).trans hf.ker.le)

theorem iso (h : Killed t X) (e : IsoA X Y) : Killed t Y :=
  h.epic e.hom_epic

theorem sub (h : Killed t X) (S : Sb X) : Killed t S.obj :=
  h.monic S.incl_monic

theorem quot (h : Killed t X) (S : Sb X) : Killed t S.quot :=
  h.epic S.proj_epic

end Killed

theorem K_mono (h : s ≤ t) (X : C) : K s X ≤ K t X :=
  (le_K_iff _ _).mpr ((killed_K _ X).mono h)

theorem le_pull_K (t : ℝ) (f : Mor X Y) : K t X ≤ f.pull (K t Y) := by
  simpa only [Mor.range_seq, Sb.range_incl, Mor.push_le_iff] using
    (killed_K t X).range_le ((K t X).incl ≫ₐ f)

theorem sends_K (t : ℝ) (f : Mor X Y) : f.Sends (K t X) (K t Y) :=
  le_pull_K t f

theorem pull_K (t : ℝ) {f : Mor X Y} (hf : f.Monic) :
    f.pull (K t Y) = K t X := by
  apply le_antisymm _ (le_pull_K t f)
  let S := f.pull (K t Y)
  change S ≤ _
  rw [← S.range_incl, range_le_K_iff, ← hf.ker_seq S.incl]
  rw [← range_le_K_iff, Mor.range_seq, Mor.push_le_iff, Sb.range_incl]

theorem K_add (hs : 0 ≤ s) (ht : 0 ≤ t) (X : C) :
    K (s + t) X = (K t X).proj.pull (K s (K t X).quot) := by
  have h (S : Sb X) :
      S ≤ K (s + t) X ↔ S ≤ (K t X).proj.pull (K s (K t X).quot) := by
    rw [← S.range_incl, range_le_K_iff, ← Mor.push_le_iff, ← Mor.range_seq, range_le_K_iff]
    rw [Mor.ker_seq, Sb.ker_proj, ← Mor.push_le_iff]
    rw [show S.incl.push (D s S.obj) = ((D s S.obj).incl ≫ₐ S.incl).range from by
      rw [Mor.range_seq, Sb.range_incl], range_le_K_iff]
    rw [Mor.ker_seq, add_comm, D_add ht hs, Mor.push_le_iff]
  exact le_antisymm ((h _).mp le_rfl) ((h _).mpr le_rfl)

theorem killed_add_D (hs : 0 ≤ s) (ht : 0 ≤ t) :
    Killed (s + t) X ↔ Killed s (D t X).obj := by
  rw [Killed, D_add hs ht]
  conv_lhs => rhs; rw [← (D t X).incl.push_bot]
  exact (D t X).incl_monic.push_injective.eq_iff

theorem killed_add_iff (hs : 0 ≤ s) (ht : 0 ≤ t) :
    Killed (s + t) X ↔ D t X ≤ K s X :=
  (killed_add_D hs ht).trans (le_K_iff _ _).symm

/-- Width bound for an extension. -/
theorem Killed.extension {f : Mor X Y} {g : Mor Y Z} (h : ExactA f g)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hX : Killed s X) (hZ : Killed t Z) :
    Killed (s + t) Y :=
  (killed_add_iff hs ht).mpr ((hZ.le_ker g).trans (h.range.ge.trans (hX.range_le f)))

theorem Killed.bip (hX : Killed t X) (hY : Killed t Y) : Killed t (bip X Y) := by
  apply bot_unique
  intro x hx
  rw [Sb.mem_bot]
  apply _root_.OAI.NumberTheory.Langlands.bip.el_ext
  · rw [Mor.map_zero]
    exact hX.le_ker (_root_.OAI.NumberTheory.Langlands.bip.fst (Y := Y)) hx
  · rw [Mor.map_zero]
    exact hY.le_ker (_root_.OAI.NumberTheory.Langlands.bip.snd (X := X)) hx

theorem killed_zero (t : ℝ) : Killed t (0 : C) :=
  bot_unique (fun _ _ => Subsingleton.elim _ _)

end OAI.NumberTheory.Langlands.Depths

namespace OAI.NumberTheory.Langlands

variable {C : Ac} [Abel C] [TauDepth C]

theorem killed_iff_tau {t : ℝ} {X : C} : Depths.Killed t X ↔ tau t X = 0 := by
  rw [Depths.Killed, ← tau_range, ← le_bot_iff]
  rw [← Mor.ker_aid X, Mor.range_le_ker_iff, Mor.seq_aid]

end OAI.NumberTheory.Langlands
