module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.LightRay
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Chop
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.LongBlocks

/-!
# Sampling anchors and density
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CX

open Function Studio Scale Filter
open scoped Studio.Slices

open Real (log exp)

variable {K : Type} [Group K] [TopologicalSpace K]
  [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {p : ℕ} [Fact p.Prime] {J : Type} [Fintype J] [DecidableEq J]
  {r : Rotor K p J}
variable {I : Batch}

/-- Anchor-only. -/
structure ClearRay (a : HP I K) : Prop where
  nonneg : 0 ≤ a
  free : ∀ᶠ n in uf.f, ∀ i, (reps a n i).1 = 0

theorem ClearRay.of {a : HP I K} {f} (d : Draw a f)
    (h : ∀ᶠ n in uf.f, ∀ i, 0 ≤ f n i ∧ (f n i).1 = 0) : ClearRay a := by
  refine ⟨(draw_zero.le d).mpr (h.mono fun _ hn i => (hn i).1), ?_⟩
  filter_upwards [h,d.eventually] with n hn he i
  rw [he]
  exact (hn i).2

theorem ClearRay.apart {a b : HP I K} (h : ClearRay a) (hb : b.IsPin) :
    a ⊓ b = 0 := by
  rw [((draw a).inf (draw b)).eq draw_zero]
  filter_upwards [h.free, hb, (draw_zero.le (draw a)).mp h.nonneg] with n ha hb ha' i
  refine le_antisymm ?_ (le_inf (ha' i) (hb i).1)
  exact ⟨inf_le_left.trans (ha i).le, inf_le_right.trans (hb i).2.le⟩

/-- Left anchor ray, one per row. -/
structure North (r : Rotor K p J) (a : HP I K) : Prop extends ClearRay a where
  lit : ∀ᶠ n in uf.f, ∀ i, ∃ m, Torch (rayL r n (lightTime i)) m (leftTorch n) (reps a n i)

/-- Right anchor ray. -/
structure South (r : Rotor K p J) (v : K) (b : HP I K) : Prop extends ClearRay b where
  lit : ∀ᶠ n in uf.f, ∀ i, ∃ m, Torch (rayR r n (lightTime i) v) m (rightTorch n) (reps b n i)

/-- Mass for each row. -/
abbrev Enough (w : HB I) := w ≪ₙ HB.natScale ^ 20

theorem level {w : HB I} (hw : Enough w) :
    ∀ᶠ n in uf.f, ∀ i, reps w n i ≤ rightLevel n := by
  obtain ⟨k,hk⟩ := hw.bound
  rw [nsmul_eq_mul] at hk
  ultra at hk
  have : ∀ᶠ (n : ℕ) in uf.f, (k:ℝ) * (n:ℝ)^20 ≤ rightLevel n := by
    unfold rightLevel
    growth [huge_N]
  exact (hk.and this).mono fun _ h i => (h.1 i).trans h.2

private theorem pick {C : ℕ → Type} [∀ n, Nonempty (C n)] {p : ∀ n, C n → Prop}
    (h : ∀ᶠ n in uf.f, ∃ x, p n x) : ∃ f : ∀ n, C n, ∀ᶠ n in uf.f, p n (f n) :=
  ⟨fun n => Classical.epsilon (p n), h.mono fun _ => Classical.epsilon_spec⟩

private theorem spawn {w : HB I} (f : RowSeq I (Pole K))
    (h : ∀ᶠ n in uf.f, ∀ i, 0 ≤ f n i ∧ (f n i).1 = 0 ∧ Pole.width (f n i) = reps w n i) :
    ∃ a : HP I K, Draw a f ∧ HP.width a = w ∧ ClearRay a := by
  have fit : PoleFit f := .of_nonneg (h.mono fun _ hn i => (hn i).1)
    ((draw w).qp.congr (h.mono fun _ hn i => (hn i).2.2.symm))
  refine ⟨HP.mk f fit, HP.draw_mk .., ((HP.draw_mk _ fit).width.eq (draw w)).mpr
    (h.mono fun _ hn i => (hn i).2.2), ClearRay.of (HP.draw_mk ..)
      (h.mono fun _ hn i => ⟨(hn i).1,(hn i).2.1⟩)⟩

variable {l : LieQuotient K} {w : HB I}

theorem exists_South (s : r.Sound) (hl : r.Lesser l)
    (hw : 0 ≤ w) (enough : Enough w) (v : K) :
    ∃ b : HP I K, HP.width b = w ∧ South r v b := by
  have : ∀ᶠ n in uf.f, ∃ f : I n → Pole K, ∀ i,
      Torch (rayR r n (lightTime i) v) (reps w n i) (rightTorch n) (f i) := by
    filter_upwards [light_up s hl, (draw_zero.le (draw w)).mp hw, level enough] with n lit nn bd
    exact Classical.skolem.mp (fun i => lit.right (nn i) (bd i) _ _)
  obtain ⟨f,hf⟩ := pick this
  obtain ⟨b,d,e,h⟩ := spawn f (w := w)
    (hf.mono fun _ hn i => ⟨(hn i).nonneg, (hn i).pin, (hn i).width⟩)
  refine ⟨_,e,h,?_⟩
  filter_upwards [hf, d.eventually] with n hn he i
  rw [he]; exact ⟨_,hn i⟩

theorem exists_North (s : r.Sound) (hl : r.Lesser l)
    {π : I.Blocks} (long : LongBlocks π)
    (hw : 0 ≤ w) (laid : Laid I.all w) (enough : Enough w) :
    ∃ A a : HP I K, HP.width A = w ∧ ClearRay A ∧ North r a ∧ Chop I.oneBlock A a := by
  let m n := reps w n (I.first n)
  have flat : ∀ᶠ n in uf.f, ∀ i, m n = reps w n i :=
    (((draw w).laid _).mp laid).mono (fun _ hn i => hn _ i (by simp))
  have : ∀ᶠ n in uf.f, ∃ f : I n → Pole K, Flare r n (m n) f := by
    filter_upwards [flares s hl, long.large, (draw_zero.le (draw w)).mp hw,
      level enough] with n lit card nn bd
    exact lit card _ (nn _) (bd _)
  obtain ⟨f,hf⟩ := pick this
  let g : RowSeq I (Pole K) := fun n _ => ∑ i, f n i
  obtain ⟨A,dA,e,hA⟩ := spawn (w := w) g (by
    filter_upwards [hf,flat] with n hn eq i
    refine ⟨Finset.sum_nonneg fun i _ => (hn.light i).nonneg, ?_, hn.total.trans (eq i)⟩
    simp [g, Prod.fst_sum, fun i => (hn.light i).pin])
  have fit : PoleFit f := by
    refine .of_nonneg (hf.mono fun _ hn i => (hn.light i).nonneg) ?_
    apply (draw w).qp.of_abs_le
    filter_upwards [hf,flat] with n hn eq i
    rw [abs_of_nonneg (Pole.width_nonneg (hn.light i).nonneg), ← eq i, ← hn.total]

    exact Pole.width_mono (Finset.single_le_sum (fun j _ => (hn.light j).nonneg) (Finset.mem_univ i))
  have da := HP.draw_mk f fit
  refine ⟨A,_,e,hA,⟨ClearRay.of da
    (hf.mono fun _ hn i => ⟨(hn.light i).nonneg, (hn.light i).pin⟩),?_⟩, Chop.make da dA ?_⟩
  · filter_upwards [hf,da.eventually] with n hn eq i
    rw [eq i]; exact ⟨_,hn.light i⟩
  · filter_upwards [hf] with n hn
    exact ⟨fun i => (hn.light i).nonneg, by simp [Batch.oneBlock, g], fun _ _ ne _ => hn.split ne⟩

omit [Fintype J] in
theorem North.grip {a b : HP I K} {v} (ha : North r a) (hb : South r v b)
    {E : HS I K} (he : E.Filled sampleTime 0.02 sampleHeight) :
    HGrip E a b := by
  ultra at he
  filter_upwards [grip_torch r, ha.lit, hb.lit, he] with n hn h g fill i
  obtain ⟨_,h⟩ := h i
  obtain ⟨_,g⟩ := g i
  exact hn _ (fill i) _ _ _ _ _ _ h g

end OAI.NumberTheory.Langlands.BlochKato.TP.CX
