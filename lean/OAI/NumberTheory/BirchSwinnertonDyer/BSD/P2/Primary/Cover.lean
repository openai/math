module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Mux
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Package
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Transport.Boost

/-!
# From fixed tests to arbitrary jets and anchors — setup

We set up the inference for a covering family of preparations
(`Preparation`), which are ready for input to the restriction
criterion. We will use arbitrary fixed simplexes for fixed
colors at fixed boxes of low enough mass; these suffice, by
multiple-box approximation, for recovering both jet tests
and pure anchor tests.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Subobject Filter
open scoped Classical

namespace BSD.P2.Primary

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count SharedCat Adapt Finset

variable {ι : Type} [Fintype ι] [LinearOrder ι] {p : Problem ι} {C : ι → ℝ}

lemma tint_frac {F : Level} {t : Tint} (ht : t.Good F) :
    ((t.fiber F).card : ℝ) / (Fintype.card F.G) = (t.deg : ℝ)⁻¹ := by
  rw [← Nat.card_eq_fintype_card,F.card_G]
  let B : FreqBox := Classical.ofNonempty
  have h := congrArg Pole.width (Tint.tiling_tiles ht B).eq_sum
  rw [B.width_pole] at h
  simp [Tint.tiles, Finset.sum_image, FreqBox.Tile.width_pole] at h
  apply mul_left_cancel₀ B.μ_pos.ne'
  rw [← div_eq_mul_inv,h]
  ring

structure Prep (p : Problem ι) (C : ι → ℝ) where
  F : Level
  S : Finset Nat.Primes
  μ : Mux p C F S
  s : Showcase (μ.loom.ink F)

namespace Prep
variable (D : Prep p C)

abbrev ink := D.μ.loom.ink D.F

abbrev scale := p.scale D.F

abbrev coords := p.coords D.F

def Ready (r : Option Level → ℝ) (k N : ℕ) (δ : ℝ) :=
  ∀ (w : World D.scale D.F) {e : w.Display D.coords p.W},
    w.Displays r k e → ∀ {g}, D.μ.loom.Thread r k w p.W e g → D.s.Good g e p.W N δ


def Tests (i) (x : (p.P i).Point) : Prop :=
  ∃ y : Adapt.Label (p.P i) D.F, y.val = x ∧ (fun _ ↦ y) ∈ D.s.tests i

def TestsTint (t : Tint) : Prop := t.fiber D.F ∈ D.s.tints

def dye (i) (x : (p.P i).Point) : Adapt.Label (p.P i) D.F :=
  if h : D.Tests i x then h.choose else (Classical.ofNonempty : D.ink.Label i)

lemma dye_spec (i x) (h : D.Tests i x) :
    (D.dye i x).val = x ∧ (fun _ ↦ D.dye i x) ∈ D.s.tests i := by
  rw [dye,_root_.dite_eq_left h]
  exact h.choose_spec

/-- Fixed test blob. -/
def blot (B : FreqBox) (t : Tint) (k : ι → ℝ) (x : ∀ i, (p.P i).Point) : Blob D.ink :=
  ⟨B,t.fiber D.F, fun i _ ↦ D.dye i (x i), k⟩

lemma blot_OK {B : FreqBox} (hB : B.μ ≤ p.W) (t : Tint)
    {k : ι → ℝ} (hk : ∀ i, 0 < k i) (x) : (D.blot B t k x).OK p.W :=
  ⟨hB,fun i ↦ (hk i).le⟩

end Prep

structure Cover (D : ℕ → Prep p C) : Prop where
  grows : Tendsto (fun n ↦ (D n).F) atTop atTop
  tests (i x) : ∀ᶠ n in atTop, (D n).Tests i x
  tint (t) : ∀ᶠ n in atTop, (D n).TestsTint t


/-- Intermediate target: preparation complete. -/
def Preparation (p : Problem ι) (r : Option Level → ℝ) (k : ℕ) :=
  ∃ (C : ι → ℝ) (D : ℕ → Prep p C) (δ : ℝ), Cover D ∧ 0 < δ ∧
    ∀ᶠ n in atTop, (D n).Ready r k n δ

structure Scene (p : Problem ι) (C : ι → ℝ) extends Prep p C where
  world : World (p.scale F) F
  [good : world.Good]
  r : Option Level → ℝ
  num : ℕ
  e : world.Display (p.coords F) p.W
  g : Layout (μ.loom.ink F) (Subobject (world.tape (p.coords F) p.W))ᵒᵈ
  thread : μ.loom.Thread r num world p.W e g

namespace Scene

attribute [instance] good

variable (D : Scene p C)

abbrev reg : Register p := ⟨D.F,D.world⟩

abbrev L := D.reg.L

/-- Approximation to a test ranging from zero to A. -/
def flash (A : ℝ) (a : Blob D.ink) : Score D.L :=
  ((D.g.simplex a).op.shift 1).scale A



variable {A : ℝ} (hA : 0 < A) {a : Blob D.ink} (ha : a.OK p.W)
include hA

lemma flash_le (a) : D.flash A a ≤ Score.const A := by
  have h := (Score.op_le_op ..).mpr (D.g.simplex_nonneg a)
  rw [Score.op_zero,Score.zero_eq] at h
  have h' := Score.scale_mono A (Score.shift_mono h (le_refl (1:ℝ)))
  rw [Score.shift_const,Score.scale_const hA.le, zero_add,mul_one] at h'
  exact h'

include ha
lemma le_flash {U : D.L} {y : ℝ} (hy : y ≤ 1) :
    U ≤ (D.flash A a).level (A*y) ↔
      ∀ q : a.Piece, 1-y < q.val → U ≤ (D.g.piece q).ofDual := by
  rw [flash,Score.level_scale _ hA,mul_div_cancel_left₀ _ hA.ne',Score.level_shift,
    Score.level_op,neg_sub,D.g.simplex_strict ha (sub_nonneg.mpr hy)]
  change (⨆ q : a.Piece, ⨆ (_ : 1-y < q.val), D.g.piece q) ≤ OrderDual.toDual U ↔ _
  exact iSup₂_le_iff


omit ha
variable {J : Type} [Fintype J] [Nonempty J]

/-- Approximation by a finite flash meet. Generator-level hypotheses
are one-sided comparisons with the target at each scale. -/
lemma approx {f : Score D.L} (hf : 0 ≤ f) (hf' : f ≤ Score.const A)
    (a : J → Blob D.ink) (ha : ∀ j, (a j).OK p.W)
    {ε : ℝ} (hε : 0 < ε)
    (lo : ∀ y ∈ Set.Ioc (0:ℝ) 1, ∀ j (q : (a j).Piece), 1-y < q.val →
      f.level (A*y) ≤ (D.g.piece q).ofDual)
    (hi : ∀ y ∈ Set.Ioc (0:ℝ) 1, ∀ U : D.L,
      (∀ j (q : (a j).Piece), 1-y-ε/A < q.val → U ≤ (D.g.piece q).ofDual) →
      U ≤ f.level (A*y)) :
    let g := univ.inf' univ_nonempty (fun j ↦ D.flash A (a j))
    f ≤ g.shift ε ∧ g ≤ f.shift ε := by
  intro g
  constructor
  · suffices h : f ≤ g from by simpa using Score.shift_mono h hε.le
    apply le_inf'
    intro j _ t
    by_cases ht : t ≤ A
    · have hy : t / A ≤ 1 := (div_le_one hA).mpr ht
      rw [← mul_div_cancel₀ t hA.ne', D.le_flash hA (ha _) hy]
      intro q hq
      exact lo _ ⟨by linarith only [hq,q.val_lt_one (ha j)],hy⟩ _ q hq
    · exact (hf' t).trans (by simp [ht])
  · have hg (j) : g ≤ D.flash A (a j) := inf'_le _ (mem_univ j)
    intro t
    rw [Score.level_shift]
    by_cases ht : t ≤ A
    · rcases le_or_gt (t-ε) 0 with he|he
      · exact le_trans (by simp [he]) (hf (t-ε))
      · have hy : (t-ε) / A ∈ Set.Ioc (0:ℝ) 1 :=
          ⟨div_pos he hA,(div_le_one hA).mpr ((sub_le_self _ hε.le).trans ht)⟩
        rw [← mul_div_cancel₀ (t-ε) hA.ne']
        refine hi _ hy _ (fun j q hq ↦ ?_)
        have h : g.level t ≤ (D.flash A (a j)).level (A*(t/A)) := by
          rw [mul_div_cancel₀ _ hA.ne']; exact hg j t
        exact (D.le_flash hA (ha j) ((div_le_one hA).mpr ht)).mp h q (by
          rwa [sub_div, ← sub_add,add_sub_cancel_right] at hq)
    · have h : g ≤ Score.const A := (hg Classical.ofNonempty).trans (D.flash_le hA _)
      exact (h t).trans (by simp [ht])

end Scene

variable {D : ℕ → Scene p C} {u : Ultrafilter ℕ} {Y : Type} [CompleteLattice Y]
  [MetricSpace Y] [LengthLattice Y] [CompleteSpace Y]
  {tr : Transport u (fun n ↦ (D n).L) Y}

structure Yields (D : ℕ → Scene p C) (tr : Transport u (fun n ↦ (D n).L) Y) : Prop where
  cover : Cover (fun n ↦ (D n).toPrep)
  le : (u : Filter ℕ) ≤ atTop
  reaches : Reaches tr (fun n ↦ (D n).g) (fun n ↦ (D n).s) p.W

namespace Yields

lemma rec_flash (h : Yields D tr) (A)
    {B : FreqBox} (hB : B.μ ≤ p.W) (t : Tint)
    {k : ι → ℝ} (hk : ∀ i, 0 < k i) (x) :
    tr.Rec (fun n ↦ (D n).flash A ((D n).blot B t k x)) := by
  apply Transport.Rec.scale
  apply Transport.Rec.shift
  apply h.reaches _ B k hk (t.deg : ℝ)⁻¹ (by have := t.cast_deg_pos; positivity)
  have H : ∀ᶠ n in atTop, ∀ i, (D n).Tests i (x i) :=
    eventually_all.mpr fun i ↦ h.cover.tests i (x i)
  filter_upwards [H,h.cover.tint t,h.cover.grows.eventually t.good_eventually] with n hx ht hg
  exact ⟨⟨ht,fun i ↦ ((D n).dye_spec i _ (hx i)).2⟩,(D n).blot_OK hB t hk _,rfl,rfl,tint_frac hg⟩


lemma rec_batch (h : Yields D tr) (A) {J : Type} [Fintype J] [Nonempty J]
    (B : J → FreqBox) (hB : ∀ j, (B j).μ ≤ p.W) (t : J → Tint)
    {k : ι → ℝ} (hk : ∀ i, 0 < k i) (x) :
    tr.Rec (fun n ↦ univ.inf' univ_nonempty
      (fun j ↦ (D n).flash A ((D n).blot (B j) (t j) k x))) :=
  Transport.Rec.inf' tr _ _ (fun j n ↦ (D n).flash A ((D n).blot (B j) (t j) k x))
    (fun j _ ↦ h.rec_flash A (hB j) _ hk x)

end Yields

omit [LinearOrder ι] in
lemma exists_flat {ε : ℝ} (he : 0 < ε) :
    ∃ k : ι → ℝ, (∀ i, 0 < k i) ∧ ∑ i, k i < ε := by
  refine ⟨fun _ ↦ ε / (Fintype.card ι + 1 : ℝ),fun _ ↦ by positivity,?_⟩
  simp only [sum_const,card_univ,nsmul_eq_mul, ← mul_div_assoc]
  rw [div_lt_iff₀ (by positivity)]
  linarith

end BSD.P2.Primary

end OAI.NumberTheory.BirchSwinnertonDyer
