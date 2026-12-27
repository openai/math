module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Energy.Box
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Paint.Index


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb

open _root_.CategoryTheory CategoryTheory BSD.SharedCat FM Energy

variable {C : Type*} [Category* C] [Abelian C] {X : C}
  {G : Grid (End X)} {P : G.Pair} {r a b : ℝ} {U : Slot P r}

namespace Energy

variable {J : Type} {s : J → ℝ} (V : ∀ j, Slot P (s j))

/-- Restriction to branches, on inputs of depth ≥ a. -/
def stepRestriction (a : ℝ) : Series Bool X →ₗ[R C] (J → Series Bool X) :=
  LinearMap.pi fun j => (V j).rep.act ∘ₗ (P.high a).act

/-- Tuples in the default target band of depth ≥ a, given as an image. -/
def stepTarget (P : G.Pair) (s : J → ℝ) (a : ℝ) :
    (J → Series Bool X) →ₗ[R C] (J → Series Bool X) :=
  LinearMap.piMap fun j => (P.high a * P.strip false 0 (s j)).act

/-- Cokernel on the step, expressed as an image: the tuples as above modulo
those in the image of restriction. -/
def stepDefect (a : ℝ) :=
  (LinearMap.range (stepRestriction V a)).mkQ ∘ₗ stepTarget P s a

/-- On the default source band in the window, the kernel of branch restriction
to the window. -/
def windowKernel (r a b : ℝ) : Submodule (R C) (Series Bool X) :=
  LinearMap.range (tile P false 0 r a b).act ⊓ LinearMap.ker (imageWindow V a b)

private def packet (P : G.Pair) (s : J → ℝ) (a b : ℝ) :
    (J → Series Bool X) →ₗ[R C] (J → Series Bool X) :=
  LinearMap.piMap fun j => (tile P false 0 (s j) a b).act

private lemma packet_eq (y : J → Series Bool X) (j) :
    packet P s a b y j = trim P b (stepTarget P s a y j) := LM.act_mul ..

private lemma image_eq' (x : Series Bool X) (j) :
    imageWindow V a b x j = trim P b (stepRestriction V a x j) := rfl

private lemma restriction_strip (x : Series Bool X) (j) :
    (P.strip false 0 (s j)).act (stepRestriction V a x j) =
      stepRestriction V a x j := rep_strip (V j) _

variable [Length C] [Length.Complete C]

lemma mem_stepTarget {y : J → Series Bool X} :
    y ∈ LinearMap.range (stepTarget P s a) ↔
      ∀ j, P.geo.Depth (y j) a ∧
        (P.strip false 0 (s j)).act (y j) = y j := by
  constructor
  · rintro ⟨x, rfl⟩ j
    exact mem_step.mp ⟨x j, rfl⟩
  · intro h
    refine ⟨y, ?_⟩
    funext j
    change (P.high a * P.strip false 0 (s j)).act (y j) = _
    rw [LM.act_mul, (h j).2, (high_fix ..).mpr (h j).1]

lemma range_le_step :
    LinearMap.range (stepRestriction V a) ≤ LinearMap.range (stepTarget P s a) := by
  rintro _ ⟨x, rfl⟩
  exact mem_stepTarget.mpr fun j =>
    ⟨depth_rep (V j) (depth_high ..), restriction_strip V ..⟩

lemma mem_kernel {x} :
    x ∈ windowKernel V r a b ↔ P.geo.Depth x a ∧
      (P.strip false 0 r).act x = x ∧ trim P b x = x ∧
        ∀ j, P.geo.Depth ((V j).rep.act x) b := by
  rw [windowKernel, Submodule.mem_inf, mem_tile, LinearMap.mem_ker,
    and_assoc, and_assoc]
  refine and_congr_right fun hx => ?_
  simp only [funext_iff, image_of_depth V b _ hx, Pi.zero_apply, trim_zero]

private lemma range_le_packet :
    LinearMap.range (imageWindow V a b) ≤ LinearMap.range (packet P s a b) := by
  rintro _ ⟨x, rfl⟩
  exact ⟨imageWindow V a b x, funext (tile_image V a b x)⟩

variable [Fintype J] {V} (D : Split U V) {c : ℝ} (cost : D.Cost c)
include cost

private lemma depth_combine {y : J → Series Bool X}
    (hy : ∀ j, P.geo.Depth (y j) b) :
    P.geo.Depth (∑ j, (D.put j).act (y j)) (b - c) :=
  P.geo.depth_sum (fun j _ => (cost j).depth (hy j))

private lemma kernel_depth {x} (hx : x ∈ windowKernel V r a b) :
    P.geo.Depth x (b - c) := by
  obtain ⟨-, hx, -, hk⟩ := (mem_kernel V).mp hx
  have h := depth_combine D cost hk
  simp only [← LM.act_mul, D.input, ← LM.act_sum, D.surjective,
    rep_fix U hx] at h
  exact h

private lemma kernel_le {a' : ℝ} (h : a' ≤ b - c) :
    windowKernel V r a b ≤ windowKernel V r a' b := by
  intro x hx
  refine (mem_kernel V).mpr ⟨?_, ((mem_kernel V).mp hx).2⟩
  exact (kernel_depth D cost hx).mono h

private lemma tail (h : a ≤ b - c) {y : J → Series Bool X}
    (hy : ∀ j, P.geo.Depth (y j) b)
    (hs : ∀ j, (P.strip false 0 (s j)).act (y j) = y j) :
    y ∈ LinearMap.range (stepRestriction V a) := by
  let x := ∑ j, (D.put j).act (y j)
  have hx : P.geo.Depth x a :=
    (depth_combine D cost hy).mono h
  refine ⟨x, ?_⟩
  funext i
  change (V i).rep.act ((P.high a).act x) = _
  rw [(high_fix ..).mpr hx]
  unfold x
  rw [map_sum, Finset.sum_eq_single i]
  · rw [← LM.act_mul, D.read, _root_.ite_eq_left rfl, rep_fix _ (hs i)]
  · intro j _ hji
    rw [← LM.act_mul, D.read, _root_.ite_eq_right (Ne.symm hji), LM.act_zero]
  · simp

private lemma defect_key (h : a ≤ b - c) (y) :
    packet P s a b y ∈ LinearMap.range (imageWindow V a b) ↔
      stepTarget P s a y ∈ LinearMap.range (stepRestriction V a) := by
  constructor
  · rintro ⟨x, hx⟩
    have hz : stepTarget P s a y - stepRestriction V a x ∈
        LinearMap.range (stepRestriction V a) := by
      apply tail D cost h
      · intro j
        rw [← trim_zero, Pi.sub_apply, map_sub, sub_eq_zero, ← image_eq',
          ← packet_eq, hx]
      · intro j
        rw [Pi.sub_apply, map_sub, restriction_strip,
          (mem_stepTarget.mp ⟨y, rfl⟩ j).2]
    exact (Submodule.sub_mem_iff_left _ (LinearMap.mem_range_self _ x)).mp hz
  · rintro ⟨x, hx⟩
    exact ⟨x, funext fun _ => by rw [image_eq', packet_eq, hx]⟩

private lemma ker_quot (h : a ≤ b - c) :
    LinearMap.ker ((LinearMap.range (imageWindow V a b)).mkQ ∘ₗ packet P s a b) =
      LinearMap.ker (stepDefect V a) := by
  rw [stepDefect, LinearMap.ker_comp, LinearMap.ker_comp, Submodule.ker_mkQ,
    Submodule.ker_mkQ]
  exact Submodule.ext (defect_key D cost h)

omit cost

variable (hs : ∀ j, 0 ≤ s j) (hw : ∑ j, s j = r)
include hs hw

private lemma rank_packet (hab : a ≤ b) :
    RankEq (packet P s a b) (density len P * r * (b - a)) := by
  have hsum : (∑ j, density len P * (s j - 0) * (b - a)) = density len P * r * (b - a) := by
    simp only [sub_zero, ← Finset.sum_mul, ← Finset.mul_sum, hw]
  rw [← hsum]
  exact RankEq.piMap (fun j => rank_tile (hs j) hab)

variable (hc : 0 ≤ c)
include cost hc

private lemma bridge (h : a ≤ b - c) :
    let μ := mass C (LinearMap.range (stepDefect V a))
    RankEq (stepDefect V a) μ ∧
    RankEq (imageWindow V a b) (density len P * r * (b - a) - μ) ∧
    Nice C (windowKernel V r a b) ∧ mass C (windowKernel V r a b) = μ := by
  have hr : 0 ≤ r := hw ▸ Finset.sum_nonneg (fun j _ => hs j)
  have hab : a ≤ b := by linarith
  have hrk : RankEq (tile P false 0 r a b).act (density len P * r * (b - a)) := by
    simpa using rank_tile (P := P) (i := false) hr hab
  have hpack := rank_packet (P := P) hs hw hab
  let k := mass C (LinearMap.range (imageWindow V a b))
  have hk : RankEq (imageWindow V a b) k := ⟨nice_imageWindow V U D.projects a b, rfl⟩
  have hfact := hk.of_range_eq (range_from_tile V U D.projects)
  have hdef := (hk.quot_range hpack (range_le_packet V)).of_ker_eq (ker_quot D cost h)
  dsimp only
  rw [hdef.eq, sub_sub_cancel]
  exact ⟨hdef, hk, hrk.intersection hfact⟩

/-- Colength of branch restriction on filtration steps, defined using step 0;
see `index_windows`. -/
def colength (V : ∀ j, Slot P (s j)) : ℝ :=
  mass C (LinearMap.range (stepDefect V 0))

/-- With equal source and total target widths, branch index can equivalently be computed

* on any step as the cokernel length;
* as volume minus rank on any sufficiently wide window;
* on such a window as the kernel length.

Here `Nice` and `RankEq` also assert that we're measuring modules actually coming
from objects in the length category. -/
lemma index_windows (h : a + c ≤ b) :
    RankEq (stepDefect V a) (colength V) ∧
    RankEq (imageWindow V a b) (density len P * r * (b - a) - colength V) ∧
    Nice C (windowKernel V r a b) ∧ mass C (windowKernel V r a b) = colength V := by
  let t := max a 0 + c
  have ha : a ≤ t - c := by simp [t]
  have ht : 0 ≤ t - c := by simp [t]
  have eq : windowKernel V r a t = windowKernel V r 0 t :=
    le_antisymm (kernel_le D cost ht) (kernel_le D cost ha)
  have he : colength V = mass C (LinearMap.range (stepDefect V a)) := by
    rw [← (bridge D cost hs hw hc ha).2.2.2, eq]
    exact (bridge D cost hs hw hc ht).2.2.2.symm
  rw [he]
  exact bridge D cost hs hw hc (by linarith)

end Energy

namespace Paint
variable [Length C] [Length.Complete C] {p : Nat.Primes} (D : Paint p U)
  {B : ℝ} (hr : 0 ≤ r) (hb : 0 ≤ B) (cost : D.split.Cost (B * r))
include hr hb cost

lemma index_colength (a : ℝ) : D.index len B a = colength D.slot := by
  have hp : 0 < (p : ℝ) := by exact_mod_cast p.prop.pos
  have hw : ∑ _ : ZMod p, r / (p : ℝ) = r := by
    rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    field_simp
  have hk := D.rank_imageWindow (mul_nonneg hb hr) a
  have e := hk.unique (index_windows D.split cost (fun _ => by positivity)
    hw (mul_nonneg hb hr) le_rfl).2.1
  rw [add_sub_cancel_left] at e
  exact sub_right_inj.mp e

/-- In the presence of the cost bound, the index is independent of a. -/
lemma index_eq (a a' : ℝ) :
    D.index len B a = D.index len B a' := by
  rw [D.index_colength hr hb cost, D.index_colength hr hb cost]

end Paint
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb
