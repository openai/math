module

public import OAI.NumberTheory.Langlands.BlochKato.Weave.Split
public import OAI.NumberTheory.Langlands.BlochKato.Surface.Slot
import OAI.NumberTheory.Langlands.Profile.ZoomBasic

/-!
# Common trays for one profile and its translate (D8)

Given short disjoint ages with finite signals, we can express both the ages
and their translates in a common refinement, varying continuously with
the relative coordinate of translation.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato
namespace Weave

open Analysis.Langlands

open Set Age

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- Scaled left translation for D8. -/
def swing (g : TimeGroup G) : Age G →ₗ[ℝ] Age G := rt g • leftLinear g⁻¹

lemma swing_apply (g : TimeGroup G) (a : Age G) :
    swing g a = rt g • a.left g⁻¹ := rfl

lemma move_nn {a : Age G} (g : TimeGroup G) (n : 0 ≤ a) :
    0 ≤ a.left g⁻¹ := by
  apply Age.le_iff.mpr
  intro z
  rw [left_apply, Age.zero_apply]
  exact mul_nonneg (inv_nonneg.mpr (rt_pos _).le) (n _)

lemma swing_nn {a : Age G} (n : 0 ≤ a) (g : TimeGroup G) : 0 ≤ swing g a :=
  smul_nonneg (rt_pos _).le (move_nn g n)

lemma swing_compact {a : Age G} (c : a.Compact) (g : TimeGroup G) :
    (swing g a).Compact := (c.left _).smul _

lemma swing_profile {a : Age G} (n : 0 ≤ a) (c : a.Compact) (g : TimeGroup G) :
    (swing g a).toProfile = a.toProfile.zoom g⁻¹ := by
  ext z
  rw [Profile.zoom_apply, toProfile_apply_of_nonneg c n,
    toProfile_apply_of_nonneg (swing_compact c g) (swing_nn n g)]
  change swing g a z = _ / u g⁻¹
  rw [swing_apply, Age.smul_apply, left_apply, rt_inv, inv_inv, u_inv, div_inv_eq_mul,
    ← rt_mul_rt]
  ring

lemma move_gleams {a : Age G} (n : 0 ≤ a) (c : a.Compact) :
    Gleams (fun g : TimeGroup G => a.left g⁻¹) := by
  have sw : Gleams (fun g => swing g a) :=
    ⟨swing_nn n, swing_compact c,
      (Profile.continuous_zoom (continuous_const (y := a.toProfile)) continuous_inv).congr
        (fun g => (swing_profile n c g).symm)⟩
  have e : (fun g : TimeGroup G => a.left g⁻¹) = (fun g => (rt g)⁻¹ • swing g a) := by
    funext g
    rw [swing_apply, inv_smul_smul₀ (rt_pos _).ne']
  rw [e]
  exact sw.smul (fun g => inv_nonneg.mpr (rt_pos g).le)
    (continuous_rt.inv₀ (fun g => (rt_pos g).ne'))

lemma short_compact {a : Age G} (h : Surface.Short a) : a.Compact := by
  obtain ⟨_, _, _, h⟩ := h
  exact h.compact isCompact_Icc.isBounded

private lemma short_left {f : Age G} (h : Surface.Short f) (g : TimeGroup G) :
    Surface.Short (f.left g) := by
  obtain ⟨a, b, e, h⟩ := h
  refine ⟨a + g.1.toAdd, b + g.1.toAdd, by linarith, (h.left g).mono ?_⟩
  intro x hx
  change -g.1.toAdd + x ∈ Icc a b at hx
  rcases hx with ⟨h₁, h₂⟩
  constructor <;> linarith

variable {ι κ X : Type} [Fintype ι] [Fintype κ] [TopologicalSpace X]

/-- Expression as refinements. -/
structure Warp (z : κ → X → Age G) (f : ι → X → Age G) where
  prev : κ → ι
  w : κ → X → ℝ
  nn j g : 0 ≤ w j g
  continuous j : Continuous (w j)
  span (a : ι → ℝ) g : ∑ j, (w j g * a (prev j)) • z j g = ∑ i, a i • f i g
  part j g : w j g • z j g ≤ f (prev j) g

def Warp.scale {z : κ → X → Age G} {f : ι → X → Age G} (L : Warp z f)
    {c : X → ℝ} (n : ∀ g, 0 ≤ c g) (cc : Continuous c) :
    Warp z (fun i g => c g • f i g) where
  prev := L.prev
  w j g := c g * L.w j g
  nn j g := mul_nonneg (n g) (L.nn j g)
  continuous j := cc.mul (L.continuous j)
  span a g := by
    calc
      _ = c g • ∑ j, (L.w j g * a (L.prev j)) • z j g := by
        simp only [Finset.smul_sum, smul_smul, mul_assoc]
      _ = _ := by rw [L.span, Finset.smul_sum]; exact Finset.sum_congr rfl fun _ _ => smul_comm ..
  part j g := by
    rw [mul_smul]
    exact smul_le_smul_of_nonneg_left (L.part j g) (n g)

namespace Palette

lemma short_dye {P : Palette G X ι} (s : ∀ i g, Surface.Short (P.f i g))
    (r : P.colors) (g : X) : Surface.Short ((P.dye r).p g) := by
  obtain ⟨i, t⟩ := P.active r
  obtain ⟨a, b, h, m⟩ := s i g
  refine ⟨a, b, h, fun z hz => ?_⟩
  have le := Age.le_iff.mp (P.fragment r g i) z
  rw [m z hz, Age.smul_apply] at le
  apply le_antisymm _ ((P.dye r).gleams.nonneg ..)
  by_contra! hp
  exact le.not_gt (mul_pos t hp)

variable {P : Palette G X (Bool × ι)}

lemma unique {b : Bool}
    (sep : ∀ g, Pairwise fun i j => P.f (b, i) g ⊓ P.f (b, j) g = 0)
    (r : P.colors) : ∃ i, ∀ j ≠ i, r.val (b, j) = 0 := by
  by_cases e : ∃ i, 0 < r.val (b, i)
  · obtain ⟨i, t⟩ := e
    refine ⟨i, fun j ne => ?_⟩
    by_contra a
    have s := lt_of_le_of_ne (P.nonneg r _) (Ne.symm a)
    obtain ⟨g, z, pos, eg⟩ := r.property
    have h := DFunLike.congr_fun (sep g ne) z
    rw [Age.inf_apply, Age.zero_apply, ← P.dir_mul, ← P.dir_mul g z (b, i), eg] at h
    exact (lt_min (mul_pos s pos) (mul_pos t pos)).ne h.symm
  · push Not at e
    obtain ⟨⟨_, i⟩, _⟩ := P.active r
    exact ⟨i, fun j _ => le_antisymm (e j) (P.nonneg ..)⟩

lemma warp {b : Bool}
    (sep : ∀ g, Pairwise fun i j => P.f (b, i) g ⊓ P.f (b, j) g = 0) :
    Nonempty (Warp (fun r : P.colors => (P.dye r).p) (fun i => P.f (b, i))) := by
  choose v hv using unique sep
  refine ⟨v, fun r _ => r.val (b, v r), fun _ _ => P.nonneg .., fun _ => continuous_const,
    fun a g => ?_, fun r g => P.fragment r g _⟩
  calc
    _ = ∑ r : P.colors, ∑ i, a i • r.val (b, i) • (P.dye r).p g := by
      refine Finset.sum_congr rfl (fun r _ => ?_)
      rw [Finset.sum_eq_single (v r)]
      · rw [smul_smul, mul_comm]
      · intro j _ ne
        rw [hv r j ne, zero_smul, smul_zero]
      · simp
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [← Finset.smul_sum, P.partition]

end Palette

/-- Uniform common refinement; right side translated as in D8. -/
structure Splice (f f' : ι → Age G) where
  κ : Type
  [fintype : Fintype κ]
  z : κ → TimeGroup G → Age G
  gleams j : Gleams (z j)
  short j g : Surface.Short (z j g)
  sep g : Pairwise fun j k => z j g ⊓ z k g = 0
  L : Warp z (fun i _ => f i)
  R : Warp z (fun i g => swing g (f' i))

attribute [instance] Splice.fintype

lemma splice {f : ι → Age G} (n : ∀ i, 0 ≤ f i) (s : ∀ i, Surface.Short (f i))
    (sep : Pairwise fun i j => f i ⊓ f j = 0)
    (fin : ∀ i, (range (f i).sig).Finite) :
    Nonempty (Splice f f) := by
  have c i := short_compact (s i)
  let P : Palette G (TimeGroup G) (Bool × ι) := {
    f := fun i g => if i.1 then (f i.2).left g⁻¹ else f i.2
    gleams
      | (false, i) => Gleams.const (n i) (c i)
      | (true, i) => move_gleams (n i) (c i)
    fin := by
      rintro ⟨b, i⟩
      apply (fin i).subset
      rintro _ ⟨⟨g, z⟩, rfl⟩
      cases b
      · exact ⟨z, rfl⟩
      · change ((f i).left g⁻¹).sig z ∈ _
        rw [sig_left]
        exact mem_range_self _
  }
  obtain ⟨L⟩ := Palette.warp (P := P) (b := false) (fun _ => sep)
  have sep' (g : TimeGroup G) : Pairwise fun i j => P.f (true, i) g ⊓ P.f (true, j) g = 0 := by
    intro i j ne
    change (f i).left g⁻¹ ⊓ (f j).left g⁻¹ = 0
    rw [← left_inf, sep ne, left_zero]
  obtain ⟨R⟩ := Palette.warp sep'
  have hs : ∀ i g, Surface.Short (P.f i g) := by
    rintro ⟨_ | _, i⟩ _
    · exact s _
    · exact short_left (s i) _
  exact ⟨{
    κ := P.colors
    z := fun r => (P.dye r).p
    gleams r := (P.dye r).gleams
    short := Palette.short_dye hs
    sep g _ _ := P.sep g
    L := L
    R := R.scale (fun g => (rt_pos g).le) continuous_rt
  }⟩

end Weave

end OAI.NumberTheory.Langlands.BlochKato
