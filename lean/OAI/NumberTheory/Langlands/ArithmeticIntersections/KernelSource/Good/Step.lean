module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.LowTest
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GermAPI

/-!
# Successive conditions: contact across a step and masked gap bound
-/
@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Filter _root_.MeasureTheory TimeGroup
open scoped Topology ENNReal

variable {G : Type} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [Group G] [IsTopologicalGroup G] [CompactSpace G]
  {R : Arith} {P : PrimePlaces R} {s : Sample P G} {m : ℝ} [GermMaskAPI]
  {k : KernelSource R G} {A : R.Bundle}

namespace KernelSource.Good

open Combinatorics.Langlands

variable {w : ℝ} (hk : k.Good s m) (hw : 0 ≤ w)
  {γ : ReturnGerm P} (hγ : γ.Selected s)

include hk hw hγ

/-- Long step of contact ending at short window. -/
private lemma step {b d l H a p q r : ℝ} {V : Profile.Cell G}
    (hl' : l ≤ H)
    (hV : ∀ z ∈ V.right (γ.theta s), scale z ∈ Set.Icc l H)
    (ha : 0 ≤ a) (hp : 0 ≤ p) (hr : 0 < r) (hro : r < a+p) (hq : q ≤ a+p-r)
    (hb : m*(H*(a+p)) ≤ b) (hd : 0 < d) (hd' : d ≤ m*(l*r)) :
    let T := k.T w
    let high (_ : ℝ) := k.ker w ((V.right (γ.theta s)).layer a)
    let low t n := k.ker w ((V.layer t).right (tauBack n))
    γ.project T b d (γ.bar T b high ⊓ γ.bar T b (low p)) ≤ γ.bar T d (low q) := by
  intro T high low
  have hm := hk.sample.pos
  have ht := hr.trans hro
  let L := d/m/r
  let U := b/m/(a+p)
  have hL : L ≤ l := (div_le_iff₀ hr).mpr ((div_le_iff₀' hm).mpr hd')
  have hU : H ≤ U := (le_div_iff₀ ht).mpr ((le_div_iff₀' hm).mpr hb)
  have h := (hk.contact γ hγ hw (show 0 < L by unfold L; positivity)
    (hL.trans (hl'.trans hU)) _
    (fun z hz => ⟨hL.trans (hV z hz).1, (hV z hz).2.trans hU⟩) ha hp hr hro).2
  rw [show m*(U*(a+p)) = b by unfold U; field_simp,
    show m*(L*r) = d by unfold L; field_simp, γ.projects_iff] at h
  simp only [Profile.Cell.layer_right, ← Profile.right_mul, mul_inv_cancel_left] at h
  unfold high
  rw [Profile.Cell.layer_right]
  apply h.trans
  exact (hγ.good hk.sample.places).bar_mono T d
    (fun _ => hk.ker_antitone hw (Profile.right_mono _ (Profile.Cell.layer_mono le_rfl hq)))

omit hk hw hγ in
private lemma mask (B : R.Bundle) (hg : γ.Good) {b d : ℝ} (hd : d ≤ b)
    {U V Q : ℝ → B.Cut} (h :
      γ.project B b d (γ.bar B b U ⊓ γ.bar B b V) ≤ γ.bar B d Q)
    (Y : ℝ → A.Cut) :
    let M := A.tensor B
    let L c Z := γ.bar M c (fun n => (Y n).boxPlus (Z n))
    γ.project M b d (L b U ⊓ L b V) ≤ L d Q := by
  intro M L
  let F c Z := γ.right A B c Z ⊔ γ.left A B c (γ.bar A c Y)
  have hF c : ScalesGap _ (F c) := hg.sup_left A B c (fun i => Y i.1)
  have hL c Z : L c Z = F c (γ.bar B c Z) :=
    (hg.bar_boxPlus A B c Y Z).trans (sup_comm ..)
  have hp Z : γ.project M b d (F b Z) = F d (γ.project B b d Z) := by
    unfold F
    rw [(γ.project_gc M b d).galois.l_sup, (γ.cyl_right A B).project hd,
      (γ.cyl_left A B).project hd, hg.project_bar A hd]
  rw [hL, hL, hL, ← (hF b).inf, hp]
  exact (hF d).mono h

variable {V : Profile.Cell G} {F : Profile G} {X Y : ℝ → A.Cut}

private lemma witness_gap {a : ℝ} (ha : 0 ≤ a)
    (hf : (V.right (γ.theta s)).layer a ≤ F) (b : ℝ) (X Y : ℝ → A.Cut) :
    let E n := (X n).boxPlus (k.ker w F)
    let W n := (Y n).boxPlus (k.ker w ((V.right (γ.theta s)).layer a))
    let M := A.tensor (k.T w)
    gap (γ.bar M b E) (γ.bar M b W) ≤ γ.directed A b X Y * (k.mult * (V.size * a)) := by
  intro E W M
  let T := k.T w
  let Z := k.ker w ((V.right (γ.theta s)).layer a)
  let high (_ : ℝ) := Z
  have hg := hγ.good hk.sample.places
  let L R := γ.left A T b R ⊔ γ.right A T b (γ.bar T b high)
  have hL : ScalesGap (T.rank - rk Z) L := by
    have h := hg.sup_right A T b (fun _ => Z)
    rw [γ.lim_const] at h
    exact h
  have he : γ.bar M b E ≤ L (γ.bar A b X) := by
    unfold L
    rw [← hg.bar_boxPlus A T b X high]
    exact hg.bar_mono M b fun n => Sb.boxPlus_mono le_rfl (hk.ker_antitone hw hf)
  have hw' : γ.bar M b W = L (γ.bar A b Y) := hg.bar_boxPlus A T b Y high
  apply (gap_mono_left he _).trans
  rw [hw', hL.map_gap, γ.directed_eq]
  refine mul_le_mul_of_nonneg_left ?_ (gap_nonneg ..)
  unfold Z T
  rw [hk.source.rank hw]
  apply (hk.codim_ker_le hw _).trans_eq
  rw [Profile.Cell.layer_right, Profile.mass_right, V.mass_layer ha]

/-- Witness at a germ. `a` high thickness, `y` tag scale; `η` mesh ratio. -/
lemma step_witness {η y a t d M c : ℝ} (hη : 1 < η)
    (hy : 0 < y) (ha : 0 < a) (ht : 0 ≤ t) (hM : a ≤ M)
    (hf : (V.right (γ.theta s)).layer a ≤ F)
    (hV : ∀ z ∈ V.right (γ.theta s), scale z ∈ Set.Icc (y/η) (η*y))
    (hd : 0 < d) (hlo : m * (y / η^3 * a) ≤ d) (hhi : d ≤ m * (y / η^2 * a))
    (hc : 0 ≤ c) (h :
      let b := m * (η*y*(a+t))
      γ.directed A b X Y ≤ b*c) :
    let E n := (X n).boxPlus (k.ker w F)
    let B := A.tensor (k.T w)
    let S u := k.lowTest w A Y (V.layer u)
    ∃ b ≥ d, ∃ W : γ.Cut B b,
      gap (γ.bar B b E) W ≤ d * (η^4 * k.mult * (V.size * (t+M)) * c) ∧
      ∀ (p q : ℝ), 0 ≤ p → p ≤ t → q ≤ p + (a - a/η) →
        γ.project B b d (γ.bar B b (S p) ⊓ W) ≤ γ.bar B d (S q) := by
  intro E B S
  have hm := hk.sample.pos
  have hη' := zero_lt_one.trans hη
  have hL : y / η ≤ η * y := calc
    _ ≤ y := div_le_self hy.le hη.le
    _ ≤ _ := le_mul_of_one_le_left hy.le hη.le
  have hs : d ≤ m * (y/η * (a/η)) := hhi.trans_eq (by ring)
  have hr : a/η < a := div_lt_self ha hη
  let b := m * (η*y*(a+t))
  have hb : d ≤ b := by
    apply hs.trans
    have ht' : a/η ≤ a+t := hr.le.trans (le_add_of_nonneg_right ht)
    exact mul_le_mul_of_nonneg_left (mul_le_mul hL ht' (by positivity) (by positivity)) hm.le
  let high (_ : ℝ) := k.ker w ((V.right (γ.theta s)).layer a)
  refine ⟨b, hb, γ.bar B b (fun n => (Y n).boxPlus (high n)), ?_, ?_⟩
  · apply (witness_gap hk hw hγ ha.le hf b X Y).trans
    have hv := V.size_nonneg
    have hk' := hk.mult_pos
    calc
      _ ≤ (b*c) * (k.mult * (V.size * a)) := mul_le_mul_of_nonneg_right h (by positivity)
      _ = (m * (y / η^3 * a)) * (η^4 * k.mult * (V.size * (t+a)) * c) := by
            unfold b
            field_simp
            ring
      _ ≤ _ := by gcongr
  · intro p q hp hpt hq
    have hb' : m * (η*y*(a+p)) ≤ b := by unfold b; gcongr
    rw [inf_comm]
    exact mask _ (hγ.good hk.sample.places) hb
      (step hk hw hγ hL hV ha.le hp (by positivity)
        (hr.trans_le (le_add_of_nonneg_right hp))
        (hq.trans_eq (by ring)) hb' hd hs) Y

end KernelSource.Good
end OAI.NumberTheory.Langlands.ArithmeticIntersections
