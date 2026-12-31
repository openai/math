module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzFrame
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorPull4
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Mat.GeoLorentzComplete
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzNormal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Smooth projection to null frames

A nonzero null column can be given a null partner by elementary algebra, smoothly
correcting an approximate partner. Using completion relative to this pair
we get a smooth correction algorithm accepting nearby metrics and a given
first (null) column (`NullFrame.exists_project`). We also give the more
general initial construction `buildNull`, working around any input with
null column and perpendicular, positive screen (without having yet chosen
partner or normalized a frame).
-/

public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false
open scoped Accelerate FastAdditive

open Filter Topology

open Mat

variable {g F : Mat 4} {k l : X 4}

-- Columns: first and last are a normalized null pair; middle form a completion.

private def pair (k l : X 4) : Mat 4 2 := fun i => ![k i, l i]

private def mid (F : Mat 4) : Mat 4 2 := fun i => ![F i 1, F i 2]

private def join (k l : X 4) (B : Mat 4 2) : Mat 4 :=
  fun i => ![k i, B i 0, B i 1, l i]

private def swapForm : Mat 2 := ![![0, 1], ![1, 0]]

private lemma swap_det : swapForm.det ≠ 0 := by
  rw [det, Matrix.det_fin_two]
  norm_num [swapForm]

private lemma four {P : Fin 4 → Prop} : (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 := by
  rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_two]
  rfl

private lemma joined (hs : g.Symm) (h : g.pull (pair k l) = swapForm)
    {B : Mat 4 2} (hb : Completes g (pair k l) B) :
    NullFrame g (join k l B) := by
  have pp := pull_eq_iff.mp h
  have bb := pull_eq_iff.mp hb.gram
  have pb := hb.col
  have bp (i j) := (hs.bil _ _).trans (pb j i)
  simp only [NullFrame, pull_eq_iff, four]
  exact ⟨⟨pp 0 0, pb 0 0, pb 0 1, pp 0 1⟩,
         ⟨bp 0 0, bb 0 0, bb 0 1, bp 0 1⟩,
         ⟨bp 1 0, bb 1 0, bb 1 1, bp 1 1⟩,
         ⟨pp 1 0, pb 1 0, pb 1 1, pp 1 1⟩⟩

private lemma pairF (h : NullFrame g F) :
    g.pull (pair (F.col 0) (F.col 3)) = swapForm := by
  have e := pull_eq_iff.mp h
  simp only [pull_eq_iff, Fin.forall_fin_two]
  exact ⟨⟨e 0 0, e 0 3⟩, e 3 0, e 3 3⟩

private lemma completesF (h : NullFrame g F) :
    Completes g (pair (F.col 0) (F.col 3)) (mid F) := by
  have e := pull_eq_iff.mp h
  apply Completes.of_col <;> simp only [Fin.forall_fin_two]
  · exact ⟨⟨e 0 1, e 0 2⟩, e 3 1, e 3 2⟩
  · exact ⟨⟨e 1 1, e 1 2⟩, e 2 1, e 2 2⟩

private lemma gram_pair (hs : g.Symm) (hk : g.bil k k = 0) (hl : g.bil l l = 0)
    (he : g.bil k l = 1) : g.pull (pair k l) = swapForm := by
  simp only [pull_eq_iff, Fin.forall_fin_two]
  exact ⟨⟨hk, he⟩, (hs.bil l k).trans he, hl⟩

lemma IsLorentz.complete_null (h : IsLorentz g) (hk : g.bil k k = 0)
    (hl : g.bil l l = 0) (he : g.bil k l = 1) :
    ∃ F : Mat 4, NullFrame g F ∧ F.col 0 = k ∧ F.col 3 = l := by
  have p := gram_pair h.symm hk hl he
  have neg : ∃ x, (g.pull (pair k l)).bil x x < 0 := by
    rw [p]
    refine ⟨![1, -1], ?_⟩
    norm_num [Mat.bil, Fin.sum_univ_two, swapForm]
  obtain ⟨B, c⟩ := exists_completes (n := 2) rfl h (by rw [p]; exact swap_det) neg
  exact ⟨_, joined h.symm p c, rfl, rfl⟩

private def partner (g : Mat 4) (k u : X 4) : X 4 :=
  let v := (g.bil k u)⁻¹ • u
  v - (g.bil v v / 2) • k

private lemma partnerF (h : NullFrame g F) :
    partner g (F.col 0) (F.col 3) = F.col 3 := by
  have e : nullMink 0 3 = 1 := rfl
  have z : nullMink 3 3 = 0 := rfl
  simp [partner, pull_eq_iff.mp h, e, z]

private lemma partner_ok (hs : g.Symm) (hk : g.bil k k = 0) {u : X 4}
    (hu : g.bil k u ≠ 0) :
    g.bil (partner g k u) (partner g k u) = 0 ∧ g.bil k (partner g k u) = 1 := by
  let v := (g.bil k u)⁻¹ • u
  let a := g.bil v v / 2
  have e : g.bil k v = 1 := by
    rw [bil_smul_right, smul_eq_mul, inv_mul_cancel₀ hu]
  have p : g.bil k (v - a • k) = 1 := by
    rw [bil_sub_right, e, bil_smul_right, hk, smul_zero, sub_zero]
  refine ⟨?_, p⟩
  change g.bil (v - a • k) (v - a • k) = 0
  rw [bil_sub_left, bil_smul_left g _ k, p, bil_sub_right, bil_smul_right g v _ k, hs.bil v k, e,
    smul_eq_mul]
  unfold a
  ring

lemma exists_dual_light (hs : g.Symm) (hk : g.bil k k = 0) {u : X 4}
    (hu : g.bil k u ≠ 0) : ∃ l, g.bil l l = 0 ∧ g.bil k l = 1 :=
  ⟨_, partner_ok hs hk hu⟩

/-! ## Smooth construction -/

private abbrev Seed := Mat 4 × X 4 × Mat 4 2 × X 4

private def dual (p : Seed) : X 4 := partner p.1 p.2.1 p.2.2.2

private def couple (p : Seed) : Mat 4 2 := pair p.2.1 (dual p)

private def corrected (p : Seed) := finish p.1 (couple p) p.2.2.1

/-- Construct a null frame given the first null column k, two candidate screen vectors,
and a test vector v pairing nontrivially with k. -/
def buildNull (p : Mat 4 × X 4 × Mat 4 2 × X 4) : Mat 4 :=
  join p.2.1 (dual p) (corrected p)

lemma buildNull_col (p : Mat 4 × X 4 × Mat 4 2 × X 4) :
    (buildNull p).col 0 = p.2.1 := by unfold buildNull; rfl

private lemma baseC (p : Seed) : CAt ⊤ (fun z => z.1.bil z.2.1 z.2.2.2) p :=
  CAt.bil contDiffAt_fst contDiffAt_snd.fst contDiffAt_snd.snd.snd

private lemma dualC {p : Seed} (hne : p.1.bil p.2.1 p.2.2.2 ≠ 0) :
    CAt ⊤ dual p := by
  have v := ((baseC p).inv hne).smul contDiffAt_snd.snd.snd
  exact v.sub (((CAt.bil contDiffAt_fst v v).div_const _).smul contDiffAt_snd.fst)

private lemma packC {p : Seed} (hne : p.1.bil p.2.1 p.2.2.2 ≠ 0) :
    CAt ⊤ (fun z => (z.1, couple z, z.2.2.1)) p := by
  refine contDiffAt_fst.prodMk (ContDiffAt.prodMk (CAt.mat_iff.mpr ?_) contDiffAt_snd.snd.fst)
  intro i
  rw [Fin.forall_fin_two]
  exact ⟨contDiffAt_pi.mp contDiffAt_snd.fst i, contDiffAt_pi.mp (dualC hne) i⟩

private lemma core {z : Seed} (hv : z.1.bil z.2.1 z.2.2.2 ≠ 0)
    (det : (z.1.pull (couple z)).det ≠ 0)
    (pos : (z.1.pull (projectAway z.1 (couple z) z.2.2.1)).PosDef) :
    ∀ᶠ p in 𝓝 z, CAt ⊤ buildNull p ∧
      (p.1.Symm → p.1.bil p.2.1 p.2.1 = 0 → NullFrame p.1 (buildNull p)) := by
  filter_upwards [(baseC z).continuousAt.eventually_ne hv,
    (packC hv).continuousAt.eventually (finish_ok_of_project det pos)] with p np hp
  constructor
  · have c : CAt ⊤ corrected p := (hp.1.comp p (packC np) :)
    apply CAt.mat_iff.mpr
    intro i
    refine four.mpr ⟨?_, ?_, ?_, ?_⟩
    · exact contDiffAt_pi.mp contDiffAt_snd.fst i
    · exact c.entry i 0
    · exact c.entry i 1
    · exact contDiffAt_pi.mp (dualC np) i
  intro hs hk
  obtain ⟨hl, e⟩ := partner_ok hs hk np
  exact joined hs (gram_pair hs hk hl e) (hp.2 hs)

/-- Removing the component in a null pair preserves the screen Gram if
the screen is already perpendicular to the first null column. -/
private lemma preserve (hs : g.Symm) {A B : Mat 4 2}
    (ha : g.pull A = swapForm) (ho : ∀ i, g.bil (A.col 0) (B.col i) = 0) :
    g.pull (projectAway g A B) = g.pull B := by
  have d : (g.pull A).det ≠ 0 := ha ▸ swap_det
  let c (i) := (g.proj A).mv (B.col i)
  -- Projections have zero second component, hence pair to zero.
  have zero i : c i 1 = 0 := by
    have h : (g.pull A).bil (axis _ 0) (c i) = 0 := by
      rw [bil_proj d, ← col_eq_mv, ho]
    simpa [ha, bil_axis_left, mv_apply, Fin.sum_univ_two, swapForm] using h
  apply pull_eq_iff.mpr
  intro i j
  change g.bil (B.col i - A.mv (c i)) (B.col j - A.mv (c j)) = _
  rw [bil_sub_left, orth_proj d, sub_zero, bil_sub_right, bil_col, hs.bil _ (A.mv (c j)),
    ← bil_proj d]
  change _ - (g.pull A).bil (c j) (c i) = _
  simp [ha, Mat.bil, swapForm, Fin.sum_univ_two, zero]

/-- Works smoothly around any null/orthogonal seed with positive screen Gram. -/
lemma buildNull_ok {B : Mat 4 2} {v : X 4}
    (hs : g.Symm) (hk : g.bil k k = 0)
    (ho : ∀ i, g.bil k (B.col i) = 0)
    (hp : (g.pull B).PosDef) (hv : g.bil k v ≠ 0) :
    ∀ᶠ p in 𝓝 (g, k, B, v), CAt ⊤ buildNull p ∧
      (p.1.Symm → p.1.bil p.2.1 p.2.1 = 0 → NullFrame p.1 (buildNull p)) := by
  obtain ⟨hl, e⟩ := partner_ok hs hk hv
  have gram : g.pull (couple (g, k, B, v)) = swapForm := gram_pair hs hk hl e
  refine core hv ?_ ?_
  · rw [gram]; exact swap_det
  · rw [preserve hs gram ho]; exact hp

private def seed (p : Mat 4 × X 4 × Mat 4) : Seed :=
  (p.1, p.2.1, mid p.2.2, p.2.2.col 3)

private lemma seedC (p) : CAt ⊤ seed p := by
  refine contDiffAt_fst.prodMk (contDiffAt_snd.fst.prodMk
    (ContDiffAt.prodMk (CAt.mat_iff.mpr ?_) ?_))
  · intro i
    rw [Fin.forall_fin_two]
    exact ⟨CAt.entry contDiffAt_snd.snd i 1, CAt.entry contDiffAt_snd.snd i 2⟩
  · exact contDiffAt_pi.mpr fun i => CAt.entry contDiffAt_snd.snd i 3

/-- Smooth correction of an approximate null frame to one for a nearby symmetric metric,
with prescribed (nearby) first null column. At every exact input the frame is unchanged. -/
lemma NullFrame.exists_project :
    ∃ P : Mat 4 × X 4 × Mat 4 → Mat 4,
      ∀ g F, NullFrame g F → P (g, F.col 0, F) = F ∧
        ∀ᶠ p in 𝓝 (g, F.col 0, F), CAt ⊤ P p ∧
          (p.1.Symm → p.1.bil p.2.1 p.2.1 = 0 →
            NullFrame p.1 (P p) ∧ (P p).col 0 = p.2.1) := by
  refine ⟨buildNull ∘ seed, fun g F h => ?_⟩
  let z := seed (g, F.col 0, F)
  have d : dual z = F.col 3 := partnerF h
  have a : couple z = pair (F.col 0) (F.col 3) := congrArg (pair _) d
  have det : (g.pull (couple z)).det ≠ 0 := by rw [a, pairF h]; exact swap_det
  have comp : Completes g (couple z) (mid F) := by rw [a]; exact completesF h
  constructor
  · have e : corrected z = mid F := comp.finish_eq det
    change join _ (dual z) (corrected z) = _
    rw [e, d]
    exact funext fun _ => funext (four.mpr ⟨rfl, rfl, rfl, rfl⟩)
  have ne : z.1.bil z.2.1 z.2.2.2 ≠ 0 := (pull_eq_iff.mp h 0 3).trans_ne one_ne_zero
  filter_upwards [(seedC _).continuousAt.eventually (core ne det (comp.project_posDef det))]
    with p hp
  exact ⟨hp.1.comp p (seedC p), fun hs hk => ⟨hp.2 hs hk, rfl⟩⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
