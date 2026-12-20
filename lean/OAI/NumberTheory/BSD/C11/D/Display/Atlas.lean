module

public import OAI.NumberTheory.BSD.C11.D.Display.Lines
public import OAI.NumberTheory.BSD.C11.D.Display.Diagonal
import OAI.NumberTheory.BSD.C11.D.Display.Transport

/-!
# Atlas of a display

Using the geometry package `AtlasGap`, provide an atlas with sector
bands, and diagonalization at cofinally many twists and sample sets.
-/

public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BSD.C11.D
open HeckeWeil.AR ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj Filter
open scoped AuxGeom.AuxFast

variable {C : Stage} {V : C.Obj} {ι S : Type}
variable (g : Display V ι S)

namespace Display

@[simp] lemma proj_univ : g.proj .univ = 1 := by simp [proj]; exact map_one _

@[simp] lemma proj_empty : g.proj ∅ = 0 := by simp [proj]; exact map_zero _

@[simp] lemma sector_univ : g.sector .univ = ⊤ := by
  ext; simp [mem_sector]

lemma ortho_proj : Ortho (fun s => g.proj {s}) where
  sq _ := by rw [proj_mul_proj, Set.inter_self]
  mul := by
    intro a b h
    have e : ({a} : Set S) ∩ {b} = ∅ := by simp [h]
    rw [proj_mul_proj, e, proj_empty]

lemma sum_proj (J : Finset S) :
    ∑ s ∈ J, g.proj {s} = g.proj J := by
  classical
  unfold proj
  rw [← map_sum]
  congr 1
  funext i
  simp [Set.indicator]

lemma len_sector_finset (J : Finset S) :
    len (g.sector J) = ∑ s ∈ J, len (g.sector {s}) := by
  rw [sector, Hom.range, ← g.sum_proj, g.ortho_proj.len_sum_map (fun _ _ => le_top)]
  rfl

lemma len_sector [Fintype S] (J : Set S) :
    len (g.sector J) = ∑ s, J.indicator (fun i => len (g.sector {i})) s := by
  classical
  simp only [Set.indicator_apply, ← Finset.sum_filter]
  simpa using g.len_sector_finset (Finset.univ.filter (· ∈ J))

end Display

variable [Fintype ι] [Fintype S]

lemma Lines.exists_lower (L : Lines ι S) (x : ι → ℤ) :
    ∃ lo : ℝ, ∀ s, lo ≤ L.q s x := by
  obtain ⟨lo,hlo⟩ := (Set.finite_range (fun s => (L.q s x : ℝ))).bddBelow
  exact ⟨lo, fun s => hlo (Set.mem_range_self s)⟩

lemma Lines.exists_upper (L : Lines ι S) (x : ι → ℤ) :
    ∃ hi : ℝ, ∀ s, (L.q s x : ℝ) ≤ hi := by
  obtain ⟨hi,hhi⟩ := (Set.finite_range (fun s => (L.q s x : ℝ))).bddAbove
  exact ⟨hi, fun s => hhi (Set.mem_range_self s)⟩

namespace Display

variable [C.Full] [AtlasGap] {L : Lines ι S} {J : Set S} {x : ι → ℤ}

@[expose, implicit_reducible]
def wing (hL : L.Good) (x : ι → ℤ) : Wing Tors V where
  row := g.row L x
  pole := (AtlasGap.rows g hL).pole x
  move := (AtlasGap.rows g hL).move x

private lemma rank_pos (hL : L.Good) {x} {H : ℤ × Tors} {p : Site ι S}
    (hp : 0 < L.q p.1 x + H.1) :
    (Module.finrank Kalg (L.code x H p) : ℤ) = L.q p.1 x + H.1 := by
  rw [(AtlasGap.codes hL).rank _ _ _ hp.ne', Int.toNat_of_nonneg hp.le]

private lemma band (hL : L.Good) {lo hi : ℝ}
    (hlo : ∀ s ∈ J, lo ≤ L.q s x) (hhi : ∀ s ∈ J, (L.q s x : ℝ) ≤ hi) :
    (g.wing hL x).Band (g.sector J) lo hi
      (∑ s, J.indicator (fun i => L.q i x * len (g.sector {i})) s) where
  vanish H hH := by
    have h (p : Site ι S) (hp : p.1 ∈ J) :
        (Module.finrank Kalg (L.code x H p) : ℝ) = 0 := by
      have e : (L.q p.1 x : ℝ) + H.1 < 0 := by linarith [hhi _ hp]
      have e' : L.q p.1 x + H.1 < 0 := by exact_mod_cast e
      rw [(AtlasGap.codes hL).rank _ _ _ e'.ne, Int.toNat_of_nonpos e'.le,
          Nat.cast_zero]
    change len ((g.render (L.code x H) (stepBy x)).thru _) = _
    rw [g.len_thru_sector J (fun _ => 0) h]
    simp [Set.indicator]
  high H hH := by
    have h (p : Site ι S) (hp : p.1 ∈ J) :
        (Module.finrank Kalg (L.code x H p) : ℝ) = L.q p.1 x + (H.1 : ℝ) := by
      have e : 0 < (L.q p.1 x : ℝ) + H.1 := by linarith [hlo _ hp]
      exact_mod_cast rank_pos hL (p := p) (x := x) (H := H) (by exact_mod_cast e)
    change len ((g.render (L.code x H) (stepBy x)).thru _) = _
    rw [g.len_thru_sector J (fun s => L.q s x + (H.1 : ℝ)) h,
      g.len_sector J, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases hs : s ∈ J <;> simp [hs, add_mul]

private lemma bandScaled (hL : L.Good) {lo hi : ℝ}
    (hlo : ∀ s ∈ J, lo ≤ L.q s x) (hhi : ∀ s ∈ J, (L.q s x : ℝ) ≤ hi) :
    IsBand (g.wing hL) x (g.sector J) lo hi
      (∑ s, J.indicator (fun i => L.q i x * len (g.sector {i})) s) := by
  intro m
  have eq s : (L.q s ((m : ℕ) • x) : ℝ) = (m : ℕ)^2 * (L.q s x : ℝ) := by
    exact_mod_cast L.q_nsmul s (m : ℕ) x
  rw [Finset.mul_sum, Finset.sum_congr (g := fun s =>
    J.indicator (fun i => L.q i ((m : ℕ) • x) * len (g.sector {i})) s) rfl
      (fun s _ => by by_cases hs : s ∈ J <;> simp [hs, eq, mul_assoc, -nsmul_eq_mul])]
  exact g.band hL
    (fun s hs => by rw [eq]; gcongr; exact hlo s hs)
    (fun s hs => by rw [eq]; gcongr; exact hhi s hs)

@[expose, implicit_reducible]
def atlas (hL : L.Good) : Atlas Tors (ι → ℤ) V where
  wing := g.wing hL
  cover := (AtlasGap.rows g hL).cover
  total x := by
    obtain ⟨lo,hlo⟩ := L.exists_lower x
    obtain ⟨hi,hhi⟩ := L.exists_upper x
    rw [← g.sector_univ]
    exact ⟨lo, hi, _, g.bandScaled hL (fun s _ => hlo s) (fun s _ => hhi s)⟩

lemma isBand_sector (hL : L.Good) {lo hi : ℝ}
    (hlo : ∀ s ∈ J, lo ≤ L.q s x) (hhi : ∀ s ∈ J, (L.q s x : ℝ) ≤ hi) :
    IsBand (g.atlas hL).wing x (g.sector J) lo hi
      (∑ s, J.indicator (fun i => L.q i x * len (g.sector {i})) s) :=
  g.bandScaled hL hlo hhi

lemma isBand_top (hL : L.Good) {lo hi : ℝ}
    (hlo : ∀ s, lo ≤ L.q s x) (hhi : ∀ s, (L.q s x : ℝ) ≤ hi) :
    IsBand (g.atlas hL).wing x ⊤ lo hi
      (∑ s, L.q s x * len (g.sector {s})) := by
  simpa using g.isBand_sector hL (J := Set.univ) (fun s _ => hlo s) (fun s _ => hhi s)

lemma isBand_singleton (hL : L.Good) (s : S) (x : ι → ℤ) :
    IsBand (g.atlas hL).wing x (g.sector {s}) (L.q s x) (L.q s x)
      (L.q s x * len (g.sector {s})) := by
  classical
  simpa [Set.indicator] using g.isBand_sector hL (x := x) (J := {s})
    (lo := L.q s x) (hi := L.q s x) (by simp) (by simp)

/-- High twists and cofinally many detecting finite tests give a cut
diagonalizable over the site algebra and shifts. -/
lemma diagonal_often (hL : L.Good) (x : ι → ℤ) (d : ℤ) :
    ∃ H : ℤ × Tors, d ≤ H.1 ∧ ∃ᶠ J : Finset Tors in atTop,
      g.Diagonal (fun s => H.1 + L.q s x)
        (Hom.pi fun t : J => (((g.atlas hL).wing x).row H).eval t).range := by
  obtain ⟨a,ha⟩ := (Set.finite_range (fun s => L.q s x)).bddBelow
  let H : ℤ × Tors := (max d (1-a), 0)
  refine ⟨H,le_max_left ..,Eventually.frequently ?_⟩
  obtain ⟨J,hJ⟩ := (L.code x H).detect
  filter_upwards [eventually_ge_atTop J] with J' hJ'
  apply g.diagonal_render (L.code x H) _ (stepBy x)
  · intro p
    rw [add_comm]
    apply rank_pos hL
    linarith [ha (Set.mem_range_self p.1),
      show 1-a ≤ H.1 from le_max_right ..]
  · exact fun i s hs e => hJ i s hs (fun t ht => e t (hJ' ht))

end Display
end OAI.NumberTheory.BSD.C11.D
