module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Stock
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.PackShift
public import OAI.NumberTheory.Langlands.Profile.Weight

/-!
# Pixel: pile and recovery

P9 TP.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Pixel

set_option linter.unusedSectionVars false

open Real TimeGroup Set Filter _root_.Topology
open scoped NNReal

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]


variable {B : Type} [Fintype B]

namespace Stock

variable (s : Stock K B)

variable {u : ℝ} (D : Finset (s.Bin u))

def pile (n : ℕ) := ∑ i ∈ D, s.ink i n

lemma pile_bound (n) : Bound s.l s.A s.A (s.L n) (s.pile D n) :=
  .sum_apart D s.bound.one_le s.bound.height_nonneg (s.L_one n)
    (fun i _ => s.ink_bound i n) (fun _ _ _ _ h => (s.ink_dry h n).inf)

lemma pile_ge {i} (h : i ∈ D) (n) : s.ink i n ≤ s.pile D n :=
  Finset.single_le_sum (fun j _ => (show 0 ≤ s.ink j n from zero_le)) h

lemma pile_pos {n x} (h : 0 < s.pile D n x) : ∃ i ∈ D, 0 < s.ink i n x := by
  rw [pile,Profile.sum_apply] at h
  exact (Finset.sum_pos_iff_of_nonneg fun _ _ => Profile.nonneg_apply ..).mp h

lemma pile_le (n) : s.pile D n ≤ s.P := by
  intro x
  rcases (s.pile D n).nonneg_apply x |>.eq_or_lt with e|p
  · exact e.symm.trans_le (s.P.nonneg _)
  obtain ⟨i,hi,h⟩ := s.pile_pos D p
  rw [pile,Profile.sum_apply,Finset.sum_eq_single_of_mem i hi]
  · exact s.ink_le i n x
  · intro j _ ne
    exact le_antisymm (not_lt.mp (s.ink_dry ne.symm n x h)) (Profile.nonneg_apply ..)

variable (u)

def deficit (n) := s.P - s.pile (Finset.univ (α := s.Bin u)) n

def loss (n) := (s.deficit u n).mass + (s.deficit u n).moment

private def mm : Profile K →+ ℝ :=
  ⟨⟨Profile.moment,Profile.moment_zero⟩,Profile.moment_add⟩

private lemma mm_sum {ι : Type} (d : Finset ι) (F : ι → Profile K) :
    (∑ i ∈ d, F i).moment = ∑ i ∈ d, (F i).moment := map_sum mm F d

private lemma mm_nsmul (n : ℕ) (F : Profile K) :
    (n • F).moment = n * F.moment := by simpa [mm] using map_nsmul mm n F

lemma loss_mass (n) :
    s.P.mass - ∑ i : s.Bin u, (s.ink i n).mass ≤ s.loss u n := by
  rw [← Profile.mass_sum, ← pile, ← Profile.mass_sub_of_le (s.pile_le _ _)]
  exact le_add_of_nonneg_right (s.deficit u n).moment_nonneg

lemma loss_moment (n) :
    s.P.moment - ∑ i : s.Bin u, (s.ink i n).moment ≤ s.loss u n := by
  rw [← mm_sum, ← pile, ← Profile.moment_sub_of_le (s.pile_le _ _)]
  exact le_add_of_nonneg_left (s.deficit u n).mass_nonneg

lemma full (n x k) (h : dist (s.f x) (peg s.w u k) ≤ s.w - 2*s.r n) :
    s.deficit u n x ≤ 0 := by
  rw [deficit,Profile.sub_apply,sup_le_iff,sub_nonpos]
  refine ⟨?_,le_rfl⟩
  by_cases p : 0 < s.P x
  · let i : s.Bin u := ⟨k,x,p,by linarith [s.r_pos n]⟩
    apply le_trans _ (s.pile_ge _ (Finset.mem_univ i) n x)
    rw [ink_apply, s.ramp_full n (d := s.depth i x) h, one_mul]
  · exact (not_lt.mp p).trans (Profile.nonneg_apply ..)

def pack : PackShift where
  w := s.w
  load := exp s.T
  gap n := 2 * (2 * s.r n)
  tends := by simpa using ((s.r_tends.const_mul 2).const_mul 2)
  cost := s.loss
  pack n m g hg sep := by
    have h : ∑ i, s.deficit (g i) n ≤ Fintype.card B • s.P := by
      intro x
      rw [Profile.sum_apply,Profile.nsmul_apply,nsmul_eq_mul]
      refine peg_pack s.w_pos (s.fit_r n) g hg sep (s.f x) (s.P.nonneg x)
        (fun i => s.deficit (g i) n x) (fun i => ?_) (fun i => s.full _ n x)
      exact (tsub_le_self : s.deficit _ _ ≤ s.P) x
    apply le_trans _ s.cost
    unfold loss
    rw [Finset.sum_add_distrib, ← Profile.mass_sum, ← mm_sum, mul_add,
      ← mm_nsmul, ← nsmul_eq_mul, ← Profile.mass_nsmul]
    exact add_le_add (Profile.mass_le_mass h) (Profile.moment_le_moment h)

lemma select' : ∃ u, s.pack.cost u 0 < s.err ∧ s.pack.Thin u :=
  s.pack.select (mul_pos (by norm_num) (mul_pos (by norm_num) (s.r_pos 0))) s.fit_m s.cheap

def shift := s.select'.choose

lemma start : s.loss s.shift 0 < s.err := s.select'.choose_spec.1

lemma recover {ε} (h : 0 < ε) : ∃ n, s.loss s.shift n < ε :=
  s.select'.choose_spec.2 ε h

end Stock

end OAI.NumberTheory.Langlands.BlochKato.TP.Pixel
