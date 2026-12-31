module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Case
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reed.RealizationBasic
import OAI.NumberTheory.Langlands.Generators
import OAI.NumberTheory.Langlands.StepInduction
import OAI.NumberTheory.Langlands.ScoreAlgebra
import OAI.NumberTheory.Langlands.Score.ScoreAffine

/-!
# Pairing for the colored ramps only

Auxiliary for a strengthening of SecondPrices.second. The paragraph before price:rank only requests constants and colored ramps in
the pairing. The reed pairing package is set up to simultaneously pair index
cuts. Give our reeds toy index cuts that are already slots; their weights
(also shifted trapezoids) are built from ramps.

This doesn't change the proof strategy leading to the First results (or
the pairing there, which already includes true index cuts). We'll also get
TapeLaws for *any* pairing on just the colored ramps from any such First
machine.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Price

open _root_.MeasureTheory Mixed First
open scoped BigOperators NNReal

set_option autoImplicit false

variable {F : GField}

private def band (p : Nat.Primes) := Set.Ioc (p.val : ℝ) (p.val + 1)

def tooth (p : Nat.Primes) (t : ℝ) : Profile F.G := .slab p.val (p.val + 1) t

private theorem tooth_apply (p t) (x : TimeGroup F.G) :
    tooth p t x = (band p).indicator (fun _ => max t 0) x.1.toAdd := by
  classical
  simp [tooth, Profile.slab, Profile.coe_bar, Set.indicator_apply, band]

private theorem band_unique {p q} {x} (hp : x ∈ band p) (hq : x ∈ band q) : p = q := by
  have hpq : p.val < q.val + 1 := by exact_mod_cast hp.1.trans_le hq.2
  have hqp : q.val < p.val + 1 := by exact_mod_cast hq.1.trans_le hp.2
  exact Subtype.ext (by omega)

/-- Encode an index as an age profile. -/
def comb (i : Ix) : Profile F.G :=
  ∑ p ∈ i.support, tooth p (i p)

private theorem comb_step (i : Ix) : (comb (F := F) i).Step :=
  Profile.Step.sum (fun _ _ => Profile.step_bar _ _ .univ _)

private theorem comb_mass {i : Ix} (hi : 0 ≤ i) :
    (comb (F := F) i).mass = i.degree := by
  rw [comb, Profile.mass_sum]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  simp [tooth, Profile.mass_slab, max_eq_left (show 0 ≤ i p from hi p)]

private theorem comb_mem (i : Ix) {x : TimeGroup F.G} {p} (hx : x.1.toAdd ∈ band p) :
    comb i x = max (i p) 0 := by
  rw [comb, Profile.sum_apply, Finset.sum_eq_single p]
  · rw [tooth_apply, Set.indicator_of_mem hx]
  · intro q _ hq
    rw [tooth_apply, Set.indicator_of_notMem (fun hy => hq (band_unique hy hx))]
  · intro hp
    rw [tooth_apply, Set.indicator_of_mem hx]
    simp [Finsupp.notMem_support_iff.mp hp]

private theorem comb_non (i : Ix) {x : TimeGroup F.G} (hx : ∀ p, x.1.toAdd ∉ band p) :
    comb i x = 0 := by
  rw [comb, Profile.sum_apply]
  exact Finset.sum_eq_zero (fun p _ => by rw [tooth_apply, Set.indicator_of_notMem (hx p)])

private theorem comb_sup (i j : Ix) :
    comb (F := F) (i ⊔ j) = comb i ⊔ comb j := by
  ext x
  rw [Profile.sup_apply]
  by_cases h : ∀ p, x.1.toAdd ∉ band p
  · rw [comb_non _ h, comb_non _ h, comb_non _ h, sup_idem]
  push Not at h
  obtain ⟨_, hx⟩ := h
  rw [comb_mem _ hx, comb_mem _ hx, comb_mem _ hx, Finsupp.sup_apply]
  grind

private theorem comb_depth {w : ℝ} (hw : 0 < w) (t : ℝ) (p : Nat.Primes) :
    comb (F := F) (Finsupp.single p (max (w-t) 0)) =
      (1-t/w).toNNReal • comb (Finsupp.single p w) := by
  ext x
  rw [Profile.smul_apply]
  by_cases h : ∀ q, x.1.toAdd ∉ band q
  · rw [comb_non _ h, comb_non _ h, mul_zero]
  push Not at h
  obtain ⟨q, hx⟩ := h
  rw [comb_mem _ hx, comb_mem _ hx]
  by_cases hpq : p = q
  · subst q
    rw [Finsupp.single_eq_same, Finsupp.single_eq_same,
      max_eq_left (le_max_right ..), max_eq_left hw.le, Real.coe_toNNReal',
      max_mul_of_nonneg _ _ hw.le, zero_mul, sub_mul, one_mul, div_mul_cancel₀ _ hw.ne']
  simp [hpq]

variable {L : Type}

/-- Forget index cuts, replace with slots on the comb. -/
def toy (D : Reed F L) : Reed F L := ⟨D.slot, D.slot ∘ comb⟩

variable [CompleteLattice L] [Ranked L] {D : Reed F L} {r w : ℝ}

theorem toy_valid (h : D.Valid r w) : (toy D).Valid r w where
  toMorphP := h.toMorphP
  rank_top := h.rank_top
  index_rank {i} hi := (h.slot_rank_step (comb_step i)).trans (by rw [comb_mass hi])
  index_sup {i j} _ _ := (congrArg D.slot (comb_sup i j)).trans
    (h.sup (comb_step _) (comb_step _))

variable [CutOK L]

private theorem toy_weight (h : D.Valid r w) (p : Nat.Primes) :
    (toy D).weight p w = (D.ramp (comb (Finsupp.single p w))).scale w := by
  refine Score.ext_gt_nonneg ((toy D).weight_nonneg _ _)
    ((Score.zero_scale _).symm.trans_le (Score.scale_mono (D.ramp_nonneg _) _))
    (fun t ht => ?_)
  rw [(toy_valid h).gt_weight _ _ ht, Score.gt_scale _ h.w_pos,
    h.gt_ramp (comb_step _) (div_nonneg ht h.w_pos.le), ← comb_depth h.w_pos]
  rfl

variable {M : Type} [CompleteLattice M] [Ranked M] [CutOK M] {P : ScorePair L M}

/-- Only pair the colored ramps. Even: one color at a time, and just
boxes of area strictly less than w; constants already paired. -/
def PairsColors (D : Reed F L) (w : ℝ) (P : ScorePair L M) : Prop :=
  ∀ b : Bin F, b.μ < w → ∃ y, P.rel (D.ramp b.profile) y

theorem step_induction_bin (Q : Profile F.G → Prop) {w : ℝ} (hw : 0 < w)
    (zero : Q 0)
    (color : ∀ b : Bin F, b.μ < w → Q b.profile)
    (join : ∀ f g : Profile F.G, f.Step → g.Step → Q f → Q g → Q (f ⊔ g))
    {f : Profile F.G} (hf : f.Step) : Q f := by
  obtain ⟨C,hC⟩ := f.bdd
  have hp : 0 < max C 1 := by positivity
  refine hf.induction Q (d := min 0.54 (w / max C 1)) (by positivity) zero ?_
    (fun _ _ hi hj _ _ _ => join _ _ hi hj)
  intro x y hxy hd g _
  let z : TimeGroup F.G := (Multiplicative.ofAdd y, g)
  change Q (.colored x y {g} (f z))
  rcases (f.nonneg z).eq_or_lt with he|hp'
  · have : Profile.colored x y {g} (f z) = 0 := by
      ext; simp [Profile.colored, ← he, Profile.coe_bar]
    exact this.symm ▸ zero
  let b : Bin F := ⟨x,y,g,f z,hxy,(lt_min_iff.mp hd).1.le,hp'⟩
  have hz : f z ≤ max C 1 := le_max_of_le_left (by simpa only [Profile.norm_apply] using hC z)
  exact color b ((mul_le_mul_of_nonneg_right hz (sub_nonneg.mpr hxy.le)).trans_lt
    ((lt_div_iff₀' hp).mp (lt_min_iff.mp hd).2))

theorem toy_admits (h : D.Valid r w) (hc : PairsColors D w P) :
    (toy D).Admits P := by
  have all {f : Profile F.G} (hf : f.Step) : ∃ y, P.rel (D.ramp f) y := by
    refine step_induction_bin (fun g => ∃ y, P.rel (D.ramp g) y) h.w_pos ?_ hc ?_ hf
    · exact ⟨_, h.ramp_zero.symm ▸ P.zero⟩
    · rintro x y hx hy ⟨_, ha⟩ ⟨_, hb⟩
      rw [h.ramp_sup hx hy]
      exact ⟨_, P.sup_rel ha hb⟩
  refine ⟨fun hf => all hf, fun p t => ?_⟩
  rw [(toy_valid h).weight_shift, toy_weight h]
  obtain ⟨_,ha⟩ := all (comb_step (Finsupp.single p w))
  exact ⟨_, P.sup_rel (P.shift_rel (P.scale_rel ha _) _) P.zero⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Price
