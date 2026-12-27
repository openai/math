module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Profile
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.ProfileBasic

/-!
# Operations on lower semicontinuous profiles
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Topology Filter Set

namespace BSD.P2.Profile

variable {p q : Profile}

lemma Basic.zero : Basic 0 := ⟨le_rfl, Compact.zero⟩

lemma Basic.add (hp : p.Basic) (hq : q.Basic) : (p + q).Basic :=
  ⟨add_nonneg hp.nonneg hq.nonneg, hp.compact.add hq.compact⟩

lemma Basic.smul (hp : p.Basic) {r : ℝ} (hr : 0 ≤ r) : (r • p).Basic :=
  ⟨smul_nonneg hr hp.nonneg, hp.compact.smul r⟩

lemma Basic.inf (hp : p.Basic) (hq : q.Basic) : (p ⊓ q).Basic :=
  ⟨le_inf hp.nonneg hq.nonneg, hp.compact.inf hq.compact⟩

lemma Basic.sup (hp : p.Basic) (hq : q.Basic) : (p ⊔ q).Basic :=
  ⟨hp.nonneg.trans le_sup_left, hp.compact.sup hq.compact⟩

lemma Basic.left (hp : p.Basic) (z) : (p.left z).Basic :=
  ⟨by simpa using hp.nonneg, hp.compact.left z⟩

lemma Basic.right (hp : p.Basic) (z) : (p.right z).Basic :=
  ⟨by simpa using hp.nonneg, hp.compact.right z⟩

lemma Basic.transpose (hp : p.Basic) : p.transpose.Basic :=
  ⟨by simpa using hp.nonneg, hp.compact.transpose⟩

lemma Lsc.zero : Lsc 0 := ⟨Basic.zero, lowerSemicontinuous_const⟩

lemma Lsc.add (hp : p.Lsc) (hq : q.Lsc) : (p + q).Lsc :=
  ⟨hp.toBasic.add hq.toBasic, hp.lsc.add hq.lsc⟩

lemma Lsc.inf (hp : p.Lsc) (hq : q.Lsc) : (p ⊓ q).Lsc :=
  ⟨hp.toBasic.inf hq.toBasic, hp.lsc.inf hq.lsc⟩

lemma Lsc.sup (hp : p.Lsc) (hq : q.Lsc) : (p ⊔ q).Lsc :=
  ⟨hp.toBasic.sup hq.toBasic, hp.lsc.sup hq.lsc⟩

lemma Lsc.left (hp : p.Lsc) (z) : (p.left z).Lsc :=
  ⟨hp.toBasic.left z, hp.lsc.comp (continuous_const.mul continuous_id')⟩

lemma Lsc.right (hp : p.Lsc) (z) : (p.right z).Lsc :=
  ⟨hp.toBasic.right z, hp.lsc.comp (continuous_id'.mul continuous_const)⟩

lemma lsc_mul_left {X : Type*} [TopologicalSpace X] {f g : X → ℝ}
    (hf : Continuous f) (hf' : ∀ x, 0 < f x) (hg : LowerSemicontinuous g) :
    LowerSemicontinuous fun x => f x * g x := by
  intro x b hb
  obtain ⟨c, hbc, hcg⟩ := exists_between ((div_lt_iff₀' (hf' x)).2 hb)
  filter_upwards [hg x c hcg, (hf.mul continuous_const).continuousAt.eventually
    (lt_mem_nhds ((div_lt_iff₀' (hf' x)).1 hbc))] with y hy hy'
  exact hy'.trans (mul_lt_mul_of_pos_left hy (hf' y))

lemma Lsc.smul (hp : p.Lsc) {r : ℝ} (hr : 0 ≤ r) : (r • p).Lsc := by
  rcases hr.eq_or_lt with h | h
  · rw [← h, zero_smul]; exact Lsc.zero
  · exact ⟨hp.toBasic.smul hr, lsc_mul_left continuous_const (fun _ => h) hp.lsc⟩

lemma Lsc.transpose (hp : p.Lsc) : p.transpose.Lsc := by
  refine ⟨hp.toBasic.transpose, ?_⟩
  rw [show p.transpose.toFun = _ from funext (p.transpose_apply)]
  exact lsc_mul_left
    (TimeType.continuous_R.inv₀ TimeType.R_ne_zero) (fun x => inv_pos.mpr x.R_pos)
    (hp.lsc.comp continuous_inv)

lemma Lsc.sum {ι : Type*} {s : Finset ι} {f : ι → Profile}
    (h : ∀ i ∈ s, (f i).Lsc) : (∑ i ∈ s, f i).Lsc :=
  Finset.sum_induction _ _ (fun _ _ => Lsc.add) Lsc.zero h

lemma Basic.sum {ι : Type*} {s : Finset ι} {f : ι → Profile}
    (h : ∀ i ∈ s, (f i).Basic) : (∑ i ∈ s, f i).Basic :=
  Finset.sum_induction _ _ (fun _ _ => Basic.add) Basic.zero h

lemma Lsc.down (hp : p.Lsc) (F : Level) : LowerSemicontinuous (p.down F) :=
  hp.lsc.comp F.continuous_liftTime

end BSD.P2.Profile

end OAI.NumberTheory.BirchSwinnertonDyer
