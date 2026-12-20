module

public import OAI.NumberTheory.EllipticRank.ANG.Paint.Fresh
public import OAI.NumberTheory.RankCircuits.DeskTheory.Flank
public import Mathlib.Analysis.Convex.Continuous

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG

open OAI.NumberTheory.RankCircuits Spectrum DeskTheory Wind
open scoped NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {P : Setup K S}
variable {α β A : Type} {p : Nat.Primes}
variable {ι : Type} [Fintype ι] {a : Chart S ι} {k : Sector ι}

open DeskTheory.Proof Config Set

variable {C : Costs S K} {L : Kit C}

lemma hue_walls {x : Station C α} {f : α → A}
    (N : Finset (Face ι))
    (exactly : ∀ p, (∀ r ∈ N, r p ≤ 0) → p ∈ k.cone)
    (ray : ∀ r ∈ N, solo x a f r = 0) :
    Hue a x k f := by
  intro q low
  apply le_antisymm _ (solo_nonneg ..)
  have cv : ConvexOn ℝ univ (solo x a f) := by
    refine ⟨convex_univ, ?_⟩
    intro r _ z _ m n hm hn _
    rw [smul_eq_mul,smul_eq_mul,←solo_smul _ _ _ hm, ←solo_smul _ _ _ hn]
    simpa only [add_zero] using! solo_recede a f x good_zero (m • r) (n • z)
  have cv' : Convex ℝ {r | solo x a f r ≤ 0} := by simpa using cv.convex_le 0
  by_contra bad
  obtain ⟨g,b,lt,gt⟩ := geometric_hahn_banach_closed_point cv'
    (isClosed_le (continuousOn_univ.mp (cv.continuousOn isOpen_univ)) continuous_const)
    (show q ∉ {r | solo x a f r ≤ 0} from bad)
  let y := (InnerProductSpace.toDual ℝ (Space ι)).symm
    (g.comp (dual ι).symm.toContinuousLinearMap)
  have e (r : Face ι) : r (mom ι y) = g r := by
    rw [← dual_inner, real_inner_comm, InnerProductSpace.toDual_symm_apply]
    simp
  have bp : 0 < b := by simpa using lt 0 (solo_zero ..).le
  have mem : mom ι y ∈ k.cone := exactly _ fun r m => by
    rw [e]
    by_contra! pos
    have le : solo x a f ((b/g r) • r) ≤ 0 := by rw [solo_smul _ _ _ (div_nonneg bp.le pos.le),
      ray r m,mul_zero]
    exact (lt _ le).ne (by rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ pos.ne'])
  rw [← e] at gt
  obtain ⟨s,hs,u,hu,eq⟩ := mem
  apply (bp.trans gt).not_ge
  rw [eq,map_smul]
  exact mul_nonpos_of_nonneg_of_nonpos hs (low u hu)

variable [WAPI]
open Filter Kit

-- Same proof as OAI.NumberTheory.RankCircuits.DeskTheory.Proof.Estate.flank_reel;
-- naming its witness.
private lemma rim (E : Estate L) {Ω : Type} [Finite Ω] [Nonempty Ω]
    {x : Reel C Ω α} (hx : x.Ready) (F : Frame S) (n : F.M) (hn : n ≠ 0) (f : α → β) :
    Flank (L.desk hx) F n f (L.desk (hx.upgrade
      (T := record (F.site n) f) good_record)) := by
  have hT : (record (K := K) (F.site n) f).Good := good_record
  constructor
  · exact L.dom_of_extension _ _ (hx.upgrade_ext hT)
  · exact E.upgrade hx hT
  · intro t
    exact hx.flank_liquid (F.site n) f (fun w => good_manifest S K (t w))
  · intro v U i bd e g
    apply (E.intermediate hx.toStock hT v).zero F U i bd (g ∘ f)
    refine Sees.proj_zero ((hx.attach hT).watches (E.arena v)) i (far_ray n e ?_) g
    intro t _
    filter_upwards [Clock.eventually_now t] with s hs
    refine ⟨s.now,hs,?_⟩
    rw [Scene.shift_zero]
    simp only [Reel.bare,Reel.attach_cfg,scale_record,pull_record]
    exact holds_record.add_left
  · rw [desk_e,desk_e]
    exact hx.flank F n hn f

lemma rims (E : Estate L) (x : Desk L.setup α) (a : Chart S ι)
    (N : Finset (Face ι)) (nz : 0 ∉ N) :
    ∃ y : Desk L.setup α,
      x.Carries id y id ∧ y.ht ≤ x.ht ∧
      x.e - y.e ≤ (∑ r ∈ N, flankFee (frame a) (dual ι r)) * rangeLog (@id α) ∧
      ∀ r ∈ N, solo (st y) a id r = 0 ∧ y.Wall (frame a) (dual ι r) id := by
  classical
  induction N using Finset.induction_on with
  | empty => exact ⟨x, Desk.Carries.refl x id, le_rfl, by simp, by simp⟩
  | @insert r N ne ih =>
    simp only [Finset.mem_insert, not_or] at nz
    obtain ⟨y,j,h,p,b⟩ := ih nz.2
    let hy := (st y).ready
    let T := tap (K := K) a (@id α) r
    have g : T.Good := good_record
    let z := L.desk (hy.upgrade g)
    have nr : dual ι r ≠ 0 := by simpa using Ne.symm nz.1
    have v : Flank y (frame a) (dual ι r) id z := rim E hy (frame a) _ nr id
    refine ⟨z,j.trans v.carry,(v.liquid 0).trans h, ?_, ?_⟩
    · rw [Finset.sum_insert ne, add_mul, add_comm, ← sub_add_sub_cancel x.e y.e z.e]
      exact add_le_add p v.loss
    intro q mq
    rcases Finset.mem_insert.mp mq with rfl | m
    · refine ⟨le_antisymm ((hy.upgrade_base .cold g g zero_le_one).trans ?_) (solo_nonneg ..),
        v.wall⟩
      rw [scale_one,one_mul,sub_nonpos]
      apply le_of_eq
      refine hy.roll.record_free _ g (.of_forall fun s => RD.holds ?_)
      rw [Reel.trial_cfg]
      exact (holds_record.pull _).add_left
    refine ⟨le_antisymm ?_ (solo_nonneg ..), (b q m).2.carry v.carry⟩
    exact (hy.upgrade_na (by constructor) g good_record).trans (b q m).1.le

lemma castwalls (E : Estate L) (x : Desk L.setup α) (a : Chart S ι)
    (N : Finset (Face ι)) (nz : 0 ∉ N)
    (exactly : ∀ p, p ∈ k.cone ↔ ∀ f ∈ N, f p ≤ 0) :
    ∃ y : Desk L.setup α,
      x.Carries id y id ∧ y.ht ≤ x.ht ∧
      x.e - y.e ≤ (∑ r ∈ N, flankFee (frame a) (dual ι r)) * rangeLog (@id α) ∧
      Hue a (st y) k id ∧ ∀ f, Haze a k y f := by
  obtain ⟨y,j,h,p,b⟩ := rims E x a N nz
  exact ⟨y,j,h,p,hue_walls N (fun p => (exactly p).mpr) (fun f m => (b f m).1),
    fun f => haze_walls N nz exactly (fun g m => (b g m).2.comp f)⟩

end OAI.NumberTheory.EllipticRank.ANG
