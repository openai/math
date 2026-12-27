module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.K10.Far.Packet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.K10.Far.Build
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.ProfileBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Lsc
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Neutral


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory MonoidalCategory Filter Topology

namespace BSD.P2.Tape.K10.Far
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H SharedCat BSD.H.Bundles
open scoped NNReal

variable {A : Arith}


variable {p q : Profile} (T : Tape A) (a b : ℝ)

namespace FramePair

def move (m : FramePair p) (z : TimeAxis) : FramePair p where
  f := m.f.right z
  g := m.g.right z
  first := m.first.right z
  second := m.second.right z
  test := by
    intro x y hx hy
    have l := m.test (x*z⁻¹) (y*z⁻¹) hx hy
    rw [TimeType.mul_R, TimeType.mul_R, mul_inv_rev, ← mul_assoc, mul_inv_cancel_right] at l
    apply le_of_mul_le_mul_left _ (TimeType.R_pos z⁻¹)
    rw [Profile.right_apply, Profile.right_apply]
    linear_combination l

private lemma surj (z : TimeAxis) : Function.Surjective (fun m : FramePair p => m.move z) := by
  rintro ⟨f,g,u,v,h⟩
  refine ⟨move ⟨f,g,u,v,h⟩ z⁻¹, ?_⟩
  simp [move,Profile.right_right]

def flip (m : FramePair p) : FramePair p.transpose where
  f := m.g
  g := m.f
  first := m.second
  second := m.first
  test := by
    intro x y hx hy
    rw [Profile.transpose_apply,mul_inv_rev,inv_inv]
    have := m.test y x hy hx
    rw [add_comm]
    refine this.trans_eq ?_
    simp
    field_simp [y.R_ne_zero]

end FramePair

private lemma wall_flip_le (p : Profile) :
    pushCut (β_ _ _).hom (wall T a b p) ≤ wall T b a p.transpose := by
  refine le_iInf fun m => ?_
  have e := wall_le T a b m.flip.first m.flip.second m.flip.test
  change _ ≤ box (T.kernel a m.g) (T.kernel b m.f) at e
  rw [Profile.transpose_transpose] at e
  exact (pushCut_mono _ e).trans_eq (box_swap ..)

lemma wall_flip (p : Profile) :
    pushCut (β_ _ _).hom (wall T a b p) = wall T b a p.transpose := by
  refine (wall_flip_le ..).antisymm ?_
  have e := pushCut_mono (β_ _ _).hom (wall_flip_le T b a p.transpose)
  rwa [← pushCut_comp, SymmetricCategory.symmetry, pushCut_id,
    Profile.transpose_transpose] at e

private def net (s : Finset (FramePair p)) (z : TimeAxis) :=
  s.inf fun m => frame T a b (m.move z)

private lemma finish (p : Profile) (z) :
    Tendsto (fun s : Finset (FramePair p) => net T a b s z) atTop (𝓝 (wall T a b p)) := by
  suffices e : (⨅ s : Finset (FramePair p), net T a b s z) = wall T a b p by
    rw [← e]; exact tendsto_atTop_iInf (fun _ _ h => Finset.inf_mono h)
  rw [wall, ← (FramePair.surj z).iInf_comp]
  exact le_antisymm (le_iInf fun m => iInf_le_of_le {m} (by simp [net]))
    (le_iInf fun s => Finset.le_inf fun m _ => iInf_le _ m)

variable [Shifts A] [H.Good A] [T.Good]

private lemma active (s : Finset (FramePair p)) : Act (net T a b s) := by
  classical
  unfold net
  induction s using Finset.induction_on with
  | empty => simpa using (Act.top (X := T.obj a ⊗ T.obj b))
  | @insert m s _ ih =>
    simp_rw [Finset.inf_insert]
    exact ((Act.kernel T a m.first.nonneg).pair (Act.kernel T b m.second.nonneg)).inf ih

lemma wall_clear (p : Profile) : Clear (wall T a b p) := by
  have h : Act (fun _ => wall T a b p) :=
    Act.closed.mem_of_tendsto (tendsto_pi_nhds.mpr (finish T a b p)) (.of_forall (active T a b))
  exact Cheap.clear (h.cheap 1)

lemma wall_prior {f g m n : Profile} (hm : 0 ≤ m) (hn : 0 ≤ n)
    (hf : f.Basic) (hg : g.Basic) (h : p.TestPair f g) :
    wall T a b p ⊓ (T.kernel a m ⊗ₖ T.kernel b n) ≤
      box (T.kernel a (m+f)) (T.kernel b (n+g)) := by
  have l := (Fuse.kernel T a hm hf.nonneg).transfer (Fuse.kernel T b hn hg.nonneg)
    (wall_clear T a b p)
  rw [Profile.right_one,Profile.right_one,dirDist_eq_zero.mpr (wall_le T a b hf hg h)] at l
  exact dirDist_eq_zero.mp (l.antisymm (dirDist_nonneg ..))

variable {F : Level} {δ η : ℝ} {r : Profile}

private lemma pay_frame (w : Profile.Wiggle F q p δ η) (hp : 0 ≤ p)
    (hr : r.Lsc) (i : r.Within F 1 δ) (m : FramePair q) :
    Pay (box (T.kernel a r) (T.kernel b p)) r.nu
      (fun n => frame T a b (m.move (low n))) 0 := by
  have v : Visible (T.kernel b p) := by simpa using (Act.kernel T b hp).visible 1
  have c : Cheap (fun n => T.kernel b (m.g.right (low n))) := by
    simpa [lo_def] using (Act.kernel T b m.second.nonneg).cheap 1
  refine (pay_test T a hr i.height m.first v c le_rfl w.pos ?_).raise (by simp)
  intro G x hx h d hd le
  rw [mul_zero]
  refine le_of_eq (dirDist_eq_zero.mpr ?_)
  have cond y (hy : 0 < m.g y) :
      d ≤ (p (y*G.θ) + (0:Profile) y - m.g y) * (y*G.θ).R := by
    rw [mul_comm]
    simpa using le.trans (w.duration i hx hy.le (m.test x y hx hy) h).le
  simpa using G.fuse_low T b hd.le hp le_rfl m.second.nonneg cond

private lemma Pay.fixed {X : A.C} [Neutral X] {U V Y : Cut X} {ξ}
    (h : Pay U ξ (fun _ => V) 0) (hy : Rational Y) (le : Y ≤ U) :
    cutChi Y ξ ≤ cutChi (Y ⊓ V) ξ := by
  obtain ⟨d,_,pos,lim⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  choose _ S rat dst price using fun n => (h.use _ (pos n)).exists
  have t : Tendsto (fun n => Y ⊓ S n) atTop (𝓝 (Y ⊓ V)) :=
    tendsto_const_nhds.inf_nhds (tendsto_iff_dist_tendsto_zero.mpr
      (squeeze_zero (fun n => dist_nonneg) dst lim))
  have l := le_cutDeg_of_tendsto t
    (((continuous_size.continuousAt.tendsto.comp t).const_mul ξ).const_sub
      (cutChi Y ξ) |>.sub lim) (.of_forall fun n =>
        ⟨hy.inf (rat n),by
          have k := price n Y hy le
          change cutChi Y ξ ≤ cutDeg _ + _ + _ + _ at k
          simp only [Function.comp_apply]
          linarith⟩)
  change cutChi Y ξ ≤ cutDeg _ + _
  linarith [l.2]

lemma compare (w : Profile.Wiggle F q p δ η) (hp : 0 ≤ p)
    (hr : r.Lsc) (i : r.Within F 1 δ)
    {Y} (hy : Rational Y) (le : Y ≤ box (T.kernel a r) (T.kernel b p)) :
    cutChi Y r.nu ≤ cutChi (Y ⊓ wall T a b q) r.nu := by
  refine Pay.fixed ?_ hy le
  refine Pay.close fun d hd => ?_
  obtain ⟨s,e⟩ := ((Metric.tendsto_nhds.mp (finish T a b q 1)) d hd).exists
  refine ⟨fun n => net T a b s (low n), ?_, .of_forall fun n => ?_⟩
  · refine Pay.lower ((Pay.fin (s := s) (fun m _ => pay_frame T a b w hp hr i m)).raise ?_)
      (sub_le_self _ hd.le)
    simpa using hd.le
  · rw [(active T a b s).isometry (Act.clear (wall_clear T a b q))]
    exact e.le

end BSD.P2.Tape.K10.Far

end OAI.NumberTheory.BirchSwinnertonDyer
