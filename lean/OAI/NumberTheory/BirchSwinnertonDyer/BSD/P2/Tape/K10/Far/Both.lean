module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.K10.Far.Capacity
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Gamma
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Neutral
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.ProfileBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Mass
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Lsc
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LatticeGap


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory MonoidalCategory Filter Topology

namespace BSD.P2.Tape.K10.Far
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H SharedCat BSD.H.Bundles
open scoped NNReal

variable {A : Arith}


variable [Shifts A] [H.Good A] (T : Tape A) [T.Good] (a b : ℝ)
variable {p m n : Profile} {F : Level}

def count (p m n : Profile) :=
  size ((T.kernel a m ⊗ₖ T.kernel b n) ⊓ wall T a b p)

omit [H.Good A] in
private lemma count_zero (p : Profile) : count T a b p 0 0 = size (wall T a b p) := by
  simp [count]

omit [Shifts A] [H.Good A] [T.Good] in
private lemma count_flip (p m n : Profile) :
    count T a b p m n = count T b a p.transpose n m := by
  rw [count,count,← wall_flip,← pushCut_braiding (T.kernel a m),← pushCut_inf,size_pushCut_mono]

omit [H.Good A] in
private lemma fresh : Free (block T a 0) := by
  unfold block
  simpa using Free.const (clear_top (T.obj a))

lemma wall_rank (hp : p.Lsc) : size (wall T a b p) = Hcut (T.kernel b p) a := by
  have k := capacity .zero (fresh T a) (fresh T b) hp
  simp [block] at k
  exact sub_eq_zero.mp k

private lemma trace_amount (hm : m.Lsc) (fm : Free (block T a m))
    (hn : n.Lsc) (fn : Free (block T b n)) (hp : p.Lsc) :
    Tendsto (fun i => Hcut (block T b n i ⊓ T.kernel b p) (a-m.mu))
      atTop (𝓝 (count T a b p m n)) := by
  have k := capacity hm fm fn hp
  have r := (((Act.kernel T a hm.nonneg).tensor (Act.kernel T b hn.nonneg)).inf
    (Act.clear (wall_clear T a b p))).rank
  replace k := k.const_sub (count T a b p m n)
  rw [sub_zero] at k
  refine k.congr fun i => ?_
  have e := r (low i)
  simp only [Profile.right_one] at e
  rw [count,← e]
  unfold block
  abel

private lemma erase (hm : m.Lsc) (fm : Free (block T a m))
    (hn : n.Lsc) (fn : Free (block T b n)) (hp : p.Lsc) :
    count T a b p m n = count T (a-m.mu) b p 0 n := by
  refine tendsto_nhds_unique (trace_amount T a b hm fm hn fn hp) ?_
  simpa using trace_amount T (a-m.mu) b .zero (fresh ..) hn fn hp

private lemma approximate (hm : 0 ≤ m) :
    ∃ r : ℕ → Profile, (∀ k, (r k).Lsc) ∧ (∀ k, Free (block T a (r k))) ∧
      (∀ k, (r k).mu = m.mu) ∧
      Tendsto (fun k => T.kernel a (r k)) atTop (𝓝 (T.kernel a m)) := by
  obtain ⟨d,_,pos,lim⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  choose r l e h f using fun k => polish T a hm (pos k)
  exact ⟨r,l,f,e,tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun _ => dist_nonneg) (fun k => (dist_comm ..).trans_le (h k)) lim)⟩

lemma delete (hm : 0 ≤ m) (hn : 0 ≤ n) (hp : p.Lsc) :
    count T a b p m n = size (wall T (a-m.mu) (b-n.mu) p) := by
  obtain ⟨r,l,f,e,h⟩ := approximate T a hm
  obtain ⟨s,k,g,u,t⟩ := approximate T b hn
  have lim : Tendsto (fun i => count T a b p (r i) (s i)) atTop (𝓝 (count T a b p m n)) :=
    continuous_size.continuousAt.tendsto.comp (
      (continuous_tensorCut.continuousAt.tendsto.comp (h.prodMk_nhds t)).inf_nhds tendsto_const_nhds)
  refine tendsto_nhds_unique lim (tendsto_const_nhds.congr fun i => ?_)
  symm
  rw [erase T a b (l i) (f i) (k i) (g i) hp,count_flip,
    erase T _ _ (k i) (g i) .zero (fresh ..) hp.transpose,count_flip,count_zero,
    Profile.transpose_transpose,e,u]

private lemma wall_passes (hp : p.Lsc) (lp : p.AtLevel F) :
    T.Passes F (fun z => T.kernel b (p.right z)) (wall T a b p) := by
  intro ε he
  obtain ⟨q,_,k,t⟩ := hp.exhaust lp
  have lim := T.tendsto_kernel b hp.nonneg (.of_forall fun n => (k n).1.nonneg)
    (exhaust_mass (fun n => (k n).1.nonneg) (fun n => (k n).2.2.le hp.nonneg) (.of_forall t))
  obtain ⟨n,d⟩ := (Metric.tendsto_nhds.mp lim _ he).exists
  obtain ⟨δ,hd,_,w⟩ := (k n).2.2.wiggle (k n).1.toBasic lp
  refine ⟨δ,hd, fun z r hr _ i => ?_⟩
  have hs := hr.right z⁻¹
  have e := (Act.clear (wall_clear T a b p)).dir
    ((Act.kernel T a hs.nonneg).pair (Act.kernel T b hp.nonneg)) z
  rw [Profile.right_one,Profile.right_one,Profile.right_right,
    inv_mul_cancel,Profile.right_one] at e
  change dirDist _ (box (T.kernel a r) _) ≤ _
  rw [e]
  have le := wall_le T a b hs (k n).1.toBasic
    (w.test (by simpa using i.right z⁻¹))
  refine (dirDist_mono le le_rfl).trans ?_
  rw [dir_box_right]
  have nn := Profile.mu_nonneg hr.nonneg
  refine mul_le_mul ?_ ((dirDist_le_dist ..).trans d.le) (dirDist_nonneg ..) nn
  rw [T.mass_obj,T.size_kernel a hs.nonneg,Profile.mu_right,sub_le_iff_le_add']
  exact sup_le (by linarith [le_posPart (a-r.mu)]) (add_nonneg (posPart_nonneg _) nn)

lemma identify (hp : p.Lsc) : T.diag a b p = wall T a b p := by
  obtain ⟨F,lp⟩ := p.level
  have h := T.orbit_kernel b hp.nonneg lp
  symm
  refine eq_of_le_of_size_le (((T.sections _ _).passes_iff h).mp
    (wall_passes T a b hp lp)) ?_
  rw [diag,(T.sections _ _).size h, wall_rank T a b hp]

theorem conclude (hp : p.Lsc) (lp : p.AtLevel F) : T.Diagonal F p where
  Hcut_zero b := kernel_vanish T b hp
  transpose a b := by rw [identify T a b hp, identify T b a hp.transpose, wall_flip]
  prior_rect hm hn hf hg h a b := by
    rw [identify T a b hp]
    exact wall_prior T a b hm.nonneg hn.nonneg hf hg h
  generation {a b _} h := by
    rw [identify T a b hp]
    exact packets T a b lp h
  prior_size hm hn a b := by
    rw [identify T a b hp, identify T _ _ hp,inf_comm]
    exact delete T a b hm.nonneg hn.nonneg hp
  compare {q} hq _ inside := by
    obtain ⟨δ,d,_,w⟩ := inside.wiggle hq.toBasic lp
    refine ⟨δ,d, fun {f} hf _ i a b => ?_⟩
    rw [identify T a b hp, identify T a b hq]
    refine ⟨wall_le T a b hf.toBasic hq.toBasic (w.test i), fun Y r le => ?_⟩
    have h := compare T a b w hp.nonneg hf i r le
    unfold cutChi at h
    unfold dirDist
    linarith

end BSD.P2.Tape.K10.Far

end OAI.NumberTheory.BirchSwinnertonDyer
