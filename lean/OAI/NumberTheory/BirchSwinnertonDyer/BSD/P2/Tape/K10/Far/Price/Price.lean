module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.K10.Far.Price.Solo

/-!
# Cost of imposing an arbitrary low profile
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
open Filter Topology Set Film SharedCat H

set_option autoImplicit false
namespace Tape.K10.Far
open MeasureTheory

variable {A : Arith} [Shifts A] [H.Good A]
  {X : A.C} [Neutral X]
variable (T : Tape A) [T.Good] (w : ℝ)
variable {p q r : Profile}

namespace Price
open Real

variable {U : Cut X} {u : ℝ → Cut X}
variable {δ D η h C : ℝ} {V W : Set TimeAxis}

private def Covered (U : Cut X) (u : ℝ → Cut X) (p q : Profile)
    (δ h C : ℝ) (V : Set TimeAxis) : Prop :=
  ∃ r v : Profile, 0 ≤ r ∧
    (∀ z ∈ V, v z = 1 ∧ |r z - q z| ≤ δ) ∧
    (∀ z ∉ V, v z = 0 ∧ r z = 0) ∧
    Pay (ceiling T w p U) (∫ z, soft p δ z) (trap T w r u) ((r.mu + h * v.mu) * C)

variable {T w}

section
omit [H.Good A]

private lemma covered_empty : Covered T w U u p q δ h C ∅ := by
  refine ⟨0,0,le_rfl,fun _ hz => hz.elim, fun _ _ => ⟨rfl,rfl⟩,?_⟩
  rw [trap_zero,Profile.mu_zero,mul_zero,add_zero,zero_mul]
  exact Pay.top

private lemma Covered.union (g : Covered T w U u p q δ h C V) (j : Covered T w U u p q δ h C W)
    (dis : Disjoint V W) : Covered T w U u p q δ h C (V ∪ W) := by
  obtain ⟨r,v,hr,r1,r0,pr⟩ := g
  obtain ⟨s,j,hs,s1,s0,ps⟩ := j
  refine ⟨r+s,v+j,add_nonneg hr hs,?_,?_,?_⟩
  · rintro z (hz|hz)
    · obtain ⟨a,b⟩ := s0 z (dis.notMem_of_mem_left hz)
      simpa only [Profile.add_apply,a,b,add_zero] using r1 z hz
    · obtain ⟨a,b⟩ := r0 z (dis.notMem_of_mem_right hz)
      simpa only [Profile.add_apply,a,b,zero_add] using s1 z hz
  · intro z hz
    obtain ⟨a,b⟩ := r0 z (fun x => hz (.inl x))
    obtain ⟨c,d⟩ := s0 z (fun x => hz (.inr x))
    simp [a,b,c,d]
  · have eq : trap T w (r+s) u = fun n => trap T w r u n ⊓ trap T w s u n := by
      have sup : r+s = r ⊔ s := by
        ext z
        rw [Profile.add_apply,Profile.sup_apply]
        by_cases hz : z ∈ V
        · rw [(s0 z (dis.notMem_of_mem_left hz)).2,add_zero,max_eq_left (show 0 ≤ r z from hr z)]
        · rw [(r0 z hz).2, zero_add,max_eq_right (show 0 ≤ s z from hs z)]
      funext n
      unfold trap
      rw [sup,Profile.right_sup,T.kernel_sup, inf_box]
      all_goals rwa [Profile.right_nonneg]
    rw [eq,Profile.mu_add,Profile.mu_add]
    exact (pr.inf ps).raise (le_of_eq (by ring))

private lemma covered_partition {ι : Type*} (label : TimeAxis → ι)
    (fin : (label '' V).Finite)
    (one : ∀ i, (V ∩ label ⁻¹' {i}).Nonempty → Covered T w U u p q δ h C (V ∩ label ⁻¹' {i})) :
    Covered T w U u p q δ h C V := by
  suffices R : ∀ s : Set ι, s.Finite → Covered T w U u p q δ h C (V ∩ label ⁻¹' s) by
    simpa only [inter_eq_self_of_subset_left (subset_preimage_image label V)] using R _ fin
  intro s hs
  induction s,hs using Set.Finite.induction_on with
  | empty => simpa only [preimage_empty,inter_empty] using covered_empty
  | @insert i s hi _ ih =>
    rw [← singleton_union,preimage_union,inter_union_distrib_left]
    rcases (V ∩ label ⁻¹' {i}).eq_empty_or_nonempty with h | h
    · rwa [h,empty_union]
    · refine (one i h).union ih (Set.disjoint_left.mpr fun z x y => hi ?_)
      exact (show label z = i from x.2) ▸ (show label z ∈ s from y.2)

variable (q) (F : Level) (m : Mesh)

private def label (z : TimeAxis) := (m.index F z, ⌊q z / m.d⌋)

variable {q}

private lemma label_finite (hq : q.Basic) :
    (label q F m '' Function.support q).Finite := by
  obtain ⟨L,l⟩ := hq.compact
  obtain ⟨M,a⟩ := q.bounded
  refine ((m.finite_meet F L).prod (finite_Icc 0 ⌊M / m.d⌋)).subset ?_
  rintro _ ⟨z,hz,rfl⟩
  refine ⟨⟨z,m.mem_stripe F z,l z hz⟩,Int.floor_nonneg.mpr (div_nonneg (hq.nonneg z) m.pos.le),
    Int.floor_mono (div_le_div_of_nonneg_right ((le_abs_self _).trans (a z)) m.pos.le)⟩

variable {F}

private lemma label_same {x y} (e : label q F m x = label q F m y) :
    |q x - q y| ≤ m.d := by
  have k : ⌊q x / m.d⌋ = ⌊q y / m.d⌋ := congrArg Prod.snd e
  have r := Int.floor_eq_iff.mp k
  have s := Int.floor_eq_iff.mp (rfl : ⌊q y / m.d⌋ = _)
  rw [← div_le_one m.pos, ← abs_of_pos m.pos, ← abs_div, sub_div, abs_le]
  constructor <;> linarith only [r.1,r.2,s.1,s.2]

private lemma label_meas : Measurable (label q F m) := by
  unfold label Mesh.index
  have f : Measurable (fun x : ℝ => ⌊x⌋) := Int.floor_mono.measurable
  refine (Measurable.prodMk (f.comp (TimeType.measurable_t.div_const m.d)) ?_).prodMk
    (f.comp (q.measurable.div_const m.d))
  change Measurable (fun z => (F.resTime z).g)
  exact TimeType.measurable_g.comp F.continuous_resTime.measurable

private lemma label_indicator (hq : q.Basic) (hf : q.AtLevel F) (i : Index F × ℤ) :
    let V := Function.support q ∩ label q F m ⁻¹' {i}
    ∃ v : Profile, MonoHeight v ∧ Function.support v = V := by
  intro V
  have mv : MeasurableSet V :=
    (measurableSet_support q.measurable).inter (label_meas m (measurableSet_singleton _))
  have ma : Measurable (V.indicator (1 : TimeAxis → ℝ)) := measurable_const.indicator mv
  refine ⟨⟨V.indicator 1,⟨F,?_⟩,fun _ => ma.comp (by fun_prop),?_⟩,?_,?_⟩
  · intro x y e
    have k : label q F m x = label q F m y := by
      unfold label Mesh.index
      rw [hf e,← F.resTime_t x,← F.resTime_g x,e]
      rfl
    have m : x ∈ V ↔ y ∈ V := by
      change q x ≠ 0 ∧ label _ _ _ _ = _ ↔ q y ≠ 0 ∧ label _ _ _ _ = _
      rw [hf e,k]
    by_cases hx : x ∈ V
    · rw [indicator_of_mem hx,indicator_of_mem (m.mp hx)]; rfl
    · rw [indicator_of_notMem hx,indicator_of_notMem (mt m.mpr hx)]
  · obtain ⟨L,l⟩ := hq.compact
    refine Profile.Tail.of_compact ⟨L,fun z hz => l z (mem_of_indicator_ne_zero hz).1⟩ ⟨1,?_⟩
    intro z
    by_cases hz : z ∈ V <;> simp [hz]
  · change ∀ z, (V.indicator 1 z : ℝ) ≠ 0 → _
    exact fun z hz => indicator_of_mem (mem_of_indicator_ne_zero hz) _
  · change Function.support (V.indicator (1 : TimeAxis → ℝ)) = _
    simp

@[expose] def Quote (p q : Profile) (U : Cut X) (u : ℝ → Cut X) (D η : ℝ) : Prop :=
  ∀ (G : Germ) x, 0 < q x → ∀ (α b : ℝ), 0 < α → α ≤ p (x * G.θ) →
    (q x + α) * (x * G.θ).R ≤ b → b ≤ (1 + η) * ((q x + α) * (x * G.θ).R) →
      dirDist (G.bar b (fun _ => U)) (G.bar b u) ≤ b * D

end

variable (m : Mesh)

variable (T w)

private lemma covered (hp : p.Lsc) (bound : ∀ x, p x ≤ h) (hq : q.Basic)
    (hU : Visible U) (hu : Cheap u) (hd : 0 ≤ D) (small : exp m.d ≤ 1 + η)
    (quote : Quote p q U u D η) :
    Covered T w U u p q m.d h (p.nu * exp m.d * D) (Function.support q) := by
  obtain ⟨F,pf,qf⟩ := Profile.common_level p q
  apply covered_partition (label q F m) (label_finite F m hq)
  rintro i ⟨x,hx⟩
  have ht := lt_of_le_of_ne (show 0 ≤ q x from hq.nonneg x) (Ne.symm hx.1)
  obtain ⟨v,one,eq⟩ := label_indicator m hq qf i
  rw [← eq] at hx ⊢
  have lab z (hz : z ∈ Function.support v) : label q F m z = i := by
    rw [eq] at hz
    exact hz.2
  refine ⟨q x • v,v,smul_nonneg ht.le one.nonneg,?_,?_,?_⟩
  · intro z hz
    refine ⟨one z hz,?_⟩
    rw [Profile.smul_apply,one z hz,mul_one]
    exact label_same m ((lab x hx).trans (lab z hz).symm)
  · intro z hz
    have ez : v z = 0 := not_ne_iff.mp hz
    simp [ez]
  · have sub : Function.support v ⊆ (m.stripe i.1).set := by
      intro z hz
      exact (m.index_eq ..).mp (congrArg Prod.fst (lab z hz))
    rw [Profile.mu_smul,← add_mul]
    apply solo T w hp pf bound ht.le one sub hx (m.stripe_len _).le hU hu hd
    intro G α b ha hap h₁ h₂
    exact quote G x ht α b ha hap h₁ (h₂.trans (mul_le_mul_of_nonneg_right small
      (mul_nonneg (add_pos ht ha).le (TimeType.R_pos _).le)))

lemma pay_exact (hp : p.Lsc) (bound : ∀ x, p x ≤ h) (hq : q.Basic)
    (hU : Visible U) (hu : Cheap u) (hd : 0 ≤ D) (hη : 0 < η)
    (quote : Quote p q U u D η) :
    Pay (ceiling T w p U) p.nu (trap T w q u)
      (p.nu * D * (q.mu + h * volume.real (Function.support q))) := by
  let V := volume.real (Function.support q)
  let price δ := (q.mu + δ * V + h * V) * (p.nu * exp δ * D)
  rw [show p.nu * D * (q.mu + h * V) = price 0 by simp [price,mul_comm]]
  refine Pay.close (fun ε hε => ?_)
  have t : Tendsto (fun n => (Mesh.test n).d) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨Mesh.tendsto_test,.of_forall fun n => (Mesh.test n).pos⟩
  have high := ((integral_soft hp).comp t).eventually
    (le_mem_nhds (show p.nu - ε < p.nu from sub_lt_self _ hε))
  have cheap := ((show Continuous price by unfold price; fun_prop).tendsto' _ _ rfl |>.comp
    Mesh.tendsto_test).eventually (ge_mem_nhds (lt_add_of_pos_right _ hε))
  have small := ((continuous_exp.tendsto _).comp Mesh.tendsto_test).eventually (ge_mem_nhds
    (show exp 0 < 1 + η by rw [exp_zero]; exact lt_add_of_pos_right _ hη))
  have close := ((Mesh.tendsto_test.mul_const V).mul_const (mass X)).eventually (ge_mem_nhds
    (show 0 * V * mass X < ε by simpa))
  obtain ⟨n,h1,h2,h3,h4⟩ := (high.and (cheap.and (small.and close))).exists
  let m := Mesh.test n
  obtain ⟨r,v,hr,inV,outV,hpay⟩ := covered T w m hp bound hq hU hu hd h3 quote
  have vV : v.mu = V := by
    have eq : v.toFun = (Function.support q).indicator 1 := by
      funext z
      by_cases hz : z ∈ Function.support q
      · rw [indicator_of_mem hz]
        exact (inV z hz).1
      · rw [indicator_of_notMem hz]
        exact (outV z hz).1
    rw [Profile.mu,eq]
    exact integral_indicator_one (measurableSet_support q.measurable)
  have near : |r-q|.mu ≤ m.d * V := by
    rw [← vV,← Profile.mu_smul]
    refine Profile.mu_mono (fun z => ?_)
    rw [Profile.abs_apply,Profile.sub_apply,Profile.smul_apply]
    by_cases hz : z ∈ Function.support q
    · rw [(inV z hz).1,mul_one]
      exact (inV z hz).2
    · rw [(outV z hz).1,(outV z hz).2,show q z = 0 from not_ne_iff.mp hz]
      simp
  refine ⟨_,(hpay.lower h1).raise (le_trans ?_ h2),.of_forall (fun k => ?_)⟩
  · rw [vV]
    refine mul_le_mul_of_nonneg_right (add_le_add ?_ le_rfl)
      (mul_nonneg (mul_nonneg (Profile.nu_nonneg hp.nonneg) (exp_pos _).le) hd)
    rw [add_comm,← sub_le_iff_le_add,← Profile.mu_sub]
    exact (Profile.mu_mono (le_abs_self _)).trans near
  · unfold trap
    rw [dist_box_left]
    refine (mul_le_mul_of_nonneg_left (sub_le_self _ (size_nonneg _)) dist_nonneg).trans
      ((mul_le_mul_of_nonneg_right ?_ (mass_nonneg X)).trans h4)
    refine (T.dist_kernel_le w (by rwa [Profile.right_nonneg])
      (by rw [Profile.right_nonneg]; exact hq.nonneg)).trans ?_
    rwa [← Profile.right_sub,← Profile.right_abs,Profile.mu_right]

end Price

lemma Price.pay_test {U : Cut X} {u : ℝ → Cut X} {h D η : ℝ}
    (hp : p.Lsc) (bound : ∀ x, p x ≤ h) (hq : q.Basic)
    (hU : Visible U) (hu : Cheap u) (hd : 0 ≤ D) (hη : 0 < η)
    (quote : ∀ (G : Germ) x, 0 < q x → 0 < p (x * G.θ) →
      ∀ b, 0 < b → b ≤ (1 + η) * (q x + p (x * G.θ)) * (x * G.θ).R →
        dirDist (G.bar b (fun _ => U)) (G.bar b u) ≤ b * D) :
    Pay (box (T.kernel w p) U) p.nu
      (fun n => box (T.kernel w (q.right (low n))) (u n))
      (p.nu * D * (q.mu + h * volume.real (Function.support q))) := by
  refine Price.pay_exact T w hp bound hq hU hu hd hη ?_
  intro G x hx α b ha hap lo hi
  have r := TimeType.R_pos (x * G.θ)
  refine quote G x hx (ha.trans_le hap) b ((mul_pos (add_pos hx ha) r).trans_le lo)
    (hi.trans ?_)
  rw [← mul_assoc]
  gcongr

end Tape.K10.Far
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
