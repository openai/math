module
public import OAI.NumberTheory.Langlands.BlochKato.SR.Foundry.FoundryTorque
import OAI.Analysis.Langlands.Age.Score.Kernel

/-!
# The rectangle estimate for pairs of disjoint changes

§46. Mixed differences of prices are controlled by the cross
quadratic term on each slot. We run the staircase via binary
subdivision.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR.Foundry

open Analysis.Langlands

open _root_.MeasureTheory _root_.Filter TimeGroup Section Fam
open scoped _root_.Topology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D} {L : Bool → Lottery}
  {S : Foundry F L} {f g : Age G} {M N : F.Model}
  {M' N' : F.Model}

structure Split (B : Surface G) (f g : Age G) : Prop where
  fst : Paper B.score f
  snd : Paper B.score g
  disj z : f z = 0 ∨ g z = 0

def duo (f g : Age G) (M N : F.Model) :=
  glue (B.rel f) (B.rel g) M N

def diff (S : Foundry F L) (f g : Age G) (M M' N N' : F.Model) :=
  S.price (duo f g M' N') - S.price (duo f g M' N) -
    S.price (duo f g M N') + S.price (duo f g M N)

namespace Split

variable (p : Split B f g)
include p

lemma swap : Split B g f := ⟨p.snd,p.fst,fun z => (p.disj z).symm⟩

lemma sep : f ⊓ g = 0 := by
  apply le_antisymm _ (le_inf p.fst.nonneg p.snd.nonneg)
  intro z
  rcases p.disj z with h|h
  · exact le_trans ((show f ⊓ g ≤ f from inf_le_left) z) h.le
  · exact le_trans ((show f ⊓ g ≤ g from inf_le_right) z) h.le

lemma apart : B.rel f ⊓ B.rel g = 0 := by rw [← InfHomClass.map_inf,p.sep,map_zero]

lemma duo_comm (hm : On f M) (hn : On g N) :
    duo f g M N = duo g f N M :=
  (hn.glue hm).swap.eq p.apart

lemma duo_twist (hm : On f M) (hn : On g N) (a : ℝ) :
    duo f g M (twist (a • B.rel g) N) = twist (a • B.rel g) (duo f g M N) :=
  ((hm.glue hn).tw_right hn.nonneg a).eq p.apart

lemma diff_comm (S : Foundry F L)
    (hm : On f M) (hm' : On f M') (hn : On g N) (hn' : On g N') :
    S.diff f g M M' N N' = S.diff g f N N' M M' := by
  unfold diff
  rw [p.duo_comm hm' hn',p.duo_comm hm' hn,p.duo_comm hm hn',p.duo_comm hm hn]
  ring

end Split

/-- Increasing change within one slot. -/
structure Step (f : Age G) (M M' : F.Model) : Prop where
  lo : On f M
  hi : On f M'
  le : M ≤ M'

lemma Step.spread (m : Step f M M') :
    ∀ᶠ a : ℝ in atTop, M' ≤ twist (a • B.rel f) M :=
  (m.hi.near.symm.trans m.lo.near).1.eventually m.lo.nonneg

namespace Valid

variable (h : S.Valid)
include h

private lemma cut (m : Step f M M') {K : ℝ} (k : 0 ≤ K)
    (t : M' ≤ twist (K • B.rel f) M) :
    let P := twist ((K/2) • B.rel f) M ⊓ M'
    Step f M P ∧ Step f P M' ∧
      P ≤ twist ((K/2) • B.rel f) M ∧ M' ≤ twist ((K/2) • B.rel f) P := by
  have d := smul_nonneg (div_nonneg k zero_le_two) m.lo.nonneg
  have r := h.inf (h.twist_on m.lo (K/2)) m.hi
  refine ⟨⟨m.lo,r,le_inf (twist_ge d _) m.le⟩, ⟨r,m.hi,inf_le_right⟩,inf_le_left,?_⟩
  rw [InfHomClass.map_inf, ← twist_add, ← add_smul, add_halves]
  exact le_inf t (twist_ge d _)

variable (p : Split B f g)
include p

lemma duo_on (hm : On f M) (hn : On g N) : On (f+g) (duo f g M N) :=
  h.glued hm hn p.apart (hm.glue hn)

variable [F.Sound] [AxisAPI]

lemma diff_nonneg (m : Step f M M') (n : Step g N N') :
    0 ≤ S.diff f g M M' N N' := by
  have r := h.price_sort (h.duo_on p m.lo n.hi) (h.duo_on p m.hi n.lo)
  have u := m.lo.glue n.hi
  have v := m.hi.glue n.lo
  have join : duo f g M' N' = duo f g M N' ⊔ duo f g M' N := by
    simpa only [sup_eq_right.mpr m.le,sup_eq_left.mpr n.le,duo] using
      (u.sup v m.lo.nonneg n.lo.nonneg).eq p.apart
  have meet : duo f g M N = duo f g M N' ⊓ duo f g M' N := by
    simpa only [inf_eq_left.mpr m.le,inf_eq_right.mpr n.le,duo] using
      (u.inf v m.lo.nonneg n.lo.nonneg).eq p.apart
  unfold diff
  rw [join,meet]
  linarith

variable [PaintAPI]

omit [AxisAPI] in
lemma spot_duo (hm : On f M) (hn : On g N) :
    ∀ᵐ z ∂kappa G, S.spot (duo f g M N) z = S.mint.paste f (S.spot M) (S.spot N) z := by
  filter_upwards [h.loc_same (hm.glue hn).1,h.loc_same (hm.glue hn).2] with z l r
  rw [Surface.age_rel] at l r
  unfold Mint.paste
  simp only [id]
  split
  next e => exact (r e).symm
  next e => exact (l ((p.disj z).resolve_left e)).symm

omit [AxisAPI] in
lemma reading_duo (hm : On f M) (hm' : On f M') (hn : On g N) :
    S.reading g (duo f g M' N) - S.reading g (duo f g M N) =
      S.reading g M' - S.reading g M := by
  unfold reading
  gather_meter
  apply S.mint.bill.congr
  filter_upwards [h.loc_same (hm.glue hn).1,h.loc_same (hm.glue hn).2,
    h.loc_same (hm'.glue hn).1,h.loc_same (hm'.glue hn).2,
    h.loc_same (hm.near.symm.trans hm'.near)] with z l r l' r' w
  rw [Surface.age_rel] at l r l' r' w
  unfold duo
  rcases p.disj z with e|e
  · rw [← r e, ← r' e, w e,sub_self,sub_self]
  · rw [← l e, ← l' e]

variable [OrdinaryAPI] [Scope.RoomAPI] [Scope.SunAPI] [BasicAPI] [RRAPI] [Scope.MeasAPI]
  [Radar.BlendAPI] [Slate.API]
variable [Degree.EnergyAPI.{0}] [Degree.GridAPI.{0}]

private lemma diff_crude (m : Step f M M') (n : Step g N N') {a : ℝ}
    (t : N' ≤ twist (a • B.rel g) N) :
    S.diff f g M M' N N' ≤ a * (S.reading g M' - S.reading g M) := by
  have e := h.diff_nonneg p m ⟨n.hi,h.twist_on n.lo a,t⟩
  have c := (p.fst.add p.snd).compact
  rw [diff,p.duo_twist m.lo n.lo,p.duo_twist m.hi n.lo,
     h.price_twist (h.duo_on p m.lo n.lo) c p.snd,
     h.price_twist (h.duo_on p m.hi n.lo) c p.snd] at e
  rw [← h.reading_duo p m.lo m.hi n.lo]
  unfold diff
  linear_combination e

variable [T2Space G]

lemma through_nonneg (hm : On f M) (hm' : On f M') : 0 ≤ S.through f g M M' := by
  apply h.keeps.pay_nonneg p.fst
  · exact (p.fst.guard (S.mint.pos f) (B.score.continuous_r g)).mul
      ((h.tight hm).guard_sep (h.tight hm'))
  filter_upwards [S.mint.pos f] with z hz
  apply mul_nonneg (h.nonneg_kernel p.fst p.snd p.sep z hz)
  unfold Mint.sep halfDist
  positivity

/-- Both steps increasing, size ≤ K. Pay quadratics plus a fee for
the diagonal after d rounds of halving. -/
private lemma staircase (m : Step f M M') (n : Step g N N') {K : ℝ} (k : 0 ≤ K)
    (t : M' ≤ twist (K • B.rel f) M)
    (s : N' ≤ twist (K • B.rel g) N) (d : ℕ) :
    S.diff f g M M' N N' ≤ S.through f g M M' + S.through g f N N' +
      K / 2^d * (S.reading g M' - S.reading g M) := by
  induction d generalizing M M' N N' K with
  | zero =>
    rw [pow_zero,div_one]
    exact (h.diff_crude p m n s).trans (le_add_of_nonneg_left (add_nonneg
      (h.through_nonneg p m.lo m.hi) (h.through_nonneg p.swap n.lo n.hi)))
  | succ d ih =>
    obtain ⟨m₁,m₂,t₁,t₂⟩ := h.cut m k t
    obtain ⟨n₁,n₂,s₁,s₂⟩ := h.cut n k s
    have k₂ := div_nonneg k zero_le_two
    have lo := ih m₁ n₁ k₂ t₁ s₁
    have hi := ih m₂ n₂ k₂ t₂ s₂
    have fcost := h.diff_crude p m₂ n₁ s₁
    have gcost := h.diff_crude p.swap n₂ m₁ t₁
    rw [p.swap.diff_comm S n₂.lo n₂.hi m₁.lo m₁.hi] at gcost
    have fsplit := h.through_split p.fst p.snd m.lo m.hi (K/2)
    have gsplit := h.through_split p.snd p.fst n.lo n.hi (K/2)
    rw [pow_succ', ← div_div]
    unfold diff at lo hi fcost gcost ⊢
    linear_combination lo + hi + fcost + gcost - fsplit - gsplit

lemma staircase_full (m : Step f M M') (n : Step g N N') :
    S.diff f g M M' N N' ≤ S.through f g M M' + S.through g f N N' := by
  obtain ⟨K,k,t,s⟩ := ((eventually_ge_atTop (0:ℝ)).and (m.spread.and n.spread)).exists
  have lim : Tendsto (fun d : ℕ => K/2^d) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  have e := ge_of_tendsto' ((lim.mul_const _).const_add _) (h.staircase p m n k t s)
  simpa using e

lemma rectangle (hm : On f M) (hm' : On f M') (hn : On g N) (hn' : On g N') :
    -(S.through f g M M' + S.through g f N N') ≤ S.diff f g M M' N N' := by
  have m₁ : Step f (M ⊓ M') M := ⟨h.inf hm hm',hm,inf_le_left⟩
  have m₂ : Step f (M ⊓ M') M' := ⟨h.inf hm hm',hm',inf_le_right⟩
  have n₁ : Step g (N ⊓ N') N := ⟨h.inf hn hn',hn,inf_le_left⟩
  have n₂ : Step g (N ⊓ N') N' := ⟨h.inf hn hn',hn',inf_le_right⟩
  have u := h.staircase_full p m₁ n₂
  have v := h.staircase_full p m₂ n₁
  have s := h.diff_nonneg p m₁ n₁
  have t := h.diff_nonneg p m₂ n₂
  rw [h.through_inf f g M M',h.through_inf g f N N']
  unfold diff at u v s t ⊢
  linear_combination u+v+s+t

end Valid
end OAI.NumberTheory.Langlands.BlochKato.SR.Foundry
