module
public import OAI.NumberTheory.Langlands.BlochKato.SR.Foundry.FoundryTorque
import OAI.NumberTheory.Langlands.BTMetric
import OAI.NumberTheory.Langlands.CAT0Basic

/-!
# Midpoint by sorting and opposite twists

§41 convexity. Work with prices before taking out the deduction.
Save an invariant lower bound for the midpoint price; every round
halves the twist radius.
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

section

variable {X : Type} [Lattice X] [Ranked X] [BT X]
  [MetricSpace X] [BTMetric X] [CAT0 X]

private lemma sorted_mid (x y : X) :
    interp (x ⊔ y) (x ⊓ y) (1/2) = interp x y (1/2) := by
  let z := interp x y (1/2)
  have h : 0 ≤ (1:ℝ)/2 := by norm_num
  have h' : (1:ℝ)/2 ≤ 1 := by norm_num
  have g := BTMetric.dist_sup_add_dist_inf x y z z
  rw [sup_idem,inf_idem] at g
  have a : dist x z = 1/2 * dist x y := by rw [dist_comm]; exact dist_interp_left x y h h'
  have b : dist y z = (1-1/2) * dist x y := by rw [dist_comm]; exact dist_interp_right x y h h'
  rw [a,b] at g
  apply dist_eq_zero.mp
  have w := dist_interp_sq_le (x ⊔ y) (x ⊓ y) z h h'
  rw [BTMetric.dist_sup_inf] at w
  exact (sq_eq_zero_iff).mp (le_antisymm (by change dist _ z ^ 2 ≤ 0; linarith) (sq_nonneg _))

private lemma shifted_mid (x y : X) (t : ℝ) :
    interp (shift x t) (shift y (-t)) (1/2) = interp x y (1/2) := by
  let z := interp x y (1/2)
  have h : 0 ≤ (1:ℝ)/2 := by norm_num
  have h' : (1:ℝ)/2 ≤ 1 := by norm_num
  have a : dist x z = 1/2 * dist x y := by rw [dist_comm]; exact dist_interp_left x y h h'
  have b : dist y z = (1-1/2) * dist x y := by rw [dist_comm]; exact dist_interp_right x y h h'
  have w := dist_interp_sq_le (shift x t) (shift y (-t)) z h h'
  simp only [BTMetric.dist_shift_left_sq,BTMetric.dist_shift_right_sq,rk_shift,a,b] at w
  apply dist_eq_zero.mp
  exact (sq_eq_zero_iff).mp (le_antisymm (by change dist _ z ^ 2 ≤ 0; linarith) (sq_nonneg _))

end

def reserveMid (S : Foundry F L) (f : Age G) (M N : F.Model) :=
  (S.price M + S.price N)/2 - S.through f f M N / 4

/-- Symmetric twist cap. -/
def Cap (f : Age G) (K : ℝ) (M N : F.Model) : Prop :=
  M ≤ twist (K • B.rel f) N ∧ N ≤ twist (K • B.rel f) M

lemma Cap.step {K : ℝ} (c : Cap f K M N) (hf : 0 ≤ f) (hk : 0 ≤ K) :
    Cap f (K/2)
      (twist ((-(K/4)) • B.rel f) (M ⊔ N))
      (twist ((-(-(K/4))) • B.rel f) (M ⊓ N)) := by
  have non := smul_nonneg hk (B.rel_nonneg.mpr hf)
  constructor
  · rw [twist_le_iff, ← twist_add, ← twist_add, ← neg_smul, ← add_smul, ← add_smul]
    ring_nf
    rw [InfHomClass.map_inf]
    exact sup_le (le_inf (twist_ge non _) c.1) (le_inf c.2 (twist_ge non _))
  · rw [twist_le_iff, ← twist_add, ← twist_add, ← neg_smul, ← add_smul, ← add_smul]
    ring_nf
    rw [zero_smul,twist_zero]
    exact inf_le_left.trans le_sup_left

namespace Valid

variable (h : S.Valid) (hf : Paper B.score f)
variable [F.Sound] [BasicAPI] [AxisAPI] [RRAPI] [OrdinaryAPI] [PaintAPI]
  [Scope.RoomAPI] [Scope.SunAPI] [Scope.MeasAPI] [Radar.BlendAPI]
  [Slate.API]
variable [Degree.EnergyAPI.{0}] [Degree.GridAPI.{0}]
include h hf

lemma reserveMid_twist (hm : On f M) (hn : On f N) (a : ℝ) :
    S.reserveMid f (twist (a • B.rel f) M) (twist (-a • B.rel f) N) = S.reserveMid f M N := by
  unfold reserveMid
  rw [h.price_twist hm hf.compact hf, h.price_twist hn hf.compact hf, h.negate_fare,
    h.through_twist hf hf hm (h.twist_on hn (-a)), S.through_comm f f M,
    h.through_twist hf hf hn hm,S.through_comm f f N,
    h.reading_twist hf.test]
  ring

/-- Produce pairs narrowing to the midpoint. -/
private lemma pairs (hm : On f M) (hn : On f N) {K : ℝ} (hk : 0 ≤ K)
    (c : Cap f K M N) (n : ℕ) :
    ∃ M' N', On f M' ∧ On f N' ∧ Cap f (K / 2^n) M' N' ∧
      S.reserveMid f M N ≤ S.reserveMid f M' N' ∧
      ∀ᵐ z ∂kappa G, S.mint.mid (S.spot M') (S.spot N') z =
        S.mint.mid (S.spot M) (S.spot N) z := by
  induction n with
  | zero =>
    rw [pow_zero,div_one]
    exact ⟨M,N,hm,hn,c,le_rfl,.of_forall fun _ => rfl⟩
  | succ n ih =>
    obtain ⟨A,D,ha,hd,c',r,e⟩ := ih
    let t := -(K / 2^n / 4)
    rw [pow_succ, ← div_div]
    refine ⟨_,_, h.twist_on (h.sup ha hd) t, h.twist_on (h.inf ha hd) (-t),
      c'.step hf.nonneg (by positivity), r.trans ?_,?_⟩
    · rw [h.reserveMid_twist hf (h.sup ha hd) (h.inf ha hd)]
      unfold reserveMid
      rw [h.through_sort]
      gcongr 2
      exact h.price_sort ha hd
    filter_upwards [e,h.loc_twist (A ⊔ D) (t • B.rel f),
      h.loc_twist (A ⊓ D) (-t • B.rel f)] with z ez u v
    refine Eq.trans ?_ ez
    change interp (S.loc (twist _ _) z) (S.loc (twist _ _) z) _ =
      interp (S.loc A z) (S.loc D z) _
    rw [u,v,neg_smul t,map_neg,Age.neg_apply,shifted_mid,h.loc_inf,h.loc_sup,sorted_mid]

lemma paid_mid_raw (hm : On f M) (hn : On f N) :
    S.Paid f (S.mint.mid (S.spot M) (S.spot N)) (S.reserveMid f M N) := by
  obtain ⟨K,hk,c⟩ := (hm.near.symm.trans hn.near).bound hm.nonneg
  choose A D ha hd cp r e using h.pairs hf hm hn hk c
  let x := S.mint.mid (S.spot M) (S.spot N)
  have close (n : ℕ) :
      ∀ᵐ z ∂kappa G, dist (S.spot (A n) z) (x z) ≤ K/2^n * f z ∧
        dist (S.spot (D n) z) (x z) ≤ K/2^n * f z := by
    filter_upwards [e n,h.loc_dist hf.nonneg (by positivity) (cp n).1 (cp n).2] with z ez le
    unfold x
    rw [← ez, Mint.mid]
    constructor
    · rw [dist_comm, dist_interp_left _ _ (by norm_num) (by norm_num)]
      exact (mul_le_mul_of_nonneg_left le (by norm_num : (0:ℝ) ≤ 1/2)).trans_eq (by ring)
    rw [dist_comm, dist_interp_right _ _ (by norm_num) (by norm_num)]
    exact (mul_le_mul_of_nonneg_left le (by norm_num : (0:ℝ) ≤ 1-1/2)).trans_eq (by ring)
  have tiny (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, K/2^n ≤ ε :=
    (tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))).eventually
      (ge_mem_nhds hε)
  have ca : S.mint.Tracks f atTop (fun n => S.spot (A n)) x :=
    fun _ hε => (tiny _ hε).mono fun n l => (close n).mono fun z b =>
      b.1.trans (mul_le_mul_of_nonneg_right l (hf.point _))
  have cd : S.mint.Tracks f atTop (fun n => S.spot (D n)) x :=
    fun _ hε => (tiny _ hε).mono fun n l => (close n).mono fun z b =>
      b.2.trans (mul_le_mul_of_nonneg_right l (hf.point _))
  have tx : S.mint.Tight f x := by
    obtain ⟨_,p,u⟩ := h.present hf.nonneg hm.toModifies
    obtain ⟨_,q,v⟩ := h.present hf.nonneg hn.toModifies
    refine ((S.earns_iff.mp p).1.mid (S.earns_iff.mp q).1).tight.congr ?_
    filter_upwards [u,v] with z uz vz
    simp only [x,Mint.mid,uz,vz]
  have t : Tendsto (fun n => S.through f f (A n) (D n)) atTop (𝓝 0) := by
    simpa only [through,Mint.torque_self] using ca.torque h.keeps hf tx cd tx f
  intro ε hε
  obtain ⟨n,⟨u,v⟩,w⟩ := (((ca ε hε).and (cd ε hε)).and
    (t.eventually (le_mem_nhds (neg_neg_of_pos hε)))).exists
  have le := r n
  change S.reserveMid f M N ≤ (S.price (A n) + S.price (D n))/2 - S.through f f (A n) (D n) / 4 at le
  rcases le_total (S.price (A n)) (S.price (D n)) with l|l
  · refine ⟨_,(hd n).toModifies,v,?_⟩
    rw [h.overlay_eq (hd n),← price]
    linarith
  refine ⟨_,(ha n).toModifies,u,?_⟩
  rw [h.overlay_eq (ha n),← price]
  linarith

lemma midpoint {m n : S.mint.Edit} {u v : ℝ}
    (p : S.mint.Earn f m u) (q : S.mint.Earn f n v) :
    S.mint.Earn f (S.mint.mid m n) ((u+v)/2 + S.mint.save f m n) := by
  obtain ⟨b,p⟩ := S.earns_iff.mp p
  obtain ⟨c,q⟩ := S.earns_iff.mp q
  obtain ⟨A,x,a,t,t',le⟩ := h.paid_sequence hf p
  obtain ⟨D,y,d,s,s',ge⟩ := h.paid_sequence hf q
  refine S.earns_iff.mpr ⟨b.mid c,?_⟩
  have prod := ((t'.add s').div_const 2).sub
    ((t.torque h.keeps hf b.tight s c.tight f).div_const 4)
  refine (Paid.limit (t.mid s) prod (.of_forall fun i =>
    (h.paid_mid_raw hf (a i) (d i)).mono
      (sub_le_sub (by gcongr; exact le i; exact ge i) le_rfl))).mono ?_
  rw [Mint.save_eq]
  apply le_of_eq
  ring

end Valid
end OAI.NumberTheory.Langlands.BlochKato.SR.Foundry
