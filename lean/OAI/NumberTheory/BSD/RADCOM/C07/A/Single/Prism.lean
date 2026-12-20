module
public import OAI.NumberTheory.BSD.RADCOM.C07.A.Single.AxisTest
public import OAI.NumberTheory.BSD.RADCOM.C04.Fan.Rank
public import OAI.NumberTheory.BSD.RADCOM.C04.Fan.Sups

/-!
# A lattice prism comparing two normalized axes

Primal notation. The diagonal kernel is a meet of tiny rectangles.
We slice by shortening one axis almost completely, then mapping to
the quotient by this kernel. On cuts stable for that axis this is a
lattice homothety. A three-anchor cost estimate will imply that slicing
on opposite axes produces nearly the same cut modulo the diagonal.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Cones.Single.Prism
open Set

variable {Λ L : Type*} [Lattice L] {lo hi : L} {r : L → ℝ}
  {P Y J Z : Λ → ℝ → L} {ε c : ℝ} {p q : Λ}

def spark (Y J : Λ → ℝ → L) (ε : ℝ) : Set L :=
  range (fun i => Y i ε ⊔ J i (ε^2)) ∪ range (fun i => Y i (ε^2) ⊔ J i ε)

def ker [InfSet L] (Y J : Λ → ℝ → L) (ε : ℝ) : L :=
  sInf (spark Y J ε)

def stub (ε : ℝ) := (1 - ε)/2

def mask (P : Λ → ℝ → L) (ε : ℝ) (p q : Λ) : L :=
  P p (stub ε) ⊓ P q (stub ε)

def slice (k m x : L) : L := k ⊔ (x ⊓ m)

structure Small (ε : ℝ) : Prop where
  pos : 0 < ε
  le : ε ≤ 1/20

lemma Small.stub_mem (h : Small ε) : stub ε ∈ Icc 0 (1/2) := by
  unfold stub
  constructor <;> linarith only [h.le,h.pos]

lemma mask_mem (h : IsFan lo hi 1 P) :
    mask P ε p q ∈ Icc lo hi :=
  inf_mem_Icc (h.mem ..) (h.mem ..)

lemma mask_eq [DecidableEq Λ] (h : IsFan lo hi 1 P) :
    mask P ε p q = packetMeet hi P {p,q} (fun _ => stub ε) := by
  rw [packetMeet_insert, h.packetMeet_singleton]; rfl

lemma pair_mask (h : IsFan lo hi 1 P) (hpq : p ≠ q) (s : Small ε)
    {i : Λ} (hp : i ≠ p) (hq : i ≠ q) :
    FanPair hi 1 P (P i ε) (mask P ε p q) := by
  classical
  rw [mask_eq h]
  refine h.pair_one (by simp [hp,hq]) s.pos.le (fun _ _ => s.stub_mem.1) ?_
  rw [Finset.sum_insert (by simp [hpq]), Finset.sum_singleton, stub]
  ring

variable [Infinite Λ]

lemma needle_inf [IsModularLattice L]
    (h : CompatibleFans lo hi 1 1 Y J) {k : L} (hk : lo ≤ k)
    (hpq : p ≠ q) (s : Small ε)
    (tiny : ∀ i, k ≤ Y i ε ⊔ J i (ε^2)) :
    k ⊓ mask Y ε p q = lo := by
  have e2 : 0 < ε^2 := sq_pos_of_pos s.pos
  obtain ⟨n,hn⟩ := exists_nat_gt (1 / ε^2)
  obtain ⟨u,hu,card⟩ := ((finite_singleton q).insert p).infinite_compl.exists_subset_card_eq n
  have e := h.right.packetMeet_eq_lo_of_le (s := u) (d := fun _ => ε^2)
    (fun _ _ => e2.le) (by
      rw [Finset.sum_const, nsmul_eq_mul, card]
      exact (div_le_iff₀ e2).mp hn.le)
  apply le_antisymm _ (le_inf hk (mask_mem h.left).1)
  rw [← e]
  apply le_packetMeet (inf_le_right.trans (mask_mem h.left).2)
  intro i hi
  obtain ⟨hp,hq⟩ : i ≠ p ∧ i ≠ q := by simpa using hu hi
  have pm := pair_mask h.left hpq s hp hq
  -- J splits, (J∨Y)∧mask ≤ J
  exact ((h.stable_right ..).splits pm).ge
    (inf_le_left.trans ((tiny i).trans (sup_comm ..).le))
    (inf_le_right.trans le_sup_right)

structure Window (lo hi : L) (r : L → ℝ) (P : Λ → ℝ → L)
    (k m : L) (ε : ℝ) : Prop where
  k_mem : k ∈ Icc lo hi
  m_mem : m ∈ Icc lo hi
  inf : k ⊓ m = lo
  pair : ∃ x, FanPair hi 1 P m x
  rank ⦃x⦄ : FanStable lo hi 1 P x →
    r (slice k m x) - r k = ε * (r x - r lo)

variable [IsModularLattice L]

lemma makeWindow {k : L}
    (v : IsValOn lo hi r)
    (h : CompatibleFans lo hi 1 1 Y J) (hk : k ∈ Icc lo hi)
    (hpq : p ≠ q) (s : Small ε) (tiny : ∀ i, k ≤ Y i ε ⊔ J i (ε^2)) :
    Window lo hi r Y k (mask Y ε p q) ε := by
  classical
  have e := needle_inf h hk.1 hpq s tiny
  have m := mask_mem (p := p) (q := q) (ε := ε) h.left
  refine ⟨hk,m,e,?_,?_⟩
  · rw [mask_eq h.left]
    exact h.left.exists_packetMeet_pair ..
  · intro x hx
    unfold slice
    rw [sup_comm, ← v.gap_eq_sup (inf_mem_Icc hx.mem m) hk,
      rankGap, inf_assoc, inf_comm _ k, e, inf_eq_right.mpr hx.mem.1, mask_eq h.left]
    have g := h.left.gap_packetMeet v hx {p,q} (fun _ => stub ε)
    rw [rankGap, Finset.sum_insert (by simp [hpq]), Finset.sum_singleton,
      max_eq_left s.stub_mem.1, min_eq_left (by linarith only [s.stub_mem.2]),
      show stub ε + stub ε = 1 - ε by unfold stub; ring, div_one] at g
    linarith only [g]

namespace Window
variable {k m x y : L} (h : Window lo hi r P k m ε)
omit [Infinite Λ]
include h

omit [IsModularLattice L] in
lemma slice_mem : slice k m x ∈ Icc lo hi :=
  ⟨h.k_mem.1.trans le_sup_left,sup_le h.k_mem.2 (inf_le_right.trans h.m_mem.2)⟩

lemma map_sup (hx : FanStable lo hi 1 P x) (hy : FanStable lo hi 1 P y) :
    slice k m (x ⊔ y) = slice k m x ⊔ slice k m y := by
  obtain ⟨_,hp⟩ := h.pair
  unfold slice
  rw [(hx.splits hp).sup_inf (hy.splits hp),sup_sup_sup_comm k _ k, sup_idem]

lemma map_inf (hx : lo ≤ x) :
    slice k m (x ⊓ y) = slice k m x ⊓ slice k m y := by
  have e : (k ⊔ (x ⊓ m)) ⊓ m = x ⊓ m := by
    rw [sup_comm, sup_inf_assoc_of_le _ inf_le_right, h.inf,
      sup_eq_left.mpr (le_inf hx h.m_mem.1)]
  unfold slice
  rw [inf_comm (k ⊔ _), sup_inf_assoc_of_le _ le_sup_left,
    inf_assoc y, inf_comm m, e, inf_left_comm y, inf_assoc]

end Window

/-! ### The comparison -/

def three (Y J : Λ → ℝ → L) (p q i : Λ) (d u e v : ℝ) : L :=
  (Y p d ⊔ J p e) ⊓ (Y q d ⊔ J q e) ⊓ (Y i u ⊔ J i v)

/-- For the shortening label pair and any third label, cost of the tiny
rectangles and three anchors. -/
def Budget (lo hi : L) (r : L → ℝ) (Y J : Λ → ℝ → L) (ε : ℝ) : Prop :=
  ∀ ⦃p q i : Λ⦄, p ≠ q → p ≠ i → q ≠ i → ∀ u ∈ Icc 0 (1/2 : ℝ),
  ∃ e ∈ Icc 0 (stub ε), ∃ v ∈ Icc 0 u, ∃ x,
    lo ≤ x ∧ (∀ z ∈ spark Y J ε, x ≤ z) ∧
    x ≤ three Y J p q i (stub ε) u e v ∧
    r hi - r x ≤ (r hi - r lo) *
      (2 * (stub ε * e) + u * v + ε * (1-u) + 32 * ε^2)

variable [SupSet L] [InfSet L] {i : Λ}

structure Valid (lo hi : L) (r : L → ℝ) (Y J Z : Λ → ℝ → L)
    (ε c : ℝ) : Prop where
  rank : IsRankOn lo hi r
  yj : CompatibleFans lo hi 1 1 Y J
  yz : CompatibleFans lo hi 1 c Y Z
  jz : CompatibleFans lo hi 1 c J Z
  small : Small ε
  cost : Budget lo hi r Y J ε

namespace Valid

variable (h : Valid lo hi r Y J Z ε c)
include h

omit h [IsModularLattice L] [SupSet L] [InfSet L] in
private lemma spark_ne : (spark Y J ε).Nonempty :=
  (range_nonempty _).inl

omit [IsModularLattice L] [Infinite Λ] in
lemma stable_spark : ∀ x ∈ spark Y J ε, FanStable lo hi c Z x := by
  rintro _ (⟨_,rfl⟩ | ⟨_,rfl⟩) <;>
    exact (h.yz.stable_left ..).sup (h.jz.stable_left ..)

lemma stable : FanStable lo hi c Z (ker Y J ε) :=
  h.rank.fanStable_sInf spark_ne h.stable_spark

omit [IsModularLattice L] in
lemma glb : IsGLB (spark Y J ε) (ker Y J ε) :=
  h.rank.glb spark_ne (fun x hx => (h.stable_spark x hx).mem)

lemma left (hpq : p ≠ q) :
    Window lo hi r J (ker Y J ε) (mask J ε p q) ε :=
  makeWindow h.rank.toIsValOn h.yj.symm h.stable.mem hpq h.small fun i =>
    (h.glb.1 (.inr ⟨i,rfl⟩)).trans (sup_comm ..).le

lemma right (hpq : p ≠ q) :
    Window lo hi r Y (ker Y J ε) (mask Y ε p q) ε :=
  makeWindow h.rank.toIsValOn h.yj h.stable.mem hpq h.small fun i =>
    h.glb.1 (.inl ⟨i,rfl⟩)

omit h [IsModularLattice L] [Infinite Λ] [SupSet L] [InfSet L] in
private lemma fill (f : IsFan lo hi 1 P) {u v : ℝ} (hu : u ≤ 1/2) (hv : v ≤ 1/2)
    (ne : p ≠ q) : hi ≤ P p u ⊔ P q v := by
  have half : (0:ℝ) ≤ 1/2 := by norm_num
  exact (f.compl (f.pair_two ne half half (by norm_num))).sup.ge.trans
    (sup_le_sup (f.anti p hu) (f.anti q hv))

omit [IsModularLattice L] [Infinite Λ] in
lemma rectangle (g d e) : Y g d ⊔ J g e ∈ Icc lo hi :=
  sup_mem_Icc (h.yj.left.mem ..) (h.yj.right.mem ..)

omit [IsModularLattice L] in
lemma three_rank (hpq : p ≠ q) (hp : p ≠ i) (hq : q ≠ i)
    {d u e v : ℝ} (hd : d ∈ Icc 0 (1/2)) (hu : u ∈ Icc 0 (1/2))
    (he : e ∈ Icc 0 d) (hv : v ∈ Icc 0 u) :
    r hi - r (three Y J p q i d u e v) =
      (r hi - r lo) * (2 * (d * e) + u * v) := by
  have rectangle_cost (g : Λ) {d e : ℝ} (hd : d ∈ Icc 0 (1/2)) (he : e ∈ Icc 0 d) :
      r hi - r (Y g d ⊔ J g e) = (r hi - r lo) * (d * e) := by
    have le : d ≤ 1 := hd.2.trans (by norm_num)
    rw [h.yj.right.rank_sup h.rank.toIsValOn (h.yj.stable_left ..),
      h.yj.left.rank h.rank.toIsValOn g ⟨hd.1,le⟩, max_eq_left he.1,
      min_eq_left (he.2.trans le), div_one, div_one, mul_assoc]
  have add {x y} (hx : x ∈ Icc lo hi) (hy : y ∈ Icc lo hi) (hs : hi ≤ x ⊔ y) :
      r hi - r (x ⊓ y) = (r hi - r x) + (r hi - r y) := by
    rw [hs.antisymm (sup_le hx.2 hy.2)]
    linarith only [h.rank.val hx hy]
  rw [three,
    add (inf_mem_Icc (h.rectangle ..) (h.rectangle ..)) (h.rectangle ..),
    add (h.rectangle ..) (h.rectangle ..),
    rectangle_cost p hd he, rectangle_cost q hd he, rectangle_cost i hu hv]
  · ring
  · exact (fill h.yj.left hd.2 hd.2 hpq).trans (sup_le_sup le_sup_left le_sup_left)
  apply (fill h.yj.right (he.2.trans hd.2) (hv.2.trans hu.2) hq).trans
  refine sup_le ?_ (le_sup_right.trans le_sup_right)
  apply (fill (h.yj.left.lower (h.yj.stable_right q e)) hd.2 hu.2 hp).trans
  exact sup_le_sup (le_inf (inf_le_right.trans le_sup_left)
    (inf_le_left.trans le_sup_right)) (inf_le_right.trans le_sup_left)

lemma gap_unit (hpq : p ≠ q) (hp : p ≠ i) (hq : q ≠ i)
    {u : ℝ} (hu : u ∈ Icc 0 (1/2)) :
    rankGap r (slice (ker Y J ε) (mask J ε p q) (Y i u))
      (slice (ker Y J ε) (mask Y ε p q) (J i u)) ≤
      (r hi - r lo) * (32 * ε^2) := by
  obtain ⟨e,he,v,hv,x,xlo,xs,xt,b⟩ := h.cost hpq hp hq u hu
  let T := three Y J p q i (stub ε) u e v
  have mt : T ∈ Icc lo hi := inf_mem_Icc (inf_mem_Icc (h.rectangle ..)
    (h.rectangle ..)) (h.rectangle ..)
  have m := h.stable.mem
  have mx := h.rank.mono ⟨xlo,xt.trans mt.2⟩ (inf_mem_Icc m mt)
    (le_inf (h.glb.2 (fun _ hx => xs _ hx)) xt)
  have t := h.three_rank hpq hp hq h.small.stub_mem hu he hv
  have cost :
      r (ker Y J ε ⊔ T) - r (ker Y J ε) ≤
        (r hi - r lo) * (ε * (1-u) + 32 * ε^2) := by
    change r hi - r T = _ at t
    linarith only [t, mx, b, h.rank.val m mt]
  have L := h.left hpq
  have R := h.right hpq
  rw [h.rank.gap_eq_sup L.slice_mem R.slice_mem]
  refine le_trans (sub_le_sub_right (h.rank.mono (sup_mem_Icc L.slice_mem R.slice_mem)
    (sup_mem_Icc m mt) ?_) _) ?_
  · refine sup_le (sup_le_sup le_rfl (le_inf (le_inf ?_ ?_) ?_))
      (sup_le_sup le_rfl (le_inf (le_inf ?_ ?_) ?_))
    · exact inf_le_right.trans (inf_le_left.trans ((h.yj.right.anti p he.2).trans le_sup_right))
    · exact inf_le_right.trans (inf_le_right.trans ((h.yj.right.anti q he.2).trans le_sup_right))
    · exact inf_le_left.trans le_sup_left
    · exact inf_le_right.trans (inf_le_left.trans le_sup_left)
    · exact inf_le_right.trans (inf_le_right.trans le_sup_left)
    · exact inf_le_left.trans ((h.yj.right.anti i hv.2).trans le_sup_right)
  · have c := R.rank (h.yj.stable_right i u)
    have j := h.yj.right.rank h.rank.toIsValOn i ⟨hu.1,hu.2.trans (by norm_num)⟩
    rw [div_one] at j
    linarith only [cost,c,congrArg (ε * ·) j]

lemma gap_spectator (hpq : p ≠ q) (hp : p ≠ i) (hq : q ≠ i) (z) :
    rankGap r (slice (ker Y J ε) (mask J ε p q) (Z i z))
      (slice (ker Y J ε) (mask Y ε p q) (Z i z)) ≤
      (r hi - r lo) * (32 * ε^2) := by
  have g := h.gap_unit hpq hp hq (u := 0) ⟨le_rfl, by norm_num⟩
  rw [h.yj.left.zero,h.yj.right.zero] at g
  have e (m) (hm : FanStable lo hi c Z m) :
      slice (ker Y J ε) m (Z i z) =
        slice (ker Y J ε) m hi ⊓ (ker Y J ε ⊔ Z i z) := by
    unfold slice
    rw [inf_comm, h.yz.right.sup_inf_left h.stable hm, inf_eq_right.mpr hm.mem.2]
  rw [e (mask J ε p q) ((h.jz.stable_left ..).inf (h.jz.stable_left ..)),
    e (mask Y ε p q) ((h.yz.stable_left ..).inf (h.yz.stable_left ..))]
  have m := sup_mem_Icc h.stable.mem (h.yz.right.mem i z)
  refine (h.rank.gap_inf_le (h.left hpq).slice_mem m (h.right hpq).slice_mem m).trans ?_
  rwa [rankGap_self,add_zero]

theorem compare (g : Λ) {d : ℝ} {s : Finset Λ} {y z : Λ → ℝ}
    (hd : d ∈ Icc 0 (1/2)) (hy : ∀ i ∈ s, y i ∈ Icc 0 (1/2)) :
    r (axisTest Y Z g d s y z) - r (axisTest J Z g d s y z) ≤
      (r hi - r lo) * (32 * ε * (2*s.card + 1)) := by
  classical
  obtain ⟨q,hq⟩ := Infinite.exists_notMem_finset (insert g s)
  obtain ⟨p,hp⟩ := Infinite.exists_notMem_finset (insert q (insert g s))
  simp only [Finset.mem_insert, not_or] at hp hq
  obtain ⟨hpq,hpg,hp⟩ := hp
  obtain ⟨hqg,hq⟩ := hq
  have L := h.left hpq
  have R := h.right hpq
  have sl (i) := (h.yj.stable_left i (y i)).sup (h.jz.stable_right i (z i))
  have sr (i) := (h.yj.stable_right i (y i)).sup (h.yz.stable_right i (z i))
  apply (mul_le_mul_iff_right₀ h.small.pos).mp
  have yl : FanStable lo hi 1 J (axisTest Y Z g d s y z) :=
    fmeet_mem (fun _ _ => FanStable.inf) (h.yj.stable_left ..) (fun i _ => sl i)
  have jr : FanStable lo hi 1 Y (axisTest J Z g d s y z) :=
    fmeet_mem (fun _ _ => FanStable.inf) (h.yj.stable_right ..) (fun i _ => sr i)
  rw [← sub_sub_sub_cancel_right _ _ (r lo), mul_sub,
    ← L.rank yl, ← R.rank jr, sub_sub_sub_cancel_right]
  clear yl jr
  refine (h.rank.sub_le_gap L.slice_mem R.slice_mem).trans ?_
  unfold axisTest
  induction s using Finset.induction_on with
  | empty =>
    rw [fmeet_empty, fmeet_empty, Finset.card_empty, Nat.cast_zero]
    exact (h.gap_unit hpq hpg hqg hd).trans (le_of_eq (by ring))
  | @insert i s ne ih =>
    rw [fmeet_insert,fmeet_insert, L.map_inf (sl i).mem.1, R.map_inf (sr i).mem.1]
    refine (h.rank.gap_inf_le L.slice_mem L.slice_mem R.slice_mem R.slice_mem).trans ?_
    rw [L.map_sup (h.yj.stable_left ..) (h.jz.stable_right ..),
      R.map_sup (h.yj.stable_right ..) (h.yz.stable_right ..)]
    simp only [Finset.mem_insert, not_or] at hp hq
    rw [Finset.forall_mem_insert] at hy
    apply (add_le_add ((h.rank.gap_sup_le L.slice_mem L.slice_mem
      R.slice_mem R.slice_mem).trans (add_le_add
        (h.gap_unit hpq hp.1 hq.1 hy.1)
        (h.gap_spectator hpq hp.1 hq.1 _))) (ih hy.2 hp.2 hq.2)).trans
    rw [Finset.card_insert_of_notMem ne, Nat.cast_add, Nat.cast_one]
    exact le_of_eq (by ring)

end Valid
end OAI.NumberTheory.BSD.RADCOM.Cones.Single.Prism
