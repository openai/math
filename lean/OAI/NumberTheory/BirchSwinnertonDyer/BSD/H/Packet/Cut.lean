module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Packet.Port

@[expose] public section
noncomputable section

/-!
Angular cutting at one port.

A toll on sectors: cuts (along nonzero directions) do not increase
total toll; merging back costs a fee times share. Thus, given a finite
distribution of sectors sharing one axis, say with incidence at most b
(any given frequency hit with probability at most b), their average
cost is bounded by b times full-sector cost plus depth-dependent fees,
where depth counts cuts used to describe the sectors.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Packet

open scoped RealInnerProductSpace

structure Toll (B : Sector → ℝ) (fee : ℝ) : Prop where
  fee_nonneg : 0 ≤ fee
  nonneg (c) : 0 ≤ B c
  small (c : Sector) : c.share = 0 → B c = 0
  cut (c) {v} : v ≠ 0 → B (c.cut v) + B (c.cut (-v)) ≤ B c
  merge (c) {v} : v ≠ 0 → B c ≤ B (c.cut v) + B (c.cut (-v)) + fee * c.share
  erase {c d : Sector} (axis : d.axis = c.axis)
    (sub : ∀ v ∈ d.dirs, v ≠ 0 → v ∈ c.dirs)
    (share : d.share = c.share) : B d ≤ B c

namespace Port
variable {τ : Dial} (p : Port τ) (S : Surface) {I : Band} {a s : ℝ}

lemma doubled {q c} (ha : 0 < a) (hs : 0 ≤ s) (hi : Mild I)
    (hq : S.feasible ((p.req a I c).resize (2*p.n)) q) :
    p.bill S a s I c ≤ Φ a (S.floor (p.req a I c) a + s) q +
      s * (p.req a I c).U S.d + 2*s*S.d*c.share := by
  have r := p.regular ha hi c
  have r' : ((p.req a I c).resize (2*p.n)).Regular := by
    obtain ⟨n,t,h,d,b⟩ := r
    exact ⟨mul_pos (by decide) n,t,h,dvd_mul_of_dvd_right d _,b⟩
  apply (S.trimmed ha.le hs hq r' (by decide : 2 ≤ 3) (n := p.n) le_rfl).trans
  apply add_le_add le_rfl
  change s * c.share * S.d * Real.log (3:ℕ) ≤ _
  push_cast
  have d := S.pos
  have w := c.share_nonneg
  linear_combination (s * S.d * c.share) * log3_high

lemma toll (ha : 0 < a) (hs : 0 ≤ s) (hi : Mild I) :
    Toll (p.bill S a s I) (2*s*S.d) := by
  have add (c : Sector) {v} (hv : v ≠ 0) :
      (p.req a I (c.cut v)).U S.d + (p.req a I (c.cut (-v))).U S.d =
      (p.req a I c).U S.d := by
    simp only [p.ideal S ha,vol, ← add_mul, ← mul_add,c.share_cut_add hv]
  have nn := p.nonneg S ha.le hs I
  refine ⟨mul_nonneg (by positivity) S.pos.le,nn,?_,?_,?_,?_⟩
  · intro c hc
    refine le_antisymm ((S.bill_upper ha.le hs p.safe).trans ?_) (nn c)
    simp [req,hc]
  · intro c v hv
    refine S.le_bill p.safe fun q h => Surface.close a fun ε he => ?_
    obtain ⟨x,y,u,w,e,g⟩ := S.cut h v he
    change S.feasible (p.req a I (c.cut v)) x at u
    change S.feasible (p.req a I (c.cut (-v))) y at w
    apply (add_le_add (S.bill_le ha.le hs u) (S.bill_le ha.le hs w)).trans
    rw [S.cost_regular h (p.regular ha hi c), S.cost_regular u (p.regular ha hi _),
      S.cost_regular w (p.regular ha hi _)]
    simp only [p.floor S ha, Φ]
    linear_combination a*g + s*(add c hv) - (I.mass / S.d + s)*e
  · intro c v hv
    refine Surface.close (a+2) fun ε he => ?_
    obtain ⟨x,u,l⟩ := S.near_bill (r := p.req a I (c.cut v)) a s p.safe he
    obtain ⟨y,w,r⟩ := S.near_bill (r := p.req a I (c.cut (-v))) a s p.safe he
    obtain ⟨q,h,e,g⟩ := S.merge_cut (r := p.req a I c) hv u w he
    apply (p.doubled S ha hs hi h).trans
    rw [S.cost_regular u (p.regular ha hi _)] at l
    rw [S.cost_regular w (p.regular ha hi _)] at r
    simp only [p.floor S ha, Φ, bill] at l r ⊢
    linear_combination l+r+a*g - s*(add c hv) - (I.mass / S.d + s)*e
  · intro c d axis sub share
    refine S.le_bill p.safe fun q h => (S.bill_le ha.le hs (S.restrict_wide h axis sub)).trans_eq ?_
    simp only [Surface.cost,req,Request.X,Request.D,Request.U,Request.width,share]

end Port

namespace Sector
variable {c d : Sector} {v : Base} {q : Plane}

open scoped Classical in
def meet (c d : Sector) : Sector := ⟨c.axis,c.dirs ∪ d.dirs⟩

lemma mem_dirs_meet : v ∈ (c.meet d).dirs ↔ v ∈ c.dirs ∨ v ∈ d.dirs := by simp [meet]

lemma region_meet (axis : d.axis = c.axis) :
    (c.meet d).region = c.region ∩ d.region := by
  ext
  simp only [region,Set.mem_inter_iff,_root_.Set.mem_ofPred_eq,mem_dirs_meet,
    or_imp,forall_and,show (c.meet d).axis = c.axis from rfl,axis]
  tauto

lemma mono (axis : d.axis = c.axis) (sub : d.region ⊆ c.region) :
    d.share ≤ c.share :=
  share_mono fun _ h => ⟨sub h, by rw [axis]⟩

lemma cut_meet (c d : Sector) (v) : (c.meet d).cut v = (c.cut v).meet d := by
  refine Sector.ext rfl ?_
  ext; simp [mem_dirs_meet,or_assoc]

lemma impossible (hv : v ≠ 0) (h : v ∈ c.dirs) (g : -v ∈ c.dirs) :
    c.share = 0 := by
  have same {d} (m : d ∈ c.dirs) : c.cut d = c := by
    refine Sector.ext rfl ?_
    ext u
    exact (c.mem_dirs_cut _ _).trans (or_iff_right_of_imp fun e => e ▸ m)
  have k := c.share_cut_add hv
  rw [same h,same g] at k
  linarith

end Sector

namespace Toll
variable {B : Sector → ℝ} {fee : ℝ} (u : Toll B fee)
include u

lemma cut_le (c : Sector) (v) : B (c.cut v) ≤ B c := by
  by_cases hv : v ≠ 0
  · exact le_trans (le_add_of_nonneg_right (u.nonneg _)) (u.cut c hv)
  have : v = 0 := not_not.mp hv
  subst v
  refine u.erase rfl ?_ ?_
  · intro d m n
    exact ((c.mem_dirs_cut _ _).mp m).resolve_left n
  · have r : (c.cut 0).region = c.region := by ext; simp [Sector.mem_cut]
    exact le_antisymm (Sector.mono rfl r.subset) (Sector.mono rfl r.ge)

lemma meet_le (c d : Sector) : B (c.meet d) ≤ B c := by
  classical
  rcases d with ⟨e,F⟩
  induction F using Finset.induction with
  | empty =>
    have : c.meet ⟨e,∅⟩ = c := by simp [Sector.meet]
    rw [this]
  | @insert v F _ ih =>
    have : c.meet ⟨e,insert v F⟩ = (c.meet ⟨e,F⟩).cut v := by
      refine Sector.ext rfl ?_
      ext
      simp only [Sector.mem_dirs_meet,Sector.mem_dirs_cut,Finset.mem_insert]
      tauto
    rw [this]
    exact (u.cut_le ..).trans ih

lemma mono {c d : Sector} (axis : d.axis = c.axis) (sub : d.region ⊆ c.region) :
    B d ≤ B c := by
  apply le_trans _ (u.meet_le c d)
  have a : d.axis = (c.meet d).axis := axis
  have r := (Sector.region_meet axis).trans (Set.inter_eq_self_of_subset_right sub)
  exact u.erase a (fun _ m _ => Sector.mem_dirs_meet.mpr (Or.inr m))
    (le_antisymm (Sector.mono a r.ge) (Sector.mono a.symm r.le))

open scoped Classical in
private lemma tree {ι : Type} [Fintype ι] {d : ι → Sector}
    {w : ι → ℝ} (nw : ∀ i, 0 ≤ w i) (one : ∑ i, w i = 1)
    {b : ℝ} (hb : 0 ≤ b)
    (cover : ∀ q : Plane, (∑ i, if q ∈ (d i).region then w i else 0) ≤ b)
    {D : List Base} {c : Sector} (axis : ∀ i, (d i).axis = c.axis)
    (ok : ∀ i v, v ∈ (d i).dirs → v ≠ 0 →
      v ∈ D ∨ v ∈ c.dirs ∨ -v ∈ c.dirs) :
    ∑ i, w i * B (c.meet (d i)) ≤ b * B c + D.length * (fee * c.share) := by
  induction D generalizing c with
  | nil =>
    simp only [List.length_nil,Nat.cast_zero,zero_mul,add_zero]
    rcases (u.nonneg c).eq_or_lt with h|h
    · rw [← h,mul_zero]
      exact Finset.sum_nonpos (fun i _ =>
        mul_nonpos_of_nonneg_of_nonpos (nw i) ((u.meet_le ..).trans h.ge))
    obtain ⟨q,hq⟩ := c.share_pos_region
      (c.share_nonneg.lt_of_ne (fun z => h.ne' (u.small c z.symm)))
    apply le_trans _ (mul_le_mul_of_nonneg_right (cover q) h.le)
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    split
    · exact mul_le_mul_of_nonneg_left (u.meet_le ..) (nw i)
    rename_i nq
    have pos : 0 < horizontal (d i).axis q := by rw [axis]; exact hq.1
    simp only [Sector.region,_root_.Set.mem_ofPred_eq,pos,true_and] at nq
    push Not at nq
    obtain ⟨v,m,g⟩ := nq
    have nz : v ≠ 0 := by rintro rfl; simp at g
    have inside := ok i v m nz
    simp only [List.not_mem_nil,false_or] at inside
    have opp := inside.resolve_left (fun e => g.not_ge (hq.2 v e))
    rw [u.small _ (Sector.impossible nz (Sector.mem_dirs_meet.mpr (Or.inr m))
      (Sector.mem_dirs_meet.mpr (Or.inl opp))), mul_zero, zero_mul]
  | cons v D ih =>
    by_cases nz : v = 0
    · subst v
      have left := ih axis (by
        intro i v m q
        rcases ok i v m q with a|a
        · exact Or.inl ((List.mem_cons.mp a).resolve_left q)
        exact Or.inr a)
      rw [List.length_cons]
      exact left.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (by exact_mod_cast (Nat.le_succ _)) (mul_nonneg u.fee_nonneg c.share_nonneg)))
    have split (i) : w i * B (c.meet (d i)) ≤
        w i * B ((c.cut v).meet (d i)) + w i * B ((c.cut (-v)).meet (d i)) +
        w i * (fee * c.share) := by
      rw [← mul_add, ← mul_add, ← Sector.cut_meet, ← Sector.cut_meet]
      refine mul_le_mul_of_nonneg_left ((u.merge _ nz).trans (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (Sector.mono rfl ?_) u.fee_nonneg))) (nw i)
      rw [Sector.region_meet (axis i)]
      exact Set.inter_subset_left
    have leaf (s) (hs : v = s ∨ -v = s) := ih (c := c.cut s) axis (by
      intro i w m q
      have h := ok i w m q
      rw [List.mem_cons] at h
      rw [Sector.mem_dirs_cut,Sector.mem_dirs_cut]
      rcases h with ((rfl|_)|_) <;> tauto)
    apply (Finset.sum_le_sum (fun i _ => split i)).trans
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
      one, List.length_cons, Nat.cast_add,Nat.cast_one]
    linear_combination leaf v (Or.inl rfl) + leaf (-v) (Or.inr rfl) + b * u.cut c nz +
      (D.length * fee) * c.share_cut_add nz

open scoped Classical in
lemma incidence {ι : Type} [Fintype ι] {w : ι → ℝ} (nw : ∀ i, 0 ≤ w i)
    (one : ∑ i, w i = 1) (e : Axis) (n : ι → Axis) (l r : ℝ)
    {b : ℝ} (hb : 0 ≤ b)
    (cover : ∀ q : Plane, (∑ i, if q ∈ (Sector.slab e (n i) l r).region then w i else 0) ≤ b) :
    ∑ i, w i * B (Sector.slab e (n i) l r) ≤
      b * B (.full e) + 2 * Fintype.card ι * fee := by
  let L := (Finset.univ : Finset ι).toList
  let D := L.map (fun i => l • e.val - (n i).val) ++ L.map (fun i => (n i).val - r • e.val)
  have len : (D.length:ℝ) = 2 * Fintype.card ι := by simp [D,L]; ring
  have h := u.tree nw one hb cover (c := .full e) (D := D) (fun _ => rfl) (by
    intro i v m _
    left
    rw [List.mem_append, List.mem_map,List.mem_map]
    rcases Sector.mem_dirs_slab.mp m with rfl|rfl
    · exact Or.inl ⟨i,by simp [L],rfl⟩
    · exact Or.inr ⟨i,by simp [L],rfl⟩)
  have eq (z) : (Sector.full e).meet (.slab e z l r) = .slab e z l r := by
    refine Sector.ext rfl ?_
    ext; simp [Sector.mem_dirs_meet]
  simpa only [eq,len,Sector.share_full,mul_one] using h

variable {e z : Axis}

lemma slab_split (orth : ⟪e.val,z.val⟫ = 0) {l m r : ℝ} (low : l ≤ m) (high : m ≤ r) :
    B (.slab e z l m) + B (.slab e z m r) ≤ B (.slab e z l r) := by
  let v := z.val - m • e.val
  have ne : v ≠ 0 := by
    have h : ⟪v,z.val⟫ = 1 := by
      simp [v,inner_sub_left,real_inner_smul_left,orth,z.prop]
    intro bad
    simp [bad] at h
  apply le_trans _ (u.cut _ ne)
  refine add_le_add (u.mono rfl ?_) (u.mono rfl ?_)
  · intro q h
    refine (Sector.mem_cut _).mpr ⟨?_,h.2 v (Sector.mem_dirs_slab.mpr (Or.inr rfl))⟩
    rw [Sector.mem_slab] at h ⊢
    exact ⟨h.1,h.2.1,h.2.2.trans high⟩
  · intro q h
    refine (Sector.mem_cut _).mpr ⟨?_,h.2 _ (Sector.mem_dirs_slab.mpr (Or.inl (neg_sub ..)))⟩
    rw [Sector.mem_slab] at h ⊢
    exact ⟨h.1,low.trans h.2.1,h.2.2⟩

lemma slab_partition (orth : ⟪e.val,z.val⟫ = 0) (f : ℕ → ℝ) (mono : Monotone f) (k : ℕ) :
    ∑ i : Fin k, B (.slab e z (f i) (f (i.val+1))) ≤ B (.slab e z (f 0) (f k)) := by
  rw [Fin.sum_univ_eq_sum_range (fun i => B (.slab e z (f i) (f (i+1))))]
  induction k with
  | zero =>
    rw [Finset.sum_range_zero]
    exact u.nonneg _
  | succ k ih =>
    rw [Finset.sum_range_succ]
    exact (add_le_add ih le_rfl).trans (u.slab_split orth
      (mono (Nat.zero_le _)) (mono (Nat.le_succ _)))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Packet.Toll
