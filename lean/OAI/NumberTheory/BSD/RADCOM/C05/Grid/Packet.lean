module
public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Core
public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.ShapeDouble

/-!
# Slow exhaustion: packets

Finite packets of nodes, all reachable from an anchor
by forward movement (to refinements) and backward movement
(from large completions), for widths up to a radius threshold.

We scale thicknesses so every point on a chosen path is large,
uniformly for widths up to this radius. We also control capacity
of nodes in the packet even beyond the threshold.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C05.Grid.Exhaust

open Filter Topology
open scoped Classical

variable {k : Kinds} {s : Shape k}
variable {F G H P Q : Face} {A : HMat ℕ} {n : ℕ}

def Rad (n : ℕ) : ℝ := 2 ^ n

theorem rad_one (n) : 1 ≤ Rad n := one_le_pow₀ (by norm_num)
theorem rad_pos (n) : 0 < Rad n := one_pos.trans_le (rad_one n)
theorem rad_nonneg (n) : 0 ≤ Rad n := (rad_pos n).le
theorem rad_mono : Monotone Rad := fun _ _ => pow_le_pow_right₀ (by norm_num)
theorem rad_succ (n) : Rad (n+1) = Rad n * 2 := pow_succ ..
theorem rad_top : Tendsto Rad atTop atTop :=
  tendsto_pow_atTop_atTop_of_one_lt (by norm_num)

def expand (F G : Face) (n : ℕ) : Face :=
  Face.scale (G \ F) (2^(n+n)) ∪ F

namespace Expand

variable (g : s.IsFace G) (fg : F ⊆ G)

theorem sub : F ⊆ expand F G n := Finset.subset_union_right

theorem mono (le : G ⊆ H) : expand F G n ⊆ expand F H n :=
  Finset.union_subset_union
    (Finset.image_subset_image (Finset.sdiff_subset_sdiff le le_rfl)) le_rfl

include g fg in
theorem union_face : s.IsFace (G \ F ∪ F) := by
  rwa [Finset.sdiff_union_of_subset fg]

include g fg in
theorem doubles_disjoint (n) :
    G.Doubles (expand F G n) ∧ Disjoint (Face.scale (G \ F) (2^(n+n))) F := by
  simpa only [Finset.sdiff_union_of_subset fg, expand] using
    ((g.subset Finset.sdiff_subset).doubles_scale (n+n)).union_disjoint
      Finset.sdiff_disjoint (union_face g fg)

include g fg in
theorem doubles (n) : G.Doubles (expand F G n) := (doubles_disjoint g fg n).1

include g fg in
theorem succ (n) : expand F (expand F G 1) n = expand F G (n+1) := by
  have cancel {L : Face} (d : Disjoint L F) : (L ∪ F) \ F = L := by
    ext x
    rw [Finset.mem_sdiff, Finset.mem_union]
    exact ⟨fun h => h.1.resolve_right h.2, fun h => ⟨.inl h, Finset.disjoint_left.mp d h⟩⟩
  rw [expand, expand, expand, cancel
      ((doubles_disjoint g fg 1).2), ← Face.scale_mul, ← pow_add]
  congr 3
  omega

include fg

theorem point (p : s.Point G) (n) : s.Point (expand F G n) :=
  (doubles p.face fg n).point p

theorem star (h : s.Node G) (n) : Star s.Node F (expand F G n) :=
  let d := doubles h.face fg n
  ⟨⟨d.face h.face, d.card.symm ▸ h.le⟩, .of_subset sub⟩

include g in
theorem cost_teq (n) :
    F.cost.TEq ((Rad n)^2 • G.cost) (expand F G n).cost := by
  have c : G.cost = (G \ F).cost + F.cost :=
    (congrArg Face.cost (Finset.sdiff_union_of_subset fg).symm).trans
      (Face.cost_union Finset.sdiff_disjoint)
  rw [c, smul_add, expand, Face.cost_union (doubles_disjoint g fg n).2,
    Face.cost_scale _ (by positivity), Nat.cast_pow, Nat.cast_ofNat, pow_add, sq]
  exact (HMat.TEq.refl ..).add (by
    have z := F.cost.teq_self_zero.smul (Rad n * Rad n)
    rw [smul_zero] at z
    exact z.trans F.cost.teq_self_zero.symm)

variable [HMat.RegionTheory]


theorem eventually_large (p : s.Point G) :
    ∀ᶠ n in atTop, ∀ A, s.Valid true A → ‖A‖ ≤ Rad n → s.Large F (expand F G n) A := by
  have c : s.Critical ∅ G G.cost := ⟨p, Finset.empty_subset _, .refl ..⟩
  have ct := s.face_empty.continuous_cap.comp
    (continuous_const (y := G.cost) |>.sub continuous_id)
  have pos : ∀ᶠ D in 𝓝 0, 0 < s.cap ∅ (G.cost - D) :=
    ct.continuousAt.eventually (lt_mem_nhds (by simpa using c.cap_pos))
  obtain ⟨ε, pe, ball⟩ := Metric.eventually_nhds_iff.mp pos
  filter_upwards [(tendsto_inv_atTop_zero.comp rad_top).eventually (gt_mem_nhds pe)]
    with n hn A valid small
  have r := rad_pos n
  have lt : dist (((Rad n)^2)⁻¹ • A) 0 < ε := by
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity)]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left small (by positivity))
    rwa [sq, mul_inv, mul_assoc, inv_mul_cancel₀ r.ne', mul_one]
  have le := sub_nonneg.mp (((p.face.valid_cost.real.sub (valid.real_smul _)).cap_empty_pos.mp
    (ball lt)).nonneg s.nonneg)
  have le' := smul_le_smul_of_nonneg_left le (sq_nonneg (Rad n))
  rw [smul_inv_smul₀ (by positivity)] at le'
  exact ⟨point fg p n, sub, (.trans (.of_le le') (cost_teq p.face fg n).tle)⟩

end Expand

/-- Bulk ambient cost. -/
def bulk (s : Shape k) (B : Finset Face) (A) := ∑ G ∈ B, s.cap G A

/-- Closure rules for marks within the allowed set. -/
structure Closed (s : Shape k) (A : HMat ℕ) (U mark : Face → Prop) : Prop where
  forward {G H : Face} : U G → U H → H.Refines G → mark G → mark H
  backward {G P : Face} : U G → U P → s.Large G P A → mark P → mark G

def weight (s : Shape k) (n : ℕ) (A : HMat ℕ) : ℝ :=
  Rad n * ((Rad n)^2)^s.dim * (1 + ‖A‖)^s.dim

structure Packet (s : Shape k) (F : Face) (n : ℕ) (P : Face)
    (B : Finset Face) (ε : ℝ) : Prop where
  mem : P ∈ B
  star {G : Face} : G ∈ B → Star s.Node F G
  reach {A : HMat ℕ} : s.Valid true A → ‖A‖ ≤ Rad n →
    ∀ {U mark}, (∀ G ∈ B, U G) → Closed s A U mark → mark P → ∀ G ∈ B, mark G
  cost (A : HMat ℕ) : bulk s B A ≤ ε * weight s n A

variable [HMat.RegionTheory] {B D : Finset Face} {ε η : ℝ}

theorem bulk_union_le (h : ∀ G ∈ B, s.IsFace G) (D : Finset Face) (A) :
    bulk s (B ∪ D) A ≤ bulk s B A + bulk s D A := by
  unfold bulk
  rw [← Finset.sum_union_inter]
  exact le_add_of_nonneg_right
    (Finset.sum_nonneg fun G g => (h _ (Finset.mem_inter.mp g).1).cap_nonneg A)

theorem Packet.glue (p : Packet s F n P B (ε/2)) (q : Packet s F n Q D (ε/2))
    (go : ∀ {A}, s.Valid true A → ‖A‖ ≤ Rad n →
      ∀ {U mark}, (∀ G ∈ B, U G) → U Q → Closed s A U mark →
        (∀ G ∈ B, mark G) → mark Q) :
    Packet s F n P (B ∪ D) ε where
  mem := Finset.mem_union_left _ p.mem
  star g := (Finset.mem_union.mp g).elim (fun b => p.star b) (fun d => q.star d)
  reach va r _ _ u cl root := by
    have ub := fun G h => u G (Finset.mem_union_left D h)
    have ud := fun G h => u G (Finset.mem_union_right B h)
    have mb := p.reach va r ub cl root
    have md := q.reach va r ud cl (go va r ub (ud Q q.mem) cl mb)
    exact fun G h => (Finset.mem_union.mp h).elim (mb G) (md G)
  cost A := by
    apply (bulk_union_le (fun _ g => (p.star g).1.face) D A).trans
    apply (add_le_add (p.cost A) (q.cost A)).trans
    rw [← add_mul, add_halves]

private theorem single {g : ℕ → Face}
    (h : ∀ n, Star s.Node F (g n)) (f : s.IsFace H)
    (bound : ∀ n A, s.cap (g n) A ≤ ((Rad n)^2)^s.dim * s.cap H A) (pe : 0 < ε) :
    ∀ᶠ n in atTop, Packet s F n (g n) {g n} ε := by
  obtain ⟨K, _, hk⟩ := f.cap_growth
  filter_upwards [rad_top.eventually (eventually_ge_atTop (K/ε))] with n hn
  refine ⟨by simp, fun m => Finset.mem_singleton.mp m ▸ h n,
    fun _ _ _ _ _ _ root _ mem => Finset.mem_singleton.mp mem ▸ root,
    fun A => ?_⟩
  rw [bulk, Finset.sum_singleton, weight]
  have rn := rad_pos n
  rw [div_le_iff₀' pe] at hn
  apply (bound n A).trans
  calc
    _ ≤ ((Rad n)^2)^s.dim * (ε * Rad n * (1 + ‖A‖)^s.dim) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply (hk A).trans
      gcongr
      exact (pow_le_pow_left₀ (norm_nonneg A) (le_add_of_nonneg_left zero_le_one) _).trans
        (pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg _)) (Nat.sub_le ..))
    _ = _ := by ring

private theorem single_expand (h : s.Node G) (sub : F ⊆ G) (pe : 0 < ε) :
    ∀ᶠ n in atTop, Packet s F n (expand F G n) {expand F G n} ε := by
  apply single (Expand.star sub h) h.face _ pe
  intro n A
  rw [expand, (Expand.union_face h.face sub).cap_scale Finset.sdiff_disjoint,
    Finset.sdiff_union_of_subset sub, Rad, pow_add, sq]
  gcongr
  · exact h.face.cap_nonneg A
  · exact one_le_mul_of_one_le_of_one_le (rad_one n) (rad_one n)
  exact (h.face.subset Finset.sdiff_subset).card_le


/-- Reachable after expansion with any fixed (small) cost fraction. -/
private def Destination (s : Shape k) (F P G : Face) : Prop :=
  ∀ ε > 0, ∀ᶠ n in atTop, ∃ B, Packet s F n (expand F P n) B ε ∧ expand F G n ∈ B

private theorem Destination.forward (h : Destination s F P G) (gh : G ⊆ H)
    (node : s.Node H) (fh : F ⊆ H) : Destination s F P H := by
  intro ε pe
  filter_upwards [h _ (half_pos pe), single_expand node fh (half_pos pe)] with n hp q
  obtain ⟨B, p, g⟩ := hp
  refine ⟨_, p.glue q ?_, Finset.mem_union_right _ q.mem⟩
  exact fun _ _ _ _ ub uh cl mb =>
    cl.forward (ub _ g) uh (.of_subset (Expand.mono gh)) (mb _ g)

private theorem Destination.backward (h : Destination s F P H) (point : s.Point H)
    (gh : G ⊆ H) (node : s.Node G) (fg : F ⊆ G) : Destination s F P G := by
  intro ε pe
  filter_upwards [h _ (half_pos pe), single_expand node fg (half_pos pe),
    Expand.eventually_large (fg.trans gh) point] with n hp q large
  obtain ⟨B, p, hh⟩ := hp
  refine ⟨_, p.glue q ?_, Finset.mem_union_right _ q.mem⟩
  exact fun a r _ _ ub ug cl mb => cl.backward ug (ub _ hh)
    ((large _ a r).mono Expand.sub (Expand.mono gh)) (mb _ hh)

variable (p : s.Point P) (fp : F ⊆ P)
include p fp

private theorem destination (g : s.Node G) (fg : F ⊆ G) :
    Destination s F P G := by
  obtain ⟨Q, l⟩ := g.face.exists_large (s.valid_self false)
  have fq := fg.trans l.subset
  have d : Destination s F P Q := by
    refine p.exchange l.point fp fq ?_ ?_
    · intro ε pe
      filter_upwards [single_expand p.node fp pe] with n pkt
      exact ⟨_, pkt, pkt.mem⟩
    · intro H v w curve fh _ _ pv pw d
      exact (d.backward pv (Finset.subset_insert ..) curve.node fh).forward
        (Finset.subset_insert ..) pw.node (fh.trans (Finset.subset_insert ..))
  exact d.backward l.point l.subset g fg

theorem visit (g : Star s.Node F G) (pe : 0 < ε) :
    ∀ᶠ n in atTop, ∃ B, Packet s F n (expand F P n) B ε ∧ G ∈ B := by
  obtain ⟨H, f, sub, r, card⟩ := (p.face.subset fp).exists_exact g.1.face g.2
  have d := destination p fp ⟨f, by rw [card]; exact g.1.le⟩ sub
  have bound n A : s.cap G A ≤ ((Rad n)^2)^s.dim * s.cap G A :=
    le_mul_of_one_le_left (g.1.face.cap_nonneg A)
      (one_le_pow₀ (one_le_pow₀ (rad_one n)))
  filter_upwards [d _ (half_pos pe), single (fun _ => g) g.1.face bound (half_pos pe)]
    with n hp q
  obtain ⟨B, pkt, hh⟩ := hp
  refine ⟨_, pkt.glue q ?_, Finset.mem_union_right _ q.mem⟩
  exact fun _ _ _ _ ub ug cl mb =>
    cl.forward (ub _ hh) ug (r.trans (Expand.doubles f sub n).refines) (mb _ hh)

def Block (s : Shape k) (F P : Face) (n : ℕ) (B : Finset Face) : Prop :=
  Packet s F n (expand F P n) B 1 ∧ expand F P (n+1) ∈ B

theorem visit_block (g : Star s.Node F G) :
    ∀ᶠ n in atTop, ∃ B, Block s F P n B ∧ G ∈ B := by
  have d := destination p fp (Expand.point fp p 1).node Expand.sub
  filter_upwards [visit p fp g (half_pos one_pos), d _ (half_pos one_pos)] with n h d
  obtain ⟨B, pkt, gm⟩ := h
  obtain ⟨D, q, next⟩ := d
  rw [Expand.succ p.face fp] at next
  exact ⟨_, ⟨pkt.glue q (fun _ _ _ _ _ _ _ mb => mb _ pkt.mem),
    Finset.mem_union_right B next⟩, Finset.mem_union_left D gm⟩

omit p fp

variable {mark : Face → Prop}

omit [HMat.RegionTheory] in
private theorem Closed.expand
    (c : Closed s A (Star s.Node F) mark)
    (l : s.Large F P A) (mp : mark P) (n) :
    mark (expand F P n) := by
  suffices ∀ H : Face, (P \ F).Doubles H →
      Disjoint H F ∧ s.Large F (H ∪ F) A ∧ mark (H ∪ F) from
    (this _ ((l.point.face.subset Finset.sdiff_subset).doubles_scale (n+n))).2.2
  intro H d
  refine d.induction ?_ ?_
  · rw [Finset.sdiff_union_of_subset l.subset]
    exact ⟨Finset.sdiff_disjoint, l, mp⟩
  rintro G w H _ double ⟨dis, lg, m⟩
  have step := double.union dis lg.point.face
  have h := step.point lg.point
  have lh : s.Large F (H ∪ F) A :=
    ⟨h, Finset.subset_union_right, lg.tle.trans (.of_le step.cost_le)⟩
  refine ⟨double.disjoint dis lg.point.face, lh, ?_⟩
  let D : Face := (G ∪ F).erase w
  have fd : F ⊆ D := Finset.subset_erase.mpr
    ⟨lg.subset, Finset.disjoint_left.mp dis double.mem⟩
  have d : Star s.Node F D := ⟨(lg.point.erase step.mem).node, .of_subset fd⟩
  have md := c.backward d ⟨lg.point.node, lg.refines⟩
    (lg.mono fd (Finset.erase_subset _ _)) m
  exact c.forward d ⟨h.node, lh.refines⟩ (by rw [step.eq]; exact Face.refines_insert ..) md

/-- A mark at a large point propagates to the whole star. -/
theorem Closed.of_large
    (c : Closed s A (Star s.Node F) mark) (ha : s.Valid true A)
    (l : s.Large F P A) (mp : mark P) (g : Star s.Node F G) :
    mark G := by
  obtain ⟨n, r, B, pkt, gm⟩ :=
    ((rad_top.eventually (eventually_ge_atTop ‖A‖)).and
      (visit l.point l.subset g one_pos)).exists
  exact pkt.reach ha r (fun _ => pkt.star) c (c.expand l mp n) _ gm

/-- A slow exhaustion of the star. -/
structure Sequence (s : Shape k) (F : Face) where
  stage : ℕ → Finset Face
  threshold : HMat ℕ → ℕ
  M : ℝ
  d : ℕ
  star {n : ℕ} {G : Face} : G ∈ stage n → Star s.Node F G
  mono : Monotone stage
  cover {G : Face} : Star s.Node F G → ∃ n, G ∈ stage n
  bound {n : ℕ} {A : HMat ℕ} : n ≤ threshold A →
    bulk s (stage n) A ≤ M * (1 + ‖A‖)^d
  step {n : ℕ} {A : HMat ℕ} {mark : Face → Prop} : threshold A ≤ n → s.Valid true A →
    Closed s A (· ∈ stage (n+1)) mark → (∀ G ∈ stage n, mark G) →
    ∀ G ∈ stage (n+1), mark G

include p fp in
private theorem exists_blocks :
    ∃ m : ℕ, ∃ b : ℕ → Finset Face,
      (∀ n, Block s F P (m+n) (b n)) ∧
      ∀ G, Star s.Node F G → ∃ n, G ∈ b n := by
  obtain ⟨m, hm⟩ := eventually_atTop.mp
    (visit_block p fp (show Star s.Node F P from ⟨p.node, .of_subset fp⟩))
  obtain ⟨f, hf⟩ := s.countable_face.exists_eq_range
    (Set.nonempty_of_mem (show P ∈ {G | s.IsFace G} from p.face))
  let goal n (B : Finset Face) := f (Nat.unpair n).1 ∈ B
  have h n : ∃ B, Block s F P (m+n) B ∧
      ((∃ D, Block s F P (m+n) D ∧ goal n D) → goal n B) := by
    by_cases h : ∃ D, Block s F P (m+n) D ∧ goal n D
    · obtain ⟨D, good, ok⟩ := h
      exact ⟨D, good, fun _ => ok⟩
    · obtain ⟨B, good, _⟩ := hm (m+n) (by omega)
      exact ⟨B, good, fun w => (h w).elim⟩
  choose b good ok using h
  refine ⟨m, b, good, fun G g => ?_⟩
  obtain ⟨i, rfl⟩ : G ∈ Set.range f := hf ▸ g.1.face
  obtain ⟨j, hj⟩ := eventually_atTop.mp (visit_block p fp g)
  refine ⟨Nat.pair i j, ?_⟩
  specialize ok (Nat.pair i j)
  simp only [goal, Nat.unpair_pair] at ok
  exact ok (hj _ ((Nat.right_le_pair i j).trans (by omega)))

omit [HMat.RegionTheory] in
private theorem weight_succ (n : ℕ) (A : HMat ℕ) :
    2 * weight s n A ≤ weight s (n+1) A := by
  have r := rad_pos n
  rw [weight, weight, ← mul_assoc, ← mul_assoc, mul_comm 2, ← rad_succ]
  have := rad_pos (n+1)
  gcongr
  exact rad_mono n.le_succ

omit [HMat.RegionTheory] in
private theorem threshold_exists (m : ℕ) (A : HMat ℕ) :
    ∃ k, ‖A‖ ≤ Rad (m+k+1) ∧ Rad (m+k) ≤ Rad m * (1 + ‖A‖) := by
  have h : ∃ k, ‖A‖ ≤ Rad (m+k+1) := by
    obtain ⟨k, hk⟩ := (rad_top.eventually (eventually_ge_atTop ‖A‖)).exists
    exact ⟨k, hk.trans (rad_mono (by omega))⟩
  refine ⟨_, Nat.find_spec h, ?_⟩
  cases eq : Nat.find h with
  | zero =>
    rw [Nat.add_zero]
    exact le_mul_of_one_le_right (rad_nonneg _) (by simp)
  | succ k =>
    apply (not_le.mp (Nat.find_min h (show k < Nat.find h by omega))).le.trans
    exact (le_add_of_nonneg_left zero_le_one).trans
      (le_mul_of_one_le_left (by positivity) (rad_one m))

/-- Every face admits a slow exhaustion. -/
theorem sequence (hf : s.IsFace F) : Nonempty (Sequence s F) := by
  obtain ⟨P, l⟩ := hf.exists_large (s.valid_self false)
  obtain ⟨m, b, block, cover⟩ := exists_blocks l.point l.subset
  choose t lo hi using threshold_exists m
  let stage n := (Finset.range (n+1)).biUnion b
  have sub n : b n ⊆ stage n :=
    fun _ h => Finset.mem_biUnion.mpr ⟨n, by simp, h⟩
  have star n G (g : G ∈ stage n) : Star s.Node F G :=
    let ⟨i, _, h⟩ := Finset.mem_biUnion.mp g
    (block i).1.star h
  have succ n : stage (n+1) = stage n ∪ b (n+1) := by
    simp only [stage, Finset.range_add_one, Finset.biUnion_insert]
    rw [Finset.union_comm]
  have bound n A : bulk s (stage n) A ≤ 2 * weight s (m+n) A := by
    have cost i : bulk s (b i) A ≤ weight s (m+i) A := by
      simpa only [one_mul] using (block i).1.cost A
    induction n with
    | zero =>
      have eq : stage 0 = b 0 := by simp [stage]
      rw [eq]
      apply (cost 0).trans
      have := rad_nonneg (m+0)
      exact le_mul_of_one_le_left (by unfold weight; positivity) (by norm_num)
    | succ n ih =>
      rw [succ]
      apply (bulk_union_le (fun G g => (star n G g).1.face) _ A).trans
      rw [two_mul]
      exact add_le_add (ih.trans (weight_succ _ _)) (cost (n+1))

  refine ⟨{
    stage := stage
    threshold := t
    M := 2 * (Rad m * ((Rad m)^2)^s.dim)
    d := 1 + 2*s.dim + s.dim
    star := star _ _
    mono := monotone_nat_of_le_succ fun n => by rw [succ]; exact Finset.subset_union_left
    cover := fun g => let ⟨n,h⟩ := cover _ g; ⟨n, sub n h⟩
    bound := ?_
    step := ?_ }⟩
  · intro n A hn
    apply (bound n A).trans
    have h := (rad_mono (Nat.add_le_add_left hn m)).trans (hi A)
    let K := Rad m * (1 + ‖A‖)
    refine le_trans (b := 2 * (K * (K^2)^s.dim * (1 + ‖A‖)^s.dim)) ?_ ?_
    · have := rad_nonneg (m+n)
      have hk : 0 ≤ K := this.trans h
      unfold weight
      gcongr
    · simp only [K, mul_pow, pow_add, pow_one, pow_mul]
      exact le_of_eq (by ring)
  · intro n A mark hn va cl prev
    have r := (lo A).trans (rad_mono (show m+t A+1 ≤ m+(n+1) by omega))
    have reach := (block (n+1)).1.reach va r (fun _ g => sub (n+1) g) cl
      (prev _ (sub n (block n).2))
    rw [succ]
    exact fun G g => (Finset.mem_union.mp g).elim (prev G) (reach G)

end OAI.NumberTheory.BSD.RADCOM.C05.Grid.Exhaust
