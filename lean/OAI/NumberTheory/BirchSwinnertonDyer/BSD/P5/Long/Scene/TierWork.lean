module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Long.Scene.Tier
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Grades
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Harvest

/-!
# Total-degree rank estimate for the output factors

We telescope through dyadic attachment bins, then individual
summands. Price the early truncations later. For rank decay at
high total degree: pay for child/parent differences.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Long.Scene

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory P3.Stars P4
open Rack Depth Depth.RankCat
open Finset

variable {C : Type*} [Category* C] [Preadditive C]
  {s : Scene} {J : Type} [Fintype J]

namespace Booth

variable {A : s.Region} (d : Bill A J)
  (b : s.Booth C)

def redeem : b.Op :=
  nprod univ (fun j => b.reset (d.stamp j).i (d.coin j) - b.reset (d.stamp j).r (d.coin j))

lemma cash [RankCat C] [RankAdd C] (q : CubeRack b₀ b.Y)
    (hi : ∀ j k, (d.stamp j).i ≠ d.coin k)
    (hr : ∀ j k, (d.stamp j).r ≠ d.coin k) :
    rk (b.cut A * b.redeem d) ≤ rk (b.cut A) * ∏ j, (d.stamp j).belt.δ := by
  apply stamp q d (b.at_mul ..)
  by_cases can : ∀ j, ((d.coin j).val : ℤ) < s.n - 1
  · let g j := click b.Y s.roof.wide (s.wing (d.coin j))
    have l : Links b.lift (b.redeem d) (b.bundle d * nprod univ g) := by
      rw [bundle,← nprod_mul]
      · exact Links.nprod fun j _ => b.lift_pay ⟨can j,hi j j⟩ ⟨can j,hr j j⟩
      · exact fun _ _ ne => b.commute_note (d.inj.ne ne)
      · exact fun _ _ ne => click_comm b.laws (apart_wing (d.inj.ne ne))
      · exact fun _ _ ne => b.commute_wing (d.inj.ne ne) (hi _ _) (hr _ _)
    have c : Commute (b.bundle d) (b.view A) :=
      .nprod_left fun _ _ => b.note_view ..
    have e := (b.lift_cut A).mul l
    rw [c.symm.left_comm] at e
    exact ⟨b.lift ≫ _, e.trans (Category.assoc ..).symm⟩
  · obtain ⟨j,n⟩ := not_forall.mp can
    have z : b.redeem d = 0 := by
      have no (r) : b.reset r (d.coin j) = 0 := b.reset_no fun h => n h.1
      apply List.prod_eq_zero
      refine List.mem_map.mpr ⟨j,by simp,?_⟩
      rw [no,no,sub_self]
    rw [z,mul_zero]
    exact ⟨0, (Limits.zero_comp ..).trans (Limits.zero_comp ..).symm⟩

end Booth

section

omit [Fintype J]

instance : Compl s.Region := ⟨fun A => ⟨_,A.sec.compl⟩⟩

def meet (I : Finset J) (f : J → s.Region) : s.Region :=
  ⟨⋂ i ∈ I, (f i).set, .biInter fun i _ => (f i).sec⟩

lemma mem_meet {I : Finset J} {f : J → s.Region} {z} :
    z ∈ meet I f ↔ ∀ i ∈ I, z ∈ f i :=
  Set.mem_iInter₂

namespace Booth

variable (b : s.Booth C)

lemma pair (A B : s.Region) :
    b.cut (A ∩ B) + b.cut (A ∩ Bᶜ) = b.cut A :=
  (b.laws.toLaws.proj _).split A.sec B.sec

lemma change (A B D : s.Region) (h : ∀ z ∈ A, z ∈ D → z ∈ B) :
    (b.cut B - b.cut D) * b.cut A = b.cut (B ∩ Dᶜ) * b.cut A := by
  rw [sub_mul, ← b.pair B D, add_mul,
    show b.cut (B ∩ D) * b.cut A = b.cut D * b.cut A from
      by rw [b.cut_mul,b.cut_mul]
         exact b.cut_eq fun z _ => and_congr_right fun a => and_iff_right_of_imp (h z a)]
  abel

lemma cut_meet (I : Finset J) (f : J → s.Region) :
    b.cut (meet I f) = nprod I (fun j => b.cut (f j)) := by
  classical
  induction I using Finset.induction with
  | empty =>
    rw [nprod_empty]
    have h : (meet ∅ f).set = Set.univ := by simp [meet]
    change b.Y.cut _ (meet ∅ f).set = _
    erw [h,b.laws.cut_univ]; rfl
  | insert j I n ih =>
    rw [nprod_insert (fun _ _ _ => b.cut_comm ..) n, ← ih,
      (b.cut_comm ..).eq,b.cut_mul]
    refine b.cut_eq fun z _ => ?_
    change z ∈ meet (insert j I) f ↔ z ∈ f j ∧ z ∈ meet I f
    simp [mem_meet]

lemma cut_mix (I : Finset J) (A : s.Region) (B D : J → s.Region)
    (h : ∀ i ∈ I, ∀ z ∈ A, z ∈ D i → z ∈ B i) :
    nprod I (fun i => b.cut (B i) - b.cut (D i)) * b.cut A =
      b.cut (A ∩ meet I (fun i => B i ∩ (D i)ᶜ)) := by
  rw [← b.cut_mul,b.cut_meet]
  exact similar
    (fun _ _ _ _ _ => .sub_left (.sub_right (b.cut_comm ..) (b.cut_comm ..))
      (.sub_right (b.cut_comm ..) (b.cut_comm ..)))
    (fun _ _ _ _ _ => b.cut_comm ..)
    (fun _ _ _ _ _ => .sub_left (b.cut_comm ..) (b.cut_comm ..))
    (fun _ i => b.change _ _ _ (h _ i))

end Booth
end

/-- Selected output leaves. -/
structure Draft (s : Scene) (p : Page) (J : Type) where
  k : ℕ
  w : s.Path k
  t : w.Watch p
  leaf : J → s.Node
  inj : Function.Injective leaf
  todo (j) : leaf j ∈ w.todo

variable {p : Page}

namespace Draft
variable (d : s.Draft p J)

abbrev Slot := Fin (d.k-1)

def fence (j) (n) := s.first (d.w.r n) (d.leaf j)

abbrev Group (m) := Fin (s.groups (d.k-1) m)

/-- Left/right boundaries of an output interval (root indices). -/
def lo {m} (g : d.Group m) := d.t.start m g
def hi {m} (g : d.Group m) := d.t.start m (g.val + 1)

def strip (j) {m} (g : d.Group m) := d.fence j (d.lo g) ∩ (d.fence j (d.hi g))ᶜ

abbrev A := d.w.trace p

def sector {f : J → ℕ} (v : ∀ j, d.Group (f j)) :=
  d.A ∩ meet univ (fun j => d.strip j (v j))

omit [Fintype J] in
lemma fence_mono {z} (h : z ∈ d.A) {n m : ℕ} (l : n ≤ m) (r : m ≤ d.k) {j}
    (h' : z ∈ d.fence j m) : z ∈ d.fence j n :=
  snake (Path.before h l r) h'

omit [Fintype J] in
lemma guard {z} (h : z ∈ d.A) {j} {i} {n m : d.Group i}
    (a : z ∈ d.strip j n) (c : z ∈ d.strip j m) : m ≤ n :=
  le_of_not_gt fun l =>
    a.2 (d.fence_mono h (d.t.start_mono _ l) ((d.t.cap ..).trans (Nat.sub_le ..)) c.1)

lemma unique {z} {f : J → ℕ} {v v' : ∀ j, d.Group (f j)} (h : z ∈ d.sector v) (h' : z ∈ d.sector v') :
    v = v' := by
  funext j
  have a := mem_meet.mp h.2 j (mem_univ _)
  have c := mem_meet.mp h'.2 j (mem_univ _)
  exact (d.guard h.1 c a).antisymm (d.guard h.1 a c)

def sub (I : Finset J) : s.Draft p I :=
  { d with leaf := fun j => d.leaf j,
           inj := d.inj.comp Subtype.val_injective,
           todo := fun j => d.todo j }

variable (b : s.Booth C)

abbrev cut := b.cut d.A

def reset (j : J) (n) := b.reset (d.w.r n) (d.leaf j)

def keep (j : J) (n) := b.keep d.w n (d.leaf j)

def interval (j : J) (n : d.Slot) := d.keep b j n - d.keep b j (n+1)

def charge (j : J) : (m n : ℕ) → b.Op
  | 0, n => d.reset b j (n+2)
  | m+1, n => d.reset b j (n+2) - d.reset b j (d.t.rep m n + 2)

def node (j : J) {m} (g : d.Group m) :=
  (d.keep b j (d.lo g) - d.keep b j (d.hi g)) * d.charge b j m (d.lo g)

/-- Support in a column. -/
abbrev Each (f : J → b.Op) := ∀ j, b.Local d.w.todo (d.leaf j) (f j)

section
omit [Fintype J]

lemma local_reset (j n) : b.Local d.w.todo (d.leaf j) (d.reset b j n) :=
  .reset (d.w.has n)

lemma local_keep (j n) : b.Local d.w.todo (d.leaf j) (d.keep b j n) :=
  .first (d.w.has n)

lemma local_int (j n) : b.Local d.w.todo (d.leaf j) (d.interval b j n) :=
  .sub (d.local_keep b j _) (d.local_keep b j _)

lemma commute {f g : J → b.Op} (hf : d.Each b f) (hg : d.Each b g) : CrossComm f g :=
  fun j k ne => (hf j).commute (hg k) (d.todo _) (d.todo _) (d.inj.ne ne)

end

lemma through {f : J → b.Op} (hf : d.Each b f) :
    Commute (d.cut b) (nprod univ f) :=
  .nprod_right fun j _ => (hf j).commute_cut (d.w.trace_away p (d.todo j))

lemma split {f g : J → b.Op} (hf : d.Each b f) (hg : d.Each b g) :
    nprod univ (fun j => f j * g j) * d.cut b =
      nprod univ f * d.cut b * nprod univ g := by
  rw [nprod_mul (d.commute _ hf hf) (d.commute _ hg hg) (d.commute _ hf hg),mul_assoc,
    (d.through _ hg).symm.eq,mul_assoc]

/-! ### Grades -/

def est (j : J) (m : ℕ) :=
  ∑ n, d.interval b j n * d.reset b j (d.t.rep m n.val + 2)

def plan : Grades J b.X where
  stage j n := if n = 0 then 0 else d.est b j (n-1)
  top := s.tiers + 2
  mask := d.cut b
  zero := by simp

def final (j : J) := b.dock d.w (d.leaf j)

section
omit [Fintype J]

lemma exact_sum (j : J) :
    d.final b j = ∑ n, d.interval b j n * d.reset b j (n.val + 2) := by
  rw [final,Booth.dock,← Fin.sum_univ_eq_sum_range]
  rfl

lemma stage (j m) : (d.plan b).stage j (m+1) = d.est b j m := by simp [plan]

lemma final_stage {n} (hi : s.tiers + 1 < n) (j) :
    (d.plan b).stage j n = d.final b j := by
  obtain _|n := n
  · omega
  rw [stage,d.exact_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [d.t.last (by omega) i.isLt.le]

lemma top (j) :
    (d.plan b).stage j (d.plan b).top = d.final b j :=
  d.final_stage b (Nat.lt_succ_self _) j

def gap (j m) := (d.plan b).stage j (m+1) - (d.plan b).stage j m

lemma nodes (j m) :
    d.gap b j m = ∑ g : d.Group m, d.node b j g := by
  have e : d.gap b j m = ∑ n, d.interval b j n * d.charge b j m (d.t.rep m n) := by
    cases m with
    | zero => rw [gap,Grades.zero,sub_zero,d.stage]; rfl
    | succ m =>
      rw [gap,d.stage,d.stage,est,est,← sum_sub_distrib]
      exact sum_congr rfl fun n _ => by rw [charge,d.t.nests m n.isLt.le,mul_sub]
  have group := d.t.sum m (d.keep b j) (d.charge b j m)
  rw [← Fin.sum_univ_eq_sum_range,← Fin.sum_univ_eq_sum_range] at group
  exact e.trans group

lemma local_stage (j n) :
    b.Local d.w.todo (d.leaf j) ((d.plan b).stage j n) := by
  cases n with
  | zero => rw [Grades.zero]; exact .zero
  | succ m =>
    rw [d.stage]
    exact .sum fun _ _ => .mul (d.local_int _ _ _) (d.local_reset _ _ _)

lemma gap_comm (f : J → ℕ) : NComm (fun j => d.gap b j (f j)) :=
  d.commute b
    (fun _ => .sub (d.local_stage _ _ _) (d.local_stage _ _ _))
    (fun _ => .sub (d.local_stage _ _ _) (d.local_stage _ _ _))

end

lemma full :
    (d.plan b).full = nprod univ (d.final b) * d.cut b := by
  rw [Grades.full,Grades.raw]
  simp_rw [top]
  rfl

/-! ### Rank of nodes at positive degrees -/

lemma zone {f : J → ℕ} (v : ∀ j, d.Group (f j)) :
    nprod univ (fun j => d.keep b j (d.lo (v j)) - d.keep b j (d.hi (v j))) * d.cut b =
      b.cut (d.sector v) :=
  b.cut_mix univ _ (fun j => d.fence j (d.lo (v j))) (fun j => d.fence j (d.hi (v j)))
    (fun _ _ _ h => d.fence_mono h (d.t.start_mono _ (Nat.le_succ _))
      ((d.t.cap ..).trans (Nat.sub_le ..)))

def claims (m : J → ℕ) (v : ∀ j, d.Group (m j+1)) : Booth.Bill (d.sector v) J :=
  ⟨d.leaf,d.inj,fun j => d.t.stamp (fun _ h => h.1) (m j) (d.lo (v j))⟩

def rate (D : ℕ) := (14000000:ℝ) * (1/2)^D

lemma rate_nn (D) : 0 ≤ rate D := by unfold rate; positivity

variable [RankCat C] [RankAdd C] (q : CubeRack b₀ b.Y)
include q

lemma rank_one (m : J → ℕ) (lo : ∀ j, m j ≤ s.tiers) (v : ∀ j, d.Group (m j + 1)) :
    rk (nprod univ (fun j => d.node b j (v j)) * d.cut b)
      ≤ rk (b.cut (d.sector v)) * ∏ j, rate (m j+1) := by
  unfold node
  simp_rw [charge]
  rw [d.split b
    (fun _ => .sub (d.local_keep b _ _) (d.local_keep b _ _))
    (fun _ => .sub (d.local_reset b _ _) (d.local_reset b _ _)),d.zone]
  have cash := b.cash (d.claims m v) q
    (fun _ j => Path.fresh (d.todo j) _)
    (fun _ j => Path.fresh (d.todo j) _)
  exact cash.trans (mul_le_mul_of_nonneg_left (prod_le_prod₀
      (fun _ _ => Belt.δ_nonneg _) (fun j _ => d.t.decay (lo j) (d.t.cap ..))) (rk_nonneg _))

omit q [RankCat C] [RankAdd C] in
lemma band_eq (f : J → ℕ) :
    (d.plan b).band f = nprod univ (fun j => d.gap b j (f j)) * d.cut b := rfl

lemma rank_bulk (m : J → ℕ) (lo : ∀ j, m j ≤ s.tiers) :
    rk (nprod univ (fun j => d.gap b j (m j+1)) * d.cut b)
      ≤ rk (𝟙 b.X) * ∏ j, rate (m j+1) := by
  classical
  simp_rw [d.nodes]
  rw [nprod_sum,Finset.sum_mul]
  refine (norm_sum_le (E:=b.Op) _ _).trans ((sum_le_sum fun v _ => d.rank_one b q m lo v).trans ?_)
  rw [← Finset.sum_mul,← RankAdd.sum _ (fun _ _ => b.cut_idem _) ?_]
  · apply mul_le_mul_of_nonneg_right _ (prod_nonneg fun _ _ => rate_nn _)
    rw [← Category.id_comp (∑ _ ∈ _, _)]
    exact rk_comp_le_left ..
  · exact fun _ _ _ _ ne => (b.cut_mul ..).trans (b.cut_void
      (fun _ _ hz => ne (d.unique hz.1 hz.2)))

lemma rank_pos (f : J → ℕ) (le : ∀ j, f j < (d.plan b).top) (pos : ∀ j, f j ≠ 0) :
    rk ((d.plan b).band f) ≤ rk (𝟙 b.X) * ∏ j, rate (f j) := by
  choose m e using fun j => Nat.exists_eq_succ_of_ne_zero (pos j)
  simp_rw [d.band_eq,e]
  exact d.rank_bulk b q m fun j => by
    have : f j < s.tiers + 2 := le j
    rw [e] at this; omega

lemma rank (f : J → ℕ) (le : ∀ j, f j < (d.plan b).top) :
    ‖(d.plan b).band f‖ ≤ rk (𝟙 b.X) * 14000000 ^ Fintype.card J * (1/2) ^ Grades.total f := by
  classical
  have eq : 14000000 ^ Fintype.card J * (1/2) ^ Grades.total f = ∏ j, rate (f j) := by
    unfold Grades.total rate
    rw [prod_mul_distrib,prod_const,card_univ,prod_pow_eq_pow_sum]
  rw [mul_assoc,eq]
  let I := univ.filter (fun j => f j ≠ 0)
  have bound := (d.sub I).rank_pos b q (fun j => f j) (fun _ => le _) (fun j => (mem_filter.mp j.property).2)
  have c := d.gap_comm b f
  have eq : (d.plan b).band f =
      nprod Iᶜ (fun j => d.gap b j (f j)) *
        ((d.sub I).plan b).band (fun j => f j) := by
    rw [d.band_eq,← show Iᶜ ∪ I = univ by ext; simp; exact (em _).symm,
      nprod_union c disjoint_compl_left,nprod_attach_univ I _ c,mul_assoc]
    rfl
  rw [eq]
  refine (rk_comp_le_left ..).trans (bound.trans (mul_le_mul_of_nonneg_left ?_ (rk_nonneg _)))
  rw [← attach_eq_univ,prod_attach _ (fun j => rate (f j))]
  exact prod_le_prod_of_subset_of_one_le₀ (subset_univ _) (fun _ _ => rate_nn _) fun j _ n => by
    have : f j = 0 := by simpa [I] using n
    rw [this,rate]; norm_num

end Draft
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Long.Scene
