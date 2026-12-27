module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Long.Mint
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Add
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Rack.CubeRack.Ballast
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RapidAPI

/-!
# Rank decay per length
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P5.Long.Scene.Booth

open CategoryTheory P3.Stars P4 Rack
open Depth Depth.RankCat

variable {s : Scene} {p : Page} {k : ℕ} {w : s.Path k}
  {C : Type*} [Category* C] [Preadditive C] [RankCat C]
  {b : s.Booth C} (q : CubeRack b₀ b.Y)

/-! ### Pricing a bundle of vouchers

Each stamp records a paid difference through two roots, on
an ordinary sector. Shrink simultaneously to the associated
belt windows (on unpaid leaves all the way to critical).
The bundle factors through the complementary projections
on all paid y-leaves here, retaining the sector. -/

structure Stamp (A : s.Region) where
  i : s.Node
  r : s.Node
  belt : s.Belt
  wi : A.set ⊆ (s.wet i).set
  wr : A.set ⊆ (s.wet r).set
  left : A.set ⊆ belt.clip.region s.roof.rack (s.axis i)
  right : A.set ⊆ belt.clip.region s.roof.rack (s.axis r)

structure Bill (A : s.Region) (J : Type) where
  coin : J → s.Node
  inj : Function.Injective coin
  stamp : J → Stamp A

section
variable {A : s.Region} {J : Type} (d : Bill A J)

namespace Bill

lemma cold (s : Scene) : ∃ v : s.roof.Shade, v.w.mass = b₀ :=
  let w := s.roof.knot.w.scaleDown b₀
  have e : w.mass = b₀ := Window.scaleDown_mass _ b₀_pos s.roof.broad
  ⟨⟨w,Window.scaleDown_le _ _,e.ge⟩,e⟩

def u := Function.extend d.coin (fun m => (d.stamp m).belt.shade) (fun _ => (cold s).choose)

lemma shade (m) : d.u (d.coin m) = (d.stamp m).belt.shade :=
  d.inj.extend_apply _ _ _

def gate (m) := (d.stamp m).belt.clip

lemma ok (m) :
    Guard ((d.gate m).wind s.g.shape.V) (s.g.W .head) (d.u (d.coin m)).w := by
  rw [d.shade]
  exact (d.stamp m).belt.guard

variable [Fintype J]

def paid := Finset.univ.image d.coin

lemma critical (i) (hi : i ∉ d.paid) : (d.u i).w.mass = b₀ := by
  have e : d.u i = (cold s).choose := by
    apply Function.extend_apply'
    simpa [paid] using hi
  rw [e]
  exact (cold s).choose_spec

end Bill

variable [Fintype J]
section
omit [RankCat C]
variable (b)

def bundle := nprod Finset.univ fun m =>
  b.wide (d.stamp m).i (d.stamp m).r (d.coin m)

def joint := nprod Finset.univ fun m =>
  b.gap d.u (d.gate m) (d.stamp m).i (d.coin m)

lemma path_bundle : ∃ f, Links (b.path d.u A) (b.bundle d) (f * b.joint d) := by
  refine ⟨nprod Finset.univ (fun m =>
    b.note _ (d.gate m) (d.stamp m).i (d.stamp m).r (d.coin m)), ?_⟩
  rw [joint,← nprod_mul]
  · exact Links.nprod fun m _ => b.path_wide (d.ok m) (d.stamp m).wi (d.stamp m).wr
      (d.stamp m).left (d.stamp m).right
  · exact fun _ _ ne => b.commute_note (d.inj.ne ne)
  · exact fun _ _ ne => Commute.sub_left (.one_left _) (.sub_right (.one_right _)
      (click_comm b.laws (apart_hinge (d.inj.ne ne))))
  · exact fun _ _ ne => Commute.sub_right (.one_right _) (b.commute_hinge (d.inj.ne ne))

end


include q

lemma sprig :
    rk (b.Y.cut (s.roof.sprig d.u d.paidᶜ) A.set) = rk (b.cut A) := by
  rw [q.sprout_rank (s.roof.sprout ..) A.sec,
    Finset.prod_eq_one, mul_one]
  · rfl
  intro i hi
  obtain ⟨h,n⟩ := Finset.mem_sdiff.mp hi
  obtain ⟨j,m,rfl⟩ := s.roof.extra h n
  rw [s.roof.sprig_new,d.critical j (Finset.mem_compl.mp m),div_self b₀_pos.ne']

variable [RankAdd C]

lemma rk_joint :
    rk (b.Y.cut _ A.set ≫ b.joint d) =
      rk (b.cut A) * ∏ m, (d.stamp m).belt.δ := by
  let t (m) := s.hinge (d.gate m) (d.stamp m).i (d.coin m)
  have ok : ∀ m, (t m).Ok s.g.W (s.roof.panel d.u) :=
    fun _ => panel_hinge (d.ok _) _
  have e : b.joint d =
      nprod (M := End _) Finset.univ (fun m => 𝟙 _ - Ticket.reset b.Y (ok m)) := by
    refine nprod_congr fun m _ => ?_
    erw [gap, click_eq _ (ok m)]; rfl
  have pay := q.rk_reset_compl (s.roof.shield d.u d.paidᶜ) t ok
    (fun _ _ ne => apart_hinge (d.inj.ne ne))
    (fun m hm => Finset.mem_compl.mp (s.roof.aux_mem.mp hm)
      (Finset.mem_image.mpr ⟨m,Finset.mem_univ _,rfl⟩))
    (by
      intro v hv ne
      obtain ⟨j,-,rfl⟩ := s.roof.extra hv (fun h => ne (s.roof.sub _ h))
      have paid : j ∈ d.paid :=
        by_contra fun n => ne (s.roof.aux_mem.mpr (Finset.mem_compl.mpr n))
      obtain ⟨m,-,rfl⟩ := Finset.mem_image.mp paid
      exact ⟨m,rfl⟩)
    (A.sec.mono (s.roof.sub _)) (fun m => (d.stamp m).left)
  rw [e,pay,sprig q]
  congr 1
  refine Finset.prod_congr rfl fun m _ => ?_
  rw [show (t m).j = s.aux _ from rfl,s.roof.sprig_new,d.shade]
  rfl

/-- Rank bound via paid differences. -/
lemma stamp {x : b.Op} (here : b.At A x)
    (l : ∃ z, x ≫ b.lift = z ≫ b.bundle d) :
    rk x ≤ rk (b.cut A) * ∏ m, (d.stamp m).belt.δ := by
  obtain ⟨z,sq⟩ := l
  obtain ⟨f,link⟩ := b.path_bundle d
  let growth := s.roof.grows d.u Finset.univ
  have e : x ≫ b.Y.arr growth.le =
      (z ≫ b.path d.u A) ≫
        (b.Y.cut _ A.set ≫ b.joint d) ≫ f := by
    rw [← b.lift_path here, ← Category.assoc, sq,Category.assoc,link,
      Category.assoc z,Category.assoc (b.Y.cut ..),← Category.assoc (b.path ..),b.path_cut]
    rfl
  have ins : (x ≫ b.Y.arr growth.le) ≫ q.back growth = x := by
    rw [Category.assoc,q.arr_back,Category.comp_id]
  rw [← ins,e, ← rk_joint q d]
  exact (rk_comp_le_left ..).trans ((rk_comp_le_right ..).trans (rk_comp_le_left ..))

end

/-! ### Paying path stamps -/

variable [RankAdd C]
include q

lemma rk_walk (h : b.walk p w ≠ 0) (hk : (k:ℝ) ≤ s.g.T^2) :
    rk (b.walk p w) ≤ rk (b.cut (w.trace p)) * discount k := by
  obtain ⟨z,-,hz⟩ := exists_at h
  let t : w.Watch p := ⟨z,hz⟩
  let d : Bill (w.trace p) (Fin (k-1)) :=
    ⟨w.coin,(simple h).coin_inj,fun m => {
      i := w.r (m.val+2)
      r := w.r (m.val+1)
      belt := t.gap m.val
      wi := w.wet ..
      wr := w.wet ..
      left := t.include_tick _ _ ⟨(t.gap _).le,le_rfl⟩
      right := t.include_tick _ _ ⟨le_rfl,(t.gap _).le⟩
    }⟩
  have rank := stamp q d (b.root_at (simple h)) (voucher h)
  have bound := discount_bound (fun _ => Belt.δ_nonneg _) (t.saving hk)
  rw [b.collapse (simple h)]
  exact (rk_comp_le_left _ _).trans (rank.trans
    (mul_le_mul_of_nonneg_left bound (rk_nonneg _)))

theorem sum_rk_walk (p) (hk : (k:ℝ) ≤ s.g.T^2) :
    ∑ w : s.Path k, rk (b.walk p w) ≤
      rk (𝟙 b.X) * s.n.toNat.choose (k+1) * discount k := by
  classical
  let keep := Finset.univ.filter (fun w : s.Path k => b.walk p w ≠ 0)
  have ne w (m : w ∈ keep) := (Finset.mem_filter.mp m).2
  let sets := (Finset.univ : Finset s.Node).powersetCard (k+1)
  have count : sets.card = s.n.toNat.choose (k+1) := by
    rw [Finset.card_powersetCard, Finset.card_univ,s.card_node]
  rw [← Finset.sum_subset (Finset.subset_univ keep)]
  swap; · intro w m h
          have z : b.walk p w = 0 := by simpa [keep] using h
          erw [z,rk_zero]
  refine (Finset.sum_le_sum (fun _ m => rk_walk q (ne _ m) hk)).trans ?_
  rw [← Finset.sum_mul]
  apply mul_le_mul_of_nonneg_right _ (discount_nn _)
  have mem w (m : w ∈ keep) : w.seen ∈ sets :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (simple (ne _ m)).card⟩
  rw [← Finset.sum_fiberwise_of_maps_to mem,← count,mul_comm,← nsmul_eq_mul,← Finset.sum_const]
  refine Finset.sum_le_sum fun v _ => ?_
  rw [← RankAdd.sum (fun w : s.Path k => b.cut (w.trace p)) (fun _ _ => b.cut_idem _) ?_]
  · rw [← Category.id_comp (∑ _ ∈ _, _)]
    exact rk_comp_le_left ..
  · intro i hi j hj ij
    obtain ⟨m,u⟩ := Finset.mem_filter.mp hi
    have e := u.trans (Finset.mem_filter.mp hj).2.symm
    exact (b.cut_mul ..).trans (b.cut_void
      (fun _ _ z => ij (Path.decode (simple (ne i m)) e.le z.1 z.2)))

lemma rk_block (p) (hk : (k:ℝ) ≤ s.g.T^2) :
    rk (b.block p k) ≤ rk (𝟙 b.X) * s.n.toNat.choose (k+1) * discount k :=
  (norm_sum_le (E := b.Op) _ _).trans (sum_rk_walk q p hk)

end BSD.P5.Long.Scene.Booth

namespace BSD.P5.Long.Scene

open CategoryTheory P3.Stars P4 Rack
open Depth Depth.RankCat
open Real

lemma spiral_lower (t : ℝ) :
    exp (logpace t / 2) ≤ 2 * exp 1 * spiral t := by
  apply le_of_mul_le_mul_right _ (logpace_pos t)
  calc
    _ ≤ exp (logpace t / 2) * (2 * exp (logpace t / 2)) :=
      mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp (logpace t / 2)]) (by positivity)
    _ = _ := by
      rw [mul_left_comm, ← exp_add, add_halves, mul_assoc (2*_),spiral_mul_logpace,logpace,
        exp_add, exp_log (pace_pos t),mul_assoc (2:ℝ)]

lemma discount_small (A : ℝ) : ∃ K : ℝ, ∀ (t : ℝ) (k : ℕ), K * spiral t ≤ k →
    discount k ≤ exp (-A * pace t) := by
  let B := max (4000000 * (2 * exp 1)) (2*A)
  refine ⟨B+1,fun t k h => ?_⟩
  let m := k-1
  have big : B * spiral t ≤ m := by
    have : (k:ℝ) ≤ m+1 := by exact_mod_cast (by omega : k ≤ m+1)
    linarith [one_le_spiral t]
  have scale : 4000000 * exp (logpace t / 2) ≤ m := by
    calc
      _ ≤ 4000000 * (2 * exp 1 * spiral t) :=
        mul_le_mul_of_nonneg_left (spiral_lower t) (by norm_num)
      _ ≤ _ := by rw [← mul_assoc]; exact (mul_le_mul_of_nonneg_right
        (le_max_left ..) (spiral_pos t).le).trans big
  have pos : (0:ℝ) < m := lt_of_lt_of_le (by positivity) scale
  have u : 4000000 / (m:ℝ) ≤ exp (-(logpace t / 2)) := by
    rw [exp_neg, ← one_div, div_le_div_iff₀ pos (exp_pos _),one_mul]
    exact scale
  refine (pow_le_pow_left₀ (by positivity) u m).trans ?_
  rw [← exp_nat_mul,exp_le_exp]
  have v := mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_right (le_max_right ..) (spiral_pos t).le).trans big)
    (logpace_pos t).le
  rw [mul_assoc,spiral_mul_logpace] at v
  linarith

namespace Booth

variable {C : Type*} [Category* C] [Preadditive C] [RankCat C] [RankAdd C]

theorem rank_decay (A B : ℝ) (hb : 0 ≤ B) : ∃ K : ℝ,
    ∀ (s : Scene) (_ : (s.n.toNat : ℝ) ≤ B * pace s.g.T)
      (b : s.Booth C) (_ : CubeRack b₀ b.Y)
      (p) (k : ℕ), K * spiral s.g.T ≤ k →
    rk (b.block p k) ≤ rk (𝟙 b.X) * exp (-A * pace s.g.T) := by
  obtain ⟨K,c⟩ := discount_small (A+B)
  refine ⟨max K (B*(1+2*B)), ?_⟩
  intro s hn b q p k hk
  rcases lt_or_ge k s.n.toNat with lt|ge
  swap; · erw [b.block_long p ge,rk_zero]; exact mul_nonneg (rk_nonneg _) (exp_pos _).le
  have small := c s.g.T k
    ((mul_le_mul_of_nonneg_right (le_max_left ..) (spiral_pos _).le).trans hk)
  have count : (s.n.toNat.choose (k+1) : ℝ) ≤ exp (B * pace s.g.T) := by
    calc
      _ ≤ 2 ^ s.n.toNat := by exact_mod_cast Nat.choose_le_two_pow _ _
      _ ≤ exp 1 ^ s.n.toNat :=
        pow_le_pow_left₀ (by norm_num) (by linarith [add_one_le_exp 1]) _
      _ ≤ _ := by rw [← exp_nat_mul,mul_one]; exact exp_le_exp.mpr hn
  have low : (k:ℝ) < B * (1+s.g.T) := by
    rw [pace,abs_of_pos s.g.pos] at hn
    exact (Nat.cast_lt.mpr lt).trans_le hn
  have big : 2*B ≤ s.g.T := by
    by_contra! h
    apply low.not_ge
    calc
      _ ≤ B * (1+2*B) := mul_le_mul_of_nonneg_left (by linarith) hb
      _ ≤ B * (1+2*B) * spiral s.g.T :=
        le_mul_of_one_le_right (by positivity) (one_le_spiral _)
      _ ≤ _ := (mul_le_mul_of_nonneg_right (le_max_right ..) (spiral_pos _).le).trans hk
  refine (rk_block q p (low.le.trans ?_)).trans ?_
  · nlinarith [s.g.one_le]
  · rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (rk_nonneg _)
    exact (mul_le_mul count small (discount_nn _) (exp_pos _).le).trans_eq
      (by rw [← exp_add]; congr 1; ring)

end Booth
end BSD.P5.Long.Scene

end OAI.NumberTheory.BirchSwinnertonDyer
