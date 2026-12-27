module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Rack.Nest


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Rack

open CategoryTheory P3.Stars P4 P4.Slice.Test Depth Depth.RankCat _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Finset

variable {C : Type*} [Category* C] [Preadditive C] [RankCat C] {β : ℝ}

namespace Nest

variable {r : Rack} {a : Test r} {M : Type} {W : M → Window} {X : Pond r.domain W C}
variable {u : ℝ} {J : Type} (z : Nest W β u a J) (x : Aquifer β X)

def base (X : Pond r.domain W C) := rk (𝟙 (X.obj z.harvest.base))

abbrev Tuple (s : Finset J) (m : s → ℕ) := ∀ j : s, z.Slot j (m j)

variable [Fintype J]

lemma raw (d : J → ℕ) :
    (z.grading x).raw d = nprod univ (fun j => (z.grading x).stage j (d j)) :=
  mul_one _

lemma full : (z.grading x).full = nprod univ (z.final X) := by
  rw [Grades.full, raw]
  exact nprod_congr fun _ _ => z.stage_high x _ (Nat.lt_succ_self _)

lemma raw_zero {d : J → ℕ} {j} (e : d j = 0) :
    (z.grading x).raw d = 0 := by
  rw [raw]
  exact List.prod_eq_zero (List.mem_map.mpr ⟨j,by simp,by rw [e,Grades.zero]⟩)

def low (d : J → ℕ) : Finset J :=
  univ.filter (fun j => d j ≤ z.depth + 1)
def high (d : J → ℕ) : Finset J :=
  univ.filter (fun j => z.depth + 1 < d j)

lemma raw_factor {d : J → ℕ} (pos : ∀ j, d j ≠ 0) :
    (z.grading x).raw d = nprod (z.high d) (z.final X) *
      nprod univ (fun j : z.low d => z.mock x j (d j - 1)) := by
  classical
  have union : z.high d ∪ z.low d = univ := by
    ext; simp [high,low,lt_or_ge]
  have disj : Disjoint (z.high d) (z.low d) :=
    disjoint_left.mpr fun _ hj lj => not_lt_of_ge (mem_filter.mp lj).2 (mem_filter.mp hj).2
  have c : NComm (fun j => (z.grading x).stage j (d j)) :=
    fun _ _ ne => (z.fluff ..).comm (z.fluff ..) ne
  rw [raw,←union,nprod_union c disj,nprod_attach_univ (z.low d) _ c]
  exact congrArg₂ (· * ·)
    (nprod_congr fun _ hj => z.stage_high x _ (mem_filter.mp hj).2)
    (nprod_congr fun j _ =>
      z.stage_low x _ (pos _) (mem_filter.mp j.property).2)

omit [Fintype J] in
lemma mocks [DecidableEq J] (s : Finset J) (m : s → ℕ) :
    nprod univ (fun j : s => z.mock x j (m j)) =
      ∑ k : z.Tuple s m, nprod univ (fun j : s => z.shot x j (m j) (k j)) *
        χ X a (⋂ j : s, z.cell j (m j) (k j)) := by
  unfold mock
  rw [nprod_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [χ_iInter (fun _ => z.sector ..) x.cube.laws]
  exact nprod_mul
    (fun _ _ ne => (z.fluff_shot ..).comm (z.fluff_shot ..) (Subtype.val_injective.ne ne))
    (fun _ _ _ => x.cube.laws.toLaws.cut_comm (z.sector ..) (z.sector ..))
    (fun _ _ _ => (z.fluff_shot ..).comm_cut (z.box ..).isSector) _

end Nest

variable {I : Type} {u : I → ℝ}
variable {r : I → Rack} {M : I → Type} {W : ∀ i, M i → Window}
variable {a : ∀ i, Test (r i)} {J : I → Type}
variable {X : ∀ i, Pond (r i).domain (W i) C}

abbrev Flights (z : ∀ i, Nest (W i) β (u i) (a i) (J i)) :=
  Σ p : Sigma J × ℕ, (z p.1.1).Slot p.1.2 p.2

structure Guided (u : I → ℝ) (z : ∀ i, Nest (W i) β (u i) (a i) (J i)) : Prop where
  fit : Fit u a
  clip : Fit (fun p : Sigma J => u p.1) (fun p => ((z p.1).t p.2).clipped (a p.1))
  ctrl : Window.Control (fun k : Flights z => u k.1.1.1)
    (fun k => ((z k.1.1.1).v k.1.1.2 k.1.2 k.2).w)
  count : ∃ B, ∀ i, (z i).Counts B
  excess : ∃ B, ∀ i, (z i).Excess B
  depth : ∃ C : ℝ, ∀ i, logpace (u i) ≤ C * ((z i).depth + 1 : ℝ)

namespace Guided

variable {z : ∀ i, Nest (W i) β (u i) (a i) (J i)}

lemma comp (h : Guided u z) {K : Type} (e : K → I) :
    Guided (u ∘ e) (fun k => z (e k)) where
  fit := h.fit.comp e
  clip := h.clip.comp (fun p : Sigma (J ∘ e) => ⟨_,p.2⟩)
  ctrl := h.ctrl.comp (fun k : Flights (fun i => z (e i)) => ⟨(⟨_,k.1.1.2⟩,k.1.2),k.2⟩)
  count := h.count.imp fun _ hb _ => hb _
  excess := h.excess.imp fun _ hb _ => hb _
  depth := h.depth.imp fun _ hb _ => hb _

variable [∀ i, Fintype (J i)]

lemma card (h : Guided u z) : Lin u (fun i => Fintype.card (J i)) :=
  h.fit.card.of_le fun i => by simpa using (z i).harvest.card

lemma tuples (h : Guided u z) [∀ i, DecidableEq (J i)]
    {s : ∀ i, Finset (J i)} {m : ∀ i, s i → ℕ}
    (cost : Lin u (fun i => Grades.total (m i))) :
    ExpLin u (fun i => Fintype.card ((z i).Tuple (s i) (m i))) := by
  obtain ⟨B,hB⟩ := h.count
  have cs : Lin u (fun i => Fintype.card ↥(s i)) :=
    h.card.of_le fun i => by simpa using (s i).card_le_univ
  refine ((expLin_pow cs B).mul (expLin_pow cost 2)).of_le' fun i => ?_
  rw [abs_of_nonneg (Nat.cast_nonneg _), Fintype.card_pi, Nat.cast_prod,
    ←card_univ, ←prod_const, Grades.total, ← prod_pow_eq_pow_sum, ←prod_mul_distrib]
  refine prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun j _ => ?_)
  rw [Fintype.card_fin]
  exact hB i j (m i j)

lemma high (h : Guided u z) {d : ∀ i, J i → ℕ}
    (cost : Lin u (fun i => Grades.total (d i))) :
    Sublin u (fun i => ((z i).high (d i)).card) := by
  obtain ⟨C,hC⟩ := h.depth
  obtain ⟨A,hA,ha⟩ := cost
  refine ⟨C*A,fun i => ?_⟩
  have c : 0 ≤ C :=
    (pos_of_mul_pos_left ((logpace_pos _).trans_le (hC i)) (by positivity)).le
  rw [abs_of_nonneg (Nat.cast_nonneg _), spiral, ← mul_div_assoc, le_div_iff₀ (logpace_pos _)]
  have t := (ha i)
  rw [abs_of_nonneg (Nat.cast_nonneg _)] at t
  let s := (z i).high (d i)
  have count : s.card * ((z i).depth + 1) ≤ Grades.total (d i) := by
    rw [←smul_eq_mul, ← sum_const]
    exact le_trans (sum_le_sum (g := d i) (fun j hj => (mem_filter.mp hj).2.le))
      (sum_le_sum_of_subset (subset_univ _))
  calc
    _ ≤ (s.card:ℝ) * (C * ((z i).depth + 1 : ℝ)) := by gcongr; apply hC
    _ ≤ C * (Grades.total (d i) : ℝ) := by
      rw [mul_left_comm]
      gcongr
      exact_mod_cast count
    _ ≤ _ := by rw [mul_assoc]; gcongr; exact t

end Guided

lemma low_cost {d : ∀ i, J i → ℕ} [∀ i, Fintype (J i)]
    (cost : Lin u (fun i => Grades.total (d i))) (s : ∀ i, Finset (J i)) :
    Lin u (fun i => Grades.total (fun j : s i => d i j - 1)) := by
  refine cost.of_le' fun i => ?_
  rw [abs_of_nonneg (Nat.cast_nonneg _)]
  apply Nat.cast_le.mpr
  rw [Grades.total]
  refine (sum_le_sum (g := fun j : s i => d i j) (fun _ _ => Nat.sub_le ..)).trans ?_
  rw [← attach_eq_univ, sum_attach]
  exact sum_le_sum_of_subset (subset_univ _)

variable [Price C] (q : Rapid u β X)

namespace Guided
variable {z : ∀ i, Nest (W i) β (u i) (a i) (J i)} (h : Guided u z)
include h

lemma hip : Hip (q.comp (Sigma.fst : Sigma J → I))
    (fun p => (z p.1).final (X p.1) p.2) :=
  (q.comp Sigma.fst).hip_reset (h.fit.comp Sigma.fst) h.clip (fun p => (z p.1).ok p.2)

variable [∀ i, Fintype (J i)]
local notation "x" => q.aq
local notation "G" i:max => Nest.grading (z i) (x i)
local notation "base" => (fun i => Nest.base (z i) (X i))

lemma classy_mocks (s : ∀ i, Finset (J i)) {m : ∀ i, s i → ℕ}
    (cost : Lin u (fun i => Grades.total (m i))) :
    Classy q base (fun i => nprod univ (fun j : s i => (z i).mock (x i) j (m i j))) := by
  classical
  refine Classy.congr ?_ (fun i => ((z i).mocks ..).symm)
  apply Classy.sum (h.tuples cost)
  let K := Σ i, (z i).Tuple (s i) (m i)
  let p : K → I := Sigma.fst
  have fit := h.fit.comp p
  have direct := (q.comp p).classy_direct (base ∘ p) fit (J:=fun k => ↥(s (p k)))
    (j:=fun k j => (z (p k)).target j)
    (fun k => ⟨fun _ => (z _).harvest.leaf _, (z _).harvest.inj.comp Subtype.val_injective⟩)
    (fun k j => (z _).le _ _ (k.2 j))
    (fun k j => (((z _).good _ _).good (k.2 j)).bubbles)
    (h.ctrl.comp (fun u : Σ k : K, ↥(s (p k)) =>
      ⟨(⟨p u.1,u.2⟩,m _ u.2),u.1.2 u.2⟩))
  exact ((q.comp p).classy_box _ fit (fun k => (BoxSector.iInter (z _).harvest.base.root_mem
    (fun j => (z _).box _ _ (k.2 j))).mono (z _).harvest.sprout.sub)).comp direct

lemma classy_raw {d : ∀ i, J i → ℕ} (cost : Lin u (fun i => Grades.total (d i))) :
    Classy q base (fun i => (G i).raw (d i)) := by
  have hi := (Deluxe.short_nprod (q := q) (F := fun i => (z i).final (X i))
     (h.high cost) (h.hip q)).classy base
  have lo := h.classy_mocks q _ (low_cost cost (fun i => (z i).low (d i)))
  apply Classy.cases (fun i => ∀ j, d i j ≠ 0)
  · exact ((lo.comp hi).reindex _).congr fun i =>
      ((z _).raw_factor (x _) i.property).symm
  · refine Classy.zero.congr fun i => ?_
    obtain ⟨j,e⟩ := not_forall.mp i.property
    exact ((z _).raw_zero _ (not_not.mp e)).symm

lemma classy_band {d : ∀ i, J i → ℕ} (cost : Lin u (fun i => Grades.total (d i))) :
    Classy q base (fun i => (G i).band (d i)) := by
  classical
  let p : (Σ i, J i → Bool) → I := Sigma.fst
  refine (Classy.sum (F := fun i => (G i).cheapTerm (d i)) ?_ ?_).congr
    fun i => ((G i).band_cheap ..).symm
  · simpa using expLin_pow h.card 2
  · have s : Lin (u ∘ p) (fun w => Grades.total (Grades.bump (d w.1) w.2)) :=
      ((cost.add h.card).comp p).of_le' fun w => by
        rw [abs_of_nonneg (Nat.cast_nonneg _),← Nat.cast_add]
        exact Nat.cast_le.mpr (Grades.total_bump_le ..)
    have c := (h.comp p).classy_raw (q.comp p) s
    exact Classy.cases
      (fun w => (G w.1).cheapTerm (d w.1) w.2 = (G w.1).raw (Grades.bump (d w.1) w.2))
      ((c.reindex _).congr fun w => w.property.symm)
      ((c.neg.reindex _).congr fun w => ((Grades.cheapTerm_pm ..).resolve_left w.property).symm)

lemma mild_full : Mild u (fun i => (G i).full) := by
  have prod := ((h.hip q).mild.nprod_paid (F := fun i => (z i).final (X i)) (fun _ => univ)).mild
    (by simpa using h.card.poly)
  exact prod.congr fun i => ((z i).full _).symm

lemma classy_full [RankAdd C] : Classy q base (fun i => (G i).full) := by
  refine Classy.of_approx (h.mild_full q) fun L => ?_
  obtain ⟨B,b⟩ := h.excess
  have rank' i d (le : ∀ j, d j < (G i).top) :
      ‖(G i).band d‖ ≤ |base i| * pace (2*B/β)^Fintype.card (J i) *
        (1/2)^Grades.total d := by
    rw [abs_of_nonneg (show 0 ≤ base i from rk_nonneg _)]
    exact (z i).rank_error (x i) (b i) d le
  have card := h.card
  obtain ⟨K,fin,d,count,cost,err⟩ := Grades.compression _ card _ (by intro; positivity)
    (expLin_pow card _) rank' L
  exact ⟨_,Classy.sum (F := fun i k => (G i).band (d ⟨i,k⟩)) count
    ((h.comp Sigma.fst).classy_band (q.comp Sigma.fst) cost),err⟩

end Guided

namespace Rapid
variable (z : ∀ i, Nest (W i) β (u i) (a i) (J i))

/-- Parallel estimate: reset tickets together under nested multiscale
near-criticality in bins. The last level can be repeated indefinitely. -/
theorem classy_parallel [RankAdd C] [∀ i, Fintype (J i)]
    (h : Guided u z) :
    Classy q (fun i => (z i).base (X i))
      (fun i => nprod univ ((z i).final (X i))) :=
  (h.classy_full q).congr fun _ => Nest.full ..

include q

theorem engulf_base (ne : ∀ i j, 0 < ((z i).bins j 0).n) :
    Engulf u (fun i => (z i).base (X i)) (fun i => rk (𝟙 ((X i).obj (a i)))) := by
  refine .of_le fun i => ?_
  rw [Nest.base,abs_of_nonneg (rk_nonneg _),abs_of_nonneg (rk_nonneg _)]
  have g : (z i).harvest.base.Broad (a i) β := by
    refine ⟨(z i).harvest.sprout,fun k hk nk => ?_⟩
    obtain ⟨j,rfl⟩ := (z i).harvest.cover k hk nk
    let l := (⟨0,ne i j⟩ : (z i).Slot j 0)
    exact ((z i).v _ _ l).gap.le.trans (Window.mass_mono ((z i).le _ _ l))
  simpa using (rk_comp_le_left ((X i).arr g.le ≫ 𝟙 _) ((q.here.cube i).back g)).trans
    (rk_comp_le_right ..)

variable {b : ∀ i, Test (r i)}

theorem engulf_sprout (hb : Fit u b) (e : ∀ i, (a i).Sprout (b i)) :
    Engulf u (fun i => rk (𝟙 ((X i).obj (b i)))) (fun i => rk (𝟙 ((X i).obj (a i)))) := by
  obtain ⟨D,bd⟩ := hb.bounded
  let s i := (b i).face \ (a i).face
  have card : Lin u (fun i => (s i).card) := hb.card.of_le' fun _ => by
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact Nat.cast_le.mpr (card_le_card sdiff_subset)
  refine Engulf.of_expLin (expLin_pow card (D/β)) fun i => ?_
  have x := q.here.cube i
  rw [abs_of_nonneg (rk_nonneg _),abs_of_nonneg (rk_nonneg _),
    ← x.laws.cut_univ, x.sprout_rank (e i) .univ,x.laws.cut_univ,←prod_const]
  refine mul_le_mul_of_nonneg_left (prod_le_prod₀
    (fun _ _ => div_nonneg (Window.mass_nonneg _) x.pos.le) ?_) (rk_nonneg _)
  intro j hj
  obtain ⟨h,n⟩ := mem_sdiff.mp hj
  exact div_le_div_of_nonneg_right
    (bd _ _ (Test.leaf_iff.mpr ⟨h,(ne_of_mem_of_not_mem (a i).root_mem n).symm⟩))
    x.pos.le

end Rapid
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Rack
