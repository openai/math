module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Rack.Quill
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Grades


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Rack
open CategoryTheory P3.Stars P4 P4.Slice.Test Depth Depth.RankCat _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Finset

variable {r : Rack} {M : Type}

/-- Bins at every level (can keep repeating the last level). -/
structure Nest (W : M → Window) (β u : ℝ) (a : Test r) (J : Type) where
  t : J → Ticket M
  ok (j) : (t j).Ok W a
  apart : Pairwise (fun j k => (t j).Apart (t k))
  pos : 0 < β
  depth : ℕ
  bins : J → ℕ → Ticket.Bins
  good (j n) : (bins j n).Good β u (t j) W a
  nested (j n) : n < depth → (bins j n).Children (bins j (n+1))

variable {W : M → Window} {β u : ℝ} {a : Test r}
variable {C : Type*} [Category* C] [Preadditive C] [RankCat C]
variable {X : Pond r.domain W C}

namespace Aquifer

variable (q : Aquifer β X)

def raise (t : Ticket M) : Ticket (Spring β) :=
  ⟨t.j, ⟨W t.m, q.gap t.m⟩, t.i, t.gate⟩

lemma valid {t : Ticket M} (h : t.Ok W a) : (q.raise t).Ok Spring.w a :=
  ⟨h.leaf,h.attach,h.ne,h.center,h.cover⟩

lemma replay {t : Ticket M} (h : t.Ok W a) :
    button q (q.valid h) = Ticket.reset X h := by
  unfold button Ticket.reset Ticket.run
  have cv := h.covered (a.graft_erase h.leaf)
  rw [← q.extends_old t.m cv]
  rfl

end Aquifer

namespace Nest

variable {J : Type} (z : Nest W β u a J)

def target (j) := (z.t j).j

lemma harvest : Harvest a z.target :=
  ⟨fun j => (z.ok j).leaf, fun _ _ eq => by_contra fun ne => (z.apart ne).ne eq⟩

lemma attach (j) : (z.t j).i ∈ z.harvest.base.face :=
  (z.harvest.mem_base _).mpr ⟨(z.ok j).attach,by
    rintro ⟨k,e⟩
    by_cases ne : j = k
    · subst j; exact (z.ok k).ne e.symm
    · exact (z.apart ne).left e.symm⟩

abbrev Slot (j n) := Fin (z.bins j n).n

def v (j n) (k : z.Slot j n) : Spring β :=
  ⟨((z.bins j n).bin k).w,((z.good j n).good k).bubbles.gap z.pos⟩

def cell (j n) (k : z.Slot j n) : Set (ℝ → ℝ) :=
  {x | time r (z.t j).i x ∈ ((z.bins j n).bin k).interval}

lemma box (j n k) :
    BoxSector z.harvest.base.face r.center (z.cell j n k) :=
  .interval (z.attach j) z.harvest.base.root_mem ((z.good j n).good k).ord

lemma sector (j n k) : IsSector a.face (z.cell j n k) :=
  ((z.box j n k).mono z.harvest.sprout.sub).isSector

lemma old (j n k) : z.cell j n k ⊆ (z.t j).region r :=
  fun _ hx => ((z.good j n).good k).old hx

lemma disjoint (j n) : Pairwise (fun k l => Disjoint (z.cell j n k) (z.cell j n l)) :=
  fun _ _ ne => Set.disjoint_left.mpr fun _ h h' => Set.disjoint_left.mp
    ((z.good j n).disjoint ne) h h'

lemma le (j n k) : (z.v j n k).w ≤ a.wind (z.target j) :=
  ((z.good j n).good k).le

def Counts (B : ℝ) : Prop :=
  ∀ j n, ((z.bins j n).n : ℝ) ≤ B * 2^n

def Excess (B : ℝ) : Prop :=
  ∀ j n, n ≤ z.depth → ∀ k, (z.v j n k).w.mass ≤ β + B / 2^n

def final (X : Pond r.domain W C) (j : J) : End (X.obj a) := Ticket.reset X (z.ok j)

variable (q : Aquifer β X)

def shot (j n) (k : z.Slot j n) : End (X.obj a) :=
  q.reset _ _ (z.harvest.leaf j) (z.le j n k)

def mock (j n) := ∑ k, z.shot q j n k * χ X a (z.cell j n k)

/-- Stage zero; stage n+1 = level n mock; then exact reset. -/
def grading : Grades J (X.obj a) where
  top := z.depth + 2
  stage j n :=
    if n = 0 then 0
    else if n ≤ z.depth + 1 then z.mock q j (n-1)
    else z.final X j
  zero := by simp
  mask := 1

lemma stage_low (j) {n} (pos : n ≠ 0) (low : n ≤ z.depth + 1) :
    (z.grading q).stage j n = z.mock q j (n-1) := by simp [grading,pos,low]

lemma stage_high (j) {n} (hi : z.depth + 1 < n) :
    (z.grading q).stage j n = z.final X j := by simp [grading,hi.not_ge, show n ≠ 0 by omega]

lemma fluff_shot (j n k) : Fluff q z.harvest j (z.shot q j n k) :=
  .direct ..

lemma fluff (j n) : Fluff q z.harvest j ((z.grading q).stage j n) := by
  simp only [grading]
  split
  · exact .zero
  split
  · exact fun _ g => Commute.sum_left _ _ _ fun k _ =>
      (z.fluff_shot q _ _ _ g).mul_left (g.cut (z.box j _ k).isSector)
  · rw [final,←q.replay]
    exact .reset _ _ rfl (z.attach j)

/-! ### Computing differences by cutting on the level bins -/

private lemma gate (j n) :
    (z.grading q).stage j n * χ X a ((z.t j).region r) = (z.grading q).stage j n := by
  simp only [grading]
  split
  · exact zero_mul _
  split
  · rw [mock,sum_mul]
    refine sum_congr rfl fun k _ => ?_
    rw [mul_assoc]
    exact congrArg (_ * ·) ((q.cube.laws.toLaws.proj a).comp_of_superset (z.sector ..)
      (z.ok j).sector (z.old ..))
  · exact Ticket.region_reset q.cube.laws (z.ok j)

include q in
private lemma partition (j n) :
    χ X a ((z.t j).region r) = ∑ k, χ X a (z.cell j n k) := by
  have l := q.cube.laws.toLaws
  refine Eq.trans ?_ ((l.proj a).biUnion (fun k _ => z.sector j n k)
    (fun _ _ _ _ ne => z.disjoint _ _ ne))
  refine l.cut_congr (z.ok j).sector (.biUnion fun _ _ => z.sector ..) ?_
  intro x hx
  simp only [Set.mem_iUnion, mem_univ, exists_true_left]
  exact ⟨(z.good j n).cover x hx, fun ⟨_,h⟩ => z.old _ _ _ h⟩

private lemma stage_cell (j n k) (le : n ≤ z.depth) {S} (hs : IsSector a.face S)
    (sub : S ⊆ z.cell j n k) :
    (z.grading q).stage j (n+1) * χ X a S = z.shot q j n k * χ X a S := by
  let P := q.cube.laws.toLaws.proj a
  rw [z.stage_low q _ (by omega) (by omega), Nat.add_sub_cancel, mock, sum_mul,
    sum_eq_single_of_mem k (mem_univ k),mul_assoc]
  · exact congrArg (_ * ·) (P.comp_of_subset hs (z.sector ..) sub)
  · intro v _ ne
    have eq : χ X a (z.cell j n v) * χ X a S = 0 :=
      P.comp_of_disjoint hs (z.sector ..) ((z.disjoint j n ne.symm).mono_left sub)
    rw [mul_assoc,eq,mul_zero]

private def diff (j n) :=
  (z.grading q).stage j (n+1) - (z.grading q).stage j n

/-- Each cell at the degree of the difference (reuse last for last)
gives a Quill at the parent level. -/
private lemma cell_piece (j m) (le : m ≤ z.depth + 1) :
    ∃ n, ∀ k, ∃ (e : Quill β z.harvest j) (l : z.Slot j (m-1)),
      e.cell = z.cell j n k ∧ e.v = z.v j (m-1) l ∧
      z.diff q j m * χ X a e.cell = e.piece q m := by
  by_cases low : m ≤ z.depth
  · refine ⟨m,fun k => ?_⟩
    obtain ⟨l,sub,sm⟩ : ∃ l, z.cell j m k ⊆ z.cell j (m-1) l ∧
        (z.v j m k).w ≤ (z.v j (m-1) l).w := by
      cases m with
      | zero => exact ⟨k,le_rfl,le_rfl⟩
      | succ n =>
        obtain ⟨l,h,g⟩ := z.nested j n low k
        exact ⟨l,fun _ hx => h hx,g⟩
    let e : Quill β z.harvest j :=
      ⟨_,(z.box j m k).isSector,_,z.le j (m-1) l,(z.v j m k).atRoot r (z.target j),
        rfl,z.harvest.base.root_mem,Set.subset_univ _,
        Spring.ok _ ((a.small_shrink ..).leaf (z.harvest.leaf j))
          (sm.trans (Test.small_wind ..).ge)⟩
    refine ⟨e,l,rfl,rfl,?_⟩
    rw [diff, Quill.piece]
    have h := z.stage_cell q j (m-1) l (by omega) (z.sector ..) sub
    split
    · subst m
      rw [Grades.zero,sub_zero]
      exact h
    · rw [Nat.sub_add_cancel (by omega)] at h
      rw [sub_mul,sub_mul]
      exact congrArg₂ (· - ·) (z.stage_cell q j m k low (z.sector ..) le_rfl) h
  · replace low : m = z.depth + 1 := by omega
    subst m
    refine ⟨z.depth,fun k => ?_⟩
    have g := (z.good j z.depth).good k
    let e : Quill β z.harvest j :=
      ⟨_,(z.box j z.depth k).isSector,_,z.le j z.depth k,
        q.raise ((z.t j).regate ((z.bins j z.depth).bin k).gate),
        rfl,z.attach j,fun _ hx => g.new hx,q.valid g.ok⟩
    refine ⟨e,k,rfl,rfl,?_⟩
    rw [diff,z.stage_high q _ (Nat.lt_succ_self _),final,← q.replay,Quill.piece,
      _root_.ite_eq_right (Nat.succ_ne_zero _), sub_mul, sub_mul]
    refine congrArg₂ (· - ·) ?_ (z.stage_cell q j z.depth k le_rfl (z.sector ..) le_rfl)
    have s := e.sector
    rw [((Fluff.reset (H:=z.harvest) (i:=j) q (q.valid (z.ok j)) rfl
      (z.attach j)).comm_cut s).eq]
    have h : Commute (e.child q) (χ X a e.cell) :=
      (Fluff.reset q e.ok e.target e.att).comm_cut s
    rw [h.eq]
    exact Ticket.reset_change_gate q.laws (q.valid (z.ok j)) e.ok
      (s.mono (z.harvest.sprout.erase (z.harvest.leaf j) (z.harvest.outside j)).sub)
      (z.old ..) e.gate

private lemma split_diff (j m) (le : m ≤ z.depth + 1) {B : ℝ} (small : z.Excess B) :
    ∃ n, ∃ e : z.Slot j n → Quill β z.harvest j,
      Pairwise (fun k l => Disjoint (e k).cell (e l).cell) ∧
      (∀ k, (e k).v.w.mass ≤ β + B/2^(m-1)) ∧
      z.diff q j m = ∑ k, (e k).piece q m := by
  obtain ⟨n,h⟩ := z.cell_piece q j m le
  choose e l he hv p using h
  refine ⟨n,e,fun k l ne => by simp only [he]; exact z.disjoint j n ne,
    fun k => by rw [hv]; exact small j _ (by omega) _,?_⟩
  simp_rw [← p,he]
  rw [←mul_sum,←z.partition q,diff,sub_mul,gate,gate]

/-! ### The degree bound -/

variable [Fintype J]

theorem rank [RankAdd C] {B : ℝ} (small : z.Excess B)
    (d : J → ℕ) (le : ∀ j, d j < (z.grading q).top)
    (r : J → ℝ)
    (zero : ∀ j, d j = 0 → 1 ≤ r j)
    (pos : ∀ j, 0 ≤ r j)
    (enough : ∀ j, d j ≠ 0 → B / 2^(d j - 1) ≤ r j * β) :
    ‖(z.grading q).band d‖ ≤ rk (𝟙 (X.obj z.harvest.base)) * ∏ j, r j := by
  classical
  choose n e hd bound split using fun j =>
    z.split_diff q j (d j) (Nat.le_of_lt_succ (le j)) small
  let S (k : ∀ j, z.Slot j (n j)) := ⋂ j, (e j (k j)).cell
  have hs k : IsSector z.harvest.base.face (S k) := .iInter fun j => (e j (k j)).sector
  have mass : ∑ k, rk (X.cut z.harvest.base (S k)) ≤ rk (𝟙 (X.obj z.harvest.base)) := by
    let l := q.cube.laws.toLaws
    rw [← RankAdd.sum _ (fun _ _ => l.cut_idem (hs _)) ?_]
    · simpa using rk_comp_le_left (𝟙 _) (∑ k, X.cut z.harvest.base (S k))
    · intro k _ m _ ne
      obtain ⟨j,h⟩ := Function.ne_iff.mp ne
      exact (l.proj _).comp_of_disjoint (hs _) (hs _)
        ((hd j h).mono (Set.iInter_subset _ j) (Set.iInter_subset _ j))
  change ‖nprod univ (fun j => z.diff q j (d j)) * 1‖ ≤ _
  simp_rw [mul_one,split]
  rw [nprod_sum]
  refine (norm_sum_le ..).trans (le_trans ?_ (mul_le_mul_of_nonneg_right mass
    (prod_nonneg (fun _ _ => pos _))))
  rw [sum_mul]
  refine sum_le_sum fun k _ => (Quill.rank q (fun j => e j (k j)) d).trans
    (mul_le_mul_of_nonneg_left ?_ (rk_nonneg _))
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun j => d j = 0) r]
  refine le_trans ?_ (le_mul_of_one_le_left
    (prod_nonneg (fun _ _ => pos _)) (one_le_prod₀ (fun j _ => zero j j.property)))
  refine prod_le_prod₀ (fun j _ =>
    sub_nonneg.mpr ((one_le_div z.pos).mpr (e _ _).v.gap.le)) ?_
  intro j _
  rw [sub_le_iff_le_add,div_le_iff₀ z.pos,add_mul,one_mul,add_comm]
  exact (bound ..).trans (by gcongr; exact enough j j.property)

lemma rank_error [RankAdd C] {B : ℝ} (small : z.Excess B) (d : J → ℕ)
    (le : ∀ j, d j < (z.grading q).top) :
    ‖(z.grading q).band d‖ ≤ rk (𝟙 (X.obj z.harvest.base)) *
      (pace (2*B/β))^Fintype.card J * (1/2)^Grades.total d := by
  refine (z.rank q small d le (fun j => pace (2*B/β) * (1/2)^d j)
    (fun j e => by rw [e,pow_zero,mul_one]; apply one_le_pace)
    (by intro j; positivity) ?_).trans ?_
  · intro j ne
    have p := z.pos
    calc
      _ = ((2*B/β) * (1/2)^d j) * β := by
        obtain ⟨k,e⟩ := Nat.exists_eq_succ_of_ne_zero ne
        rw [e,Nat.succ_sub_one,pow_succ,one_div,inv_pow]
        field_simp
      _ ≤ _ := by
        gcongr
        exact (le_abs_self _).trans (le_add_of_nonneg_left zero_le_one)
  · rw [prod_mul_distrib,prod_const,card_univ,prod_pow_eq_pow_sum,mul_assoc]
    exact le_rfl

end Nest
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Rack
