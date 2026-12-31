module

public import OAI.NumberTheory.Langlands.RankedLimit
public import OAI.NumberTheory.Langlands.Subrank.SubrankQuotient

/-!
# Blowing up over longer and longer observation intervals

An unbounded ranked lattice, built via ultralimit. `Rep` relates a
sequence and its limit, and carries finite-rank boundedness of the
sequence along the ultrafilter. Every point has a representative.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.RowGeometry

open Filter Set Topology

abbrev far : Filter ℕ := (Ultrafilter.of (atTop : Filter ℕ) : Filter ℕ)

lemma far_le : far ≤ atTop := Ultrafilter.of_le _

/-- Sequence of subranks (not necessarily strict). -/
structure Scale (L : ℕ → Type*) [∀ n, Lattice (L n)] [∀ n, OrderBot (L n)] where
  r (n : ℕ) : Subrank (L n)
  zero (n) : r n ⊥ = 0

namespace Scale

variable {L : ℕ → Type*} [∀ n, Lattice (L n)] [∀ n, OrderBot (L n)]
variable (s : Scale L)

def Bdd (x : ∀ n, L n) : Prop := ∃ C : ℝ, ∀ᶠ n in far, s.r n (x n) ≤ C

lemma bdd_bot : s.Bdd ⊥ := ⟨0, Eventually.of_forall fun n => (s.zero n).le⟩

lemma r_nn (n x) : 0 ≤ s.r n x :=
  (s.zero n).symm.trans_le ((s.r n).mono bot_le)

namespace Bdd
variable {s} {x y : ∀ n, L n}

lemma of_le (h : s.Bdd x) (le : ∀ᶠ n in far, y n ≤ x n) : s.Bdd y := by
  obtain ⟨C,b⟩ := h
  exact ⟨C,(b.and le).mono fun n hn => ((s.r n).mono hn.2).trans hn.1⟩

lemma sup (h : s.Bdd x) (k : s.Bdd y) : s.Bdd (x ⊔ y) := by
  obtain ⟨C,b⟩ := h
  obtain ⟨D,c⟩ := k
  refine ⟨C+D,?_⟩
  filter_upwards [b,c] with n u v
  refine (le_add_of_nonneg_right (s.r_nn n (x n ⊓ y n))).trans ?_
  exact ((s.r n).mod ..).trans_le (add_le_add u v)

lemma tendsto (h : s.Bdd x) :
    Tendsto (fun n => s.r n (x n)) far (𝓝 (far.limUnder (fun n => s.r n (x n)))) := by
  let f := fun n => s.r n (x n)
  obtain ⟨C,b⟩ := h
  have h : map f far ≤ 𝓟 (Icc 0 C) :=
    le_principal_iff.mpr (b.mono fun n u => ⟨s.r_nn n _,u⟩)
  obtain ⟨a,-,k⟩ := isCompact_Icc.ultrafilter_le_nhds ((Ultrafilter.of atTop).map f) h
  exact tendsto_nhds_limUnder ⟨a,k⟩

end Bdd

def BSeq := {x // s.Bdd x}

instance : Lattice s.BSeq :=
  Subtype.lattice (fun _ _ => Bdd.sup)
    (fun _ _ h _ => h.of_le (Eventually.of_forall fun _ => inf_le_left))

instance : OrderBot s.BSeq := Subtype.orderBot s.bdd_bot

def length : Subrank s.BSeq where
  toFun x := far.limUnder (fun n => s.r n (x.1 n))
  mono {x y} le := le_of_tendsto_of_tendsto' x.2.tendsto y.2.tendsto
    (fun n => (s.r n).mono (le n))
  mod x y := tendsto_nhds_unique_of_eventuallyEq
    ((x ⊔ y).2.tendsto.add (x ⊓ y).2.tendsto) (x.2.tendsto.add y.2.tendsto)
    (Eventually.of_forall fun n => (s.r n).mod ..)

abbrev Space := s.length.Space

structure Rep (x : ∀ n, L n) (a : s.Space) : Prop where
  bdd : s.Bdd x
  eq : s.length.proj ⟨x,bdd⟩ = a

def out (a : s.Space) : ∀ n, L n := a.out.1

def lim (x : ∀ n, L n) : s.Space :=
  open Classical in if h : s.Bdd x then s.length.proj ⟨x,h⟩ else ⊥

lemma rep_out (a) : s.Rep (s.out a) a := ⟨a.out.2, a.proj_out⟩

lemma rep_bot : s.Rep ⊥ ⊥ := ⟨s.bdd_bot,s.length.proj_bot⟩

variable {s} {x y : ∀ n, L n} {a b : s.Space}

lemma Bdd.rep (h : s.Bdd x) : s.Rep x (s.lim x) :=
  ⟨h, by rw [lim,dite_eq_left h]⟩

namespace Rep
variable (h : s.Rep x a) (k : s.Rep y b)
include h

lemma unique (g : s.Rep x b) : a = b := h.eq.symm.trans g.eq

lemma rank : Tendsto (fun n => s.r n (x n)) far (𝓝 (rk a)) := by
  erw [← h.eq,s.length.rk_proj]
  exact h.bdd.tendsto

include k

lemma inf : s.Rep (x ⊓ y) (a ⊓ b) := by
  erw [← h.eq, ← k.eq, ← s.length.proj_inf]
  exact ⟨h.bdd.of_le (Eventually.of_forall fun _ => inf_le_left),rfl⟩

lemma sup : s.Rep (x ⊔ y) (a ⊔ b) := by
  erw [← h.eq, ← k.eq, ← s.length.proj_sup]
  exact ⟨h.bdd.sup k.bdd,rfl⟩

lemma gap : Tendsto (fun n => (s.r n).gap (x n) (y n)) far (𝓝 (gap a b)) :=
  h.rank.sub (h.inf k).rank

lemma dist : Tendsto (fun n => (s.r n).dist (x n) (y n)) far (𝓝 (rdist a b)) :=
  (h.gap k).add (k.gap h)

lemma of_le (le : ∀ᶠ n in far, x n ≤ y n) : a ≤ b :=
  gap_nonpos.mp (le_of_tendsto (h.gap k) (le.mono fun n u => ((s.r n).gap_of_le u).le))

lemma of_eq (eq : ∀ᶠ n in far, x n = y n) : a = b :=
  le_antisymm (h.of_le k (eq.mono fun _ u => u.le)) (k.of_le h (eq.mono fun _ u => u.ge))

end Rep

variable (s)

lemma rank_bot : rk (⊥ : s.Space) = 0 :=
  tendsto_nhds_unique_of_eventuallyEq s.rep_bot.rank tendsto_const_nhds
    (Eventually.of_forall s.zero)

private lemma slow (g : ℕ → ℕ → Prop) (hg : ∀ i, ∀ᶠ n in far, g i n) :
    ∃ k : ℕ → ℕ, ∀ i, ∀ᶠ n in far, i ≤ k n ∧ g (k n) n := by
  classical
  refine ⟨fun n => Nat.findGreatest (fun j => g j n) n, fun i => ?_⟩
  filter_upwards [hg i, (eventually_ge_atTop i).filter_mono far_le] with n gn ni
  exact ⟨Nat.le_findGreatest ni gn,Nat.findGreatest_spec (P := fun j => g j n) ni gn⟩

private lemma complete : letI := Ranked.metricSpace s.Space; CompleteSpace s.Space := by
  let := Ranked.metricSpace s.Space
  apply Metric.complete_of_cauchySeq_tendsto
  intro u hu
  let x := fun i => s.out (u i)
  let g (j n : ℕ) := ∀ i ∈ Finset.range (j+1),
    (s.r n).dist (x i n) (x j n) ≤ dist (u i) (u j) + 1 / ((j:ℝ)+1)
  have hg (j) : ∀ᶠ n in far, g j n := by
    refine (eventually_all_finset _).mpr fun i _ => ?_
    have le := lt_add_of_pos_right (dist (u i) (u j))
      (by positivity : (0:ℝ) < 1 / ((j:ℝ)+1))
    exact ((s.rep_out _).dist (s.rep_out _)).eventually (ge_mem_nhds le)
  obtain ⟨k,hk⟩ := slow g hg
  let y := fun n => x (k n) n
  have close (ε : ℝ) (pos : 0 < ε) :
      ∃ i, ∀ j ≥ i, ∀ᶠ n in far, (s.r n).dist (x j n) (y n) ≤ ε := by
    obtain ⟨i,h⟩ := Metric.cauchySeq_iff.mp hu (ε/2) (half_pos pos)
    obtain ⟨r,hr⟩ := exists_nat_one_div_lt (half_pos pos)
    refine ⟨i,fun j ij => ?_⟩
    filter_upwards [hk j,hk r] with n a b
    refine (a.2 j (Finset.mem_range.mpr (Nat.lt_succ_of_le a.1))).trans ?_
    have t : (1:ℝ)/((k n:ℝ)+1) ≤ ε/2 :=
      le_trans (one_div_le_one_div_of_le (by positivity)
        (add_le_add_left (Nat.cast_le.mpr b.1) _)) hr.le
    exact (add_le_add (h j ij _ (ij.trans a.1)).le t).trans_eq (add_halves ε)
  have b : s.Bdd y := by
    obtain ⟨i,h⟩ := close 1 zero_lt_one
    obtain ⟨C,b⟩ := (s.rep_out (u i)).bdd
    refine ⟨C+1,?_⟩
    filter_upwards [b,h i le_rfl] with n bn dn
    change s.r n (x i n) ≤ C at bn
    have l := ((s.r n).sub_le_gap (y n) (x i n)).trans ((s.r n).gap_le_dist ..)
    rw [(s.r n).dist_comm] at l
    linarith
  refine ⟨s.lim y, Metric.tendsto_atTop.mpr fun ε pos => ?_⟩
  obtain ⟨i,h⟩ := close _ (half_pos pos)
  exact ⟨i,fun j ij =>
    (le_of_tendsto ((s.rep_out (u j)).dist b.rep) (h j ij)).trans_lt (half_lt_self pos)⟩

instance : RankCC s.Space := by
  let := Ranked.metricSpace s.Space
  have := s.complete
  exact RankMetric.rankCC_of_completeSpace _

end Scale
end OAI.NumberTheory.Langlands.ArithmeticIntersections.RowGeometry
