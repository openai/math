module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Diagonal.Compare

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
## Several pairs simultaneously

The implications for diagonal restriction obtained in Compare extend
to multiple pairs by replacing tests, one coordinate at a time.

We work with a `Duet`: two families of rulers on one wire, all
commuting across different coordinates and between families.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Diagonal
open _root_.CategoryTheory CategoryTheory SharedCat

variable {C : Type*} [Category* C] [Abelian C] [Length C] [Length.Complete C]
variable {ι : Type*} {W : Wire C} {P : ι → Pencil}

/-- Family of mutually commuting rulers. -/
structure Rulers (P : ι → Pencil) (a : ι → ℚ) (W : Wire C) where
  ruler (i : ι) : Ruler (P i) (a i) W
  comm : Pairwise fun i j => (ruler i).Comm (ruler j)

namespace Rulers
variable {a : ι → ℚ} (X : Rulers P a W)

instance : CoeFun (Rulers P a W) (fun _ => ∀ i, Ruler (P i) (a i) W) := ⟨ruler⟩

variable (k : ∀ i, Card (P i) (a i))

lemma pw : Pairwise fun i j => Commute ((X i).probe (k i)) ((X j).probe (k j)) :=
  fun _ _ h => X.comm h ..

variable [Fintype ι]

def op : W.Operator := cross Finset.univ fun i => (X i).probe (k i)

lemma fix (i) : (X i).probe (k i) * X.op k = X.op k :=
  cross.fix (Finset.mem_univ i) (X.pw k) ((X i).idem _)

lemma idem : X.op k * X.op k = X.op k :=
  cross.idem (X.pw k) fun i _ => (X i).idem _

lemma cost : Sheet.Cost (X.op k) (∑ i, (k i).fee) :=
  Sheet.Cost.cross fun i _ => (X i).cost _

end Rulers

structure Duet (P : ι → Pencil) (a : ℚ) (W : Wire C) where
  x : Rulers P (fun _ => a) W
  y : Rulers P (fun _ => a) W
  comm : ∀ i j, (x i).Comm (y j)

namespace Duet
open Duo

variable {a : ℚ} (D : Duet P a W)

def duo (i) : Duo (P i) a W := ⟨D.x i,D.y i,D.comm i i⟩

lemma test_comm {i j} (ne : i ≠ j) (k u) :
    Commute ((D.duo i).op k) ((D.duo j).op u) :=
  ((D.y.comm ne k.snd u.snd).mul_right ((D.comm j i u.fst _).symm)).mul_left
    ((D.comm i j k.fst u.snd).mul_right (D.x.comm ne _ u.fst))

lemma preserves_x {i j} (ne : i ≠ j) (k) :
    (D.x i).Preserves ((D.duo j).op k) :=
  ((D.comm i j).preserves k.snd).mul ((D.x.comm ne).preserves k.fst)

lemma preserves_y {i j} (ne : i ≠ j) (k) :
    (D.y i).Preserves ((D.duo j).op k) :=
  ((D.y.comm ne).preserves k.snd).mul ((D.comm j i).symm.preserves k.fst)

section
variable [Fintype ι] (k : ∀ i, Test (P i) a)

def op : W.Operator := cross Finset.univ fun i => (D.duo i).op (k i)

lemma op_mul : D.op k = D.y.op (fun i => (k i).snd) * D.x.op (fun i => (k i).fst) :=
  cross.mul (D.y.pw _) (D.x.pw _) (fun i j _ => D.comm i j ..)

lemma op_mul' : D.op k = D.x.op (fun i => (k i).fst) * D.y.op (fun i => (k i).snd) := by
  rw [op_mul]
  exact cross.commute fun i _ => (cross.commute (fun j _ => D.comm i j ..)).symm

lemma fix_x (i) : (D.x i).probe (k i).fst * D.op k = D.op k := by
  rw [op_mul', ← mul_assoc, D.x.fix (fun i => (k i).fst)]

lemma fix_y (i) : (D.y i).probe (k i).snd * D.op k = D.op k := by
  rw [op_mul, ← mul_assoc, D.y.fix (fun i => (k i).snd)]

end

variable {δ η : ℝ} {s : Window a η} {f z : W.Union} {i : ι}

def light (δ : ℝ) (i) (k : Light (P i) a δ) := (D.duo i).op k

lemma pw_light (δ) :
    Pairwise fun i j => ∀ k u, Commute (D.light δ i k) (D.light δ j u) :=
  fun _ _ ne _ _ => D.test_comm ne ..

variable {D}

lemma inject {t : Finset ι}
    (hn : ∀ i ∈ t, f ∈ (D.x i).thin s.a)
    (hz : cross.Killed (D.light s.δ) t f) : f = 0 := by
  have li (i) := (D.duo i).light_exists s.δ_pos
  exact hz.zero (fun i g => g ∈ (D.x i).thin s.a) (D.pw_light _)
    (fun _ _ ne k _ => (D.preserves_x ne k).thin)
    (fun i _ _ => Duo.inject (D:=D.duo i) (by exact_mod_cast s.a_pos.le) (a_le s) s.a_lt)
    hn

variable [Fintype ι]

/-- Depth comparison from agreement on diagonals. -/
lemma compare (hn : ∀ j, f ∈ (D.x j).thin s.a)
    (hv : cross.Killed (D.light s.δ) Finset.univ (f-z))
    {x : (P i).Point} {h : ℝ} (hz : (D.duo i).Van z x h)
    {u : ℚ} (hu : u < h-(P i).baseline (a-s.a) x-s.a) :
    f ∈ (D.y i).deep x u := by
  classical
  obtain ⟨p,rfl,rfl⟩ := Card.exists_at (D.y i).land a x u
  rw [← Ruler.probe_zero]
  apply inject (s:=s) (D:=D) (t:=Finset.univ.erase i)
    (fun j _ => ((D.comm j i).preserves _).thin (hn j))
  intro k
  let R := cross (Finset.univ.erase i) fun j => D.light s.δ j (k j)
  have ne {j} (h : j ∈ Finset.univ.erase i) := (Finset.mem_erase.mp h).1.symm
  have rx : (D.x i).Preserves R :=
    .cross (fun j hj => D.preserves_x (ne hj) _)
  have ry : (D.y i).Preserves R :=
    .cross (fun j hj => D.preserves_y (ne hj) _)
  have rz := hz.map (R:=R) (fun w => cross.commute fun _ hj => D.test_comm (ne hj) w _)
  change R ((D.y i).probe p f) = 0
  rw [← Module.End.mul_apply, ← (ry.comm p).eq, Module.End.mul_apply, Ruler.probe_zero]
  apply Duo.compare (D:=D.duo i) (by exact_mod_cast s.a_pos.le) (a_le s) s.a_lt
    (rx.thin (hn i)) _ rz hu
  intro j
  rw [← map_sub]
  exact hv.erase (D.pw_light _) (Finset.mem_univ i) k j

structure Board (D : Duet P a W) (s : Window a η) (Z : ι → ℚ) where
  deck (i : ι) : Deck (D.duo i) s (Z i)

def board (h : ∀ i, (D.duo i).Ready s) (Z : ι → ℚ) : Board D s Z :=
  ⟨fun i => (h i (Z i)).some⟩

namespace Board
variable {Z : ι → ℚ} (B : Board D s Z)

/-- Index for joint tests. -/
abbrev Index (s : Window a η) (Z : ι → ℚ) := ∀ i, Fin (s.tests (Z i))

def tests (j : Index s Z) (i) := (B.deck i).tests (j i)

def op (j : Index s Z) := D.op (B.tests j)

lemma cost (j : Index s Z) :
    ∃ c, Sheet.Cost (B.op j) c ∧ c.width ≤ Fintype.card ι * (2*η) := by
  choose c hc hw using fun i => (B.deck i).cost (j i)
  refine ⟨∑ i, c i, Sheet.Cost.cross fun i _ => hc i, ?_⟩
  simpa [Pole.width_sum] using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hw i)

/-- Joint tests detect on sums satisfying the background depths. -/
lemma detects (hn : ∀ i, (D.duo i).Past (Z i+s.a) f)
    (h : ∀ j, B.op j f = 0) :
    cross.Killed (D.light s.δ) Finset.univ f := by
  have ne (i : ι) : Nonempty (Fin (s.tests (Z i))) := ⟨⟨0,tests_pos ..⟩⟩
  let F i j := (D.duo i).op ((B.deck i).tests j)
  have hz : cross.Killed F Finset.univ f := h
  intro k
  exact hz.replace (fun i => (D.duo i).Past (Z i+s.a))
    (fun _ _ ne _ _ => D.test_comm ne ..)
    (fun _ _ ne => D.test_comm ne ..)
    (fun _ _ ne _ => D.test_comm ne ..)
    (fun _ _ ne _ _ q => q.map (fun _ => D.test_comm ne ..))
    (fun _ _ ne _ q => q.map (fun _ => D.test_comm ne ..))
    (fun i _ _ hf h => (B.deck i).detects hf h (k i))
    (fun i _ => hn i)

end Board

lemma sample_zero
    (hv : cross.Killed (D.light s.δ) Finset.univ f)
    (X Y : ∀ i, Card (P i) a)
    (hx : ∀ i, (X i).t = s.a)
    (hy : ∀ i, (Y i).t = s.b)
    (e : ∀ i, (X i).x = (Y i).x) :
    D.y.op Y (D.x.op X f) = 0 := by
  let k (i) : Test (P i) a :=
    ⟨X i,Y i,by rw [hx]; exact_mod_cast s.a_pos.le,
      by rw [hy]; exact_mod_cast s.b_pos.le, (e i).symm⟩
  change (D.y.op (fun i => (k i).snd) * D.x.op (fun i => (k i).fst)) f = 0
  rw [← op_mul]
  exact hv (fun i => ⟨k i,by simpa [Test.total,k,hx,hy] using s.sample_lt⟩)

open Filter Real Topology

def beta (K δ : ℝ) := K*δ*log (2/δ)

lemma beta_zero (K) : Tendsto (beta K) (𝓝[>] 0) (𝓝 0) := by
  have : Continuous fun δ : ℝ => K*(δ*log 2 - δ*log δ) :=
    continuous_const.mul ((continuous_id.mul continuous_const).sub continuous_mul_log)
  have t := this.continuousAt (x:=0) |>.continuousWithinAt (s:=Set.Ioi 0)
  simp [ContinuousWithinAt] at t
  refine t.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ (h : 0 < δ)
  rw [beta,log_div (by norm_num) h.ne']
  ring

lemma beta_lo {K : ℝ} (hk : 0 < K) :
    ∀ᶠ δ in 𝓝[>] 0, K*δ ≤ beta K δ := by
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by positivity : 0 < 2/Real.exp 1))]
    with δ (hd : 0 < δ) (lt : δ < _)
  exact le_mul_of_one_le_right (by positivity)
    ((le_log_iff_exp_le (by positivity)).mpr ((le_div_iff₀ hd).mpr ((lt_div_iff₀' (exp_pos _)).mp lt).le))

variable (D)

/-- For small enough thickness δ, with tolerance of order δ log(1/δ),
a sampling window ready for rectangular tests at all coordinates,
uniformly in required curve widths. -/
lemma sharp (ha : 0 < a) :
    ∃ K, 0 < K ∧ ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ η, beta K δ ≤ η →
      ∃ s : Window a η, s.δ = δ ∧ s.K = K ∧ ∀ i, (D.duo i).Ready s := by
  choose b hb using fun i => (D.duo i).ready
  obtain ⟨B,hB⟩ := (Set.finite_range b).bddAbove
  let K := max B (12+1/(a:ℝ))
  have hk : 0 < K := by unfold K; positivity
  refine ⟨K,hk,?_⟩
  filter_upwards [beta_lo hk, eventually_all.mpr hb, Window.make
    (show 0 < (a:ℝ) by positivity) (le_max_right B _)] with δ lo ready make η h
  obtain ⟨s,hd,e⟩ := make η (lo.trans h)
  exact ⟨s,hd,e,fun i => ready i η s hd ((hB ⟨i,rfl⟩).trans
    ((le_max_left ..).trans_eq e.symm)) (by rw [e];exact h)⟩

end Duet
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Diagonal
