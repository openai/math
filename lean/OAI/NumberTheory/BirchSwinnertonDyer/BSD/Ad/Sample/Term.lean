module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Fold

/-!
# Four generators

Compare metric midpoints through shifted lattice terms. Midpoints of endpoint
pairs are limits of terms. Agreement of distances and volumes on term
evaluations therefore extends to the midpoints.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Sample

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open H2 CAT _root_.Filter Filter Topology
open scoped Classical

inductive Corner
| sl | sr | tl | tr
deriving DecidableEq, Fintype

/-- Rationally shifted corners, joins and meets. -/
inductive Term
| atom (k : Corner) (s : ℚ)
| join (u v : Term)
| meet (u v : Term)

namespace Term

instance : Countable Term := by
  let S : ℕ → Set Term := Nat.rec ∅ fun _ A =>
    ((A ∪ Set.range (Function.uncurry atom)) ∪
      Set.image2 join A A) ∪ Set.image2 meet A A
  have next n : S (n+1) = ((S n ∪ Set.range (Function.uncurry atom)) ∪
      Set.image2 join (S n) (S n)) ∪ Set.image2 meet (S n) (S n) := rfl
  have mono : Monotone S :=
    monotone_nat_of_le_succ fun _ _ h => .inl (.inl (.inl h))
  have small (n : ℕ) : (S n).Countable := by
    induction n with
    | zero => exact Set.countable_empty
    | succ n ih =>
      rw [next]
      exact ((ih.union (Set.countable_range _)).union (ih.image2 ih _)).union (ih.image2 ih _)
  apply Set.countable_univ_iff.mp
  refine (Set.countable_iUnion small).mono ?_
  rintro t -
  rw [Set.mem_iUnion]
  induction t with
  | atom k s => exact ⟨1,.inl (.inl (.inr ⟨(k,s),rfl⟩))⟩
  | join u v hu hv =>
    obtain ⟨n,hn⟩ := hu; obtain ⟨m,hm⟩ := hv
    exact ⟨max n m + 1,.inl (.inr ⟨u,mono (le_max_left ..) hn,v,mono (le_max_right ..) hm,rfl⟩)⟩
  | meet u v hu hv =>
    obtain ⟨n,hn⟩ := hu; obtain ⟨m,hm⟩ := hv
    exact ⟨max n m + 1,.inr ⟨u,mono (le_max_left ..) hn,v,mono (le_max_right ..) hm,rfl⟩⟩

/-- Number of row blocks in the generator. -/
def rows : Term → ℕ
| atom .. => 1
| join u v => rows u + rows v - 1
| meet u v => rows u + rows v

/-- Number of column blocks in the generator. -/
def cols : Term → ℕ
| atom .. => 1
| join u v => cols u + cols v
| meet u v => cols u + cols v

lemma rows_pos (t : Term) : 0 < t.rows := by induction t <;> rw [rows] <;> omega
lemma rows_le (t : Term) : t.rows ≤ t.cols := by
  induction t <;> rw [rows,cols] <;> omega
lemma cols_pos (t : Term) : 0 < t.cols := t.rows_pos.trans_le t.rows_le

def slide (r : ℚ) : Term → Term
| atom k s => atom k (r+s)
| join u v => join (slide r u) (slide r v)
| meet u v => meet (slide r u) (slide r v)

variable {X : Type*} [Lattice X] [Shifted X]

section
variable (x : Corner → X) (R : ℝ)

/-- Evaluate in lattice, with chosen unit. -/
def eval : Term → X
| atom k s => shift (s*R) (x k)
| join u v => eval u ⊔ eval v
| meet u v => eval u ⊓ eval v

lemma eval_atom_zero (k) : (atom k 0).eval x R = x k := by simp [eval]

lemma eval_slide (r : ℚ) (t : Term) :
    (t.slide r).eval x R = shift (r*R) (t.eval x R) := by
  induction t <;> simp [eval, slide, add_mul, *, shift_sup, shift_inf]

/-- Bookkeeping for a generator with output restricted by equations.
Total volume per base dimension. The join step projects to fewer rows;
the volume subtracted comes from the kernel. -/
def total : Term → ℝ
| atom k s => vol ((atom k s).eval x R)
| join u v => total u + total v - vol ((meet u v).eval x R)
| meet u v => total u + total v

/-- What will directly be read via a probe, in the cloud limit. -/
def bill (t : Term) := total x R t / t.rows

lemma vol_eval (t) :
    vol (eval x R t) = 2 * total x R t - total x R (join t t) := by
  simp only [total,eval,inf_idem]
  ring
end

variable [MetricSpace X] [Loose X] {x : Corner → X}

lemma near {c : X} (h : ∀ i, Near c (x i)) (R : ℝ) (t) :
    Near c (eval x R t) := by
  induction t with
  | atom k _ => rw [eval]; exact (h k).shift_right _
  | join _ _ hu hv => rw [eval]; exact hu.sup hv
  | meet _ _ hu hv => rw [eval]; exact hu.inf hv

/-- Midpoints can be approximated by terms, using Fold. -/
lemma approx [CAT0 X] {i j} (h : Near (x i) (x j)) :
    ∃ t : ℕ → Term, Tendsto (fun n => eval x 1 (t n)) atTop (𝓝 (mid (x i) (x j))) := by
  let S := Set.range (eval x 1)
  have atom_closed (k) : x k ∈ closure S := subset_closure ⟨_,eval_atom_zero ..⟩
  have shift_closed (a : X) (ha : a ∈ closure S) (s : ℝ) : shift s a ∈ closure S := by
    refine map_mem_closure₂ (f := shift) (by exact continuous_snd.h2Shift continuous_fst)
      (Rat.denseRange_cast s) ha ?_
    rintro _ ⟨r,rfl⟩ _ ⟨v,rfl⟩
    exact ⟨v.slide r, by rw [eval_slide,mul_one]⟩
  have fold {a b} (h : Fold (x i) (x j) a b) : a ∈ closure S ∧ b ∈ closure S := by
    induction h with
    | start => exact ⟨atom_closed i, atom_closed j⟩
    | move _ _ ih => exact ⟨shift_closed _ ih.1 _,shift_closed _ ih.2 _⟩
    | sort _ ih =>
      refine ⟨map_mem_closure₂ (f := (· ⊓ ·)) continuous_inf ih.1 ih.2 ?_,
        map_mem_closure₂ (f := (· ⊔ ·)) continuous_sup ih.1 ih.2 ?_⟩
      · rintro _ ⟨u,rfl⟩ _ ⟨v,rfl⟩; exact ⟨meet u v,by rw [eval]⟩
      · rintro _ ⟨u,rfl⟩ _ ⟨v,rfl⟩; exact ⟨join u v,by rw [eval]⟩
  obtain ⟨a,b,hfold,ha,_⟩ := h.fold_mid (isMix_mid ..)
  have hm : mid (x i) (x j) ∈ closure S := isClosed_closure.mem_of_tendsto ha
    (Eventually.of_forall fun n => (fold (hfold n)).1)
  obtain ⟨s,hr,hs⟩ := mem_closure_iff_seq_limit.mp hm
  choose f hf using hr
  exact ⟨f, by simpa only [hf]⟩

variable {Y : Type*} [Lattice Y] [Shifted Y] [MetricSpace Y] [Loose Y]

/-- Agreement on test bills between two corner configurations. -/
structure Pair (x : Corner → X) (y : Corner → Y) : Prop where
  left (i j) : Near (x i) (x j)
  right (i j) : Near (y i) (y j)
  agrees (t : Term) : t.bill x 1 = t.bill y 1

namespace Pair

variable {y : Corner → Y} (h : Pair x y)
include h

omit [Loose X] [Loose Y] in
theorem total_eq (t : Term) : t.total x 1 = t.total y 1 :=
  (div_left_inj' (by exact_mod_cast t.rows_pos.ne')).mp (h.agrees t)

omit [Loose X] [Loose Y] in
theorem vol_eq (t : Term) : vol (t.eval x 1) = vol (t.eval y 1) := by
  rw [vol_eval,vol_eval,h.total_eq,h.total_eq]

theorem area_eq (u v : Term) :
    area (u.eval x 1) (v.eval x 1) = area (u.eval y 1) (v.eval y 1) := by
  have e (t : ℝ) :
      gap (u.eval x 1) (shift t (v.eval x 1)) =
        gap (u.eval y 1) (shift t (v.eval y 1)) := by
    induction t using (Rat.denseRange_cast (𝕜:=ℝ)).induction_on with
    | hp =>
      exact isClosed_eq (continuous_const.h2Gap (continuous_const.h2Shift continuous_id))
        (continuous_const.h2Gap (continuous_const.h2Shift continuous_id))
    | ih r =>
      simpa only [gap,eval,eval_slide,mul_one] using congrArg₂ (· - ·)
        (h.vol_eq (join u (v.slide r))) (h.vol_eq (v.slide r))
  simp only [area,e]

theorem dist_eq (u v : Term) :
    dist (u.eval x 1) (v.eval x 1) = dist (u.eval y 1) (v.eval y 1) := by
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  have l := near (h.left .sl) 1
  have r := near (h.right .sl) 1
  rw [← ((l u).symm.trans (l v)).area_sum, ← ((r u).symm.trans (r v)).area_sum,
    h.area_eq,h.area_eq]

variable [CAT0 X] [CAT0 Y]

theorem approx_mid (i j) : ∃ t : ℕ → Term,
    Tendsto (fun n => eval x 1 (t n)) atTop (𝓝 (mid (x i) (x j))) ∧
    Tendsto (fun n => eval y 1 (t n)) atTop (𝓝 (mid (y i) (y j))) := by
  obtain ⟨t,ht⟩ := approx (h.left i j)
  refine ⟨t,ht,?_⟩
  have d : dist (x i) (x j) = dist (y i) (y j) := by
    simpa only [eval_atom_zero] using h.dist_eq (atom i 0) (atom j 0)
  have ha (k) : Tendsto (fun n => dist (eval y 1 (t n)) (y k))
      atTop (𝓝 (dist (mid (x i) (x j)) (x k))) :=
    (ht.dist tendsto_const_nhds).congr' (Eventually.of_forall fun n =>
      by simpa only [eval_atom_zero] using h.dist_eq (t n) (atom k 0))
  have hz := ((((ha i).pow 2).add ((ha j).pow 2)).div_const 2).sub_const
    (dist (y i) (y j)^2/4)
  rw [dist_mid_right, dist_comm _ (x i), dist_mid_left,d] at hz
  conv at hz => rhs; arg 1; ring_nf
  apply tendsto_iff_dist_tendsto_zero.mpr
  have ht2 : Tendsto (fun n => dist (eval y 1 (t n)) (mid (y i) (y j)) ^ 2)
      atTop (𝓝 0) := squeeze_zero (fun _ => sq_nonneg _)
        (fun _ => dist_mid_sq_le ..) hz
  simpa [Real.sqrt_sq] using ht2.sqrt

theorem dist_mid (i j k l) :
    dist (mid (x i) (x j)) (mid (x k) (x l)) =
      dist (mid (y i) (y j)) (mid (y k) (y l)) := by
  obtain ⟨t,ht,ht'⟩ := h.approx_mid i j
  obtain ⟨u,hu,hu'⟩ := h.approx_mid k l
  exact tendsto_nhds_unique_of_eventuallyEq (ht.dist hu) (ht'.dist hu')
    (Eventually.of_forall fun _ => h.dist_eq ..)

theorem vol_mid (i j) :
    vol (mid (x i) (x j)) = vol (mid (y i) (y j)) := by
  obtain ⟨t,ht,ht'⟩ := h.approx_mid i j
  exact tendsto_nhds_unique_of_eventuallyEq
    (continuous_vol.continuousAt.tendsto.comp ht)
    (continuous_vol.continuousAt.tendsto.comp ht')
    (Eventually.of_forall fun _ => h.vol_eq _)

end Pair
end Term
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Sample
