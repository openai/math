module
import Mathlib.Topology.Algebra.Group.ContinuousDiv
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.FormsOps
public import OAI.NumberTheory.HeckeWeil.AR.Rank
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Roof

/-!
# Metric on a component of forms

Optional packaging. `W.Forms A` consists of forms commensurable with A,
with ValLat structure, complete under `[W.FormComplete]`.

Also `W.torComplete` deduces completeness of torsion subobject lattices.
-/

set_option maxHeartbeats 60000

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet OAI.NumberTheory.HeckeWeil.AR Filter Topology

variable (W : Coh)

structure Forms (A : W.C.Ob) where
  val : W.C.Ob
  mem : W.Comm A val

variable {W} [W.Strict] {A B C D : W.C.Ob}

namespace Forms

omit [W.Strict] in
@[ext] theorem ext {x y : W.Forms A} (h : x.val = y.val) : x = y := by cases x; cases y; cases h; rfl

omit [W.Strict] in
theorem bundle (x : W.Forms A) : W.Bundle x.val := x.mem.right

omit [W.Strict] in
theorem eta (x : W.Forms A) : W.η.ob x.val = W.η.ob A := x.mem.eta.symm

theorem comm (x y : W.Forms A) : W.Comm x.val y.val :=
  x.mem.symm.trans y.mem

def base (a : W.Bundle A) : W.Forms A := ⟨A, a.comm⟩

instance : ValLat (W.Forms A) where
  le x y := W.Below x.val y.val
  le_refl x := x.bundle.below
  le_trans _ _ _ := Below.trans
  le_antisymm _ _ h k := ext (h.antisymm k)
  sup x y := ⟨_, x.mem.trans (x.comm y).join_left.comm⟩
  le_sup_left x y := (x.comm y).join_left
  le_sup_right x y := (x.comm y).join_right
  sup_le _ _ _ := Below.join
  inf x y := ⟨_, x.mem.trans (x.comm y).meet_left.comm.symm⟩
  inf_le_left x y := (x.comm y).meet_left
  inf_le_right x y := (x.comm y).meet_right
  le_inf _ _ _ := Below.meet
  len x := W.d x.val
  len_mono _ _ := Below.d_le
  len_val x y := (add_comm _ _).trans (x.comm y).valuation

theorem le_iff (x y : W.Forms A) : x ≤ y ↔ W.Below x.val y.val := Iff.rfl

@[simp] theorem val_inf (x y : W.Forms A) :
    (x ⊓ y).val = W.meet x.val y.val := rfl

@[simp] theorem val_sup (x y : W.Forms A) :
    (x ⊔ y).val = W.join x.val y.val := rfl

@[simp] theorem d_val (x : W.Forms A) : W.d x.val = len x := rfl

@[simp] theorem formGap_val (x y : W.Forms A) : W.formGap x.val y.val = gap x y :=
  (x.comm y).gap_meet

instance : OAI.NumberTheory.HeckeWeil.AR.Strict (W.Forms A) where
  strictMono_len _ _ lt := lt_of_not_ge fun le => lt.ne
    (ext (((le_iff ..).mp lt.le).eq_of_d le))

instance : MetricSpace (W.Forms A) := rankMetric _

theorem dist_eq (x y : W.Forms A) : dist x y = d1 x y := rfl

@[simp] theorem formDist_val (x y : W.Forms A) : W.formDist x.val y.val = dist x y := by
  rw [formDist, formGap_val, formGap_val, dist_eq, d1]

instance : SortMetric (W.Forms A) := rankSortMetric _ dist_eq
instance : TopologicalLattice (W.Forms A) := SortMetric.topo
instance : OrderClosedTopology (W.Forms A) := SortMetric.closed

theorem len_lipschitz : LipschitzWith 1 (len : W.Forms A → ℝ) :=
  LipschitzWith.of_dist_le_mul fun x y => by
    simpa only [Real.dist_eq, NNReal.coe_one, one_mul, dist_eq] using abs_sub_le_d1 x y

instance : ContinuousLen (W.Forms A) := ⟨len_lipschitz.continuous⟩

theorem dist_of_le {x y : W.Forms A} (le : x ≤ y) : dist x y = len y - len x :=
  d1_of_le le

section
variable [W.FormComplete]

theorem hasLim_inc (u : ℕ → W.Forms A) (m : Monotone u)
    (c : ℝ) (bd : ∀ n, len (u n) ≤ c) : ∃ x, Tendsto u atTop (𝓝 x) := by
  have t := tendsto_atTop_ciSup (len_mono.comp m) ⟨c, Set.forall_mem_range.mpr bd⟩
  obtain ⟨X,l,d⟩ := FormComplete.inc (fun n => (u n).val) _
    (fun n => m (Nat.le_succ n)) t
  let x : W.Forms A := ⟨X, (u 0).mem.trans (l 0).comm⟩
  refine ⟨x, tendsto_iff_dist_tendsto_zero.mpr ?_⟩
  change len x = _ at d
  have t' : Tendsto (len ∘ u) atTop (𝓝 (len x)) := d.symm ▸ t
  simpa only [dist_of_le (show u _ ≤ x from l _), sub_self, Function.comp_apply] using t'.const_sub (len x)

theorem hasLim_dec (u : ℕ → W.Forms A) (m : Antitone u)
    (c : ℝ) (bd : ∀ n, c ≤ len (u n)) : ∃ x, Tendsto u atTop (𝓝 x) := by
  have t := tendsto_atTop_ciInf (len_mono.comp_antitone m) ⟨c, Set.forall_mem_range.mpr bd⟩
  obtain ⟨X,l,d⟩ := FormComplete.dec (fun n => (u n).val) _
    (fun n => m (Nat.le_succ n)) t
  let x : W.Forms A := ⟨X, (u 0).mem.trans (l 0).comm.symm⟩
  refine ⟨x, tendsto_iff_dist_tendsto_zero.mpr ?_⟩
  change len x = _ at d
  have t' : Tendsto (len ∘ u) atTop (𝓝 (len x)) := d.symm ▸ t
  simpa only [dist_comm _ x, dist_of_le (show x ≤ u _ from l _), sub_self, Function.comp_apply]
    using t'.sub_const (len x)

private theorem tail_sup (u : ℕ → W.Forms A) (r : ℕ → ℝ) (r0 : ∀ n, 0 ≤ r n)
    (small : ∀ n, dist (u (n+1)) (u n) ≤ r n - r (n+1)) (k : ℕ) :
    ∃ x, IsLUB (Set.range (fun n => u (k+n))) x ∧ len x ≤ len (u k) + r k := by
  let v : ℕ → W.Forms A := Nat.rec (u k) (fun n z => u (k+n+1) ⊔ z)
  have mono : Monotone v := monotone_nat_of_le_succ (fun _ => le_sup_right)
  have le (n) : u (k+n) ≤ v n := by cases n; exact le_rfl; exact le_sup_left
  have step (n) : len (v n) ≤ len (u k) + r k - r (k+n) := by
    induction n with
    | zero => simp [v]
    | succ n ih =>
      have g : gap (u (k+n+1)) (v n) ≤ _ := (gap_anti_right _ (le n)).trans
        ((gap_le_d1 ..).trans (small (k+n)))
      rw [gap_eq_sup] at g
      change len (v (n+1)) - _ ≤ _ at g
      rw [← Nat.add_assoc]
      linarith
  have bd (n) : len (v n) ≤ len (u k) + r k := (step n).trans (sub_le_self _ (r0 _))
  obtain ⟨x, t⟩ := hasLim_inc v mono _ bd
  refine ⟨x, ⟨?_, ?_⟩, le_of_tendsto_of_tendsto' t.len tendsto_const_nhds bd⟩
  · rintro _ ⟨n,rfl⟩
    exact ge_of_tendsto t ((eventually_ge_atTop n).mono (fun _ h => (le n).trans (mono h)))
  · intro y upper
    refine le_of_tendsto_of_tendsto' t tendsto_const_nhds (fun n => ?_)
    induction n with
    | zero => exact upper ⟨0,rfl⟩
    | succ n ih => exact sup_le (upper ⟨n+1,rfl⟩) ih

instance : CompleteSpace (W.Forms A) := by
  obtain ⟨r,m,r0,t⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  let e := fun n => r n - r (n+1)
  apply Metric.complete_of_convergent_controlled_sequences e
    (fun n => sub_pos.mpr (m (Nat.lt_succ_self n)))
  intro u hu
  choose v lub bd using tail_sup u r (fun n => (r0 n).le)
    (fun n => (hu n _ _ (Nat.le_succ n) le_rfl).le)
  have le (n) : u n ≤ v n := (lub n).1 ⟨0,rfl⟩
  have anti : Antitone v := by
    intro i j h
    apply (lub j).2
    rintro _ ⟨n,rfl⟩
    exact (lub i).1 ⟨j+n-i, congrArg u (by omega)⟩
  have lo (n) : len (u 0) - e 0 ≤ len (v n) := by
    apply le_trans _ (len_mono (le n))
    have l := (abs_sub_le_d1 (u 0) (u n)).trans (hu 0 _ _ le_rfl (Nat.zero_le n)).le
    linarith [le_abs_self (len (u 0) - len (u n))]
  obtain ⟨x,tv⟩ := hasLim_dec v anti _ lo
  refine ⟨x,tv.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) t)⟩
  rw [dist_comm, dist_of_le (le n)]
  linarith [bd n]

end
end Forms

/-! ## Intervals are subobjects of torsion objects, and conversely -/

theorem Tor.exists_band (h : W.Tor A) :
    ∃ B C, W.Below B C ∧ W.band B C = A := by
  have k : W.FullCut (W.roof A).src (W.roof A).ker :=
    ⟨W.roof_src A, by wt, by rw [W.η.cut_kerT,h.eta_arr_zero (W.roof_tgt A), Ob.ker_zero]⟩
  exact ⟨_, _, k.below, by rw [band,k.im_incl,h.quot_roof]⟩

namespace Below

variable {U V : W.C.Cut}

theorem gap_bandCut (h : W.Below C B) (l : W.Below A D) (k : W.Below D B) :
    W.charge.gap (W.bandCut A B C) (W.bandCut A B D) = W.formGap C D := by
  rwₒ [bandCut, W.charge.gap_map, l.comap_bandCut k, h.gap_im k]

theorem d1_bandCut (h : W.Below A C) (k : W.Below C B) (l : W.Below A D)
    (m : W.Below D B) :
    W.charge.d1 (W.bandCut A B C) (W.bandCut A B D) = W.formDist C D := by
  rw [Charge.d1, k.gap_bandCut l m, m.gap_bandCut h k, Coh.formDist]

theorem gap_bandForm (h : W.Below A B) (u : U ≤ (W.band A B).full) (v : V ≤ (W.band A B).full) :
    W.formGap (W.bandForm A B U) (W.bandForm A B V) = W.charge.gap U V := by
  rw [← (h.bandForm_right U).gap_bandCut (h.bandForm_left V) (h.bandForm_right V),
    h.bandCut_bandForm u, h.bandCut_bandForm v]

theorem dist_bandForm (h : W.Below A B) (u : U ≤ (W.band A B).full) (v : V ≤ (W.band A B).full) :
    W.formDist (W.bandForm A B U) (W.bandForm A B V) = W.charge.d1 U V := by
  rw [Coh.formDist,h.gap_bandForm u v,h.gap_bandForm v u,Charge.d1]

theorem completeOn_band [W.FormComplete] (h : W.Below A B) :
    W.charge.CompleteOn (W.band A B).full := by
  refine ⟨h.tor_band.strict, ?_⟩
  intro u le c
  let v : ℕ → W.Forms A := fun n => ⟨_, (h.bandForm_left (u n)).comm⟩
  have cv : CauchySeq v := Metric.cauchySeq_iff.mpr (by
    intro ε hε
    obtain ⟨N,hN⟩ := c ε hε
    refine ⟨N, fun i hi j hj => ?_⟩
    rw [← Forms.formDist_val]
    exact (h.dist_bandForm (le i) (le j)).trans_lt (hN i hi j hj))
  obtain ⟨x,t⟩ := cauchySeq_tendsto_of_complete cv
  have b : Forms.base h.left ≤ x :=
    ge_of_tendsto t (Eventually.of_forall (fun n => h.bandForm_left (u n)))
  have a : x ≤ (⟨_, h.comm⟩ : W.Forms A) :=
    le_of_tendsto t (Eventually.of_forall (fun n => h.bandForm_right (u n)))
  refine ⟨W.bandCut A B x.val, by wt, (tendsto_iff_dist_tendsto_zero.mp t).congr (fun i => ?_)⟩
  rw [← Forms.formDist_val]
  exact ((h.bandForm_left (u i)).d1_bandCut (h.bandForm_right (u i)) b a).symm.trans
    (by rw [h.bandCut_bandForm (le i)])

end Below

theorem torComplete (W : Coh) [W.Strict] [W.FormComplete] : W.TorComplete where
  completeOn h := by
    obtain ⟨_,_,b,rfl⟩ := h.exists_band
    exact b.completeOn_band

end OAI.NumberTheory.BSD.RADCOM.Coh
