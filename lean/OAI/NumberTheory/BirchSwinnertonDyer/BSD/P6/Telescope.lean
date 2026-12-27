module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spend
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.System
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.MomentBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Tactic.Tactic

/-!
# Telescoping moment sequences

For reconstruction. Expand an infinite matrix coefficient as limit of
readings at successive precisions. Differences gain exponential decay in
precision. Graded sums then give the PM weight estimate for the error,
and decay across an input-output gap.
-/

@[expose] public section
noncomputable section

set_option maxHeartbeats 30000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD
open _root_.CategoryTheory CategoryTheory Limits SharedCat P2 P3.Vol P4 BSD.Bound Log

variable {I J K : Type}


namespace P6
open Motion
open Filter Topology

namespace Recon

variable {C : Type*} [Category* C] [Preadditive C] [Linear ℝ C] [CostCat C]
  {W : C}

private lemma summable_step [CostLinear ℝ C]
    {u a b w : I → ℝ} {F : I → ℕ → Series W W} {c : ℝ} (hc : 0 < c)
    (h : PMWeight (fun x : I × ℕ => |u x.1| + ell x.2) (fun x => a x.1) (fun x => b x.1)
      (fun x => w x.1 - c * x.2) (fun x => F x.1 x.2)) :
    (∀ i, Summable (F i)) ∧ PMWeight u a b w (fun i => ∑' n, F i n) := by
  let d (_ : I) (n : ℕ) := ⌊c * n⌋₊
  have hd : Moderate (fun x : Σ _ : I, ℕ => |u x.1| + ell (d x.1 x.2)) (fun x => x.2) := by
    refine Moderate.of_le' (f := fun x => ((d x.1 x.2 : ℝ) + 1) / c) ?_ ?_
    · simp only [div_eq_mul_inv]
      growth_bound
    · intro x
      rw [abs_of_nonneg (by positivity), le_div_iff₀ hc, mul_comm]
      exact (Nat.lt_floor_add_one _).le
  let G := (Grading.nat u).regrade d hd
  have hf : PMWeight G.param (fun x => a x.1) (fun x => b x.1) (G.decay w)
      (fun x => F x.1 x.2) :=
    ((h.reindex (fun x : Σ _ : I, ℕ => (x.1,x.2))).mono
      (G.poly_base.abs.add hd.ell)).of_le
        (fun x => sub_le_sub_left (Nat.floor_le (by positivity : 0 ≤ c * x.2)) _)
  exact ⟨PMWeight.summable (a := a) (b := b) (w := w) G hf, PMWeight.tsum G hf⟩

lemma detect_exp [CostLinear ℝ C]
    {a b c : ℝ} {F : Series W W} (hc : 0 < c)
    (h : PMWeight (fun n : ℕ => ell n) (fun _ => a) (fun _ => b)
      (fun n => -c * n) (fun _ => F)) :
    F = 0 := by
  have hs := (summable_step (u := fun _ : Unit => 0) (a := fun _ => a) (b := fun _ => b)
    (w := fun _ => 0) (F := fun _ _ => F) hc (by simpa using h.reindex Prod.snd)).1 ()
  exact tendsto_nhds_unique tendsto_const_nhds hs.tendsto_atTop_zero

lemma gain {u a b w w' : I → ℝ} {F : I → Series W W}
    (h : PMWeight u a b w F)
    (c : ℝ) (k : ∀ i, F i ≠ 0 → w i ≤ w' i + c) :
    PMWeight u a b w' F :=
  PMWeight.cases (fun i => F i = 0) (PMWeight.zero.congr (fun i => i.2.symm))
    ((h.reindex Subtype.val).of_le_add (Poly.const _ c) (fun i => k _ i.2))

abbrev extra (u : I → ℝ) (x : I × ℕ) : ℝ := |u x.1| + ell x.2

def delta (F : I × ℕ → Series W W) (x : I × ℕ) : Series W W :=
  F (x.1,x.2+1) - F x

lemma telescope [CostLinear ℝ C]
    {u a b : I → ℝ} {F : I × ℕ → Series W W} {c : ℝ} (hc : 0 < c)
    (h₀ : PMWeight u a b (fun _ => 0) (fun i => F (i,0)))
    (hd : PMWeight (extra u) (fun x => a x.1) (fun x => b x.1)
      (fun x => -c * x.2) (delta F))
    (g : I → ℝ) (hg₀ : ∀ i, 0 ≤ g i) (C₀ : ℝ)
    (hg : ∀ i n, F (i,n) ≠ 0 → g i ≤ n + C₀) :
    ∃ f : I → Series W W,
      (∀ i, Tendsto (fun n => F (i,n)) atTop (𝓝 (f i))) ∧
      PMWeight u a b (fun i => -(c/2) * g i) f ∧
      PMWeight (extra u) (fun x => a x.1) (fun x => b x.1)
        (fun x => -(c/2) * x.2) (fun x => f x.1 - F x) := by
  let E (x : I × ℕ) (n : ℕ) := delta F (x.1,x.2+n)
  let w (x : I × ℕ) := -(c/2) * (x.2 + g x.1)
  have h₁ (i) (n : ℕ) (h : delta F (i,n) ≠ 0) : g i ≤ n + 1 + C₀ := by
    by_cases hf : F (i,n) = 0
    · simpa using hg i (n+1) (by simpa [delta,hf] using h)
    · linarith [hg _ _ hf]
  have hu : Poly (extra (extra u)) (fun x => extra u (x.1.1,x.1.2+x.2)) := by
    unfold extra
    simp only [Nat.cast_add, show ∀ x y : ℝ, abs (|x| + ell y) = |x| + ell y from fun _ _ => abs_of_nonneg (by positivity)]
    growth_bound
  have hd' : PMWeight (extra (extra u)) (fun x => a x.1.1) (fun x => b x.1.1)
      (fun x => w x.1 - c/2 * x.2) (fun x => E x.1 x.2) := by
    refine gain ((hd.reindex _).mono hu) (c/2 * (C₀+1)) ?_
    intro x h
    have := mul_le_mul_of_nonneg_left (h₁ _ _ h) (half_pos hc).le
    simp only [w,Nat.cast_add] at this ⊢
    linarith only [this]
  obtain ⟨hs,hw⟩ := summable_step (u := extra u) (F := E) (a := fun x => a x.1)
    (b := fun x => b x.1) (w := w) (half_pos hc) hd'
  let f i := (∑' n, E (i,0) n) + F (i,0)
  have he (i) (n) : (∑' k, E (i,n) k) = f i - F (i,n) := by
    induction n with
    | zero => simp [f]
    | succ n ih =>
      rw [(hs (i,n)).tsum_eq_zero_add] at ih
      have he' (k) : E (i,n) (k+1) = E (i,n+1) k := by simp [E,← add_assoc,add_right_comm n 1 k]
      simp only [he'] at ih
      change F (i,n+1) - F (i,n) + _ = _ at ih
      rw [← sub_add_cancel (f i) (F (i,n)), ← ih]; abel

  refine ⟨f, ?_, ?_, (hw.of_le ?_).congr (fun x => he x.1 x.2)⟩
  · intro i
    refine (((hs (i,0)).hasSum.tendsto_sum_nat).add_const (F (i,0))).congr ?_
    intro n
    simpa [E,delta] using congrArg (· + F (i,0)) (Finset.sum_range_sub (fun n => F (i,n)) n)
  · have hu₀ : Poly u (fun i => extra u (i,0)) := by
      simpa [extra] using (Poly.refl u).abs
    refine (((hw.reindex _).mono hu₀).of_le (fun i => by simp [w])).add
      (gain h₀ (c/2 * C₀) (fun i h => ?_))
    have := mul_le_mul_of_nonneg_left (hg _ _ h) (half_pos hc).le
    push_cast at this
    linarith
  · exact fun x => mul_le_mul_of_nonpos_left
      (le_add_of_nonneg_right (hg₀ x.1)) (neg_nonpos.mpr (half_pos hc).le)

end Recon

/-! ## Detection

A standard spending plan over one point. PM precision n detects
arrow equality, even after compression to any two levels ≥ n.
-/

namespace Trial

abbrev b := Bgt.basic (fun n : ℕ => ell n)

abbrev low : Rise b.u :=
  ⟨id, by
    change ExpLin (fun n : ℕ => ell n) (fun n => (n : ℝ))
    growth_bound⟩

abbrev p := Spend.ofRise b low true

lemma change : Bgt.spark.Change b (fun _ => ()) :=
  Bgt.change_basic _ (Lin.const _ _)

lemma const (c : Bgt I) (i : I) : c.Change b (fun _ => i) :=
  (c.change_point i).trans change

abbrev q (e : Epoch) (s : Finset ℝ) := p.atZone e s

variable {e : Epoch} {s : Finset ℝ}

abbrev copy (e : Epoch) (s : Finset ℝ) :=
  PCat.reindex (change.can e s)

lemma ok {X Y : PCat (e.base s b)} (f : X ⟶ Y) : (q e s).Ok f :=
  (q e s).ok_of_bi rfl _

variable {X Y : PCat (e.base s Bgt.spark)}

abbrev cut (d k : Rise b.u) (f : X ⟶ Y) :=
  (q e s).cut d k ((copy e s).map f) (ok _)

variable {d k : Rise b.u}

lemma detect_mat {x y : Unit → RList}
    {F G : PMatrix (End (Formal.of e.R.W.arch)) y x}
    (hd : low ≤ d) (hk : low ≤ k)
    (h : (q e s).base.ctrl.Rel ((F.reindex (fun _ => ())).cut d.level k.level)
      ((G.reindex (fun _ => ())).cut d.level k.level)) :
    F = G := by
  refine PMatrix.ext (fun | (), row, col => ?_)
  apply sub_eq_zero.mp
  obtain ⟨c,hc,B,_,hw⟩ := PMBase.Small.wt h
  let m := max ((y ()).d row) ((x ()).d col)
  have hentry := hw.entryAt (fun n : ℕ => n + m)
    (fun n => ⟨row, ((le_max_left _ _).trans (Nat.le_add_left m n)).trans (hk _)⟩)
    (fun n => ⟨col, ((le_max_right _ _).trans (Nat.le_add_left m n)).trans (hd _)⟩)
  refine Recon.detect_exp (a := -B * 1) (b := B * 1) hc ((hentry.mono ?_).of_le ?_)
  · change Poly (fun n : ℕ => ell n) (fun n => ell (n+m : ℕ))
    push_cast
    growth_bound
  · intro n
    exact mul_le_mul_of_nonpos_left (Nat.cast_le.mpr (Nat.le_add_right n m))
      (neg_nonpos.mpr hc.le)

lemma detect {f g : X ⟶ Y} (hd : low ≤ d) (hk : low ≤ k)
    (h : cut d k f = cut d k g) : f = g :=
  PCat.Hom.ext (detect_mat hd hk (((q e s).cut_eq_iff ..).mp h))

lemma detect_floor {f g : X ⟶ Y} (hd : low ≤ d) (hk : low ≤ k)
    (h : (q e s).embed.map (((copy e s).map f).cut d k) =
      (q e s).embed.map (((copy e s).map g).cut d k)) :
    f.floor = g.floor := by
  unfold Precision.embed at h
  rw [PMBase.fromExact_map, PMBase.fromExact_map, Proj.Rep.arrow_eq_iff] at h
  have he : f.floor.const = g.floor.const := detect_mat hd hk h
  exact PMatrix.ext fun i r c => congrArg (fun F => F i r c 0) he

end Trial
end P6
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
