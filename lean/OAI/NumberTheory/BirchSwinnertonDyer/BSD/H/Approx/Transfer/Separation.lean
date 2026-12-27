module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.TransferDepth
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bounds

/-!
# Separation and replication

Two tools for estimating the cost of joint observations:

* staying within a budget on adding an array of observations;
* a **lower** bound on the cost of copying a sum of two signals,
  by convexity and a small auxiliary displacement.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Approx.Transfer

open Filter Topology
open Reel

variable {N K L M D I : Type} [NormedField K]

/-- Reel recording a label function at a point. -/
abbrev recAt (a : Base) (x : L → D) : Reel N K L :=
  record (fun _ => a.place) x

lemma shift_recAt (a b : Base) (x : L → D) :
    shift (fun _ => b) (recAt a x) = (recAt (a+b) x : Reel N K L) :=
  shift_record_locs (c := fun _ => a) ..

lemma pull_recAt (a : Base) (x : L → D) (f : M → L) :
    pull f (recAt a x) = (recAt a (fun b => x (f b)) : Reel N K M) :=
  pull_record ..

lemma recAt_pi [Fintype I] (a : Base) (x : L → I → D) :
    recAt a x = ∏ i, (recAt a (fun b => x b i) : Reel N K L) := by
  have h := reps_record (L := D) (K := K) (I := N) I (fun _ => a.place)
  simpa [reps_def] using congrArg (fun V => pull x V) h.symm

variable [Finite L] [Finite M]
variable {l : Lens N K} {X : Reel N K L} {Y : Reel N K M}

lemma ranges [Fintype I] (good : l.Good X) {V : I → Reel N K L} {p : ℝ}
    (fee : ∀ i B, X ∣ B → l.Good B → l.Range B (V i) 0 p) :
    l.Range X (∏ i, V i) 0 (Fintype.card I * p) := by
  classical
  suffices ∀ s : Finset I, l.Range X (∏ i ∈ s, V i) 0 (s.card * p) from by
    simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using good.one
  | insert i s h ih =>
      rw [Finset.prod_insert h, mul_comm, Finset.card_insert_of_notMem h, Nat.cast_add,
        add_mul,Nat.cast_one,one_mul]
      simpa only [zero_add] using ih.mul (fee i _ (dvd_mul_right ..) ih.good)

/-- Variant for observations with no upper bound budgeted. -/
lemma ups [Fintype I] (good : l.Good X) {V : I → Reel N K L}
    (fee : ∀ i B, X ∣ B → l.Good B → l.Good (B * V i) ∧ 0 ≤ l.inc B (V i)) :
    l.Good (X * ∏ i, V i) ∧ l.press X ≤ l.press (X * ∏ i, V i) := by
  classical
  suffices ∀ s : Finset I, l.Good (X * ∏ i ∈ s, V i) ∧
      l.press X ≤ l.press (X * ∏ i ∈ s, V i) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simpa
  | insert i s h ih =>
      rw [Finset.prod_insert h,mul_comm (V i), ← mul_assoc]
      have t := fee i _ (dvd_mul_right ..) ih.1
      exact ⟨t.1, ih.2.trans (sub_nonneg.mp t.2)⟩

lemma record_cost (g : l.Good X) {x : L → D} {a : Base} (h : l.Holds X (fun _ => a.place) x)
    (u : Base) :
    l.Range X (recAt u x) 0 (dist a u * Real.log (Nat.card (Set.range x))) := by
  have e : Isometry Base.place := Space.isometry_ofBase
  exact g.record_range h (.of_forall fun _ => (e.dist_eq a u).le)

variable [AddCommGroup D] {x : L → D} {y : M → D} {a b : Base}

omit [Finite L] in
/-- If at one point there is already a holding of the first summand,
recording the sum or the second summand makes no difference. -/
lemma records_eq {z : L → D} (h : l.Holds X (fun _ => a.place) x) :
    X * recAt a (x + z) =ᶠ[l.ul] X * recAt a z := by
  have hz : l.Holds (X * recAt a (x + z)) (fun _ => a.place) z := by
    have t := (h.mul _).zip_call
      ((l.holds_record (fun _ => a.place) (x+z)).mul_left X) (fun j k => k - j)
    simpa using t
  have hs : l.Holds (X * recAt a z) (fun _ => a.place) (x + z) :=
    (h.mul _).zip_call ((l.holds_record _ z).mul_left X) (·+·)
  exact hz.mul_record.symm.trans (by rw [mul_right_comm]; exact hs.mul_record)

private lemma separates (hx : l.Holds X (fun _ => a.place) x)
    (gx : l.Good X) (gc : l.Good (Y * recAt b y)) :
    let J : Reel N K (L × M) := pull Prod.fst X * shift (fun _ => a-b)
      (pull Prod.snd Y * recAt b (fun p => x p.1 + y p.2))
    l.Good J ∧ l.press J = l.press X + l.press (Y * recAt b y) := by
  let s : N → Base := fun _ => a-b
  have e : pull Prod.fst X * shift (fun _ => a-b)
        (pull Prod.snd Y * recAt b (fun p : L × M => x p.1 + y p.2)) =ᶠ[l.ul]
      pull Prod.fst X * pull Prod.snd (shift (fun _ => a-b) (Y * recAt b y)) := by
    rw [pull_shift, map_mul (pull _), pull_recAt]
    simp only [map_mul,shift_recAt,add_sub_cancel,← mul_assoc]
    exact records_eq ((hx.pull _).mul _)
  have h := gx.prod ((Lens.good_shift s).mpr gc)
  exact ⟨h.1.congr e.symm, (Lens.press_congr e).trans (h.2.trans (by rw [Lens.press_shift]))⟩

private lemma auxiliary {t : ℝ} (tp : 0 < t) (ht : t ≤ 1)
    (hx : l.Holds X (fun _ => a.place) x) (gx : l.Good X) (gc : l.Good (Y * recAt b y))
    (hm : l.Holds X (fun _ => ((1-t) • a + t • b).place) x)
    (g : l.Good (pull Prod.fst X *
      (pull Prod.snd Y * recAt b (fun p => x p.1 + y p.2)))) :
    l.press X + l.press (Y * recAt b y) ≤ l.press (pull Prod.fst X *
      (pull Prod.snd Y * recAt b (fun p => x p.1 + y p.2))) := by
  let d : N → Base := fun _ => a-b
  let e : N → Base := fun _ => (1-t) • a + t • b - b
  let W := pull Prod.snd Y * recAt b (fun p : L × M => x p.1 + y p.2)
  have r : l.toZoom.Interp t (shift d W) W (shift e W) := by
    simpa only [shift_zero] using
      (Zoom.Interp.refl l.toZoom t W).shift ⟨tp.le,ht⟩ (a := d) (b := 0) (c := e)
        (.of_forall fun i => by dsimp [d,e]; module)
  have k := separates hx gx gc
  have k' := separates hm gx gc
  have le := Lens.press_interp ⟨tp.le,ht⟩ ((Zoom.Interp.refl _ _ _).mul r) k.1 g k'.1
  unfold d e W at le
  rw [k.2,k'.2] at le
  apply le_of_mul_le_mul_left _ tp
  linarith only [le]

/-- A lower bound by separation: recording a sum costs at least recording
the second summand separately. We translate the second system and sum
record until the record is where the first summand is held. With an extra
(first-system) record we get this separation also on an interior point
of the segment. By convexity the original (untranslated) cost must be
at least that high. The extra record is nearly free if taken close to
the first endpoint.
-/
lemma separate (hx : l.Holds X (fun _ => a.place) x)
    (gx : l.Good X) (gc : l.Good (Y * recAt b y))
    (g : l.Good (pair X Y * recAt b (fun p => x p.1 + y p.2))) :
    l.press X + l.press (Y * recAt b y) ≤
      l.press (pair X Y * recAt b (fun p => x p.1 + y p.2)) := by
  let cost := l.press (pair X Y * recAt b (fun p => x p.1 + y p.2))
  let C := Real.log (Nat.card (Set.range (fun p : L × M => x p.1)))
  let m (t : ℝ) := (1-t) • a + t • b
  have lim : Tendsto (fun t => cost + dist a (m t)*C) (𝓝[>] 0) (𝓝 cost) := by
    have h : Continuous (fun t => cost + dist a (m t)*C) := by unfold m; fun_prop
    simpa [m] using h.continuousAt (x:=0) |>.mono_left nhdsWithin_le_nhds
  apply ge_of_tendsto lim
  filter_upwards [Ioc_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with t ht
  have copy := record_cost gx hx (m t)
  have hc := record_cost g (((hx.pull Prod.fst).mul _).mul _) (m t)
  have join : pull Prod.fst (X * recAt (m t) x) *
      (pull Prod.snd Y * recAt b (fun p : L × M => x p.1 + y p.2)) =
      pair X Y * recAt b (fun p => x p.1 + y p.2) * recAt (m t) (fun p => x p.1) := by
    rw [pair,map_mul,pull_recAt]
    ac_rfl
  have test := auxiliary ht.1 ht.2 (hx.mul _) copy.good gc
    ((l.holds_record (fun _ => (m t).place) x).mul_left X) (join.symm ▸ hc.good)
  rw [join] at test
  exact (add_le_add_left (sub_nonneg.mp copy.lo) _).trans (test.trans (sub_le_iff_le_add'.mp hc.hi))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Approx.Transfer
