module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.LCDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Capacity


@[expose] public section
noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Filter
open scoped ENNReal Topology

namespace BSD.P3.Vol
open Probe Probe.RAb

variable {P : Probe.{u}} {𝕜 : Type} [RCLike 𝕜]


variable {U V : P.C} {X Y Z : P.RAb}

namespace Balls

/-- Convergence on a test. -/
def HasLim (B : Balls X) (x : ℕ → X U) (y : X U) : Prop :=
  ∀ r > 0, ∀ᶠ n in atTop, B.ball r (y - x n)

section

variable {B : Balls X} {x : ℕ → X U} {y z : X U}

theorem HasLim.unique (hy : B.HasLim x y) (hz : B.HasLim x z) : y = z := by
  refine sub_eq_zero.mp (B.eq_zero fun r hr => ?_)
  obtain ⟨n, h, g⟩ := ((hy _ (half_pos hr)).and (hz _ (half_pos hr))).exists
  simpa using B.sub_mem (half_pos hr).le (half_pos hr).le h g

theorem HasLim.res (hy : B.HasLim x y) (a : V ⟶ U) :
    B.HasLim (fun n => X.res a (x n)) (X.res a y) := by
  intro r hr
  filter_upwards [hy r hr] with n hn
  simpa using (B.ball r).res a hn

theorem HasLim.mem_cl (hy : B.HasLim x y) {A : X.Part}
    (hx : ∀ᶠ n in atTop, A (x n)) : B.cl A y := by
  rw [B.cl_apply]
  intro r hr
  obtain ⟨n, h, g⟩ := (hx.and (hy _ hr)).exists
  simpa using Part.mem_add h g

theorem Closed.mem_of_hasLim {A : X.Part} (h : B.Closed A) (hy : B.HasLim x y)
    (hx : ∀ᶠ n in atTop, A (x n)) : A y := h (hy.mem_cl hx)

theorem HasLim.add {x' : ℕ → X U} (hy : B.HasLim x y) (hz : B.HasLim x' z) :
    B.HasLim (fun n => x n + x' n) (y+z) := by
  intro r hr
  filter_upwards [hy _ (half_pos hr), hz _ (half_pos hr)] with n hn hn'
  simpa [sub_add_sub_comm] using B.add_mem (half_pos hr).le (half_pos hr).le hn hn'

theorem HasLim.neg (hy : B.HasLim x y) : B.HasLim (fun n => -x n) (-y) := by
  intro r hr
  filter_upwards [hy r hr] with n hn
  rw [← B.neg_mem_iff, neg_sub, neg_sub_neg]
  exact hn

theorem hasLim_const (B : Balls X) (y : X U) : B.HasLim (fun _ => y) y := by
  intro r _; simp

theorem hasLim_of_bounds {r : ℕ → ℝ}
    (hy : ∀ (n : ℕ) (t : ℝ), (∑' k, r (n+k)) < t → B.ball t (y - x n)) :
    B.HasLim x y := by
  intro t ht
  filter_upwards [(tendsto_sum_nat_add r).eventually (gt_mem_nhds ht)] with n hn
  exact hy _ _ (by simpa only [Nat.add_comm n] using hn)

variable (B)

theorem step_bound {r : ℕ → ℝ} (hr : ∀ n, 0 ≤ r n)
    (hx : ∀ n, B.ball (r n) (x (n+1) - x n)) (n m : ℕ) :
    B.ball (∑ k ∈ Finset.range m, r (n+k)) (x (n+m) - x n) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, add_comm, ← Nat.add_assoc]
    simpa using B.add_mem (hr _) (Finset.sum_nonneg fun _ _ => hr _) (hx (n+m)) ih

variable {B}

theorem HasLim.bounds (hy : B.HasLim x y) {r : ℕ → ℝ}
    (hr : ∀ n, 0 ≤ r n) (hs : Summable r)
    (hx : ∀ n, B.ball (r n) (x (n+1) - x n))
    (n : ℕ) (t : ℝ) (ht : (∑' k, r (n+k)) < t) :
    B.ball t (y - x n) := by
  have he := sub_pos.mpr ht
  obtain ⟨m, hm, hm'⟩ := ((hy _ he).and (eventually_ge_atTop n)).exists
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hm'
  have tail : Summable (fun k => r (n+k)) := by
    simpa only [Nat.add_comm n] using (summable_nat_add_iff n).mpr hs
  have hl := tail.sum_le_tsum (Finset.range m) (fun _ _ => hr _)
  simpa using B.add_mem he.le (tsum_nonneg fun _ => hr _) hm
    (B.mono_mem hl (B.step_bound hr hx n m))

theorem Complete.exists_hasLim (h : B.Complete) (x : ℕ → X U) (r : ℕ → ℝ)
    (hr : ∀ n, 0 ≤ r n) (hs : Summable r)
    (hx : ∀ n, B.ball (r n) (x (n+1) - x n)) :
    ∃ y, B.HasLim x y := by
  obtain ⟨y, hy⟩ := h x r hr hs hx
  exact ⟨y, hasLim_of_bounds hy⟩

end

section

variable {B : Balls X} {C : Balls Y} {f : X ⟶ Y}

theorem Cont.image_cl (hf : B.Cont C f) (A : X.Part) :
    (B.cl A).image f ≤ C.cl (A.image f) := by
  refine le_iInf fun t => le_iInf fun ht => h_eq_zero.mp (bot_unique ?_)
  apply ge_of_tendsto (hf _ ht)
  filter_upwards [self_mem_nhdsWithin] with s hs
  refine (h_mono_left (Part.image_mono f (B.cl_le A hs)) _).trans ?_
  rw [Part.image_add]
  simpa using h_add_add_le (A.image f) ((B.ball s).image f) (A.image f) (C.ball t)

theorem Closed.preimage {D : Y.Part} (hD : C.Closed D) (hf : B.Cont C f) :
    B.Closed (D.preimage f) :=
  Part.image_le_iff_le_preimage.mp
    ((hf.image_cl _).trans (hD.cl_le_iff.mpr (Part.image_le_iff_le_preimage.mpr le_rfl)))

theorem IsClosed.pull {S : Subobject Y} (hS : C.IsClosed S) (hf : B.Cont C f) :
    B.IsClosed (S.pull f) := by
  rw [IsClosed, Subobject.part_pull]; exact Closed.preimage hS hf

theorem Cont.isClosed_kernel (hf : B.Cont C f) :
    B.IsClosed (kernelSubobject f) := by
  rw [IsClosed, Subobject.part_kernel]; exact C.closed_bot.preimage hf

/-- Closed graph lemma for limits on a test. -/
theorem Cont.hasLim {x : ℕ → X U} {y : X U} {z : Y U} (hf : B.Cont C f)
    (hy : B.HasLim x y) (hz : C.HasLim (fun n => f (x n)) z) :
    f y = z := by
  refine sub_eq_zero.mp (C.eq_zero fun t ht => ?_)
  have th := half_pos ht
  have incl : (⨅ s, ⨅ _ : 0 < s, (B.ball s).image f + C.ball (t/2)) ≤ C.ball t := by
    apply h_eq_zero.mp
    apply bot_unique
    apply ge_of_tendsto (hf _ th)
    filter_upwards [self_mem_nhdsWithin] with s hs
    refine (h_mono (iInf_le_of_le s (iInf_le _ hs)) (show C.ball (t/2) + C.ball (t/2) ≤ _
      from by simpa using C.add_ball th.le th.le)).trans ?_
    simpa using h_add_add_le ((B.ball s).image f) (C.ball (t/2)) (C.ball (t/2)) (C.ball (t/2))
  apply incl
  simp only [Part.iInf_apply]
  intro s hs
  obtain ⟨n, h, g⟩ := ((hy s hs).and (hz _ th)).exists
  simpa using Part.mem_add (Part.mem_image f h) (C.neg_mem g)

end

variable (B : Balls Y) (i : X ⟶ Y) [Mono i]

private theorem preimage_bot : (⊥ : Y.Part).preimage i = ⊥ := by
  rw [← Part.image_bot i, Part.preimage_image_of_mono]

/-- Induced balls on a subgroup. -/
def induced : Balls X where
  ball r := (B.ball r).preimage i
  ball_nonpos h := by rw [B.ball_nonpos h, preimage_bot]
  neg_ball r := by rw [← Part.preimage_neg, B.neg_ball]
  add_ball hr hs := by
    rw [← Part.image_le_iff_le_preimage, Part.image_add]
    refine (add_le_add ?_ ?_).trans (B.add_ball hr hs) <;>
      exact Part.image_le_iff_le_preimage.mpr le_rfl
  sep := by simp_rw [← Part.preimage_iInf]; rw [B.sep, preimage_bot]
  exhaust := by rw [← Part.preimage_iSup, B.exhaust, Part.preimage_top]

@[simp] theorem induced_ball (r : ℝ) : (B.induced i).ball r = (B.ball r).preimage i := rfl

theorem induced_cl (A : X.Part) :
    (B.induced i).cl A = (B.cl (A.image i)).preimage i := by
  simp only [cl, induced_ball, Part.preimage_iInf, Part.preimage_image_add]

theorem induced_hasLim (x : ℕ → X U) (y : X U) :
    (B.induced i).HasLim x y ↔ B.HasLim (fun n => i (x n)) (i y) := by
  simp [HasLim]

variable {B}

theorem RightCont.induced (h : B.RightCont) : (B.induced i).RightCont := by
  intro r
  simp only [induced_ball, ← Part.preimage_iInf, h r]

variable {i}

theorem image_cl_induced (hi : B.IsClosed (Subobject.mk i)) (A : X.Part) :
    ((B.induced i).cl A).image i = B.cl (A.image i) := by
  rw [induced_cl, Part.image_preimage]
  rw [IsClosed, Subobject.part_mk] at hi
  exact inf_eq_right.mpr (hi.cl_le_iff.mpr (Part.image_mono _ le_top))

theorem closed_induced_iff (hi : B.IsClosed (Subobject.mk i)) (A : X.Part) :
    (B.induced i).Closed A ↔ B.Closed (A.image i) := by
  simp only [Closed, ← image_cl_induced hi, Part.image_le_image_iff]

theorem Complete.induced (h : B.Complete) (hi : B.IsClosed (Subobject.mk i)) :
    (B.induced i).Complete := by
  intro U x r hr hs hx
  obtain ⟨y, hy⟩ := h.exists_hasLim (fun n => i (x n)) r hr hs (fun n => by simpa using hx n)
  rw [IsClosed, Subobject.part_mk] at hi
  obtain ⟨y, _, rfl⟩ := (Part.image_apply_of_mono ..).mp
    (hi.mem_of_hasLim hy (.of_forall fun _ => Part.mem_image _ trivial))
  exact ⟨y, ((induced_hasLim ..).mpr hy).bounds hr hs hx⟩

end Balls

namespace Gauge

variable (B : Gauge Y) (i : X ⟶ Y) [Mono i]

def induced (hi : B.IsClosed (Subobject.mk i)) : Gauge X :=
  ⟨B.toBalls.induced i, B.complete.induced hi⟩

@[simp] theorem induced_ball (hi) (r : ℝ) :
    (B.induced i hi).ball r = (B.ball r).preimage i := rfl

theorem IsLC.induced {B : Gauge Y} (hi) (h : B.IsLC) :
    (B.induced i hi).IsLC := by
  intro s hs ε hε
  filter_upwards [h _ hs _ hε] with t ht
  exact (h_preimage_le ..).trans ht

def subgroup (S : Subobject Y) (hS : B.IsClosed S) : Gauge (S : P.RAb) :=
  B.induced S.arrow (by simpa using hS)

@[simp] theorem subgroup_ball (S : Subobject Y) (hS) (r : ℝ) :
    (B.subgroup S hS).ball r = (B.ball r).preimage S.arrow := rfl

theorem IsLC.subgroup {B : Gauge Y} (S : Subobject Y) (hS) (h : B.IsLC) :
    (B.subgroup S hS).IsLC := h.induced _ _

end Gauge

namespace Banach

variable (B : Banach 𝕜 Y) (i : X ⟶ Y) [Mono i]

/-- Given scalar action compatible with the inclusion. -/
def induced (hi : B.IsClosed (Subobject.mk i))
    (s : Scalars 𝕜 X) (hs : s.Inter B.scalar i) : Banach 𝕜 X where
  toGauge := B.toGauge.induced i hi
  rightCont := B.rightCont.induced i
  scalar := s
  scalar_ball a r := by
    rw [Gauge.induced_ball, Gauge.induced_ball, ← Part.preimage_comp, hs.comm,
        Part.preimage_comp]
    exact Part.preimage_mono _ (B.scalar_ball a r)

@[simp] theorem induced_ball (hi s hs) (r : ℝ) :
    (B.induced i hi s hs).ball r = (B.ball r).preimage i := rfl

@[simp] theorem induced_scalar (hi s hs) :
    (B.induced i hi s hs).scalar = s := rfl

theorem induced_rank_le (hi s hs) : (B.induced i hi s hs).rank ≤ B.rank :=
  iInf_mono fun _ => iInf_mono fun _ => ENNReal.div_le_div_right (h_preimage_le ..) _

end Banach

end BSD.P3.Vol

end OAI.NumberTheory.BirchSwinnertonDyer
