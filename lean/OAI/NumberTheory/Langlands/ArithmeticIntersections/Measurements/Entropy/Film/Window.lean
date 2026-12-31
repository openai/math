module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Tri

/-!
# Moving window around a positive mark, and dilation
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
namespace Film

open Zoom Kaleid Kaleid.Air Filter
open scoped Topology RealInnerProductSpace
set_option autoImplicit false
variable {D : Tube}

variable {v : Plane} {a b : ℕ → ℝ} {x y : Air D}

lemma Flow.mul (h : Flow v a x) (k : Flow v b y) : Flow v (a+b) (x*y) := by
  induction x using hence; induction y using hence
  exact flow_feed.mpr (((flow_feed.mp h).and (flow_feed.mp k)).mono fun _ e => e.1.mul e.2)

lemma Flow.pow (h : Flow v a x) (p : ℕ) : Flow v (p • a) (x^p) := by
  induction p with
  | zero => rw [zero_smul,pow_zero]; exact Flow.one
  | succ p ih => rw [succ_nsmul,pow_succ]; exact ih.mul h

lemma Flow.bound (h : Flow v a x) {t} (ht : Tendsto a D.f (𝓝 t)) : Bound .ab v t x := by
  induction x using hence
  exact fun _ e => Under.iff.mpr
    (((flow_feed.mp h).and (ht.eventually (gt_mem_nhds e))).mono fun _ k => k.1.mono k.2.le)

lemma Flow.of_cut {c} (h : ∀ n, ∀ q ∈ c n, ⟪v,q⟫ ≤ a n) (x : Air D) :
    Flow v a (cut D .ab c x) := by
  induction x using hence
  exact flow_feed.mpr (.of_forall fun _ => Margin.of_on (CellCuts.on_proj ..) (h _))

lemma Flow.kill (h : Flow v a x) {c} (ne : ∀ n, ∀ q ∈ c n, a n < ⟪v,q⟫) :
    cut D .ab c x = 0 := by
  induction x using hence
  exact same ((flow_feed.mp h).mono fun _ k => k.tight (D.tight _) _ (ne _))


structure Window (D : Tube) where
  val : ℝ
  pos : 0 < val
  l : ℕ → Bar
  r : ℕ → Bar
  lt : Tendsto (fun n => (l n : ℝ)) D.f (𝓝 val)
  rt : Tendsto (fun n => (r n : ℝ)) D.f (𝓝 val)

namespace Window

variable (w : Window D)

abbrev lo := fun n => (w.l n : ℝ)
abbrev hi := fun n => (w.r n : ℝ)
abbrev cell := fun n => band D.v (w.l n) (w.r n)
abbrev mid := cut D .ab w.cell
abbrev left := cut D .ab (fun n => low D.v (w.l n))
abbrev right := cut D .ab (fun n => high D.v (w.l n) ⊓ high D.v (w.r n))

lemma sum (x) : w.mid x + w.right x + w.left x = x := by
  induction x using hence with | _ f =>
  refine same (.of_forall fun n => ?_)
  dsimp [cell,band]
  rw [← CellCuts.proj_proj,← CellCuts.proj_proj,← map_add,split,add_comm,split]

lemma left_flow (x) : Flow D.v w.lo (w.left x) :=
  .of_cut (fun _ _ h => (mem_low.mp h).le) x

lemma right_flow (x) : Flow (-D.v) (-w.hi) (w.right x) :=
  .of_cut (fun _ _ h => by rw [inner_neg_left]; exact neg_le_neg (mem_high.mp h.2).le) x

lemma lower (x) : Flow (-D.v) (-w.lo) (w.mid x) :=
  .of_cut (fun _ _ h => by rw [inner_neg_left]; exact neg_le_neg (mem_band.mp h).1.le) x

lemma upper (x) : Flow D.v w.hi (w.mid x) :=
  .of_cut (fun _ _ h => (mem_band.mp h).2.le) x


lemma keep (l : Flow (-D.v) (-w.lo) x) (r : Flow D.v w.hi x) : w.mid x = x := by
  have a : w.left x = 0 := l.kill fun _ _ h => by
    rw [inner_neg_left]; exact neg_lt_neg (mem_low.mp h)
  have b : w.right x = 0 := r.kill fun _ _ h => mem_high.mp h.2
  simpa [a,b] using w.sum x

lemma kill_left (h : Flow D.v w.lo x) : w.mid x = 0 :=
  h.kill fun _ _ e => (mem_band.mp e).1

lemma kill_right (h : Flow (-D.v) (-w.hi) x) : w.mid x = 0 :=
  h.kill fun _ _ e => by rw [inner_neg_left]; exact neg_lt_neg (mem_band.mp e).2

def spot : Spot D where
  val := w.val
  pos := w.pos
  cell := w.cell
  land x := ⟨(w.upper x).bound w.rt,(w.lower x).bound w.lt.neg⟩
  common i := by
    ext x; induction x using hence
    exact same (.of_forall fun _ => by dsimp [cell]; rw [D.shared_band i])

section

variable {p : ℕ}

def scale (hp : 0 < p) (z : Bar) : Bar :=
  ⟨p • z.r,by rw [nsmul_eq_mul]; exact mul_ne_zero (by positivity) z.ne⟩

def dilate (hp : 0 < p) : Window D where
  val := p * w.val
  pos := mul_pos (by positivity) w.pos
  l n := scale hp (w.l n)
  r n := scale hp (w.r n)
  lt := by simp only [scale,nsmul_eq_mul]; exact w.lt.const_mul _
  rt := by simp only [scale,nsmul_eq_mul]; exact w.rt.const_mul _


lemma kept_pow (hp : 0 < p) (x) : (w.dilate hp).mid ((w.mid x)^p) = (w.mid x)^p := by
  have h := (w.lower x).pow p
  rw [smul_neg] at h
  exact (w.dilate hp).keep h ((w.upper x).pow p)

end

end Window

lemma Spot.enclose (d : Spot D) (x : Air D) :
    ∃ w : Window D, d.op (w.mid x) = d.op x := by
  classical
  obtain ⟨a,-,l,at'⟩ := exists_seq_strictMono_tendsto d.val
  obtain ⟨b,-,r,bt⟩ := exists_seq_strictAnti_tendsto d.val
  choose A u v using fun n => Bar.between (l n)
  choose B s t using fun n => Bar.between (r n)
  have L := tendsto_of_tendsto_of_tendsto_of_le_of_le at' tendsto_const_nhds
    (fun n => (u n).le) (fun n => (v n).le)
  have R := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds bt
    (fun n => (s n).le) (fun n => (t n).le)
  induction x using hence with | _ f =>
  let p n k := D.ax.proj (d.cell n) (D.bandCut (A k) (B k) (f n)) = D.ax.proj (d.cell n) (f n)
  have h (k) : ∀ᶠ n in D.f, p n k :=
    Germ.coe_eq.mp (Tape.slice_spot d (feed f) (v k) (s k))
  let g n := Nat.findGreatest (p n) n
  have ht : Tendsto g D.f atTop := by
    refine tendsto_atTop.2 fun k => ?_
    filter_upwards [h k,(eventually_ge_atTop k).filter_mono D.free] with n hn ge
    exact Nat.le_findGreatest ge hn
  refine ⟨⟨d.val,d.pos,A ∘ g,B ∘ g,L.comp ht,R.comp ht⟩,same ?_⟩
  exact (h 0).mono fun n hn => Nat.findGreatest_spec (Nat.zero_le n) hn

end Film

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
