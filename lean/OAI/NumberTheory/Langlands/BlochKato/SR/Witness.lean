module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Shots
import OAI.NumberTheory.Langlands.BlochKato.SR.Recur
import OAI.NumberTheory.Langlands.BlochKato.SR.Ports.Gather
import OAI.NumberTheory.Langlands.BlochKato.SR.Wake.Kick

/-!
# SR §47: witness

Recurrence gives separate witnesses for each axis, with an exponential loss
at the larger precision. Combine these by an implicit proximal step with
small weights, and upgrade the bounds via transfer. Then heat to pay for
a wider range of precisions.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.SR
open Real Filter
variable {ι : Type} [Fintype ι] [DecidableEq ι] {R : Spectrum ι}
variable {G : Ground} {p : Ports ι G} {k n K C : ℝ}

namespace Wake

inductive Bid where
| low | high | fromV | toV
deriving DecidableEq

open Bid

instance : Fintype Bid :=
  ⟨{low, high, fromV, toV}, by intro i; cases i <;> simp⟩

def picks (k n : ℝ) : Bid → Ports.Pick
  | low => ⟨t k n, s n - gap k n, 1⟩
  | high => ⟨u k n, s n, (exp n)⁻¹⟩
  | fromV => ⟨t k n, r n + 1, (exp n)⁻¹⟩
  | toV => ⟨t k n, r n, (exp n)⁻¹⟩

lemma valid (hk : 200 ≤ k) (hn : 0 ≤ n) (i : Bid) :
    (picks k n i).OK := by
  have ht : t k n ≤ 1 := exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) hn)
  have hu : u k n ≤ 1 := exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) hn)
  have he := inv_le_one_of_one_le₀ (one_le_exp hn)
  have hp : 0 ≤ (exp n)⁻¹ := by positivity
  cases i
  · exact ⟨tpos .., ht, zero_le_one, le_rfl⟩
  · exact ⟨upos .., hu, hp, he⟩
  · exact ⟨tpos .., ht, hp, he⟩
  · exact ⟨tpos .., ht, hp, he⟩

def src (p : Ports ι G) (k : ℝ) (y : ℝ → G.X) (n : ℝ) : Station p.D :=
  ⟨t k n, t k n, p.ax (y n) (s n - gap k n) (r n + 1), tpos .., tpos ..⟩

def dst (p : Ports ι G) (k : ℝ) (y : ℝ → G.X) (n : ℝ) : Station p.D :=
  ⟨u k n, t k n, p.ax (y n) (s n) (r n), upos .., tpos ..⟩

def Holds (p : Ports ι G) (k : ℝ) (y : ℝ → G.X) (C : ℝ) :=
  ∀ᶠ n in atTop, p.Gather (y n) (picks k n) C

variable {y : ℝ → G.X}

lemma bound_shift {a : ℝ} (h : -C ≤ (exp n)⁻¹ * a) : -(C * exp n) ≤ a := by
  rw [le_inv_mul_iff₀ (exp_pos _)] at h
  exact le_trans (by ring_nf; exact le_rfl) h

lemma Holds.low (h : Holds p k y C) :
    ∀ᶠ n in atTop, -C ≤ (src p k y n).h := by
  filter_upwards [h] with n hn
  have := hn.horiz Bid.low
  simpa [Ports.hPick,picks,src,Station.h,p.h_ax (tpos k n)] using this

variable [Nonempty ι]

lemma Holds.origin (h : Holds p k y C) {a b : ℝ → ℝ} (ha : Grows a 0) (hb : Grows b 0) :
    ∃ o, Grows (fun n => dist o (p.ax (y n) (a n) (b n))) 0 := by
  refine ⟨p.ax G.o 0 0, ?_⟩
  have near : Grows (fun n => dist (y n) G.o) 0 := by
    apply (Grows.c C).cover
    filter_upwards [h] with n hn
    rw [abs_of_nonneg dist_nonneg]
    exact hn.near
  apply Grows.of_sq
  refine ((near.sq.plus ((ha.sq.plus hb.sq).div_const 4)).mono (by simp)).congr ?_
  refine Eventually.of_forall fun n => ?_
  rw [dist_comm,p.ax_dist,sub_zero,sub_zero]

lemma Holds.kicked (h : Holds p k y C) (hk : 200 ≤ k) (hc : 0 ≤ C) :
    Kick k (src p k y) (dst p k y) := by
  have gs : Grows s 0 := Grows.arg.scale_left _
  have gr : Grows r 0 := by
    unfold r; simpa [neg_mul] using (Grows.arg.scale_left (-100)).minus (Grows.c 1)
  refine ⟨hk, ?_, ?_, fun _ => rfl, fun _ => rfl, ?_⟩
  · refine ⟨by linarith,le_rfl,h.origin (gs.minus (Grows.arg.scale_left _))
      (gr.plus (Grows.c 1)),Grows.e _,Grows.e _, ⟨C,?_⟩, ⟨C,?_⟩⟩
    · filter_upwards [eventually_ge_atTop 0, h.low] with n hn hl
      exact (neg_le_neg (le_mul_of_one_le_right hc (one_le_exp hn))).trans hl
    · filter_upwards [h] with n hn
      simp only [src,Station.v,p.v_ax (tpos k n)]
      exact bound_shift (hn.vert fromV)
  · refine ⟨by linarith,by linarith,h.origin gs gr,Grows.e _,Grows.e _,⟨C,?_⟩,⟨C,?_⟩⟩
    · filter_upwards [h] with n hn
      simp only [dst,Station.h,p.h_ax (upos k n)]
      exact bound_shift (hn.horiz high)
    · filter_upwards [h] with n hn
      simp only [dst,Station.v,p.v_ax (tpos k n)]
      exact bound_shift (hn.vert toV)
  · apply (((Grows.exp_arg.mul (Grows.exp_arg.scale C))).mono (by norm_num)).cover
    filter_upwards [h] with n hn
    rw [abs_of_nonneg (Station.S_nonneg _), ← inv_mul_le_iff₀ (exp_pos n),
      ← inv_mul_le_iff₀ (exp_pos n)]
    exact hn.both high toV

variable {A : Device R → Prop} {δ : ℝ}

lemma Holds.upgrade (h : Holds p k y C) (hk : 200 ≤ k) (hc : 0 ≤ C) (hK : 0 ≤ K)
    (hp : p.Prepared A k δ K) (cl : CompleteLayers A) :
    ∀ᶠ n in atTop, -C - 1 ≤ p.H (y n) (u k n) (s n) := by
  obtain ⟨L,hu,hl⟩ := hp.transfer
  obtain ⟨w,hw⟩ := cl _ L hu
  have hb : p.Bright K w := ⟨L,hl,hw⟩
  have := kick (y := y) (h.kicked hk hc) hK hb (fun _ => rfl) (fun _ => rfl)
  filter_upwards [h.low,this] with n hlow hup
  simpa only [dst,Station.h,p.h_ax (upos k n)] using sub_le_iff_le_add.mpr (hlow.trans hup)

section

variable {k : ℕ}

omit [Nonempty ι] in
lemma seeds (hk : 200 ≤ (k:ℝ)) (hd : 0 < δ) (hs : δ*k ≤ 1/100)
    (cl : CompleteLayers A) (hp : p.Prepared A k δ K) :
    ∃ B, ∀ᶠ n : ℝ in atTop, ∃ y, dist y G.o ≤ B ∧
      ∀ i, -1 ≤ p.hPick y (picks k n i) := by
  obtain ⟨B,hb⟩ := hp.recurrence_y (by linarith) hd hs cl
  refine ⟨B,?_⟩
  filter_upwards [hb,eventually_ge_atTop 0] with n h hn
  obtain ⟨y,hy,hlo,hhi⟩ := h
  have work {a b} (ha : t k n ≤ a) (hb : b ≤ -(100*n)) :
      -1 ≤ (exp n)⁻¹ * p.H y a b := by
    rw [le_inv_mul_iff₀ (exp_pos _),mul_neg_one]
    exact (hhi.trans (p.H_anti (tpos ..) y hb)).trans (p.H_mono (tpos ..) ha ..)
  refine ⟨y,hy,fun i => ?_⟩
  cases i
  · simp only [Ports.hPick,picks,one_mul]
    rw [show s n - gap k n = -(4*k*n) by unfold s gap; ring]
    exact hlo
  · exact work (exp_le_exp.mpr (by linarith)) (by simp only [picks,s]; linarith)
  · exact work le_rfl (by simp only [picks,r]; linarith)
  · exact work le_rfl (by simp only [picks,r]; linarith)

variable {g : Game ι} {goal : ℝ}

lemma holds (hk : 200 ≤ (k:ℝ)) (hd : 0 < δ) (hs : δ*k ≤ 1/100)
    (cl : CompleteLayers A) (h : g.Campaign A k δ K goal) :
    ∃ C, 0 ≤ C ∧ ∃ y, Holds g.p k y C ∧ Holds g.q k y C := by
  obtain ⟨B,hb⟩ := seeds hk hd hs cl h.left
  obtain ⟨D,hD⟩ := seeds hk hd hs cl h.right
  obtain ⟨C,hc,gather⟩ := g.p.gather (I := Bid) h.challenge.projection
    (le_max_left 0 (max B D))
  let : Nonempty g.G.X := ⟨g.G.o⟩
  let y n := Classical.epsilon fun x => g.p.Gather x (picks k n) C
  have left : Holds g.p k y C := by
    filter_upwards [hb,hD,eventually_ge_atTop 0] with n hx hz hn
    obtain ⟨x,hx,xx⟩ := hx
    obtain ⟨z,hz,zz⟩ := hz
    apply Classical.epsilon_spec (p := fun x => g.p.Gather x (picks k n) C)
    apply gather _ (valid hk hn)
    · exact ⟨x, (hx.trans (le_max_left ..)).trans (le_max_right ..), xx⟩
    · refine ⟨z, (hz.trans (le_max_right ..)).trans (le_max_right ..), fun i => ?_⟩
      rw [Ports.vPick,g.mirror.vert _ _ (valid hk hn i).pos]
      exact zz i
  refine ⟨C,hc,y,left,?_⟩
  filter_upwards [left,eventually_ge_atTop 0] with n hn hpos
  exact hn.mirror g.mirror (valid hk hpos)

lemma witness (hk : 200 ≤ (k:ℝ)) (hd : 0 < δ) (hs : δ*k ≤ 1/100) (hK : 0 ≤ K)
    (cl : CompleteLayers A) (h : g.Campaign A k δ K goal) :
    g.p.Witness k (1 + K*151) := by
  obtain ⟨C,hc,y,yp,yq⟩ := holds hk hd hs cl h
  apply Eventually.frequently
  filter_upwards [yp,yp.upgrade hk hc hK h.left cl,yq.upgrade hk hc hK h.right cl,
    eventually_ge_atTop (2*C+2)] with n hy hu hv hn
  obtain ⟨z,hz,gain⟩ := h.challenge.warming (y n) (s n) (show 0 ≤ 151*n by linarith)
    (upos k n)
  have htime : 2 * u k n ≤ exp (-(k*n/2)) := by
    calc
      _ ≤ exp 1 * u k n := by
        exact mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp (1:ℝ)]) (upos ..).le
      _ ≤ _ := by
        rw [u,← exp_add,exp_le_exp]
        have : 0 ≤ n := by linarith
        linear_combination (n / 2) * hk + hn + 2 * hc + 69 * this
  have pos := mul_pos two_pos (upos k n)
  refine ⟨z, by linarith [hy.near], ?_⟩
  rw [show s n + 2 * (151*n) = 2*n by unfold s; ring] at gain
  rw [← g.mirror.vert _ _ (upos ..)] at hv
  refine le_trans ?_ (((add_le_add hu hv).trans gain).trans
    (add_le_add (g.p.H_mono pos htime ..) (g.p.V_mono pos htime ..)))
  linarith [mul_nonneg hK (show 0 ≤ n by linarith)]

end
end Wake

public theorem findsWitness [Nonempty ι] (R : Spectrum ι) : FindsWitness R := by
  intro A cl K hk
  refine ⟨1 + K*151, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 200] with k high
  have high' : 200 ≤ (k:ℝ) := by exact_mod_cast high
  have pos : 0 < (k:ℝ) := by linarith
  refine ⟨1/100/k, by positivity, ?_⟩
  intro δ hd hs g goal h
  exact Wake.witness high' hd ((le_div_iff₀ pos).mp hs) hk.le cl h

end OAI.NumberTheory.Langlands.BlochKato.SR
