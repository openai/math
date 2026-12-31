module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Mound
import OAI.NumberTheory.Langlands.BlochKato.SR.Realign
import OAI.NumberTheory.Langlands.BlochKato.SR.Echo

/-!
# Limit of straightened gauges
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Cal EN Lab _root_.Filter _root_.MeasureTheory
open scoped Topology

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n m : ℕ} {B : Movie K n m} {S : Roll K} {T : Screen B S} {a : T.R}

namespace Arena.Mound
variable {A : Arena T} {r : Root A.toVenue} (h : A.Mound r)
include h
variable {x y : A.g.X a} {u v : ∀ i, T.W i a}

lemma limit {f : ∀ i, T.W i a → ℝ} {c : T.I → ℝ} {C M}
    (lip : ∀ i x y, |f i x - f i y| ≤ M * dist x y)
    (hc : Tendsto c T.U.f (𝓝 C))
    (cap : ∀ i, |f i (r.seat i a)| ≤ c i)
    (hx : A.Sees x u) :
    Tendsto (fun i => f i (u i)) T.U.f (𝓝 (limUnder T.U.f fun i => f i (A.rep i x))) := by
  have b := ((h.dist_tendsto (h.sees x) (h.seat a)).const_mul M).add hc
  have t := limit_of_bounds (w := fun i => f i (A.rep i x)) b.neg b
    (Eventually.of_forall fun i => abs_le.mp
      ((sub_le_iff_le_add.mp (abs_sub_abs_le_abs_sub _ _)).trans (add_le_add (lip ..) (cap _))))
  apply t.congr_dist
  have d := (h.dist_tendsto (h.sees x) hx).const_mul M
  rw [dist_self,mul_zero] at d
  exact squeeze_zero (fun i => dist_nonneg) (fun i => lip ..) d

lemma meter {f : ∀ i, T.W i a → ℝ → ℝ} {c z : T.I → ℝ} {C}
    (lip : ∀ i x y t s, (f i x t - f i y s)^2 ≤ dist x y ^ 2 + (t-s)^2)
    (hc : Tendsto c T.U.f (𝓝 C))
    (cap : ∀ i, |f i (r.seat i a) 0 - z i| ≤ c i)
    (t) (hx : A.Sees x u) :
    Tendsto (fun i => f i (u i) t - z i) T.U.f
      (𝓝 (limUnder T.U.f fun i => f i (A.rep i x) t - z i)) := by
  refine h.limit (f := fun i y => f i y t - z i) (M := 1) ?_ (hc.const_add |t|) ?_ hx
  · intro i x y
    rw [sub_sub_sub_cancel_right,one_mul]
    exact le_of_sq_le_sq (by simpa using lip i x y t t) dist_nonneg
  · intro i
    refine (abs_sub_le _ _ _).trans (add_le_add ?_ (cap i))
    rw [← sq_le_sq]
    simpa using lip i (r.seat i a) (r.seat i a) t 0

variable (o : Bool)

lemma call_sq (i) (x y : T.W i a) (t s) :
    (A.call o i x t - A.call o i y s)^2 ≤ dist x y ^ 2 + (t-s)^2 :=
  h.good.gauge_sq ..

lemma call (t) (hx : A.Sees x u) :
    Tendsto (fun i => A.call o i (u i) t - A.call o i (r.seat i a) 0) T.U.f
      (𝓝 (A.J o x t)) := by
  let z i := A.call o i (r.seat i a) 0
  let L (x : A.g.X a) s := limUnder T.U.f fun i => A.call o i (A.rep i x) s - z i
  have d s {x : A.g.X a} {u} (hx : A.Sees x u) :
      Tendsto (fun i => A.call o i (u i) s - z i) T.U.f (𝓝 (L x s)) :=
    h.meter (h.call_sq o) (C := 0) tendsto_const_nhds (fun i => by simp [z]) s hx
  have zero : L (A.g.o a) 0 = 0 := tendsto_nhds_unique (d 0 (h.seat a)) (by simp [z])
  have b s (x : A.g.X a) :
      Tendsto (fun i => A.stakeJ o i (A.rep i x) s - z i) T.U.f (𝓝 (L x s)) := by
    simpa using (h.good.bulb_call o s (fun i => A.rep i x)).add (d s (h.sees x))
  rw [show A.J o x t = L x t from Tendsto.limUnder_eq (by
    simpa [zero] using (b t x).sub (b 0 (A.g.o a)))]
  exact d t hx

lemma zero_J (a : T.R) : A.J o (A.g.o a) 0 = 0 :=
  tendsto_nhds_unique (h.call o 0 (h.seat a)) (by simp)

lemma calls (t s) (hx : A.Sees x u) (hy : A.Sees y v) :
    Tendsto (fun i => A.call o i (u i) t - A.call o i (v i) s) T.U.f
      (𝓝 (A.J o x t - A.J o y s)) := by
  simpa using (h.call o t hx).sub (h.call o s hy)

lemma stakes (x y : A.g.X a) (t s) :
    Tendsto (fun i => A.stakeJ o i (A.rep i x) t - A.stakeJ o i (A.rep i y) s) T.U.f
      (𝓝 (A.J o x t - A.J o y s)) := by
  have d := ((h.good.bulb_call o t (fun i => A.rep i x)).add
    (h.calls o t s (h.sees x) (h.sees y))).sub
    (h.good.bulb_call o s (fun i => A.rep i y))
  simpa using d

lemma sq_J (x y : A.g.X a) (t s) :
    (A.J o x t - A.J o y s)^2 ≤ dist x y ^ 2 + (t-s)^2 :=
  le_of_tendsto_of_tendsto'
    ((h.calls o t s (h.sees x) (h.sees y)).pow 2)
    (((h.tracks a x y).pow 2).add_const _) (fun _ => h.call_sq ..)

lemma gain (x : A.g.X a) (s) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ A.gain o x s (s+t) := by
  have l : A.J o x s - A.J o x (s+t) ≤ t :=
    le_of_sq_le_sq (by simpa using h.sq_J o x x s (s+t)) ht
  unfold Arena.gain
  linarith

lemma bass (x : A.g.X a) :
    A.bass o x = ∑ j ∈ Finset.range (A.s.K+1),
      stakeW A.s.C j * (A.J o x (radii j) - A.J o (A.g.o a) (radii j)) := by
  apply Tendsto.limUnder_eq
  simp only [Venue.bass, ← Finset.sum_sub_distrib, ← mul_sub]
  exact tendsto_finsetSum _ fun _ _ => (h.stakes ..).const_mul _

lemma correction (hx : A.Sees x u) :
    Tendsto (fun i => r.note o i (u i) - r.face o i (u i)) T.U.f (𝓝 (A.bass o x)) := by
  rw [h.bass]
  simp only [r.note_face, add_sub_cancel_left]
  exact tendsto_finsetSum _ fun _ _ => (h.calls _ _ _ hx (h.seat a)).const_mul _

omit h in
lemma seat_note (a : T.R) :
    Tendsto (fun i => r.note o i (r.seat i a)) T.U.f (𝓝 0) := by
  simpa [r.note_face] using (r.seat_face o a).2

lemma nil_J (t) (a : T.R) : A.J o (A.g.o a) t = A.J o (A.g.o T.nil) t :=
  tendsto_nhds_unique (h.call o t (h.seat a))
    (by simpa only [r.seat_call] using h.call o t (h.seat T.nil))

end Arena.Mound
end OAI.NumberTheory.Langlands.BlochKato.SR
