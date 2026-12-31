module

public import OAI.Geometry.PlaneColoring.Fan.CellRealization
public import OAI.Geometry.PlaneColoring.Fan.Schema.Test

/-! # Opposite tests -/

open OAI.Tactic

@[expose] public section
noncomputable section
namespace OAI.Geometry.PlaneColoring.Fan
open Set Filter _root_.Topology
open scoped InnerProductSpace

open FiniteModel Schema

variable {H : Cover} {l : Lot} {d : D}

lemma D.ok.shiftedGap (hd : d.ok l) (t : Bool) : (Schema.shiftedGap l d t).ok l := by
  cases t
  · exact hd.prev.gap
  · exact hd.gap

namespace Frame

variable (f : Frame H l) {x : ℂ} {a : Color} {t : Bool}

lemma shift_gap (hd : d.ok l) (t) :
    ∀ᶠ ε in 𝓝[>] 0, ∃ θ ∈ f.bin (shiftedGap l d t),
      ray θ = ray (shift (f.angle d) t ε + 3/2) := by
  cases t
  · have e := f.ray_nextAngle hd.prev
    rw [hd.next_prev] at e
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr (f.lt_nextAngle hd.prev))] with ε hε
    refine ⟨shift (f.nextAngle (d.prev l)) false ε + 3/2, ?_, ?_⟩
    · simp only [shiftedGap,Bool.false_eq_true,↓reduceIte,bin_gap,shift]
      constructor <;> linarith [hε.1,hε.2]
    · rw [ray_add_three_halves,ray_add_three_halves,ray_shift_congr e]
  · filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr (f.lt_nextAngle hd))] with ε hε
    refine ⟨_,?_,rfl⟩
    simp only [shiftedGap,↓reduceIte,bin_gap,shift]
    constructor <;> linarith [hε.1,hε.2]

lemma trial_gap (hd : d.ok l) (x t) :
    f.trial x d t ≤ wedge x (f.bin (shiftedGap l d t)) := by
  intro s hs
  apply mem_scan.mpr
  apply ((f.phase d.j).generic t).1
  filter_upwards [f.shift_gap hd t] with ε hε
  obtain ⟨θ,hθ,e⟩ := hε
  rw [← beam_congr_ray e]
  exact beam_le_wedge x hθ hs

lemma trial_half (x d t u) :
    f.trial x d t ≤ Cut.half x (f.angle d) u (t ^^ u) := by
  intro s hs
  apply mem_scan.mpr
  exact ((f.phase d.j).generic t).1 (Cut.half_shift hs)

lemma trial_transfer {k h} (hd : d.ok l) (hr : receives l d t k h) (x) :
    f.trial x d t ≤ f.patch x k h := by
  rcases hr with ⟨rfl,rfl⟩|⟨rfl,rfl|rfl|rfl⟩
  · rw [patch_whole]; exact f.trial_gap hd _ _
  · rw [patch_even]; exact (f.trial_half _ _ _ true).trans (Cut.half_le ..)
  · rw [patch_half]; cases t <;> exact f.trial_half _ _ _ _
  · rw [patch_half]; cases t <;> exact f.trial_half _ _ _ _

private lemma trial_generic (d t) {z : ℂ} (hz : ‖z‖ = 1) :
    ∀ᶠ ε in ((f.phase (D.j d)).ultra t : Filter ℝ),
      ⟪ray (shift (f.angle d) t ε + 3/2), z⟫_ℝ ≠ 0 := by
  obtain ⟨θ,rfl⟩ := exists_ray_eq hz
  apply ((f.phase d.j).generic t).1
  filter_upwards [ray_shift_eventually_ne (f.angle d) t (ray θ),
    ray_shift_eventually_ne (f.angle d) t (-ray θ)] with ε ne ne'
  intro e
  rcases Cover.parallel_of_orth hz e (inner_ray_quarter _) with eq|eq
  · rw [ray_add_three_halves,ray_add_three_halves] at eq
    exact ne (mul_right_cancel₀ Complex.I_ne_zero eq)
  · rw [ray_add_three_halves,ray_add_three_halves,← neg_mul] at eq
    exact ne' (mul_right_cancel₀ Complex.I_ne_zero eq)

private lemma trial_off (d t) {y : ℂ} (hd : dist x y = 1) :
    ∀ᶠ z in f.trial x d t, dist z y ≠ 1 := by
  apply mem_scan.mpr
  have hz : ‖y-x‖ = 1 := by rwa [← dist_eq_norm,dist_comm]
  filter_upwards [f.trial_generic d t hz] with ε he
  rcases he.lt_or_gt with lt|gt
  · exact (Cover.dist_farther hd lt).mono fun _ h => h.ne'
  · exact (Cover.dist_closer hd gt).mono fun _ h => h.ne

end Frame

lemma Meets.no_R [H.Good] {x y : ℂ} {p} {l : Filter ℂ} (h : Meets H l p)
    (hd : dist x y = 1) (hl : l ≤ 𝓝 x) (off : ∀ᶠ z in l, dist z y ≠ 1) :
    ¬ PairHas p (H.R y) := by
  rintro ⟨a,b,-,e,r⟩
  obtain ⟨z,hz,ne,eq⟩ := ((h.freq e).and_eventually
    (off.and ((r.probe ((dist_comm ..).trans hd)).filter_mono hl))).exists
  exact ne ((dist_comm ..).trans (eq hz))

namespace Frame

variable (f : Frame H l) {x : ℂ} {a : Color} {t : Bool}

lemma trial_no_O [H.Good] {p} (h : Meets H (f.trial x d t) p) :
    ¬ PairHas p (H.O x) := by
  rintro ⟨a,b,ne,e,-,-,y,hd,r⟩
  exact h.no_R hd ((scan_patch ..).tends.trans nhdsWithin_le_nhds)
    (f.trial_off d t hd) ⟨_,_,ne,e,r⟩

private lemma trial_seen (x d t) :
    ∀ᶠ ε in ((f.phase (D.j d)).ultra t : Filter ℝ), ∀ a,
      Seen H (f.trial x d t) a ↔ H.Tangent x a (shift (f.angle d) t ε + 3/2) := by
  apply eventually_all.mpr
  intro a
  have e : Seen H (f.trial x d t) a ↔ ∀ᶠ ε in ((f.phase d.j).ultra t : Filter ℝ),
      H.Tangent x a (shift (f.angle d) t ε + 3/2) := frequently_scan
  by_cases h : Seen H (f.trial x d t) a
  · exact (e.mp h).mono fun _ h' => iff_of_true h h'
  · exact (Ultrafilter.eventually_not.mpr (e.not.mp h)).mono fun _ h' => iff_of_false h h'

private lemma trial_opp (hd : d.ok l) (x t) :
    ∀ᶠ ε in ((f.phase d.j).ultra t : Filter ℝ), ∀ a,
      Seen H (f.trial x d.opp t) a ↔ H.Tangent x a (shift (f.angle d) t ε + 3/2 + 3) := by
  have hs := f.trial_seen x d.opp t
  rw [D.j_opp] at hs
  filter_upwards [hs] with ε h
  have e : ray (shift (f.angle d.opp) t ε + 3/2) = ray (shift (f.angle d) t ε + 3/2 + 3) := by
    rw [ray_add_three,ray_add_three_halves,ray_add_three_halves,
      ray_shift_neg (f.ray_angle_opp hd),neg_mul]
  exact fun a => (h a).trans ⟨fun t => t.congr e,fun t => t.congr e.symm⟩

lemma trial_not_tame (hd : d.ok l) (h : Seen H (f.trial x d t) a)
    (h' : Seen H (f.trial x d.opp t) a) :
    ¬ H.Tame x a := by
  rintro ⟨-,θ,hs⟩
  obtain ⟨ε,⟨t,t'⟩,ne⟩ := (((f.trial_seen x d t).and (f.trial_opp hd x t)).and
    (f.trial_generic d t (norm_ray θ))).exists
  have s := hs _ ((t _).mp h)
  have s' := hs _ ((t' _).mp h')
  rw [ray_add_three,inner_neg_right,neg_nonneg] at s'
  exact ne ((real_inner_comm ..).trans (le_antisymm s' s))

def Union (x : ℂ) (d : D) (t : Bool) (a : Color) :=
  Seen H (f.trial x d t) a ∨ Seen H (f.trial x d.opp t) a

def Resid (x : ℂ) (d : D) (t : Bool) (a : Color) :=
  a ∈ H.M x ∧ a ∉ f.sample x d t ∧ a ∉ f.sample x d.opp t

lemma union_realized (hd : d.ok l) (x t) :
    ∃ θ, ∀ a, f.Union x d t a ↔ H.Tangent x a θ ∨ H.Tangent x a (θ+3) := by
  obtain ⟨_,h,h'⟩ := ((f.trial_seen x d t).and (f.trial_opp hd x t)).exists
  exact ⟨_,fun _ => or_congr (h _) (h' _)⟩

lemma union_exact (hd : d.ok l) {p : Palette} (hc : p.card = 2)
    (eq : ∀ a, f.Union x d t a ↔ a ∈ p) :
    PairHas p (H.R x) := by
  obtain ⟨θ,h⟩ := f.union_realized hd x t
  obtain ⟨a,b,ne,rfl⟩ := Finset.card_eq_two.mp hc
  exact ⟨_,_,ne,rfl,ne,θ,fun c => by rw [← h,eq]; simp⟩

private lemma union_sample (hd : d.ok l) (h : f.Union x d t a) :
    a ∈ H.M x ∧ a ∉ f.sample x d t := by
  obtain ⟨ε,⟨r,w⟩,w'⟩ := (((f.reading x d t).and (f.trial_seen x d t)).and
    (f.trial_opp hd x t)).exists
  rcases h with h|h
  · have ht := (w _).mp h
    exact ⟨ht.mem,fun ha => r.dot_ne ha ht (inner_ray_quarter _)⟩
  · have ht := (w' _).mp h
    exact ⟨ht.mem,fun ha => r.dot_ne ha ht (by
      rw [ray_add_three,inner_neg_left,inner_ray_quarter,neg_zero])⟩

lemma residual (hd : d.ok l) (h : f.Union x d t a) : f.Resid x d t a := by
  have h' : f.Union x d.opp t a := by rw [Union,hd.opp_opp,or_comm]; exact h
  obtain ⟨m,n⟩ := f.union_sample hd h
  exact ⟨m,n,(f.union_sample hd.opp h').2⟩

lemma union_multi (hd : d.ok l) (hx : H.Hard x) (t a) :
    ∃ b, b ≠ a ∧ f.Union x d t b := by
  obtain ⟨θ,h⟩ := f.union_realized hd x t
  by_contra! hn
  have hi : H.R x a a := hx.r_eq_pair (t := θ) (fun c hc =>
    .inl (by_contra fun ne => hn c ne ((h c).mpr hc)))
  exact hi.1 rfl

lemma resid_pair [H.Good] (hd : d.ok l) (hx : H.Hard x) {p : Palette} (hc : p.card = 2)
    (hp : ∀ a, f.Resid x d t a → a ∈ p) :
    PairHas p (H.R x) := by
  obtain ⟨θ,h⟩ := f.union_realized hd x t
  obtain ⟨a,b,ne,rfl⟩ := Finset.card_eq_two.mp hc
  refine ⟨_,_,ne,rfl,hx.r_eq_pair (t := θ) (fun c tc => ?_)⟩
  simpa using hp c (f.residual hd ((h c).mpr tc))

end Frame
end OAI.Geometry.PlaneColoring.Fan
