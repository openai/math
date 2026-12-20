module
public import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.Pair
public import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.Piece

/-! # Two-sided mask bounds and payment -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Dusk
open OAI.NumberTheory.RankCircuits Chip Bose Filter Topology MeasureTheory Momentum Spectrum Virtual
open Real (exp)
open scoped Classical RealInnerProductSpace

variable {S : Scene} {p : Nat.Primes} {A : Type}
  [CommRing A] [Algebra (Cp p) A]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {u : Store S p A}
variable {r : S.Site} {T : Scene}

variable {F : Frame S} {x : F.M}


namespace Sat
variable (s : Sat u) (v : View F x r)

def masks (d : Duo S.Site) (z : s.R) : s.Bills :=
  fun i => mask p d.tool (s.get i z)

variable {s} {z : s.R}
variable {a b : ℝ} {w : F.M} {m : (v.model s).A}

/-- Pay for a symmetric tent mask via cell valuation tests. -/
lemma spend_tent (h : s.Reads v.place z m)
    (ha : 0 < a) (hb : a ≤ b) (hw : w ≠ 0) (ints : ‖m‖ ≤ 1)
    (tests : ∀ V, Away V → ∀ d : ℝ, 0 < d →
      (∀ q ∈ V, d ≤ min (-a + ⟪w,q⟫) (b - ⟪w,q⟫)) →
      ‖(v.model s).act.e v.base V m‖ ≤ exp (-d))
    (duo : Duo S.Site)
    (lo : duo.lo = ⟨F.site (x+w),-a⟩)
    (hi : duo.hi = ⟨F.site (x-w),b⟩) :
    s.Spends (s.masks duo z) 0 := by
  let f : Fence F.M := ⟨w,(a+b)/2,hw⟩
  have pos : 0 < f.b := by dsimp [f]; linarith
  have top := h.piece v
  obtain ⟨l,t,e,hl,ht,_,_,kl,kt⟩ := top.cut f (fun _ => pos.ne') top.eval.capture

  have pl : s.Spends (s.taps duo.right l) 0 := by
    rw [show duo.right = flat (F.site (x+w)) (-a) from funext fun _ => lo]
    have yl := hl.eval.steep (frame_isChart F) kl zero_le_one
    rw [one_smul] at yl
    refine hl.spend (fun _ => neg_lt_zero.mpr ha) yl (by simpa [f]) ints
      (fun V sub away d hd hd' => tests V away d hd fun q hq => ?_) ((b-a)/2) ?_
    · have hq' : ⟪w,q⟫ < (a+b)/2 := (sub hq).2
      have g := hd' q hq
      rw [add_sub_cancel_left] at g
      exact le_min g (by linarith)
    · intro q hq
      have hq' : ⟪w,q⟫ < (a+b)/2 := hq.2
      rw [add_sub_cancel_left]; linarith
  have pt : s.Spends (s.taps duo.left t) 0 := by
    rw [show duo.left = flat (F.site (x-w)) b from funext fun _ => hi]
    have yt : s.Eval (F.site (x-w)) t := by
      simpa [f,sub_eq_add_neg] using ht.eval.steep (frame_isChart F) kt zero_le_one
    have g (q) (hq : q ∈ Set.univ ∩ f.flip.side) : (a+b)/2 < ⟪w,q⟫ := by
      have : ⟪-w,q⟫ < -((a+b)/2) := hq.2
      rwa [inner_neg_left, neg_lt_neg_iff] at this
    refine ht.spend ?_ yt (by simpa) ints
      (fun V sub away d hd hd' => tests V away d hd fun q hq => ?_) ((b-a)/2) ?_
    · intro hz
      have := g 0 hz; rw [inner_zero_right] at this; linarith
    · have h := hd' q hq
      rw [sub_sub_cancel_left, inner_neg_left] at h
      exact le_min (by linarith [g _ (sub hq)]) h
    · intro q hq
      rw [sub_sub_cancel_left, inner_neg_left]; linarith [g q hq]
  rw [← add_zero (0:ℝ)]
  refine (pt.add pl).weaken (.of_forall fun i => ?_)
  rw [masks,taps,taps,e,map_add,add_comm (s.get i l), ← duo.pieces_taps]
  exact mask_le ..


variable (s)

/-- Pay a tent mask on a signal in the base store. -/
lemma free_tent {z : u.B} (h : s.Reads v.place (s.of z) m)
    (ha : 0 < a) (hb : a ≤ b) (hw : w ≠ 0) (ints : ‖m‖ ≤ 1)
    (tests : ∀ V, Away V → ∀ d : ℝ, 0 < d →
      (∀ q ∈ V, d ≤ min (-a + ⟪w,q⟫) (b - ⟪w,q⟫)) →
      ‖(v.model s).act.e v.base V m‖ ≤ exp (-d))
    (duo : Duo S.Site)
    (lo : duo.lo = ⟨F.site (x+w),-a⟩)
    (hi : duo.hi = ⟨F.site (x-w),b⟩) :
    Free (mask p duo.tool z) u.r := by
  have h := spend_tent v h ha hb hw ints tests duo lo hi
  unfold masks at h
  simp only [s.get_of, ← issue_mask] at h
  simpa [Free] using h.descend


variable {s}

/-- In a witnessed split of an integral input, both pieces
are center-evaluable and integral. -/
lemma Reads.tent_int (h : s.Reads v.place z m)
    (ha : 0 < a) (hb : a ≤ b) (hw : w ≠ 0) (ints : ‖m‖ ≤ 1)
    {l t} (e : z = t + l)
    (hi : s.Tapped (flat (F.site (x-w)) b) t)
    (lo : s.Tapped (flat (F.site (x+w)) (-a)) l) :
    ∃ n, s.Reads v.place t n ∧ s.Reads v.place l (m-n) ∧ ‖n‖ ≤ 1 := by
  have eval : s.Eval (F.site x) (l+t) := by
    rw [add_comm, ← e,v.here]; exact h.eval
  have et := (eval.both (d:=w) zero_lt_one zero_lt_one
    (by simpa using lo.eval) (by simpa [sub_eq_add_neg] using hi.eval)).2
  rw [v.here] at et
  let n := s.dense v.place (s.den r t)
  have rt : s.Reads v.place t n := ⟨et,rfl⟩
  have rl : s.Reads v.place l (m-n) := by rw [← add_sub_cancel_left t l, ← e]; exact h.sub rt
  refine ⟨n,rt,rl,?_⟩
  have cut : IsCut Set.univ w a := ⟨.univ,hw,fun _ => ha.ne'⟩
  rw [← (v.model s).act.univ v.base n, ← Action.cut _ v.base cut]
  refine (IsUltrametricDist.norm_add_le_max ..).trans (max_le ?_ ?_)
  · rw [show (1:ℝ) = exp (-0) by simp]
    refine rt.tap_proj v cut.left hi (fun q hq => ?_)
    have : ⟪w,q⟫ < a := hq.2
    rw [sub_sub_cancel_left,inner_neg_left]; linarith
  · rw [← sub_sub_cancel m n,map_sub, sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max ..).trans (max_le
      (((v.model s).contraction v.base cut.flip.left m).trans ints) ?_)
    rw [norm_neg,show (1:ℝ) = exp (-0) by simp]
    refine rl.tap_proj v cut.flip.left lo (fun q hq => ?_)
    have : ⟪-w,q⟫ < -a := hq.2
    rw [inner_neg_left] at this
    rw [add_sub_cancel_left]; linarith
