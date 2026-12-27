module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.Election.Concentrate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.Degree.Convolution

/-!
# Product call upper bound for generator tilts
-/

@[expose] public noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Filter Topology

namespace BSD.H.Bundles

open SharedCat

namespace Election

namespace Setup

variable (P : Setup) {X Y Z : P.R}

/-- A profile using generators. -/
def profileOf (p : Tilt (Req P X)) : P.Profile X :=
  p.via (fun i v ↦ v.get i)

theorem now_of (p : Tilt (Req P X)) (v : Ballot P) :
    P.now (P.profileOf p) v = p.via v.get :=
  Tilt.via_via ..

theorem later_of (p : Tilt (Req P X)) :
    P.later (P.profileOf p) = p.via Req.cut :=
  Tilt.via_via ..

theorem quiet_of (p : Tilt (Req P X)) : P.Quiet Set.univ (P.profileOf p) := by
  intro r hr
  rw [P.later_of] at hr
  obtain ⟨a,-,rfl⟩ := List.mem_map.mp hr
  exact P.free a.1.key

/-- Tilted degree by generators. -/
def tilt (x : P.Mark X) (p : Tilt (Req P X)) := (P.δ x).tilt (p.via Req.cut)

theorem post_of (x : P.Mark X) (p : Tilt (Req P X)) :
    P.post x (P.profileOf p) = P.tilt x p := by rw [post, P.later_of, tilt]

/-- Request with generator references. -/
def ask (x : P.Mark X) (p : Tilt (Req P X)) (s : ℝ) :=
  Req.form x (p.via Aim.direct) s

theorem ask_deg (x : P.Mark X) (p) (s) :
    (P.ask x p s).degree = P.tilt x p := by
  rw [ask, Req.form_degree, Tilt.via_via]; rfl

theorem ask_win (x : P.Mark X) (p) (s) :
    (P.tilt x p).Wins s (P.ask x p s).cut := by
  rw [← P.ask_deg x p s]; exact Req.wins _

theorem ask_ξ (x : P.Mark X) (p) (s) :
    (P.ask x p s).ξ = (P.tilt x p).call s := by
  rw [Req.ξ_eq, P.ask_deg]; rfl

theorem ask_call (x : P.Mark X) (p) (s) (v : Ballot P) :
    v.call (P.ask x p s) = v.t.call x (p.via v.get) s := by
  rw [Ballot.call, Ballot.q, ask, Req.form_refs, Tilt.via_via]
  rfl

/-- Combine two profiles. -/
def product (p : P.Profile X) (q : P.Profile Y) : P.Profile (X ⊗ Y) :=
  p.via (fun A v ↦ v.t.c.left Y (A v)) ++ q.via (fun A v ↦ v.t.c.right X (A v))

theorem pre_product (x : P.Mark X) (y : P.Mark Y) (p) (q) (v : Ballot P) :
    P.pre (P.mul x y) (P.product p q) v =
      (v.t.axis x (P.now p v) y).tilt ((P.now q v).via (v.t.c.right X)) := by
  rw [Trial.axis, Degree.tilt_tilt]
  simp only [pre, product, now, Tilt.via_append, Tilt.via_via]
  rfl

theorem later_product (p : P.Profile X) (q : P.Profile Y) :
    P.later (P.product p q) = (P.later p).via (P.cyl.left Y) ++
      (P.later q).via (P.cyl.right X) := by
  simp only [later, product, Tilt.via_append, Tilt.via_via, Function.comp_def,
    P.cut_left, P.cut_right]

theorem callLimit (x : P.Mark X) (p) :
    Degree.CallLimit P.u P.w (P.pre x p) (P.post x p) where
  nonneg := .of_forall (fun v ↦ v.t.wnn)
  mass := by
    rw [P.top_size]
    exact tendsto_const_nhds.congr fun v ↦ (v.t.scaled_top X).symm
  deg := (P.relax x p).tendsto_top
  call := P.call_lim x p

theorem conv_lim (x : P.Mark X) (p) (e : Degree (P.LC Y)) (s : ℝ) :
    Tendsto (fun v : Ballot P ↦ v.t.w * (P.pre x p v).conv e s) P.u
      (𝓝 ((P.post x p).conv e s)) := by
  simpa only [mul_one,w] using (P.callLimit x p).conv (Degree.CallLimit.const _ e) s

end Setup

namespace Scenario

variable {P : Setup} {B X : P.R} {b : P.Mark B} {p : P.Profile B}
    (S : Scenario b p) (x : P.Mark X) (q : Tilt (Req P X))

/-- Reoptimized (scaled) call on a bin. -/
def val (r : ℝ) (v : Ballot P) (j : S.Ix v) :=
  (S.ballot v j).t.call x (q.via (S.ballot v j).get) r

theorem bound (s : ℝ) (v : Ballot P) :
    v.t.w * (P.pre (P.mul b x) (P.product p (P.profileOf q)) v).call s ≤
      S.mix.mean (fun v j ↦ S.val x q (s - (S.d v).r j) v j) v := by
  rw [P.pre_product, P.now_of]
  refine ((S.d v).product x (q.via v.get) s).trans ?_
  simp only [Trial.Draw.outDeg, Tilt.via_via]
  exact le_rfl

/-- Positive part of the bin excess over the limit. -/
def loss (r : ℝ) (v : Ballot P) (j : S.Ix v) :=
  max (S.val x q r v j - (P.tilt x q).call r) 0

theorem loss_small (orth : P.Quiet Set.univ p) (r : ℝ) :
    S.mix.Small (S.loss x q r) := by
  have h := S.mix.overshoot_call S.ballot S.error (P.ask x q r)
    (fun k _ ↦ P.stable S orth k)
  simp only [P.ask_call, P.ask_ξ] at h
  exact h

theorem loss_uniform (ε : ℝ) (he : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ r t, dist r t < δ → ∀ v j,
      S.loss x q r v j ≤ ε + S.loss x q t v j := by
  have nn := P.nn X
  have h : 0 < 2 * P.m X + 1 := by positivity
  refine ⟨_,div_pos he h,fun r t hd v j ↦ ?_⟩
  have h₁ : S.val x q r v j - S.val x q t v j ≤ P.m X * dist r t :=
    (le_abs_self _).trans (Trial.call_dist ..)
  have h₂ : (P.tilt x q).call t - (P.tilt x q).call r ≤ P.m X * dist r t := by
    rw [← P.top_size, dist_comm]
    exact (le_abs_self _).trans ((P.tilt x q).call_lipschitz.dist_le_mul ..)
  refine max_le ?_ (add_nonneg he.le (le_max_right ..))
  apply le_trans _ (add_le_add le_rfl (le_max_left ..))
  linarith only [h₁, h₂, (lt_div_iff₀ h).mp hd, dist_nonneg (x := r) (y := t)]

theorem loss_moving (orth : P.Quiet Set.univ p) (bd : S.Bounded) (s : ℝ) :
    S.mix.Small (fun v j ↦ S.loss x q (s - (S.d v).r j) v j) := by
  obtain ⟨l,h,k⟩ := bd
  exact S.mix.small_moving (S.loss_small x q orth) (S.loss_uniform x q)
    (K := Set.Icc (s-h) (s-l)) isCompact_Icc (.of_forall fun v j ↦
      ⟨sub_le_sub_left (k v j).2 _, sub_le_sub_left (k v j).1 _⟩)

/-- Conditioning bounds the product call by the slope convolution.

The first tilt can use any orthogonal references; the second one
uses generators. -/
theorem upper (orth : P.Quiet Set.univ p) (bd : S.Bounded) (s : ℝ) :
    (P.post (P.mul b x) (P.product p (P.profileOf q))).call s ≤
      (P.post b p).conv (P.tilt x q) s := by
  have t := (S.loss_moving x q orth bd s).2.add (P.conv_lim b p (P.tilt x q) s)
  rw [zero_add] at t
  apply le_of_tendsto_of_tendsto' (P.call_lim ..) t
  intro v
  apply (S.bound x q s v).trans
  have k : S.mix.mean (fun v' j ↦ (P.tilt x q).call (s - (S.d v').r j)) v ≤
      v.t.w * (P.pre b p v).conv (P.tilt x q) s :=
    (S.d v).conv (P.tilt x q) s
  apply le_trans _ (add_le_add le_rfl k)
  rw [← S.mix.add]
  exact S.mix.mono _ _ v (fun _ ↦ sub_le_iff_le_add.mp (le_max_left ..))

end Scenario

namespace Setup

variable (P : Setup) {X Y : P.R}

theorem upper (x : P.Mark X) (y : P.Mark Y)
    (p : Tilt (Req P X)) (q : Tilt (Req P Y)) (s : ℝ) :
    ((P.δ (P.mul x y)).tilt ((p.via Req.cut).via (P.cyl.left Y) ++
      (q.via Req.cut).via (P.cyl.right X))).call s ≤
    (P.tilt x p).conv (P.tilt y q) s := by
  obtain ⟨S,bd,-⟩ := Scenario.exists_prefix x (P.profileOf p) s
  have h := S.upper y q (P.quiet_of p) bd s
  rwa [P.post_of, post, P.later_product, P.later_of, P.later_of] at h

end Setup
end Election
end BSD.H.Bundles

end OAI.NumberTheory.BirchSwinnertonDyer
