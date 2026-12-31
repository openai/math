module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.TerminalSpec
import OAI.MathematicalPhysics.NewtonianGravity.Three.RayCut.Ray
import OAI.MathematicalPhysics.NewtonianGravity.Three.Buffers
import OAI.MathematicalPhysics.NewtonianGravity.Three.Smooth
import OAI.MathematicalPhysics.NewtonianGravity.AnalyticBound
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.Deriv.Prod

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.Terminal

open Function Filter Set
open scoped Topology FastNormed FastBox FastCenter

noncomputable section

variable {D : Dim}

open Two Final

variable {t : Terminal D} {S : Setup D} {k : Knobs} {a : Access D.d} {n : ℕ} {s : Setting D}
variable {B : ℝ}

private abbrev P (D : Dim) := D.Weights × ℝ

private theorem phys (p : P D) (n : ℕ) : Slot.Phys (D.physical n p.1 p.2) :=
  ⟨inv_pos.mpr (scaleL.pos n), rfl⟩

/-! ## Phase monotonicity -/

private theorem monotone_of_regular {f : ℝ → ℝ} {a b : ℝ}
    (h : ∀ x ∈ uIcc a b, deriv f x ≠ 0) :
    StrictMonoOn f (uIcc a b) ∨ StrictAntiOn f (uIcc a b) := by
  have hc : ContinuousOn f (uIcc a b) :=
    fun _ hx => (differentiableAt_of_deriv_ne_zero (h _ hx)).continuousAt.continuousWithinAt
  refine hc.strictMonoOn_of_injOn_Icc' inf_le_sup ?_
  have hh {x y} (hx : x ∈ uIcc a b) (hy : y ∈ uIcc a b) (he : f x = f y) : y ≤ x := by
    by_contra! hxy
    have hs := Icc_subset_Icc hx.1 hy.2
    obtain ⟨c, hc', e⟩ := exists_deriv_eq_zero hxy (hc.mono hs) he
    exact h _ (hs (Ioo_subset_Icc_self hc')) e
  exact fun _ hx _ hy he => le_antisymm (hh hy hx he.symm) (hh hx hy he)

/-- Strict phase monotonicity on longitude intervals at fixed processor base
(and fixed orbit label). Positivity of τ holds eventually by the site specification. -/
public theorem phase_monotone {l r : ℝ} {p : D.Weights × ℝ} {b : D.Base} {o : OrbitLabel D.d}
    (ht : 0 < t.τ n) (hB : 0 < B)
    (h : ∀ θ ∈ uIcc l r, t.GoodAt S k a n s B (p, b, o, θ)) :
    let f := fun θ => (t.term a n s (p, b, o, θ)).2.2
    StrictMonoOn f (uIcc l r) ∨ StrictAntiOn f (uIcc l r) := by
  have hp := mul_pos (inv_pos.mpr hB) (show 0 < t.aperture k n from
    div_pos (pow_pos ht _) (Real.rpow_pos_of_pos (scaleL.pos n) _))
  exact monotone_of_regular fun θ hθ => abs_pos.mp (hp.trans_le (h θ hθ).phase.1)

/-! ## Auxiliary curve at fixed cut base

For turn θ, the cut base is yaw(θ) applied to the processor base, plus a
tiny error. Through any given terminal point, we keep the cut base fixed and
vary θ on an interval, solving uniquely for processor base by contraction
near the corresponding yaw of the original base. This uses analyticity and
smallness of the error on balls; the solve uses yaw(−θ) as an independent
bounded parameter in the contraction.

Along this curve the derivative into cut readings is nonzero; but everything
there is constant except phase. Thus phase is strictly monotone. This works
without requiring error bounds small compared to the phase aperture.
-/

section Curve

variable {E F : Type} [FastBox E] [FastBox F]

open scoped FastBoxCLM
open Metric

/-- Right side of the correction equation u = A f(z.1 + u, z.2). -/
private def fixMap (f : E × F → E)
    (p : ((E × F) × (E →L[ℝ] E)) × E) : E :=
  p.1.2 (f (p.1.1.1 + p.2, p.1.1.2))

private def corr (f : E × F → E) (q : (E × F) × (E →L[ℝ] E)) : E :=
  rootNear (fun v => v - fixMap f (q, v)) 0

private theorem fix_bound {f : E × F → E} {z} {A : E →L[ℝ] E}
    {r L M : ℝ} (hr : 0 < r) (hr' : r ≤ 1) (ha : ‖A‖ ≤ L) (hf : ABound r f z M) :
    ABound (r / 4) (fixMap f) ((z, A), 0) (2 * (1 + L) * M) := by
  let x := ((z, A), (0 : E))
  have h := ABound.sub_center (r := r / 4) (x := x)
  have hp : ABound (r / 4) (fun p => p.1.2) x (1 + L) := by
    apply ((h.fst.snd.add (ABound.const A)).mono (add_le_add (by linarith only [hr']) ha)).congr
    exact fun p _ => (sub_add_cancel p.1.2 A).symm
  apply hp.clm_apply
  refine hf.comp_lt (M := max (r / 4 + r / 4) (r / 4)) ?_ (by
    rw [max_lt_iff]; constructor <;> linarith only [hr])
  apply ((h.fst.fst.fst.add h.snd).prodMk h.fst.fst.snd).congr
  intro p _
  refine Prod.ext ?_ rfl
  change p.1.1.1 + p.2 - z.1 = (p.1.1.1 - z.1) + (p.2 - 0)
  rw [sub_zero, add_sub_right_comm]

private theorem correction {f : E × F → E} {z} {A : E →L[ℝ] E}
    {r L M : ℝ} (hr : 0 < r) (hr' : r ≤ 1) (ha : ‖A‖ ≤ L) (hf : ABound r f z M)
    (hs : 2 * (1 + L) * M < r / 8) :
    ‖corr f (z, A)‖ ≤ r ∧
      DifferentiableAt ℝ (corr f) (z, A) ∧
      (∀ᶠ q in 𝓝 (z, A), corr f q = q.2 (f (q.1.1 + corr f q, q.1.2))) ∧
      (∀ b, ‖f (b, z.2)‖ ≤ M → b = z.1 + A (f (b, z.2)) → b = z.1 + corr f (z, A)) := by
  have hr4 := div_pos hr (show (0 : ℝ) < 4 by norm_num)
  obtain ⟨h, hq⟩ := (fix_bound hr hr' ha hf).fixed hr4 (by linarith only [hs])
  refine ⟨(h.norm_le hr4).trans (by linarith only [hs, hr]), (h.analyticAt hr4).differentiableAt,
    eventually_of_mem (ball_mem_nhds _ hr4) (fun q h => (hq q h).1), ?_⟩
  intro b hfb hb
  conv_lhs => rw [hb]
  refine congrArg _ ((hq _ (mem_ball_self hr4)).2 _ ?_ ?_)
  · have hla : ‖A‖ ≤ 2 * (1 + L) := by linarith only [ha, norm_nonneg A]
    exact (A.le_of_opNorm_le_of_le hla hfb).trans_lt (by linarith only [hs, hr])
  · change A (f (b, z.2)) = A (f (z.1 + A (f (b, z.2)), z.2))
    rw [← hb]

private theorem interval_inj {f : E × F × ℝ → E × F × ℝ} {o : F} {w : E} {a b : ℝ}
    (ho : ∀ z, (f z).2.1 = z.2.1) (g : ℝ → E)
    (h : ∀ θ ∈ uIcc a b, RegularAt f (g θ, o, θ) ∧ DifferentiableAt ℝ g θ ∧
      ∀ᶠ t in 𝓝 θ, (f (g t, o, t)).1 = w)
    (he : f (g a, o, a) = f (g b, o, b)) : a = b := by
  let phase t := (f (g t, o, t)).2.2
  have hn (θ) (hθ : θ ∈ uIcc a b) : deriv phase θ ≠ 0 := by
    intro hz
    obtain ⟨hf, hg, heq⟩ := h θ hθ
    have hd := hg.hasDerivAt.prodMk ((hasDerivAt_const θ o).prodMk (hasDerivAt_id θ))
    have hu := hf.diff.hasFDerivAt.comp_hasDerivAt θ hd
    have hp : HasDerivAt phase 0 θ := hz ▸ hu.differentiableAt.snd.snd.hasDerivAt
    have hv := (hasDerivAt_const θ w).prodMk ((hasDerivAt_const θ o).prodMk hp)
    have hk := hu.unique (hv.congr_of_eventuallyEq (heq.mono fun t ht =>
      Prod.ext ht (Prod.ext (ho _) rfl)))
    have h0 := hf.inj (hk.trans (map_zero _).symm)
    exact one_ne_zero (congrArg (fun x => x.2.2) h0)
  have hp : phase a = phase b := congrArg (fun x => x.2.2) he
  rcases monotone_of_regular hn with hh | hh <;>
    exact hh.injOn left_mem_uIcc right_mem_uIcc hp

private theorem curve_inj {Y A : ℝ → E →L[ℝ] E} {L M r : ℝ}
    (hr : 0 < r) (hr' : r ≤ 1) (hs : 2 * (1 + L) * (M + M) < r / 8)
    (hay : ∀ θ x, A θ (Y θ x) = x) (hya : ∀ θ x, Y θ (A θ x) = x)
    (ha : ∀ θ, ‖A θ‖ ≤ L) (da : Differentiable ℝ A)
    {f : E × F × ℝ → E × F × ℝ} (ho : ∀ z, (f z).2.1 = z.2.1)
    {o : F} {x y : E} {a b : ℝ}
    (h : ∀ θ ∈ uIcc a b, ∀ v, dist v (A θ (Y a x)) ≤ r →
      ABound r (fun z => (f z).1 - Y z.2.2 z.1) (v, o, θ) M ∧ RegularAt f (v, o, θ))
    (hy : ‖(f (y, o, b)).1 - Y b y‖ ≤ M)
    (he : f (x, o, a) = f (y, o, b)) : a = b ∧ x = y := by
  let w := (f (x, o, a)).1
  let c θ := A θ (Y a x)
  let err z := (f z).1 - Y z.2.2 z.1
  have hx : ‖err (x, o, a)‖ ≤ M :=
    (h _ left_mem_uIcc x (by rw [hay, dist_self]; exact hr.le)).1.norm_le hr

  let F₀ z := err (x, o, a) - err z
  have eq (θ v) : v = c θ + A θ (F₀ (v, o, θ)) ↔ (f (v, o, θ)).1 = w := by
    have hi := (show LeftInverse (A θ) (Y θ) from hay θ).injective
    rw [← hi.eq_iff, map_add, hya]
    dsimp [c, F₀, err]
    rw [hya, ← add_sub_assoc, add_sub_cancel, sub_sub_eq_add_sub, eq_sub_iff_add_eq, add_comm]
    exact add_right_cancel_iff

  let q θ := ((c θ, o, θ), A θ)
  let g θ := c θ + corr F₀ (q θ)
  have sol (θ) (hθ : θ ∈ uIcc a b) :=
    correction (f := F₀) hr hr' (ha θ)
      (((ABound.const (err (x, o, a))).mono hx).sub (h θ hθ _ ((dist_self _).le.trans hr.le)).1)
      hs

  have endpoint (θ) (hθ : θ ∈ uIcc a b) (v) (hv : ‖err (v, o, θ)‖ ≤ M)
      (hw : (f (v, o, θ)).1 = w) : v = g θ :=
    (sol θ hθ).2.2.2 _ ((norm_sub_le _ _).trans (add_le_add hx hv)) ((eq θ v).mpr hw)
  have hx' := endpoint a left_mem_uIcc x hx rfl
  have hy' := endpoint b right_mem_uIcc y hy (congrArg Prod.fst he.symm)

  have he' : f (g a, o, a) = f (g b, o, b) := by rw [← hx', ← hy', he]
  have hab : a = b := by
    refine interval_inj (w := w) ho g ?_ he'
    intro θ hθ
    obtain ⟨hsmall, d, near, _⟩ := sol θ hθ
    have hdist : dist (g θ) (c θ) ≤ r := by simpa [g] using hsmall
    have dc : DifferentiableAt ℝ c θ := (da θ).clm_apply (differentiableAt_const _)
    have dq : DifferentiableAt ℝ q θ :=
      (dc.prodMk ((differentiableAt_const _).prodMk differentiableAt_id)).prodMk (da θ)
    refine ⟨(h θ hθ _ hdist).2, dc.add (d.comp (f := q) θ dq), ?_⟩
    exact (dq.continuousAt.eventually near).mono fun t ht =>
      (eq t (g t)).mp (congrArg (c t + ·) ht)
  exact ⟨hab, hx'.trans ((congrArg g hab).trans hy'.symm)⟩

private theorem freeze {G : Type} [FastBox G] {f : E × F → G} {r M : ℝ} {x y}
    (h : ABound r f (x, y) M) (hr : 0 < r) : ABound r (fun z => f (x, z)) y M := by
  refine h.comp ?_ hr
  exact ((ABound.const (x - x)).prodMk ABound.sub_center).mono
    (max_le (by simpa using hr.le) le_rfl)

end Curve

/-! ## Comparing representatives

By uniqueness on the ray chart, two points yielding the same cut state must
differ at most by deck on the cut readings. We now show they differ at most
by deck / full turns even on the processor side. Namely:

* At equal orbit we can shift the second point by full turns to lie in a
  common buffered longitude interval with the first point (`Overlap`).
* Then deck-transform if needed so the readings agree exactly.
* Now we are in the situation of `curve_inj` (`Comparison.compare`): a
  whole curve joining the inputs, giving equal phase only if they coincide.

The comparison uses a larger compact environment for the estimates and solves,
allowing arbitrary yaw and a buffer.
-/

private abbrev radius (k : Knobs) (n : ℕ) : ℝ := scaleL n ^ (-8 * k.A)
private abbrev error (k : Knobs) (n : ℕ) : ℝ := scaleL n ^ (-1 + 100 * k.A)
private abbrev width (k : Knobs) (n : ℕ) : ℝ := scaleL n ^ (-6.99 * k.A)

private theorem radius_pos : 0 < radius k n :=
  Real.rpow_pos_of_pos (scaleL.pos n) _

private structure Comparison (t : Terminal D) (S : Setup D) (k : Knobs) (a : Access D.d)
    (n : ℕ) (s : Setting D) (K K' : D.Env) (B : ℝ) (J) : Prop where
  overlap : t.Overlap S k a n s K
  loc : t.Local S k a n s B J (t.buffer S k a n s K')
  sec : ∀ x ∈ t.buffer S k a n s K', t.SectionAt S k a n s K' x
  radius_le : radius k n ≤ 1
  small : ∃ L, (∀ θ, ‖D.yaw θ‖ ≤ L) ∧
    2 * (1 + L) * (error k n + error k n) < radius k n / 8
  move {w e b} : S.Near t.j K n (1 * width k n) w e b →
    ∀ θ b', dist b' (D.yaw θ b) ≤ radius k n →
      S.Near t.j K' n (4 * width k n) w e b'

private def deckPair {F : Type} (r : D.Base × F) := (D.deckBase r.1, r.2)

private theorem deckPair_involutive {F : Type} : Involutive (deckPair (D := D) (F := F)) :=
  fun _ => Prod.ext (D.deckBase_involutive _) rfl

private def ModDeck {F : Type} (r s : D.Base × F) : Prop := s = r ∨ s = deckPair r

private theorem ModDeck.trans {F : Type} {r s u : D.Base × F}
    (h : ModDeck r s) (h' : ModDeck s u) : ModDeck r u := by
  rcases h' with rfl | rfl
  · exact h
  · rcases h with rfl | rfl
    · exact .inr rfl
    · exact .inl (deckPair_involutive _)

private theorem ModDeck.snd {F : Type} {r s : D.Base × F} (h : ModDeck r s) :
    s.2 = r.2 := by rcases h with rfl | rfl <;> rfl

namespace Comparison

variable {K K' : D.Env} {J}
variable (c : Comparison t S k a n s K K' B J)
include c

private theorem move_yaw {x X'} (hx : t.Point S k a n s K x X')
    {ℓ H} (hb : t.Window k a n s 0.75 4 ℓ H) (θ : ℝ) :
    (x.1, D.yaw θ x.2.1, ℓ) ∈ t.buffer S k a n s K' :=
  ⟨H, hx.config, hx.axis, c.move hx.near θ _ ((dist_self _).le.trans radius_pos.le), hb⟩

private theorem move_label {x X'} (hx : t.Point S k a n s K x X')
    {ℓ H} (hb : t.Window k a n s 0.75 4 ℓ H) :
    (x.1, x.2.1, ℓ) ∈ t.buffer S k a n s K' := by
  have := c.move_yaw hx hb 0
  rw [D.yaw_zero] at this
  exact this

private theorem incl : t.dom S k a n s K ⊆ t.buffer S k a n s K' := by
  rintro x ⟨H, hx⟩
  obtain ⟨_, hb⟩ := c.overlap _ _ _ _ hx hx rfl
  exact c.move_label hx (hb _ left_mem_uIcc)

variable {p : P D} {x y : D.Base} {o : OrbitLabel D.d} {α β : ℝ} {X' Y' : Rn D.d}

private theorem compare (hx : t.Point S k a n s K (p, x, o, α) X')
    (hy : (p, y, o, β) ∈ t.buffer S k a n s K')
    (hb : ∀ θ ∈ uIcc α β, t.Window k a n s 0.75 4 (o, θ) X')
    (he : t.reading a n s p (x, o, α) = t.reading a n s p (y, o, β)) :
    α = β ∧ x = y := by
  obtain ⟨L, hL, hs⟩ := c.small
  refine curve_inj (f := t.reading a n s p) radius_pos c.radius_le hs
    (A := fun θ => D.yaw (-θ)) D.yaw_neg_yaw D.yaw_yaw_neg (fun _ => hL _) ?_
    (fun _ => rfl) ?_ ((c.loc.point _ hy).base.norm_le radius_pos) he
  · intro θ
    exact (D.analyticAt_yaw (-θ)).differentiableAt.comp θ differentiableAt_id.neg
  · intro θ hθ v hv
    rw [← D.yaw_add] at hv
    have h : (p, v, o, θ) ∈ t.buffer S k a n s K' :=
      ⟨X', hx.config, hx.axis, c.move hx.near _ _ hv, hb θ hθ⟩
    exact ⟨freeze (c.loc.point _ h).base radius_pos, (c.sec _ h).regular⟩

private theorem shift_reading (hy : (p, y, o, β) ∈ t.buffer S k a n s K') (m : ℤ) :
    ModDeck (t.reading a n s p (y, o, β)) (t.reading a n s p (y, o, β + laps m)) ∧
      t.box a n s (p, y, o, β) = t.box a n s (p, y, o, β + laps m) := by
  have h := c.loc.laps m _ hy
  dsimp only [shift] at h
  unfold reading cut box
  rw [h]
  unfold laps
  rcases D.yaw_two_pi_mul_int m with e | e <;> rw [e]
  · exact ⟨.inl rfl, rfl⟩
  · exact ⟨.inr rfl, rfl⟩

private theorem deckPair_reading (hy : (p, y, o, β) ∈ t.buffer S k a n s K')
    (hy' : (p, D.deckBase y, o, β) ∈ t.buffer S k a n s K') :
    t.reading a n s p (D.deckBase y, o, β) = deckPair (t.reading a n s p (y, o, β)) ∧
      t.box a n s (p, D.deckBase y, o, β) = deckPair (t.box a n s (p, y, o, β)) := by
  have h := c.loc.equivariant D.deck D.deck_diag _ hy
  simp only [Dim.Symmetry.coords, D.deck_energy, one_mul, D.deck_base, Prod.mk.eta] at h
  unfold reading cut box
  rw [h hy']
  exact ⟨rfl, rfl⟩

private theorem compare_mod (hx : t.Point S k a n s K (p, x, o, α) X')
    (hy : (p, y, o, β) ∈ t.buffer S k a n s K')
    (hy' : (p, D.deckBase y, o, β) ∈ t.buffer S k a n s K')
    (hb : ∀ θ ∈ uIcc α β, t.Window k a n s 0.75 4 (o, θ) X')
    (he : ModDeck (t.reading a n s p (x, o, α)) (t.reading a n s p (y, o, β))) :
    α = β ∧ ModDeck (t.box a n s (p, x, o, α)) (t.box a n s (p, y, o, β)) := by
  rcases he with h | h
  · obtain ⟨rfl, rfl⟩ := c.compare hx hy hb h.symm
    exact ⟨rfl, .inl rfl⟩
  · obtain ⟨hr, hb'⟩ := c.deckPair_reading hy hy'
    rw [h, deckPair_involutive] at hr
    obtain ⟨rfl, rfl⟩ := c.compare hx hy' hb hr.symm
    exact ⟨rfl, .inr (by rw [hb', deckPair_involutive])⟩

private theorem unique_mod {o'}
    (hx : t.Point S k a n s K (p, x, o, α) X')
    (hy : t.Point S k a n s K (p, y, o', β) Y')
    (he : ModDeck (t.reading a n s p (x, o, α)) (t.reading a n s p (y, o', β))) :
    ModDeck (t.box a n s (p, x, o, α)) (t.box a n s (p, y, o', β)) ∧
    ∃ m, (o', β) = shift (laps m) (o, α) := by
  obtain rfl : o' = o := congrArg Prod.fst he.snd
  obtain ⟨m, hb⟩ := c.overlap _ _ _ _ hx hy rfl
  have hright := hb _ right_mem_uIcc
  have hy' := c.move_yaw hy hright (2 * Real.pi)
  rw [D.yaw_two_pi] at hy'
  obtain ⟨hs, hbox⟩ := c.shift_reading (c.incl ⟨_, hy⟩) m
  obtain ⟨hα, h⟩ := c.compare_mod hx (c.move_label hy hright) hy' hb (he.trans hs)
  rw [hbox]
  refine ⟨h, -m, ?_⟩
  simp only [hα, shift, laps, Int.cast_neg, mul_neg, add_neg_cancel_right]

private theorem branch (cross : CrossingAPI) :
    t.Branch S k a n s B J (t.dom S k a n s K) where
  point _ hx := c.loc.point _ (c.incl hx)
  image _ hx := c.loc.image _ (c.incl hx)
  equivariant g hg _ hx hy := c.loc.equivariant g hg _ (c.incl hx) (c.incl hy)
  laps m _ hx := c.loc.laps m _ (c.incl hx)
  box_inj hx hy := c.loc.box_inj (c.incl hx) (c.incl hy)
  cut_inj := by
    rintro ⟨p, x, o, α⟩ ⟨p', y, o', β⟩ hx hy hp he
    obtain rfl : p = p' := hp
    have hx' := (c.loc.point _ (c.incl hx)).realizes.self_of_nhds.cut
    have hy' := (c.loc.point _ (c.incl hy)).realizes.self_of_nhds.cut
    obtain ⟨_, hx⟩ := hx
    obtain ⟨_, hy⟩ := hy
    apply c.unique_mod hx hy
    exact (RayCut.state_inj cross (phys p n) hx' hy' rfl he).imp
      (fun h => congrArg Prod.snd h) (fun h => congrArg Prod.snd h)

end Comparison

private theorem small_eventually [k.Strong] (L : ℝ) :
    ∀ᶠ n in atTop, 2 * (1 + L) * (error k n + error k n) < radius k n / 8 := by
  have ha : -1 + 100 * k.A < -8 * k.A := by
    linarith only [Knobs.Strong.small (k := k) 1000]
  filter_upwards [scaleL.eventually_mul_le ha (32 * (1 + L) + 1)] with n hn
  have hp : 0 < error k n := Real.rpow_pos_of_pos (scaleL.pos n) _
  change _ * error k n ≤ radius k n at hn
  linear_combination hn / 8 + hp / 8

/-- Across-frame uniqueness, via the phase along a curve with cut base fixed. -/
public theorem Buffered.valid [k.Strong] (cross : CrossingAPI)
    (h : t.Buffered S k a) (ch : ChartsSpec S k t.j t.microcode t.charts)
    {K} (hK : Dim.Bounded S.idx K) :
    t.Valid S k a K := by
  have hA : 0 < k.A := k.lo_pos _
  have hδ : -8 * k.A < -6.99 * k.A := mul_lt_mul_of_pos_right (by norm_num) hA
  have hneg := mul_neg_of_neg_of_pos (show (-8 : ℝ) < 0 by norm_num) hA
  obtain ⟨K', hK', _, δ, hδ', hsub⟩ := hK.yawImage.buffer
  have hnear := Setup.near_buffer_add hK.yawImage hδ' hsub hδ hneg
  obtain ⟨_, _, _, _, _, h₁⟩ := h K hK
  obtain ⟨B, hB, J, hJ, hJ', h₂⟩ := h K' hK'
  obtain ⟨L, _, hL⟩ := D.exists_bound_yaw
  refine ⟨B, hB, J, hJ, hJ', ?_⟩
  have ha : 1000 * k.A < 1 := by
    linarith only [Knobs.Strong.small (k := k) 1000]
  filter_upwards [h₁, h₂, eventually_sectionAt cross ch ha hK' 4, hnear,
    small_eventually (k := k) L] with n h₁ h₂ hsec hn hs s
  refine Comparison.branch (K' := K') ?_ cross
  refine {
    overlap := (h₁ s).2
    loc := (h₂ s).1
    radius_le := Real.rpow_le_one_of_one_le_of_nonpos (scaleL.one_le n) hneg.le
    small := ⟨L, hL, hs⟩
    sec := ?_
    move := ?_
  }
  · intro x hx
    obtain ⟨_, h'⟩ := hx
    exact hsec h'.config h'.near ((h₂ s).1.point _ ⟨_, h'⟩)
  · intro w e b hb θ b' hb'
    refine (hn (hb.yaw θ) ?_).mono (Subset.refl K') ?_
    · rw [Prod.dist_eq]
      exact max_le ((dist_self _).le.trans radius_pos.le) hb'
    · have hw : 0 ≤ width k n := Real.rpow_nonneg (scaleL.pos n).le _
      change 1 * width k n + width k n ≤ _
      linarith only [hw]

end
end OAI.MathematicalPhysics.NewtonianGravity.Three.Terminal
