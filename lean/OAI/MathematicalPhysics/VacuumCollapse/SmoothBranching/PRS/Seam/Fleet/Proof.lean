module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Seam.Fleet
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Seam.Fleet.Windows
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Secants of the gas

PRS I.D.4. Builds on Windows (individual trials). This file
proves the secant claims, treats the two gas moments, and assembles
the contract `Fleet.API`. Main results:

* `Test.gas`: panel test for positive macroscopic momenta, using
  the secant transport equation along hits.
* `Test.tail`: bounded *weighted* secant down to momentum zero,
  using the same equation along a unit step (and the maximum
  principle from larger momenta).
* `Test.load`: panel test through integration.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Seam.Fleet

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

open Set Filter Topology
open scoped ContDiff FastInstances

section

open Ultra
open Sphere Sphere.Adia Finish

open Ultra.Extensions
open scoped FilterAll RealArith

open Drift

/-! ## Cancellation test along three intervals

Suppose endpoints have limits common to the three lanes;
derivatives are bounded, and pass the cancellation test at points
common to all three intervals. Then the increments pass the test.

On a common interval apply MVT to the linear combination. In general
we trim the intervals to a common interval; negligible cost since
derivatives bounded and we can trim by tiny amounts (if limiting
length nonzero).
-/

section

lemma fast_mvt (g dg : Hy (ℝ → ℝ)) {a b : Hy ℝ}
    (hd : ∀ t : Hy ℝ, Ev (t ∈ uIcc a b) → Ev (HasDerivAt g (dg t) t)) :
    ∃ t : Hy ℝ, Ev (t ∈ uIcc a b) ∧ Ev (g b - g a = dg t * (b-a)) := by
  have h : Ev (∀ t ∈ uIcc a b, HasDerivAt g (dg t) t) :=
    ev_forall.mpr fun t => ev_imp.mpr (hd t)
  obtain ⟨t, ht⟩ := ev_exists.mp (show Ev (∃ t ∈ uIcc a b, g b - g a = dg t * (b-a))
    from filter_all _ => mvt _ _ _ _ ¡h)
  exact ⟨t, ev_and.mp ht⟩

variable {p : Fan} {g dg : Hy (Tri → ℝ → ℝ)}

lemma mix_der (p : Fan) {g dg : Tri → ℝ → ℝ} {t}
    (h : ∀ i, HasDerivAt (g i) (dg i t) t) :
    HasDerivAt (fun x => p.mix (fun i => g i x)) (p.mix (fun i => dg i t)) t :=
  (((h 0).const_mul _).add ((h 1).const_mul _)).add ((h 2).const_mul _)

lemma beam_common {a b : Hy ℝ} (hlen : b-a ≲ 1)
    (hd : ∀ (i : Tri) (t : Hy ℝ), Ev (t ∈ uIcc a b) →
      Ev (HasDerivAt (g i) (dg i t) t))
    (ht : ∀ t : Hy ℝ, Ev (t ∈ uIcc a b) → p.Beam (fun i => dg i t)) :
    p.Beam (fun i => g i b - g i a) where
  b i := by
    obtain ⟨t, h, e⟩ := fast_mvt (g i) (dg i) (hd i)
    exact (b_of_eq (((ht t h).b i).rS.mulLS hlen) e).rV
  bal := by
    have hm (t : Hy ℝ) (h : Ev (t ∈ uIcc a b)) :
        Ev (∀ i, HasDerivAt (g i) (dg i t) t) :=
      eventually_all.mpr fun i => hd i t h
    obtain ⟨t, h, e⟩ := fast_mvt (a := a) (b := b)
      (fun x => p.mix (fun i => g i x)) (fun x => p.mix (fun i => dg i x))
      (fun t h => filter_all _ => mix_der p ¡(hm t h))
    apply (((ht t h).bal.tinyS.mulRS hlen).zeroS).congr
    filter_upwards [e] with j he
    rw [← he]
    simp only [Fan.mix, smul_eq_mul]
    rarith

variable {a b : Hy (Tri → ℝ)} {α β : ℝ}

lemma trim (ha : ∀ i : Tri, a i ⇢ α) (hb : ∀ i : Tri, b i ⇢ β)
    (hne : α ≠ β) :
    ∃ u : Hy ℝ, u ⇢ α ∧ ∀ i : Tri, Ev (u ∈ uIcc (a i) (b i)) := by
  rcases Ne.lt_or_gt hne with h|h
  · have l := ((ha 0).max (ha 1)).max (ha 2)
    rw [max_self, max_self] at l
    refine ⟨_, l, fun i => ?_⟩
    filter_upwards [l.ev_lt (hb i) h] with j hj
    refine mem_uIcc.mpr (.inl ⟨?_, hj.le⟩)
    fin_cases i
    · exact le_max_of_le_left (le_max_left ..)
    · exact le_max_of_le_left (le_max_right ..)
    · exact le_max_right ..
  · have l := ((ha 0).min (ha 1)).min (ha 2)
    rw [min_self, min_self] at l
    refine ⟨_, l, fun i => ?_⟩
    filter_upwards [(hb i).ev_lt l h] with j hj
    refine mem_uIcc.mpr (.inr ⟨hj.le, ?_⟩)
    fin_cases i
    · exact min_le_of_left_le (min_le_left ..)
    · exact min_le_of_left_le (min_le_right ..)
    · exact min_le_right ..

lemma beam_intervals (ha : ∀ i : Tri, a i ⇢ α) (hb : ∀ i : Tri, b i ⇢ β)
    (hd : ∀ (i : Tri) (t : Hy ℝ), Ev (t ∈ uIcc (a i) (b i)) →
      Ev (HasDerivAt (g i) (dg i t) t) ∧ dg i t ≲ 1)
    (ht : ∀ t : Hy ℝ, (∀ i : Tri, Ev (t ∈ uIcc (a i) (b i))) →
      p.Beam (fun i => dg i t)) :
    p.Beam (fun i => g i (b i) - g i (a i)) := by
  have small (i : Tri) {x y : Hy ℝ}
      (hx : Ev (x ∈ uIcc (a i) (b i))) (hy : Ev (y ∈ uIcc (a i) (b i)))
      (hl : y-x ⇢ 0) : g i y - g i x ⇢ 0 := by
    have h (t : Hy ℝ) (e : Ev (t ∈ uIcc x y)) :=
      hd i t (filter_all _ => uIcc_subset_uIcc ¡hx ¡hy ¡e)
    obtain ⟨t, ht, e⟩ := fast_mvt (g i) (dg i) fun t ht => (h t ht).1
    exact (hl.tinyS.mulRS (h t ht).2).zeroS.congr
      (filter_all _ => (mul_comm ..).trans (¡e).symm)
  have le (i : Tri) : Ev (a i ∈ uIcc (a i) (b i)) := filter_all _ => left_mem_uIcc
  have ri (i : Tri) : Ev (b i ∈ uIcc (a i) (b i)) := filter_all _ => right_mem_uIcc
  by_cases h : α = β
  · subst β
    exact .of_tiny fun i => small i (le i) (ri i) ((hb i).diffV (ha i))
  obtain ⟨u, lu, hu⟩ := trim ha hb h
  obtain ⟨v, lv, hv⟩ := trim hb ha (Ne.symm h)
  have hv (i : Tri) : Ev (v ∈ uIcc (a i) (b i)) :=
    filter_all _ => uIcc_comm (b i) (a i) ▸ ¡(hv i)
  have incl (t : Hy ℝ) (e : Ev (t ∈ uIcc u v)) (i : Tri) :
      Ev (t ∈ uIcc (a i) (b i)) :=
    filter_all _ => uIcc_subset_uIcc ¡(hu i) ¡(hv i) ¡e
  apply (beam_common (lv.sub lu).bS (fun i t e => (hd i t (incl t e i)).1)
    (fun t e => ht t (incl t e))).change
  intro i
  have l := small i (le i) (hu i) (lu.diffV (ha i))
  have r := small i (hv i) (ri i) ((hb i).diffV lv)
  have m := l.add r
  rw [add_zero] at m
  exact m.congr (filter_all _ => by rarith)

end

/-! ## Secant evolution

A lane is a pair (plus and minus drift) and a scale d.
Take the d-scaled difference of fitted roots. Along an arc with
*time offset* t, follow the plus ray and compare at common fitted
(x, z); evolve this secant times exp(-t). The residual is the gradient
on the minus side applied to the secant of velocities (pushed to raw
variables), with factor -exp(-t).
-/

structure Lane where
  a : Drift
  b : Drift
  d : ℝ

namespace Lane

variable (l : Lane)

def val (s x z : ℝ) := sec l.d (l.a.fit s x z) (l.b.fit s x z)

def dx (s x z : ℝ) := sec l.d (l.a.vx s x z) (l.b.vx s x z)

def dz (s x z : ℝ) := sec l.d (l.a.vz s x z) (l.b.vz s x z)

def push (s x z : ℝ) : Phase :=
  ((0, l.b.h s * l.dx s x z), l.dz s x z)

def src (s x z : ℝ) := slopeMap l.b (l.b.point s x z) (l.push s x z)

def along (p : Phase) (s : ℝ) :=
  l.val s (l.a.X p s) (l.a.Z p s)

def wave (c : ℝ) (p : Phase) (t : ℝ) := Real.exp (-t) * l.along p (c+t)

def residual (c : ℝ) (p : Phase) (t : ℝ) :=
  -Real.exp (-t) * l.src (c+t) (l.a.X p (c+t)) (l.a.Z p (c+t))

variable {l} {p : Phase} {s : ℝ}

lemma field_push (hb : l.b.Nice) (hd : l.d ≠ 0) (s x z) :
    ((1, l.b.hd s * (x-1) + l.b.h s * l.a.vx s x z), l.a.vz s x z) =
      l.b.field (l.b.point s x z) + l.d • l.push s x z := by
  have e : l.b.hd s * (x-1) + l.b.h s * l.b.vx s x z = z^2/2 + l.b.q s x := by
    rw [vx, speed]
    field_simp [(hb.pos s).ne']
    rarith
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · change 1 = 1 + l.d * 0
    rarith
  · change _ = z^2/2 + l.b.q s x + l.d * (l.b.h s * l.dx s x z)
    rw [mul_left_comm l.d, dx, sec, smul_eq_mul, mul_inv_cancel_left₀ hd]
    dsimp only
    rarith [e]
  · change _ = l.b.vz s x z + l.d * l.dz s x z
    rw [dz, sec, smul_eq_mul, mul_inv_cancel_left₀ hd, add_sub_cancel]

lemma der_minus (ha : l.a.Nice) (hb : l.b.Nice) (hd : l.d ≠ 0)
    (hf : DifferentiableAt ℝ l.b.root (l.b.point s (l.a.X p s) (l.a.Z p s))) :
    HasDerivAt (fun t => l.b.fit t (l.a.X p t) (l.a.Z p t))
      (l.b.fit s (l.a.X p s) (l.a.Z p s) + l.d * l.src s (l.a.X p s) (l.a.Z p s)) s := by
  have dr := ((hasDerivAt_id' s).prodMk
    ((hb.dh s).mul ((ha.dX p s).sub_const 1))).prodMk (ha.dZ' p s)
  have dr' : HasDerivAt (fun t => l.b.point t (l.a.X p t) (l.a.Z p t))
      (l.b.field (l.b.point s (l.a.X p s) (l.a.Z p s)) +
        l.d • l.push s (l.a.X p s) (l.a.Z p s)) s :=
    by rw [← field_push hb hd]; exact dr
  have h := hf.hasFDerivAt.comp_hasDerivAt s dr'
  rw [map_add, map_smul, hb.transport hf] at h
  exact h

lemma der_plus {a : Drift} (ha : a.Nice) (p s) :
    HasDerivAt (fun t => a.fit t (a.X p t) (a.Z p t))
      (a.fit s (a.X p s) (a.Z p s)) s := by
  have e (t) : a.fit t (a.X p t) (a.Z p t) = Real.exp (t-p.1.1) * a.root p := by
    rw [fit, ha.y_X]; exact ha.root_ray ..
  simp only [e]
  exact ((((hasDerivAt_id' s).sub_const _).exp).mul_const _).congr_deriv
    (by rw [mul_one])

lemma der_along (ha : l.a.Nice) (hb : l.b.Nice) (hd : l.d ≠ 0)
    (hf : DifferentiableAt ℝ l.b.root (l.b.point s (l.a.X p s) (l.a.Z p s))) :
    HasDerivAt (l.along p) (l.along p s - l.src s (l.a.X p s) (l.a.Z p s)) s :=
  (((der_plus ha p s).sub (der_minus ha hb hd hf)).const_mul l.d⁻¹).congr_deriv
    (by rw [along, val, sec, smul_eq_mul, ← sub_sub, mul_sub, inv_mul_cancel_left₀ hd])

lemma der_wave (ha : l.a.Nice) (hb : l.b.Nice) (hd : l.d ≠ 0) {c t}
    (hf : DifferentiableAt ℝ l.b.root
      (l.b.point (c+t) (l.a.X p (c+t)) (l.a.Z p (c+t)))) :
    HasDerivAt (l.wave c p) (l.residual c p t) t :=
  ((hasDerivAt_id' t).neg.exp.mul
    ((der_along ha hb hd hf).comp_const_add c t)).congr_deriv
      (by rw [residual]; rarith)

lemma wave_start (ha : l.a.Nice) (c u x z) :
    l.wave c (l.a.point (c+u) x z) u = Real.exp (-u) * l.val (c+u) x z := by
  let p := l.a.point (c+u) x z
  have ex : l.a.X p (c+u) = x := (l.a.X_self p).trans (ha.col_point ..)
  have ez : l.a.Z p (c+u) = z := l.a.Z_self p
  rw [wave, along, ex, ez]

lemma val_feed (ha : l.a.Nice) (hb : l.b.Nice) (s) {z} (hz : 0 < z) :
    l.val s 1 z = sec l.d (l.a.feed (s, z)) (l.b.feed (s, z)) := by
  simp only [val, fit, y_one, ha.seam_value _ _ hz, hb.seam_value _ _ hz]

end Lane

/-! ## Trials, windows and panels under soundness -/

variable {A : Type} {S : Scene A} {F : Fleet A} {L : Lens S}

def Sound.station (h : F.Sound L) {a : ℝ} (ha : a ∈ Icc (-1) 1) : Station F.deck :=
  ⟨_, _, h.ref a ha⟩

lemma Sound.trial (h : F.Sound L) {u : Hy A} (hu : S.good u) :
    Trial F.deck (F.drift u) where
  nice := h.nice _ hu
  covers c := by
    obtain ⟨_, hM⟩ := Scene.cover hu c
    exact ⟨h.station hM.mem, h.freeze hM⟩

lemma Sound.window (h : F.Sound L) {u : Hy A} {c : Hy ℝ} {a} (hu : S.Mark u c a) :
    Window (F.drift u) c (h.station hu.mem) :=
  ⟨h.trial hu.good, h.freeze hu⟩

structure Test (F : Fleet A) (L : Lens S) extends Panel S where
  ok : F.Sound L
  fits : L.Fits toPanel

abbrev Sound.test (h : F.Sound L) {P : Panel S} (hP : L.Fits P) : Test F L :=
  ⟨P, h, hP⟩

lemma Ambient.mem {d : Deck} {x : Hy (Tri → ℝ)} {w} (hx : Ambient d x w) :
    w ∈ d.J :=
  (hx.lim 0).closed d.compact.isClosed (hx.inDeck 0)

namespace Test

variable (P : Test F L)

def T : Station F.deck := P.ok.station P.mem
def b : Hy (Tri → Bool → Drift) := fun i j => F.drift (P.u i j)
def l : Hy (Tri → Lane) := fun i => ⟨P.b i true, P.b i false, P.d i⟩

lemma window (i : Tri) (j : Bool) : Window (P.b i j) (P.s i) P.T :=
  P.ok.window (P.mark i j)

lemma trial (i : Tri) (j : Bool) : Trial F.deck (P.b i j) :=
  (P.window i j).toTrial

lemma plus (i : Tri) : Window (P.l i).a (P.s i) P.T := P.window i true

lemma minus (i : Tri) : Window (P.l i).b (P.s i) P.T := P.window i false

lemma nz_d (i : Tri) : Ev ((P.l i).d ≠ 0) := P.nz i

variable {t : Hy ℝ}

lemma beam_push (ht : t ≲ 1)
    {x z : Hy (Tri → ℝ)} {w v : ℝ}
    (hx : Ambient F.deck x w) (hz : ∀ i : Tri, z i ⇢ v) :
    P.Beam (fun i => (P.l i).push (P.s i+t) (x i) (z i)) := by
  have hh := P.ok.h P.fits t ht
  have hd := P.ok.hd P.fits t ht
  obtain ⟨hq, hk⟩ := P.ok.pot P.fits t ht hx
  have x1 : P.Lit (w-1) (fun i _ => x i-1) := (Fan.Lit.flat hx.lim).sub (.const _)
  have s := (hq.sub (hd.mul x1)).div hh P.T.S.h_pos.ne'
  have z0 : P.Lit v (fun i _ => z i) := .flat hz
  have vx := s.add (((z0.pow 2).div (.const 2) (by norm_num)).div hh P.T.S.h_pos.ne')
  have vz := hk.neg.mul z0
  have h0 : P.Beam (fun _ => (0:ℝ)) := .of_tiny fun _ => .const _
  exact (h0.pair (vx.beam.smul fun i => hh.lim i false)).pair vz.beam

variable [FlowAPI]

/-- Cancellation of residual sources at synchronized times.
This also suffices to bound them in one lane only (repeat the
time offset and fitted position across lanes). -/
lemma beam_src (ht : t ≲ 1)
    {x z : Hy (Tri → ℝ)} {w v : ℝ}
    (hx : Ambient F.deck x w) (hz : ∀ i : Tri, z i ⇢ v) (hv : 0 < v) :
    P.Beam (fun i => (P.l i).src (P.s i+t) (x i) (z i)) := by
  obtain ⟨τ, lt⟩ := ht.nearS
  have e : P.T.b.col (P.T.b.point τ w v) ∈ F.deck.J := by
    rw [P.T.nice.col_point]; exact hx.mem
  exact (P.beam_push ht hx hz).apply fun i =>
    (P.minus i).grad ((P.minus i).point (add_center _ lt) (hx.lim i) (hz i)) hv e

lemma src_bound (i : Tri) (ht : t ≲ 1)
    {x z : Hy ℝ} {v : ℝ}
    (hx : Ev (x ∈ F.deck.J)) (hz : z ⇢ v) (hv : 0 < v) :
    (P.l i).src (P.s i+t) x z ≲ 1 := by
  obtain ⟨_, -, lx⟩ := F.deck.compact.exists_near hx
  exact ((P.beam_src ht ⟨fun _ => lx, fun _ => hx⟩ (fun _ => hz) hv).b i).rS

lemma der (i : Tri) {p : Hy Phase} (hp : Ev (0 < p.2))
    (hx : Ev ((P.l i).a.X p (P.s i+t) ∈ F.deck.J)) :
    Ev (HasDerivAt ((P.l i).wave (P.s i) p) ((P.l i).residual (P.s i) p t) t) := by
  have hz : Ev (0 < (P.l i).a.Z p (P.s i+t)) :=
    filter_all _ => (P.l i).a.Z_pos ¡hp _
  have hd := (P.minus i).diff ((P.minus i).below (P.s i+t)
    ((P.l i).a.Z p (P.s i+t)) (.of_mem hx)) hz
  exact filter_all _ => Lane.der_wave ¡((P.plus i).nice) ¡((P.minus i).nice) ¡(P.nz_d i) ¡hd

/-! ## Panel gas test at positive macroscopic momentum -/

variable {a r : Hy (Tri → ℝ)} {α ρ : ℝ}
  {p : Hy (Tri → Phase)} {Q : Phase}

/-- Given starting points p tending to station Q, transfer
cancellation along arcs in the deck with limiting offsets α to ρ. -/
lemma transfer
    (hp : ∀ i : Tri, Seen (P.s i) (p i) Q) (hQ : 0 < Q.2)
    (ha : ∀ i : Tri, a i ⇢ α) (hr : ∀ i : Tri, r i ⇢ ρ)
    (hi : ∀ i : Tri, Ev (∀ t ∈ uIcc (a i) (r i),
      (P.l i).a.X (p i) (P.s i+t) ∈ F.deck.J))
    (h : P.Beam (fun i => (P.l i).wave (P.s i) (p i) (r i))) :
    P.Beam (fun i => (P.l i).wave (P.s i) (p i) (a i)) := by
  have hx (i : Tri) (t : Hy ℝ) (ht : Ev (t ∈ uIcc (a i) (r i))) :
      Ev ((P.l i).a.X (p i) (P.s i+t) ∈ F.deck.J) :=
    filter_all _ => (¡(hi i)) _ ¡ht
  refine (h.sub (beam_intervals (g := fun i => (P.l i).wave (P.s i) (p i))
    (dg := fun i => (P.l i).residual (P.s i) (p i)) ha hr ?_ ?_)).congr
      (fun _ => filter_all _ => sub_sub_cancel ..)
  · intro i t ht
    obtain ⟨τ, -, lt⟩ := (ha i).uIccS (hr i) ht
    refine ⟨P.der i ((hp i).z.ev_pos hQ) (hx i t ht), ?_⟩
    have s := P.src_bound i lt.bS (hx i t ht)
      ((P.plus i).seen_ray (hp i) (add_center _ lt)).z (P.T.b.Z_pos hQ τ)
    exact lt.neg.expS.neg.bS.mulLS s
  · intro t ht
    obtain ⟨τ, -, lt⟩ := (ha 0).uIccS (hr 0) (ht 0)
    have s := P.beam_src lt.bS
      ⟨fun i => (P.plus i).X_lim (hp i) (add_center _ lt), fun i => hx i t (ht i)⟩
      (fun i => ((P.plus i).seen_ray (hp i) (add_center _ lt)).z) (P.T.b.Z_pos hQ τ)
    exact s.smul fun _ => lt.neg.expS.neg

lemma seam
    (hp : ∀ i : Tri, Seen (P.s i) (p i) Q) (hQ : 0 < Q.2)
    (hr : ∀ i : Tri, r i ⇢ ρ)
    (hi : ∀ i : Tri, Ev ((P.l i).a.Y (p i) (P.s i+r i) = 0)) :
    P.Beam (fun i => (P.l i).wave (P.s i) (p i) (r i)) := by
  let z : Hy (Tri → ℝ) := fun i => (P.l i).a.Z (p i) (P.s i+r i)
  have hz (i : Tri) : z i ⇢ P.T.b.Z Q ρ :=
    ((P.plus i).seen_ray (hp i) (add_center _ (hr i))).z
  have pos := P.T.b.Z_pos hQ ρ
  have e := P.ok.feed P.fits r z ρ _ hr hz pos
  apply (e.beam.smul (fun i => (hr i).neg.expS)).congr
  intro i
  filter_upwards [(P.plus i).nice, (P.minus i).nice, hi i, (hz i).ev_pos pos] with j ha hb hi hz
  rw [Lane.wave, Lane.along, ha.X_eq_one.mpr hi, Lane.val_feed ha hb _ hz]
  rfl

lemma gas (ha : ∀ i : Tri, a i ⇢ α)
    {x z : Hy (Tri → ℝ)} {w v}
    (hx : Ambient F.deck x w) (hz : ∀ i : Tri, z i ⇢ v) (hv : 0 < v) :
    P.Lit (P.T.S.r.f (P.T.S.y w) v)
      (fun i j => (P.b i j).fit (P.s i + a i) (x i) (z i)) := by
  let Q := P.T.b.point α w v
  have hX : P.T.b.col Q ∈ F.deck.J := by
    unfold Q
    rw [P.T.nice.col_point]
    exact hx.mem
  have seen (i : Tri) (j : Bool) :
      Seen (P.s i) ((P.b i j).point (P.s i + a i) (x i) (z i)) Q :=
    (P.window i j).point (add_center _ (ha i)) (hx.lim i) (hz i)
  refine ⟨fun i j => (P.window i j).value (seen i j) hv hX, ?_⟩
  by_cases hm : ¬ P.T.mark Q
  · have e (i : Tri) (j : Bool) :
        Ev ((P.b i j).fit (P.s i + a i) (x i) (z i) = 0) :=
      (P.window i j).vacuum (seen i j) hX hm
    exact .of_tiny fun i => (Near.const 0).congr (filter_all _ => by
      rw [¡(e i true), ¡(e i false), sec, sub_self, smul_zero])
  rw [not_not] at hm
  let p : Hy (Tri → Phase) :=
    fun i => (P.l i).a.point (P.s i + a i) (x i) (z i)
  have hp (i : Tri) : Seen (P.s i) (p i) Q := seen i true
  obtain ⟨ρ, hρ⟩ := P.T.hit hv hm hX
  have hi (i : Tri) : Ev ((P.l i).a.col (p i) ∈ F.deck.J) :=
    filter_all _ => by
      unfold p
      rw [(¡((P.plus i).nice)).col_point]
      exact ¡(hx.inDeck i)
  choose r hr ht hw using fun i => (P.plus i).lift_hit (hp i) (hi i) hv hm hρ
  let u : Hy (Tri → ℝ) := fun i => r i
  have g := P.transfer hp hv ha (r := u) hr (fun i => filter_all _ => fun t h =>
      (¡(hw i)) t (by simpa only [p, point, add_sub_cancel_left]))
    (P.seam hp hv hr ht)
  apply (g.smul fun i => (ha i).expS).congr
  intro i
  filter_upwards [(P.plus i).nice] with j h
  unfold p
  rw [Lane.wave_start h, smul_eq_mul, Real.exp_neg, mul_inv_cancel_left₀ (Real.exp_ne_zero _)]
  rfl

end Test

/-! ## Residual near the fitted horizon

The stronger secant control we need at small z has the same weight
as the gas bound (for the root), wt=rt⁴ with rt=z^{1/5}.
On populated rays, the fitted velocity secant is ≲ z:

* vertical velocity already proportional to z;
* horizontal: fit at zero, bounded spatial derivative of speed
  secant, and use the cone.

Our gradient bound then gives ≲ wt on the residual.
-/

namespace Lane

variable (l : Lane)

/-- Secants of: -k; h'/h; 1/h. -/
def dk (s x : ℝ) := sec l.d (-l.a.k s x) (-l.b.k s x)
def dep (s : ℝ) := sec l.d (l.a.hd s/l.a.h s) (l.b.hd s/l.b.h s)
def dih (s : ℝ) := sec l.d (1/l.a.h s) (1/l.b.h s)

lemma dz_eq (s x z) : l.dz s x z = l.dk s x * z := by
  simp only [dz, vz, dk, sec, smul_eq_mul]
  rarith

lemma d_speed {b : Drift} (h : b.Nice) (s x) :
    HasDerivAt (b.speed s) (-b.k s x - b.hd s/b.h s) x := by
  have d := (hasDerivAt_id' x).sub_const (1:ℝ)
  have y : HasDerivAt (b.y s) (b.h s) x :=
    (d.const_mul _).congr_deriv (mul_one _)
  have q := (h.good'.dq s _).comp x y
  refine ((q.sub (d.const_mul (b.hd s))).div_const (b.h s)).congr_deriv ?_
  rw [mul_one, k, sub_div, mul_div_cancel_right₀ _ (h.pos s).ne']

lemma speed_zero {b : Drift} (h : b.Nice) (s) : b.speed s 0 = 0 := by
  rw [speed, h.fit]; rarith

lemma dx_eq (ha : l.a.Nice) (hb : l.b.Nice) (s x z) :
    ∃ u ∈ uIcc 0 x,
      l.dx s x z = (l.dk s u - l.dep s)*x + l.dih s*(z*z)*(1/2) := by
  obtain ⟨u, hu, e⟩ := mvt _ _ 0 x fun u _ =>
    (d_speed ha s u).sub (d_speed hb s u)
  simp only [Pi.sub_apply, speed_zero ha, speed_zero hb] at e
  refine ⟨u, hu, ?_⟩
  simp only [dx, vx, dk, dep, dih, sec, smul_eq_mul]
  rarith [e*l.d⁻¹]

end Lane

namespace Test

variable (P : Test F L) (i : Tri) {t x z : Hy ℝ}

lemma dk (ht : t ≲ 1) (hx : Ev (x ∈ F.deck.J)) :
    (P.l i).dk (P.s i+t) x ≲ 1 := by
  obtain ⟨_, -, lx⟩ := F.deck.compact.exists_near hx
  exact ((P.ok.pot P.fits t ht ⟨fun _ => lx, fun _ => hx⟩).2.neg.beam.b i).rS

lemma dep (ht : t ≲ 1) : (P.l i).dep (P.s i+t) ≲ 1 :=
  (((P.ok.hd P.fits t ht).div (P.ok.h P.fits t ht) P.T.S.h_pos.ne').beam.b i).rS

lemma dih (ht : t ≲ 1) : (P.l i).dih (P.s i+t) ≲ 1 :=
  (((Fan.Lit.const 1).div (P.ok.h P.fits t ht) P.T.S.h_pos.ne').beam.b i).rS

lemma push (ht : t ≲ 1) (hx : Ev (x ∈ F.deck.J)) (hz : z ≲ 1) (cone : x ≲ z) :
    ‖(P.l i).push (P.s i+t) x z‖ ≲ z := by
  let l : Hy Lane := P.l i
  let s : Hy ℝ := P.s i+t
  obtain ⟨u, hu⟩ := ev_exists.mp (show Ev (∃ u ∈ uIcc 0 x,
      l.dx s x z = (l.dk s u - l.dep s)*x + l.dih s*(z*z)*(1/2)) from
    filter_all _ => l.dx_eq ¡((P.plus i).nice) ¡((P.minus i).nice) s x z)
  have hu' : Ev (u ∈ F.deck.J) :=
    filter_all _ => uIcc_subset_Icc F.deck.zero_mem ¡hx (¡hu).1
  have dx : l.dx s x z ≲ z :=
    b_of_eq ((((P.dk i ht hu').sub (P.dep i ht)).mulLS cone).add
      (((P.dih i ht).mulLS (hz.mulLS Bound.rfl)).mulRS (.const _))) (ev_and.mp hu).2
  have dz : l.dz s x z ≲ z := by
    simp only [Lane.dz_eq]
    exact (P.dk i ht hx).mulLS .rfl
  have hh : l.b.h s ≲ 1 := ((P.minus i).toTrial.height s).1
  exact (Bound.zero.rV.pairV (hh.mulLS dx).rV).pairV dz.rV

lemma src [FlowAPI] (ht : t ≲ 1) (hx : Ev (x ∈ F.deck.J)) (z : Hy ℝ) :
    (P.l i).src (P.s i+t) x z ≲ wt z := by
  let p : Hy Phase := (P.l i).b.point (P.s i+t) x z
  by_cases e : Ev ((P.l i).b.root p = 0)
  · refine b_of_eq .zero ?_
    filter_upwards [(P.minus i).nice, e] with j h he
    rw [Lane.src, slope_zero h he]
    rfl
  have pop : Ev ((P.l i).b.fit (P.s i+t) x z ≠ 0) := ev_not.mpr e
  obtain ⟨pos, cone, hz⟩ := (P.minus i).fit_support (.of_mem hx) pop
  have slope := (P.minus i).slope_z ((P.minus i).below (P.s i+t) z (.of_mem hx)) pos
  exact (Bound.rfl.applyV (P.push i ht hx hz cone)).rS.trans slope

end Test

/-! ## Advancing a bad secant

Score is absolute fitted secant divided by wt. Scale d charged by
the secant will also be evolved (growing exponentially if c>0).
Suppose huge score in a lane at panel center.

* Some population. By our test at positive macroscopic momentum
  and cone estimate, we are low (tiny z and x).
* One time unit along plus ray: by Secant Evolution, to estimate
  the score at the original point by the new score, we pay
  * a bounded residual contribution;
  * on the new score, a multiplier tending to exp(-1 + c + 4κ/5),
    strictly less than one.
  Thus score doesn't decrease.

This gives the advance step (`Jump`). Then apply the same maximum
principle as for the individual gas tail. We may have to go to new
panels at later times; this works via lens shift since if score is
huge then d is tiny (by individual tail bound).
-/

namespace Lane

variable (l : Lane)

def score (s x z : ℝ) := |l.val s x z| / wt z

lemma nn (s x) {z} (hz : 0 < z) : 0 ≤ l.score s x z :=
  div_nonneg (abs_nonneg _) (wt_pos hz).le

/-- Charge exp(r) more scale. -/
def grow (r : ℝ) : Lane := ⟨l.a, l.b, l.d*Real.exp r⟩

lemma more (c u s) :
    (l.grow (c*(s-u))).grow c = l.grow (c*(s+1-u)) := by
  unfold grow
  dsimp only
  rw [mul_assoc, ← Real.exp_add, show c*(s-u)+c=c*(s+1-u) by rarith]

lemma val_grow (r s x z) :
    l.val s x z = Real.exp r * (l.grow r).val s x z := by
  simp only [val, grow, sec, smul_eq_mul, mul_inv_rev, mul_assoc]
  rw [mul_inv_cancel_left₀ (Real.exp_ne_zero _)]

lemma wave0 (ha : l.a.Nice) (s x z) :
    l.wave s (l.a.point s x z) 0 = l.val s x z := by
  simpa using l.wave_start ha s 0 x z

lemma wave1 (p : Phase) (c s) :
    |l.wave s p 1| / wt p.2 =
      Real.exp (-1+c+4*l.a.age p (s+1)/5) *
        (l.grow c).score (s+1) (l.a.X p (s+1)) (l.a.Z p (s+1)) := by
  rw [wave, along, l.val_grow c, ← mul_assoc, ← Real.exp_add, abs_mul,
    abs_of_pos (Real.exp_pos _), score, Z, wt_exp, Real.exp_add (-1+c)]
  simp only [div_eq_mul_inv, mul_inv_rev]
  generalize Real.exp (-1+c) = E
  generalize |(l.grow c).val _ _ _| = V
  rarith [mul_inv_cancel₀ (Real.exp_ne_zero (4*l.a.age p (s+1)*5⁻¹)) * (E * V * (wt p.2)⁻¹)]

lemma pay (ha : l.a.Nice) (c s x) {z} (hz : 0 < z) :
    let p := l.a.point s x z
    l.score s x z ≤ |l.wave s p 1 - l.wave s p 0| / wt z +
      Real.exp (-1+c+4*jump l.a p/5) *
        (l.grow c).score (s+1) (l.a.X p (s+1)) (l.a.Z p (s+1)) := by
  intro p
  change _ ≤ _ + Real.exp (-1+c+4*l.a.age p (s+1)/5) * _
  rw [← wave1, score, ← l.wave0 ha s x z]
  change _ ≤ _ + _ / wt z
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ (wt_pos hz).le
  rw [add_comm]
  simpa using abs_sub (l.wave s p 1) (l.wave s p 1 - l.wave s p 0)

def Jump (D : Deck) (c s x z ε : ℝ) : Prop :=
  z ≤ 1 ∧ ∃ x' ∈ D.J, ∃ z', 0 < z' ∧ z' ≤ 1 ∧ (1+ε)*z < z' ∧
    l.score s x z ≤ (l.grow c).score (s+1) x' z'

end Lane

section
variable {D : Deck} {l : Hy Lane} {s x z : Hy ℝ}

lemma score_b (hv : l.val s x z ≲ wt z) : l.score s x z ≲ 1 :=
  bdiv hv.abs

lemma val_b (hz : Ev (0 < z)) (h : l.score s x z ≲ 1) :
    l.val s x z ≲ wt z :=
  (abs_same _).2.trans (of_bdiv h (filter_all _ => (wt_pos ¡hz).ne'))

variable [FlowAPI] (ha : Trial D l.a) (hb : Trial D l.b)
include ha hb

lemma val_occ (hx : Ev (x ∈ D.J)) (h : Ev (l.val s x z ≠ 0)) :
    Ev (0 < z) ∧ x ≲ z ∧ z ≲ 1 := by
  by_cases hp : Ev (l.a.fit s x z = 0)
  · refine hb.fit_support (.of_mem hx) (s := s) ?_
    filter_upwards [hp, h] with i hp h
    intro he
    exact h (by rw [Lane.val, hp, he, sec, sub_self, smul_zero])
  exact ha.fit_support (.of_mem hx) (ev_not.mpr hp)

lemma tiny_scale (hx : Ev (x ∈ D.J)) (hz : Ev (0 < z))
    (hh : 1 ≺ l.score s x z) : l.d ⇢ 0 := by
  apply near_zero_iff.mpr
  intro hd
  have i : l.d⁻¹ ≲ 1 := by simpa using bdiv hd
  exact hh (score_b (i.mulLS ((ha.fit_tail s (.of_mem hx) hz).sub
    (hb.fit_tail s (.of_mem hx) hz))))

end

lemma grows {r m u v : Hy ℝ} {a}
    (hu : 1 ≺ u) (hr : r ≲ 1) (hm : m ⇢ a) (ha : a < 1)
    (h : Ev (0 ≤ u ∧ 0 ≤ m ∧ u ≤ r + m*v)) : Ev (u ≤ v) := by
  by_contra hn
  apply hu
  have b : (1-m)*u ≲ 1 := by
    apply b_of_le hr
    filter_upwards [ev_not.mpr hn, hm.ev_lt (.const _) ha, h] with i hv e h
    exact ⟨mul_nonneg (sub_nonneg.mpr e.le) h.1,
      by rarith [h.2.2, h.2.1 * (not_le.mp hv)]⟩
  have i := ((Near.const 1).sub hm).ibS (sub_pos.mpr ha).ne'
  simpa using (i.mul (.refl u)).trans b

lemma tiny_mem (D : Deck) {x : Hy ℝ} (hx : x ⇢ 0) : Ev (x ∈ D.J) :=
  hx.mem (Icc_mem_nhds D.left_neg (zero_lt_one.trans D.right_gt))

namespace Test

variable (P : Test F L) (i : Tri) {x z : Hy ℝ} [FlowAPI]

lemma val_center (hx : Ev (x ∈ F.deck.J)) {v} (hz : z ⇢ v) (hv : 0 < v) :
    (P.l i).val (P.s i) x z ≲ 1 := by
  obtain ⟨_, -, lx⟩ := F.deck.compact.exists_near hx
  have h := P.gas (fun _ => Near.const 0)
    ⟨fun _ => lx, fun _ => hx⟩ (fun _ => hz) hv
  simp only [add_zero] at h
  exact (h.beam.b i).rS

lemma low (hx : Ev (x ∈ F.deck.J))
    (hh : 1 ≺ (P.l i).score (P.s i) x z) :
    Seen (P.s i) ((P.l i).a.point (P.s i) x z) (P.T.horizon 0) := by
  have e : Ev ((P.l i).val (P.s i) x z ≠ 0) := filter_all _ => fun he =>
    (¡(hh.nz)) (by rw [Lane.score, he, abs_zero, zero_div])
  obtain ⟨pos, cone, hz⟩ := val_occ (P.plus i).toTrial (P.minus i).toTrial hx e
  obtain ⟨v, l⟩ := hz.nearS
  rcases ((Near.const _).le l (filter_all _ => (¡pos).le)).eq_or_lt with rfl|hv
  · rw [← P.T.point_horizon]
    exact (P.plus i).point (sub0 _) (cone.trans_strict l.tinyS).zeroS l
  · exact (hh (score_b ((P.val_center i hx l hv).trans
      ((lim_wt l).ibS (wt_pos hv).ne')))).elim

lemma wave_delta {p : Hy Phase} (hp : Seen (P.s i) p (P.T.horizon 0))
    (hz : Ev (0 < p.2)) :
    |(P.l i).wave (P.s i) p 1 - (P.l i).wave (P.s i) p 0| / wt p.2 ≲ 1 := by
  have h (t : Hy ℝ) (ht : Ev (t ∈ uIcc (0:ℝ) 1)) :
      Ev (HasDerivAt ((P.l i).wave (P.s i) p) ((P.l i).residual (P.s i) p t) t) ∧
      (P.l i).residual (P.s i) p t ≲ wt p.2 := by
    obtain ⟨_, -, lt⟩ := isCompact_uIcc.exists_near ht
    obtain ⟨-, lx, la⟩ := (P.plus i).low_ray hp (add_center _ lt)
    have hx := tiny_mem F.deck lx
    have z : (P.l i).a.Z p (P.s i+t) ≲ p.2 := Bound.rfl.mulRS la.expS.bS
    exact ⟨P.der i hz hx, lt.neg.expS.neg.bS.mulLS
      ((P.src i lt.bS hx _).trans (bwt z))⟩
  obtain ⟨t, ht, e⟩ := fast_mvt _ _ fun t ht => (h t ht).1
  simp only [sub_zero, mul_one] at e
  exact bdiv (b_of_eq (h t ht).2 e).abs

lemma jump_at (hx : Ev (x ∈ F.deck.J)) (hz : Ev (0 < z))
    (hh : 1 ≺ (P.l i).score (P.s i) x z)
    {ε : Hy ℝ} (he : ε ⇢ 0) :
    Ev ((P.l i).Jump F.deck S.c (P.s i) x z ε) := by
  let l : Hy Lane := P.l i
  let s : Hy ℝ := P.s i
  let p : Hy Phase := l.a.point s x z
  let y : Hy ℝ := l.a.X p (s+1)
  let w : Hy ℝ := l.a.Z p (s+1)
  have low := P.low i hx hh
  obtain ⟨lz, lx, la⟩ := (P.plus i).low_step low
  have m := ((Near.const (-1+S.c)).add
    (((Near.const 4).mul la).div (.const 5) (by norm_num))).expS
  have g : Ev (l.score s x z ≤ (l.grow S.c).score (s+1) y w) :=
    grows hh (P.wave_delta i low hz) m (by
      rw [Real.exp_lt_one_iff]
      have h : S.c ≤ 1/100 := P.ok.cost.trans (by norm_num)
      rarith [h, P.T.κ_le])
    (filter_all _ => ⟨l.nn s x ¡hz, (Real.exp_pos _).le, l.pay ¡((P.plus i).nice) _ _ _ ¡hz⟩)
  exact filter_all _ =>
    ⟨(¡(low.z.ev_lt (.const 1) zero_lt_one)).le, y, ¡(tiny_mem F.deck lx), w,
      l.a.Z_pos (p := p) ¡hz _, (¡(lz.ev_lt (.const 1) zero_lt_one)).le,
      ¡((P.plus i).gain low hz he), ¡g⟩

def later : Hy (ℝ → Lane) :=
  fun t => (P.l i).grow (S.c*(t-P.s i))

variable {t : Hy ℝ}

lemma jump_later (ht : After (P.s i) t)
    (hx : Ev (x ∈ F.deck.J)) (hz : Ev (0 < z))
    (hh : 1 ≺ (P.later i t).score t x z)
    {ε : Hy ℝ} (he : ε ⇢ 0) :
    Ev ((P.later i t).Jump F.deck S.c t x z ε) := by
  obtain ⟨_, _, q⟩ := P.fits.shift i t ht
    (tiny_scale (l := P.later i t) (P.plus i).toTrial (P.minus i).toTrial hx hz hh)
  exact (P.ok.test q).jump_at 0 hx hz hh he

lemma score_later (ht : After (P.s i) t)
    (hx : Ev (x ∈ F.deck.J)) (hz : Ev (0 < z)) :
    (P.later i t).score t x z ≲ 1 := by
  refine control (fun u : ℝ × ℝ × ℝ => t ≤ u.1 ∧ u.2.1 ∈ F.deck.J ∧ 0 < u.2.2)
    (fun u => u.2.2) (fun u => (P.later i u.1).score u.1 u.2.1 u.2.2)
    ?_ (t, x, z) (filter_all _ => ⟨le_rfl, ¡hx, ¡hz⟩)
  intro ε he u hu hh
  obtain ⟨hs, h⟩ := ev_and.mp hu
  have j := P.jump_later i (ht.trans (.of_le hs)) (ev_and.mp h).1 (ev_and.mp h).2 hh he
  filter_upwards [hu, j] with k hu j
  obtain ⟨hu', y, hy, w, hw, hw', gain, g⟩ := j
  have e : (P.later i u.1).grow S.c = P.later i (u.1+1) :=
    (P.l i).more S.c (P.s i) u.1
  rw [e] at g
  exact ⟨(P.later i u.1).nn _ _ hu.2.2, hu.2.2, hu', (u.1+1, y, w),
    ⟨hu.1.trans (lt_add_one _).le, hy, hw⟩, g, gain, hw'⟩

lemma tail (ht : t ≲ 1)
    (hx : Ev (x ∈ F.deck.J)) (hz : Ev (0 < z)) :
    (P.l i).val (P.s i+t) x z ≲ wt z := by
  obtain ⟨_, lt⟩ := ht.nearS
  have m := ((Near.const S.c).mul (add_center (P.s i) lt)).expS.bS
  have g := val_b hz (P.score_later i (.add ht) hx hz)
  exact b_of_eq (m.mulLS g) (filter_all _ => (P.l i).val_grow ..)

lemma val (ht : t ≲ 1) (hx : Ev (x ∈ F.deck.J)) (z : Hy ℝ) :
    (P.l i).val (P.s i+t) x z ≲ 1 := by
  by_cases e : Ev ((P.l i).val (P.s i+t) x z = 0)
  · exact b_of_eq .zero e
  obtain ⟨pos, -, hz⟩ := val_occ (P.plus i).toTrial (P.minus i).toTrial hx (ev_not.mpr e)
  obtain ⟨_, lz⟩ := hz.nearS
  exact (P.tail i ht hx pos).trans (lim_wt lz).bS

lemma diff (ht : t ≲ 1) (hx : Ev (x ∈ F.deck.J)) (z : Hy ℝ) :
    (P.b i true).fit (P.s i+t) x z - (P.b i false).fit (P.s i+t) x z ≲ P.d i :=
  ((P.val i ht hx z).rV.unzoomV (P.nz_d i)).rS

end Test

/-! ## Gas moments

Use the momentum substitution z=t⁵, t>0. Then we integrate the
pair `packet`; the components are

    5 f² / t,      5 jac f² / t¹¹.

On population t ≲ 1, f ≲ t⁴, jac ≲ t⁴ (cone), hence packet ≲ t.
Thus the integrand extends continuously through zero; and by the
momentum cutoff we only need integrate on compact intervals. We get
continuity of the integral for individual trials.

Packet secant ≲ t as well, since our weighted secant bound says
the secant of f is ≲ t⁴. This lets us handle the Lit test on packet
through t=0; then we conclude by the integration lemma.
-/

open MeasureTheory

def payload (x t a : ℝ) : ℝ × ℝ :=
  (5*a / t, 5*(jac x * a) / t^11)

def packet (b : Drift) (s x t : ℝ) :=
  payload x t (b.fit s x (t^5)^2)

/-- Converting the integral. We need no integrability assumption
for substitution here, nor for moving the Jacobian scalar into the
integral (important for the singular D moment itself on the horizon,
where the scalar is zero). -/
lemma subst_fifth (g : ℝ → ℝ) :
    (∫ z in Ioi (0:ℝ), g z) = ∫ t in Ioi (0:ℝ), 5*t^4 * g (t^5) := by
  have hd (x) (_ : x ∈ Ioi (0:ℝ)) :
      HasDerivWithinAt fifth (5*x^4) (Ioi 0) x := by
    apply HasDerivAt.hasDerivWithinAt
    simpa using! hasDerivAt_pow 5 x
  have e := integral_image_eq_integral_deriv_smul_of_monotoneOn
    measurableSet_Ioi hd (fifth.monotone.monotoneOn _) g
  rw [OrderIso.image_Ioi, fifth_zero] at e
  exact e

lemma packets (b : Drift) (s x) :
    b.load s x =
      (∫ t in Ioi (0:ℝ), (packet b s x t).1,
       ∫ t in Ioi (0:ℝ), (packet b s x t).2) := by
  rw [Drift.load, loadAt, Radial.moment, Radial.moment, ← integral_const_mul]
  refine Prod.ext ?_ ?_ <;> dsimp only <;> rw [subst_fifth] <;>
    apply setIntegral_congr_fun measurableSet_Ioi <;> intro t ht <;>
    change 0 < t at ht <;> simp only [packet, payload]
  · rw [zpow_zero]; field_simp
  · rw [zpow_neg]; field_simp

lemma cut_pack {b : Drift} {s x r : ℝ} (hr : 0 ≤ r)
    (hc : Continuous (packet b s x)) (hz : ∀ t, r < t → packet b s x t = 0) :
    (∫ t in (0:ℝ)..r, packet b s x t) = b.load s x := by
  have empty (t) (ht : t ∈ Ioi 0 \ Ioc 0 r) :=
    hz t (not_le.mp fun he => ht.2 ⟨ht.1, he⟩)
  have hi : IntegrableOn (packet b s x) (Ioc 0 r) volume :=
    (hc.intervalIntegrable 0 r).1
  rw [intervalIntegral.integral_of_le hr, packets]
  refine Prod.ext ?_ ?_
  · rw [fst_integral hi]
    exact (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      Ioc_subset_Ioi_self fun t ht => congrArg Prod.fst (empty t ht)).symm
  · rw [snd_integral hi]
    exact (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      Ioc_subset_Ioi_self fun t ht => congrArg Prod.snd (empty t ht)).symm

lemma payload_zero (x t) : payload x t 0 = 0 := by simp [payload]

lemma packet_zero {b : Drift} {s x t} (e : b.fit s x (t^5) = 0) :
    packet b s x t = 0 := by rw [packet, e, sq, mul_zero, payload_zero]

lemma rt_support {b : Drift} {s x t} (h : b.fit s x (t^5) ≠ 0) : 0 < t := by
  have e : 0 < t^5 := root_pos_z (p := b.point s x (t^5)) h
  exact rt_fifth t ▸ rt_pos e

lemma packet_empty (b : Drift) (s x) {t} (ht : t ≤ 0) : packet b s x t = 0 :=
  packet_zero (by_contra fun h => ht.not_gt (rt_support h))

structure PacketAt (b : Drift) (M s x t : ℝ) : Prop where
  bound : ‖packet b s x t‖ ≤ M * max t 0
  cut : M < t → packet b s x t = 0
  cont : 0 < t → ContinuousAt b.root (b.point s x (t^5))

structure Tube (b : Drift) (R M : ℝ) : Prop where
  nice : b.Nice
  pos : 0 < M
  pkg : ∀ s x t, x < R → PacketAt b M s x t

namespace Tube

variable {b : Drift} {R M : ℝ} (h : Tube b R M)
include h

lemma contAt {p : (ℝ × ℝ) × ℝ} (hx : p.1.2 < R) :
    ContinuousAt (fun q => packet b q.1.1 q.1.2 q.2) p := by
  have cs := (continuous_fst.fst).continuousAt (x := p)
  have cx := (continuous_fst.snd).continuousAt (x := p)
  have ct := continuous_snd.continuousAt (x := p)
  rcases le_or_gt p.2 0 with e|e
  · unfold ContinuousAt
    dsimp only
    rw [packet_empty _ _ _ e]
    have m := (ct.max (continuousAt_const (y := 0))).const_mul M
    simp only [max_eq_right e, mul_zero] at m
    exact squeeze_zero_norm' ((cx.eventually (gt_mem_nhds hx)).mono
      fun q hq => (h.pkg q.1.1 q.1.2 q.2 hq).bound) m
  · have cy := (h.nice.cont_h.continuousAt.comp cs).mul (cx.sub (continuousAt_const (y := 1)))
    have cp : ContinuousAt (fun q => b.point q.1.1 q.1.2 (q.2^5)) p :=
      (cs.prodMk cy).prodMk (ct.pow 5)
    have f := (((h.pkg _ _ _ hx).cont e).comp
      (f := fun q : Phase => b.point q.1.1 q.1.2 (q.2^5)) cp).pow 2
    exact ((f.const_mul 5).div ct e.ne').prodMk
      ((((continuous_jac.continuousAt.comp cx).mul f).const_mul 5).div
        (ct.pow 11) (pow_ne_zero _ e.ne'))

lemma cont (s) {x} (hx : x < R) : Continuous (packet b s x) :=
  continuous_iff_continuousAt.mpr fun t =>
    (h.contAt (p := ((s, x), t)) hx).comp (continuousAt_const.prodMk continuousAt_id)

lemma cut (s) {x r} (hx : x < R) (hr : M ≤ r) :
    (∫ t in (0:ℝ)..r, packet b s x t) = b.load s x :=
  cut_pack (h.pos.le.trans hr) (h.cont s hx) fun t ht =>
    (h.pkg s x t hx).cut (hr.trans_lt ht)

lemma load (p : ℝ × ℝ) (hx : p.2 < R) :
    ContinuousAt (Function.uncurry b.load) p := by
  obtain ⟨r, hp, hr⟩ := exists_between hx
  let f (q : ℝ × ℝ) := packet b q.1 (min q.2 r)
  have cf : Continuous (Function.uncurry f) := by
    refine continuous_iff_continuousAt.mpr fun q => ?_
    have c : ContinuousAt (fun u => ((u.1.1, min u.1.2 r), u.2)) q :=
      ((continuous_fst.fst.prodMk (continuous_fst.snd.min continuous_const)).prodMk
        continuous_snd).continuousAt
    have e := ContinuousAt.comp (f := fun u : Phase => ((u.1.1, min u.1.2 r), u.2)) (x := q)
      (h.contAt ((min_le_right ..).trans_lt hr)) c
    exact e
  have ci := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) cf 0 M
  apply ci.continuousAt.congr
  filter_upwards [continuous_snd.continuousAt.eventually (gt_mem_nhds hp)] with q hq
  change q.2 < r at hq
  simpa only [f, min_eq_left hq.le] using! h.cut q.1 (hq.trans hr) le_rfl

end Tube

/-! ### Weight gain and regularity of the integral -/

section
variable {x t a : Hy ℝ}

lemma div_bound (h : a ≲ t*x) : a/x ≲ t := by
  simp only [div_eq_mul_inv]
  have e := h.mul (.refl x⁻¹)
  simp only [mul_assoc] at e
  exact e.trans (Bound.rfl.mulRS (bdiv (Bound.refl x)))

lemma payload_bound (hx : x ≲ t^5) (ht : t ≲ 1) (ha : a ≲ t^4*t^4) :
    ‖payload x t a‖ ≲ t := by
  have j : jac x ≲ t^4 := by
    simpa only [wt_fifth] using! (bwt hx).const_mul 5
  unfold payload
  refine Bound.pairV (div_bound ?_).rV (div_bound ?_).rV
  · have h : t^6 ≲ 1 := by simpa using ht.pow 6
    exact (ha.const_mul 5).trans (b_of_eq (h.mulLS Bound.rfl) (filter_all _ => by rarith))
  · exact ((j.mul ha).const_mul 5).trans (.of_ev_eq (filter_all _ => by rarith))

lemma pow5_b (h : t^5 ≲ 1) : t ≲ 1 :=
  of_bpow (n := 5) (by simpa) (by decide)

end

namespace Trial

variable {D : Deck} {b : Hy Drift} {s x t : Hy ℝ}
  [FlowAPI] (h : Trial D b)
include h

lemma fit5 (s : Hy ℝ) (hx : Below D x) (ht : Ev (0 < t)) :
    b.fit s x (t^5) ≲ t^4 := by
  simpa only [wt_fifth] using h.fit_tail s hx
    (show Ev (0 < t^5) from filter_all _ => pow_pos ¡ht _)

lemma packet_support (hx : Below D x) (hp : Ev (packet b s x t ≠ 0)) :
    Ev (0 < t) ∧ t ≲ 1 ∧ x ≲ t^5 := by
  have e : Ev (b.fit s x (t^5) ≠ 0) := filter_all _ => mt packet_zero ¡hp
  obtain ⟨-, cone, hz⟩ := h.fit_support hx e
  exact ⟨filter_all _ => rt_support ¡e, pow5_b hz, cone⟩

lemma packet_bound (s : Hy ℝ) (hx : Below D x) (t : Hy ℝ) :
    ‖packet b s x t‖ ≲ max t 0 := by
  by_cases e : Ev (packet b s x t = 0)
  · exact b_of_eq .zero (filter_all _ => by rw [¡e, norm_zero])
  obtain ⟨pos, ht, cone⟩ := h.packet_support hx (ev_not.mpr e)
  have f := h.fit5 s hx pos
  simp only [packet, sq]
  exact (payload_bound cone ht (f.mul f)).trans
    (.of_ev_eq (filter_all _ => (max_eq_left (¡pos).le).symm))

lemma pkg (s : Hy ℝ) (hx : Below D x) (t : Hy ℝ)
    {m : Hy ℝ} (mp : Ev (0 < m)) (lm : m ⇢ 0) :
    Ev (PacketAt b m⁻¹ s x t) := by
  have g := clear_tiny (h.packet_bound s hx t)
    (filter_all _ => le_max_right ..) lm
  have hc : Ev (0 < t → ContinuousAt b.root (b.point s x (t^5))) := by
    refine ev_imp.mpr fun ht => ?_
    have hd := h.diff (h.below s (t^5) hx) (filter_all _ => pow_pos ¡ht _)
    exact filter_all _ => (¡hd).continuousAt
  have e : Ev (packet b s x t ≠ 0 → t ≤ m⁻¹) := by
    refine ev_imp.mpr fun hp => ?_
    have ht := clear_tiny (h.packet_support hx hp).2.1
      (ev_const.mpr zero_le_one) lm
    filter_upwards [mp, ht] with i mp ht
    rw [← one_div, le_div_iff₀' mp]
    exact (le_abs_self _).trans ht
  filter_upwards [mp, g, hc, e] with i mp g hc e
  exact ⟨(le_inv_mul_iff₀ mp).mpr ((le_abs_self _).trans g),
    fun lt => by_contra fun hn => lt.not_ge (e hn), hc⟩

lemma tube : ∃ R M : ℝ, D.right < R ∧ Ev (Tube b R M) := by
  obtain ⟨m, mp, e⟩ := sat (fun m => Tube b (D.right + m) m⁻¹) fun m mp lm => by
    have lr : D.right + m ⇢ D.right := by simpa using (Near.const D.right).add lm
    have e : Ev (∀ s x t, x < D.right + m → PacketAt b m⁻¹ s x t) :=
      ev_forall.mpr fun s => ev_forall.mpr fun _ => ev_forall.mpr fun t =>
        ev_imp.mpr fun hx => h.pkg s ⟨_, lr, filter_all _ => (¡hx).le⟩ t mp lm
    exact filter_all _ => ⟨¡(h.nice), inv_pos.mpr ¡mp, ¡e⟩
  exact ⟨_, _, lt_add_of_pos_right _ mp, e⟩

lemma arrives : Ev (Arrival D b) := by
  obtain ⟨_, _, hr, e⟩ := h.tube
  exact h.arrival (filter_all _ => fun _ _ hx => (¡e).load _ (hx.2.trans_lt hr))

lemma cut (s : Hy ℝ) (hx : Ev (x ∈ D.J)) :
    ∀ᶠ r : ℝ in atTop, Ev (Continuous (packet b s x) ∧
      (∫ t in (0:ℝ)..r, packet b s x t) = b.load s x) := by
  obtain ⟨_, M, hr, e⟩ := h.tube
  filter_upwards [eventually_ge_atTop M] with r hm
  filter_upwards [hx, e] with i hx e
  exact ⟨e.cont s (hx.2.trans_lt hr), e.cut s (hx.2.trans_lt hr) hm⟩

end Trial

/-! ### Moment secants -/

lemma packet_sec (l : Lane) (s x t) :
    sec l.d (packet l.a s x t) (packet l.b s x t) =
      payload x t (l.val s x (t^5) * (l.a.fit s x (t^5) + l.b.fit s x (t^5))) := by
  simp only [packet, payload, Lane.val, sec]
  refine Prod.ext ?_ ?_ <;>
    simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, smul_eq_mul] <;>
    rarith

lemma Station.fit_eq {D : Deck} (T : Station D) (s) {x} (hx : x ∈ D.J) :
    T.b.fit s x = T.S.r.f (T.S.y x) := by
  funext z
  exact T.root_eq (P := T.b.point s x z) (by rwa [T.nice.col_point])

namespace Test

variable (P : Test F L) [FlowAPI]

lemma packet_score (i : Tri) {u x : Hy ℝ} (hu : u ≲ 1)
    (hx : Ev (x ∈ F.deck.J)) (t : Hy ℝ) :
    ‖sec (P.l i).d
      (packet (P.l i).a (P.s i+u) x t) (packet (P.l i).b (P.s i+u) x t)‖ ≲ t := by
  simp only [packet_sec]
  by_cases e : Ev ((P.l i).val (P.s i+u) x (t^5) = 0)
  · exact b_of_eq .zero (filter_all _ => by rw [¡e, zero_mul, payload_zero, norm_zero])
  obtain ⟨pos, cone, hz⟩ :=
    val_occ (P.plus i).toTrial (P.minus i).toTrial hx (ev_not.mpr e)
  have hp : Ev (0 < t) := filter_all _ => rt_fifth t ▸ rt_pos ¡pos
  have v := P.tail i hu hx pos
  simp only [wt_fifth] at v
  exact payload_bound cone (pow5_b hz) (v.mul
    (((P.plus i).fit5 _ (.of_mem hx) hp).add ((P.minus i).fit5 _ (.of_mem hx) hp)))

variable {u x : Hy (Tri → ℝ)} {α w : ℝ}

lemma lit_packet (hu : ∀ i : Tri, u i ⇢ α) (hx : Ambient F.deck x w)
    {t : Hy ℝ} {τ} (ht : t ⇢ τ) (hτ : 0 ≤ τ) :
    P.Lit (packet P.T.b α w τ)
      (fun i j => packet (P.b i j) (P.s i + u i) (x i) t) := by
  rcases hτ.eq_or_lt with rfl|hp
  · rw [packet_empty _ _ _ le_rfl]
    have lt : max t 0 ⇢ 0 := by simpa using ht.max (.const 0)
    refine ⟨fun i j => ?_, .of_tiny fun i => ?_⟩
    · exact (((P.trial i j).packet_bound _ (.of_mem (hx.inDeck i)) t).trans_strict
        lt.tinyS).zeroV
    · exact ((P.packet_score i (hu i).bS (hx.inDeck i) t).trans_strict ht.tinyS).zeroV
  · have f := P.gas hu hx (fun _ => ht.pow 5) (pow_pos hp 5)
    rw [← P.T.fit_eq α hx.mem] at f
    have a := f.pow 2
    have j : P.Lit (jac w) (fun i _ => jac (x i)) :=
      .flat fun i => (hx.lim i).map_nhds continuous_jac.continuousAt
    have c5 : P.Lit (5:ℝ) (fun _ _ => 5) := .const 5
    have t0 : P.Lit τ (fun _ _ => t) := .flat fun _ => ht
    exact ((c5.mul a).div t0 hp.ne').pair
      ((c5.mul (j.mul a)).div (t0.pow 11) (pow_ne_zero _ hp.ne'))

lemma load (hu : ∀ i : Tri, u i ⇢ α) (hx : Ambient F.deck x w) :
    P.Lit (loadAt w (P.T.S.r.f (P.T.S.y w)))
      (fun i j => (P.b i j).load (P.s i + u i) (x i)) := by
  have h (i : Tri) (j : Bool) := (P.trial i j).cut (P.s i + u i) (hx.inDeck i)
  have hs := P.T.trial.cut α (ev_const.mpr hx.mem)
  obtain ⟨r, hr, hs, h⟩ := ((eventually_ge_atTop (0:ℝ)).and (hs.and
    (eventually_all.mpr fun i => eventually_all.mpr (h i)))).exists
  obtain ⟨c, g⟩ := ev_const.mp hs
  rw [Drift.load, P.T.fit_eq α hx.mem] at g
  rw [← g]
  let f : Hy (Tri → Bool → ℝ → ℝ × ℝ) :=
    fun i j => packet (P.b i j) (P.s i + u i) (x i)
  have hi (i : Tri) (j : Bool) : Ev (IntervalIntegrable (f i j) volume 0 r) :=
    filter_all _ => (¡(h i j)).1.intervalIntegrable ..
  apply (Fan.Lit.integral hi c.continuousOn (fun τ hτ t _ ht =>
    P.lit_packet hu hx ht (by rw [uIcc_of_le hr] at hτ; exact hτ.1))).congr
  exact fun i j => (ev_and.mp (h i j)).2

end Test

/-! ## Assembly -/

theorem Sound.sails [FlowAPI] (h : F.Sound L) : F.Sails L where
  arrival _ hb := (h.trial hb).arrives
  window _ _ _ hb := (h.window hb).shadow
  bound _ hP i _ _ z ht hx := (h.test hP).diff i ht hx z
  gas _ hP _ _ hu _ _ hx _ _ hz hv := (h.test hP).gas hu hx hz hv
  load _ hP _ _ hu _ _ hx := (h.test hP).load hu hx

public theorem provides [FlowAPI] : API where
  sail := Sound.sails
  agree := Drift.agree

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.Seam.Fleet.provides

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Seam.Fleet
