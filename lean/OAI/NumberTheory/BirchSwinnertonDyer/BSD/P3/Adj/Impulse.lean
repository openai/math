module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Adj.Recovery

/-!
# Impulse columns

On a narrow time cell, iterate rewrite jumps through successively padded
frequency intervals. Add impulses across a finite time partition on each
axis, multiply columns from both axes.
-/
@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits


namespace BSD.P3.Adj
open SharedCat P2 Marker
open scoped NNReal

attribute [-simp] End.one_def End.mul_def

open Set

lemma wave_bounds (p : Nat.Primes) (j : ℤ) {t : ℝ} (h : t ∈ Ico 0 (Phase.period p)) :
    Phase.wave p j t ∈ Icc ((p.val : ℝ)^j / p.val) ((p.val : ℝ)^j) := by
  have hp : 0 < (p.val : ℝ) := by exact_mod_cast p.property.pos
  constructor
  · rw [div_eq_mul_inv,Phase.wave]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have := Real.exp_le_exp.mpr (neg_le_neg h.2.le)
    rw [Real.exp_neg,Phase.period,Real.exp_log hp] at this
    exact this
  · exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr h.1))

variable {p : Nat.Primes} {R S : Type*} [Ring R] [Ring S]
variable {L H : WindowActions p R} {F : Profile} {o : Ori}

variable {e : R} {d D : ℝ} {j : ℤ}

/-- Can jump on a range of times. -/
def Fires (L : WindowActions p R) (e : R) (D : ℝ) (j : ℤ) (a : Qbar) (x : R) : Prop :=
  ∀ (o : Ori) {B : Set ℝ}, MeasurableSet B → B ⊆ Ico 0 (Phase.period p) →
    ∀ {I J} {d}, I ≤ o.span → J ≤ o.span →
      (∀ t ∈ B, Leap 1 D I J d (Phase.wave p j t)) →
        L.marker.Jump o a I J d x (L.time B * e)

lemma Fires.relabel {a} {x y : R} (h : Fires L e D j a x)
    (he : L.Clear e) (eq : x * e = y * e) :
    Fires L e D j a y := by
  intro o B hm hb I J d hi hj leap
  have swap : L.marker.proj o I * (L.time B * e) = e * (L.marker.proj o I * L.time B) := by
    rw [← (he.time _).eq,(he.proj ..).left_comm]
  obtain ⟨f,b⟩ := h o hm hb hi hj leap
  constructor
  · rw [mul_assoc, swap, mul_assoc, sub_mul, ← mul_assoc _ e] at f ⊢
    simpa [← mul_assoc,eq] using f
  · have r : y * L.marker.repl o 1 J * e = x * L.marker.repl o 1 J * e := by
      simp only [mul_assoc,← (he.repl ..).eq]
      rw [← mul_assoc,← eq, mul_assoc]
    rw [mul_assoc,swap,← mul_assoc,mul_assoc _ (_ - 1),sub_mul] at b ⊢
    rwa [r]

private lemma advance {a : Qbar} {I J} {x b c : R}
    (h : L.marker.Jump o a I J d x b)
    (hx : L.Clear x) (hc : Commute b c) (hi : L.marker.proj o I * c = c) :
    L.marker.tay o a d * (L.marker.repl o 1 J * c) * b =
      x * (L.marker.tay o a d * c * b) := by
  have e := congrArg (· * c) h.fwd
  rw [zero_mul,mul_assoc,hc.eq,mul_assoc _ (L.marker.proj ..),← mul_assoc (L.marker.proj ..),hi,
    mul_sub, sub_mul, sub_eq_zero, ← (hx.tay ..).eq] at e
  simpa only [mul_assoc] using e

/-- Enough depth and aperture to jump n times. -/
structure Runway (p : Nat.Primes) (D : ℝ) (j : ℤ) (d A : ℝ) (n : ℕ) : Prop where
  pos : 0 < d
  depth : D ≤ d
  step : d ≤ (p.val : ℝ)^j / p.val
  room : d + n * (p.val : ℝ)^j ≤ A

lemma Runway.mono {A n} (r : Runway p D j d A n) {i} (h : i ≤ n) : Runway p D j d A i :=
  { r with room := le_trans (by have := p.prop.pos; gcongr) r.room }

private lemma half_fix (h : L.Laws) (a : Qbar) (hd : 0 < d) :
    L.marker.tay o a d * L.marker.tay o 0 (d/2) = L.marker.tay o 0 (d/2) := by
  have absorb := h.marker.tay_absorb' o a (show d/2 ≤ d by linarith)
  rw [h.marker.tay_zero, ← h.marker.tay_proj o a, ← mul_assoc, absorb]

section OneAxis

variable {ι : Type} {a : ι → Qbar} {x : ι → R} {n : ℕ}
  (h : L.Laws) (he : L.Clear e) (hx : ∀ i, L.Clear (x i))
  (hf : ∀ i, Fires L e D j (a i) (x i))
  (r : Runway p D j d o.aperture n)

include h he hx hf

private lemma walk {B} (hm : MeasurableSet B) (hb : B ⊆ Ico 0 (Phase.period p))
    (hd : 0 < d) (I : ℕ → NonemptyInterval ℝ)
    (hi : I 0 = o.head (d/2)) (hi' : ∀ m ≤ n, I m ≤ o.span)
    (leap : ∀ m < n, ∀ t ∈ B, Leap 1 D (I m) (I (m+1)) d (Phase.wave p j t)) :
    ∃ c, (∀ b, Free L o b → Commute b c) ∧
      L.marker.proj o (I n) * c = c ∧
      ∀ i, L.marker.tay o (a i) d * c * (L.time B * e) =
        (x i)^n * L.marker.tay o 0 (d/2) * (L.time B * e) := by
  induction n with
  | zero =>
    refine ⟨L.marker.tay o 0 (d/2), fun _ hz => hz.tay .., ?_, ?_⟩
    · rw [hi,h.marker.proj_tay]
    · intro i; rw [pow_zero,one_mul,half_fix h _ hd]
  | succ n ih =>
    obtain ⟨c,hc,supp,label⟩ := ih (fun m hm => hi' m (by omega))
      (fun m hm => leap m (by omega))
    refine ⟨L.marker.repl o 1 (I (n+1)) * c, fun _ hz => (hz.repl ..).mul_right (hc _ hz),
      ?_, fun i => ?_⟩
    · rw [← mul_assoc,h.marker.proj_repl (hi' _ le_rfl) (.inr punit_one)]
    · rw [advance (hf i o hm hb (hi' n (by omega)) (hi' _ le_rfl) (leap _ (by omega)))
          (hx _) (hc _ (.clear ((h.clear_time _).mul he))) supp, label, pow_succ']
      simp only [mul_assoc]

omit h he hx hf in
private def Pulse (L : WindowActions p R) (e : R) (a : ι → Qbar) (x : ι → R)
    (o : Ori) (d : ℝ) (n : ℕ) (v : R) : Prop :=
  ∃ c, (∀ b, Free L o b → Commute b c) ∧
    ∀ i, L.marker.tay o (a i) d * c * e = (x i)^n * L.marker.tay o 0 (d/2) * v

omit h he hx hf in
private lemma Pulse.add {v w} (hv : Pulse L e a x o d n v) (hw : Pulse L e a x o d n w) :
    Pulse L e a x o d n (v+w) := by
  obtain ⟨c,hc,hc'⟩ := hv
  obtain ⟨c',hg,hg'⟩ := hw
  exact ⟨c+c', fun _ hb => (hc _ hb).add_right (hg _ hb), fun _ => by
    rw [mul_add,add_mul,hc',hg',mul_add]⟩

include r

private lemma narrow {B} (hm : MeasurableSet B) (hb : B ⊆ Ico 0 (Phase.period p))
    {l u : ℝ} (hl : 0 ≤ l) (hu : u ≤ (p.val : ℝ)^j) (hlu : l ≤ u)
    (hw : ∀ t ∈ B, Phase.wave p j t ∈ Icc l u) (short : n * (u-l) ≤ d/2) :
    Pulse L e a x o d n (L.time B * e) := by
  have := r.pos
  let I (m : ℕ) : NonemptyInterval ℝ :=
    ⟨(m*l,d/2 + m*u), (mul_le_mul_of_nonneg_left hlu (Nat.cast_nonneg m)).trans
      (le_add_of_nonneg_left (by positivity))⟩
  have := hl.trans hlu
  have span (m : ℕ) (hm : m ≤ n) : I m ≤ o.span := by
    change 0 ≤ m*l ∧ d/2 + m*u ≤ o.aperture
    refine ⟨by positivity, le_trans ?_ r.room⟩
    gcongr
    linarith
  have eq : I 0 = o.head (d/2) := by
    have ds : d/2 ≤ o.aperture := by simpa [I] using (span 0 (Nat.zero_le _)).2
    ext <;> simp [I,o.clip_eq (by positivity) ds]
  have leap (m) (mn : m < n) (t) (ht : t ∈ B) :
      Leap 1 D (I m) (I (m+1)) d (Phase.wave p j t) := by
    have step := r.step.trans (wave_bounds p j (hb ht)).1
    refine ⟨by simpa using r.depth.trans step, ?_,step,?_⟩
    · have hw' : ((m+1 : ℕ) : ℝ)*(u-l) ≤ d/2 := le_trans
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr mn) (sub_nonneg.mpr hlu)) short
      change d/2 + _ - _ ≤ _
      linarith
    · constructor
      · change ((m+1 : ℕ) : ℝ)*l ≤ m*l + Phase.wave p j t
        push_cast; linarith [(hw t ht).1]
      · change d/2 + m*u + Phase.wave p j t ≤ d/2 + ((m+1 : ℕ) : ℝ)*u
        push_cast; linarith [(hw t ht).2]
  obtain ⟨c,hc,_,label⟩ := walk h he hx hf hm hb r.pos I eq span leap
  refine ⟨c * L.time B, fun _ hz => (hc _ hz).mul_right (hz.time _), fun i => ?_⟩
  rw [← mul_assoc,mul_assoc _ (L.time B),label]

private lemma bisect {B} (hm : MeasurableSet B) (hb : B ⊆ Ico 0 (Phase.period p))
    {l u : ℝ} (hl : 0 ≤ l) (hu : u ≤ (p.val : ℝ)^j) (hlu : l ≤ u)
    (hw : ∀ t ∈ B, Phase.wave p j t ∈ Icc l u) (m : ℕ) (sz : n * (u-l) ≤ 2^m * (d/2)) :
    Pulse L e a x o d n (L.time B * e) := by
  induction m generalizing B l u with
  | zero => exact narrow h he hx hf r hm hb hl hu hlu hw (by simpa using sz)
  | succ m ih =>
    let z := (l+u)/2
    let S₀ := Phase.wave p j ⁻¹' Iic z
    have ms : MeasurableSet S₀ := measurableSet_Iic.preimage (by unfold Phase.wave; fun_prop)
    have h₁ : l ≤ z := by unfold z; linarith
    have h₂ : z ≤ u := by unfold z; linarith
    rw [pow_succ] at sz
    have pl := ih (hm.inter ms) (inter_subset_left.trans hb) hl (h₂.trans hu) h₁
      (fun t ht => ⟨(hw t ht.1).1,ht.2⟩) (by unfold z; linarith)
    have pr := ih (hm.diff ms) (sdiff_subset.trans hb) (hl.trans h₁) hu h₂
      (fun t ht => ⟨le_of_not_ge ht.2,(hw t ht.1).2⟩) (by unfold z; linarith)
    simpa [← add_mul, L.time.sdiff hm ms] using pl.add pr

private lemma pulse : Pulse L e a x o d n e := by
  let u := (p.val : ℝ)^j
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt (n * (u-0) / (d/2)) (show (1:ℝ)<2 by norm_num)
  have := p.prop.pos
  conv_rhs => rw [← one_mul e, ← h.time_range]
  exact bisect h he hx hf r measurableSet_Ico (subset_refl _) le_rfl le_rfl
    (by positivity) (fun t ht => ⟨(Phase.wave_pos ..).le,(wave_bounds p j ht).2⟩)
    m ((div_lt_iff₀ (half_pos r.pos)).mp hm).le

end OneAxis

private lemma compose {a b c f r s : R}
    (left : a * c * e = r * e) (right : b * f * e = s * e)
    (comm : Commute e (b*f)) (ca : Commute b a) (cc : Commute b c) :
    b * a * (c*f) * e = r * s * e := by
  rw [ca.eq,mul_assoc a b,cc.left_comm,← mul_assoc a c,
    mul_assoc,← comm.eq,← mul_assoc,left,mul_assoc,comm.eq,right,mul_assoc]

lemma impulses_of_fires (joint : L.Joint H) (he : Inert L H e)
    {k : ℕ} {δ : R} {u : Fin k × Fin k → Pair F} {G : Grid k δ}
    {i : ℤ} {D' : ℝ}
    (rx : Runway p D i d o.aperture (2*k)) (ry : Runway p D' j d o.aperture (2*k))
    (hx : ∀ t, Inert L H (G.x t)) (hy : ∀ t, Inert L H (G.y t))
    (fx : ∀ t, Fires L e D i (u t).a (G.x t))
    (fy : ∀ t, Fires H e D' j (u t).b (G.y t)) :
    Impulses L H o d u G e := by
  intro n m h
  obtain ⟨c,hc,lc⟩ := pulse joint.left he.left (fun t => (hx t).left) fx
    (rx.mono (i := n) (by omega))
  obtain ⟨f,hf,lf⟩ := pulse joint.right he.right (fun t => (hy t).right) fy
    (ry.mono (i := m) (by omega))
  refine ⟨c*f, fun _ hb => (hc _ hb.left).mul_right (hf _ hb.right), fun t => ?_⟩
  rw [row,tile,compose (lc t) (lf t)
    ((he.right.tay ..).mul_right (hf _ (.clear he.right)))
    ((joint.symm.clear_tay _ _ _).tay ..)
    (hc _ (.clear (joint.symm.clear_tay _ _ _)))]
  rw [mul_assoc (G.x t ^ n), (((hy t).pow m).left.tay ..).symm.left_comm,
    ((joint.clear_tay _ _ _).tay ..).eq, ← mul_assoc]

end BSD.P3.Adj

end OAI.NumberTheory.BirchSwinnertonDyer
