module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE.Power
public import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE.Buy

/-!
# Buying the guards

Tail/strip estimates in side faces, paying only within a radial cap;
free in radial faces.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE


open NNReal MeasureTheory

namespace Buy

variable {ι : Type} {Y : Sky ι} {μ : Measure (Mom ι)} {a : ℝ}
    {e : Aspect} {M : ℝ} {x : Y.R} {σ d t : ℝ} {j : Face ι}

/-- Getting an order gain on a piece x requires buying only within the radial cap 2d.
If the requested face is radial (and threshold high), the low radial piece is zero. -/
private theorem radial_cap {cost : ℝ} (hd : 0 < d) (hc : 0 ≤ cost)
    (hb : Y.Tick 0 σ x) (hσ : σ < d)
    (hx : Y.Edge home (-normal e j) (-t) x) (hr : j.1 = none → 2*d ≤ t)
    (pay : ∀ i sgn, j = (some i,sgn) →
      let y := Y.slice home radial (2*d) x
      Y.Edge home radial (2*d) y →
      Y.Edge home (-side e (i,sgn)) (-t) y →
      Y.better 2 (-d) y →
      Buy μ a Y cost (fun s => s.Z.Tick s.c (-d) (s.f y))) :
    Buy μ a Y cost (fun s => s.Z.Tick s.c (-d) (s.f x)) := by
  let y := Y.slice home radial (2*d) x
  have h₁ : Y.Edge home radial (2*d) y := Y.slice_lo ..
  have h₂ : Y.Edge home (-normal e j) (-t) y := hx.slice ..
  have low : Buy μ a Y cost (fun s => s.Z.Tick s.c (-d) (s.f y)) := by
    rcases j with ⟨_|i, sgn⟩
    · have hz : y = 0 := by
        specialize hr rfl
        cases sgn
        · rw [normal, neg_neg] at h₂
          exact h₂.conflict ((Y.positive ..).mono (by linarith))
        · exact h₁.conflict (h₂.mono (by linarith))
      refine (free (fun s => ?_)).relax hc
      rw [hz,map_zero]
      exact .zero
    · exact pay i sgn rfl h₁ h₂ (((hb.tilt zero_le).slice ..).better (by linarith))
  have high : Y.Tick 1 (-d) (Y.high radial (2*d) x) :=
    (hb.slice ..).raise (Y.slice_lo ..) zero_le (by push_cast; linarith)
  refine low.imp (fun s h => ?_)
  rw [← Y.slice_pair home radial (2*d) x, map_add]
  exact h.add ((s.moves.tick high).tilt s.tilt)

private theorem strip_gain (ht : Temperate μ e M) (ha : 0 < a)
    (hd : 0 < d) (hb : Y.Tick 0 σ x) (hσ : σ < d)
    {u v : ℝ} (htu : t ≤ u) (hv : 0 < v) (hgap : v ≤ t ∨ u ≤ -v)
    (hr : j.1 = none → 2*d ≤ t) :
    Buy μ a Y (M*(2*d)^2*(u-t) / v^3)
      (fun s => s.Z.Tick s.c (-d) (s.Z.strip (normal e j) t u (s.f x))) := by
  let z := Y.strip (normal e j) t u x
  have hz : Y.Edge home (-normal e j) (-t) z := Y.slice_lo ..
  have hbuy : Buy μ a Y (M*(2*d)^2*(u-t) / v^3)
      (fun s => s.Z.Tick s.c (-d) (s.f z)) := by
    refine radial_cap hd ?_ ((hb.slice ..).slice ..) hσ hz hr ?_
    · have := ht.pos
      have := sub_nonneg.mpr htu
      positivity
    · rintro i sgn rfl y hyr hyt ho
      exact strip ht ha (by positivity) hyr hyt (((Y.slice_lo ..).slice ..).slice ..)
        htu hv hgap ho (by linarith) (by linarith)
  refine hbuy.imp (fun s h => ?_)
  rwa [Sky.strip, Sky.high, ← s.moves.slice, ← s.moves.slice]

private theorem tail_gain (ht : Temperate μ e M) (ha : 0 < a)
    {q : ℝ} (hq : 0 < q) (hle : 2*q ≤ 1) (j : Face ι)
    (hb : Y.Tick 0 σ x) (htp : 0 < t) (hσ : σ < q*t) :
    Buy μ a Y (M*(2*q)^2)
      (fun s => s.Z.Tick s.c (-(q*t)) (s.Z.high (normal e j) t (s.f x))) := by
  have hd := mul_pos hq htp
  have hbuy : Buy μ a Y (M*(2*q)^2)
      (fun s => s.Z.Tick s.c (-(q*t)) (s.f (Y.high (normal e j) t x))) := by
    refine radial_cap hd (by have := ht.pos; positivity) (hb.slice ..) hσ (Y.slice_lo ..)
      (fun _ => by linarith [mul_le_mul_of_nonneg_right hle htp.le]) ?_
    rintro i sgn _ y hyr hyt ho
    refine (tail ht ha (by positivity) hyr hyt htp ho (by linarith) (by linarith)).relax ?_
    rw [div_le_iff₀ (by positivity)]
    exact le_of_eq (by ring)
  refine hbuy.imp (fun s h => ?_)
  rwa [Sky.high, ← s.moves.slice]

end Buy

namespace Cert

variable {ι T : Type} [Fintype ι] {B : T → Band ι} {wide : Set T}
    {K C L N : ℕ} {δ : ℝ} {A Atom : Type} [Ring A]
    (c : Cert B wide K C L N δ A Atom)

variable {X Y : Sky ι} {s : ℝ≥0} {p : Dial}
    {u : Option ι → X.R} {G : Extras Atom wide → X.R}

namespace Active

variable {μ : Measure (Mom ι)} {M a : ℝ}

private theorem stairs (h : p.Tuned B wide K C L N δ)
    (ht : Temperate μ p.e M) (ha : 0 < a) (j : Face ι)
    {x : X.R} {b σ : ℝ} (hb : 0 < b) (hx : X.Tick 0 σ x) (hσ : σ < p.r.α*L*b) :
    Buy μ a X (p.stairs L M)
      (fun s => s.Z.Stair s.c p L (normal p.e j) b (s.f x)) := by
  have hp := mul_pos p.r.pos h.L_pos
  have buys := Buy.all (I := Fin (p.n+1)) (fun i =>
    Buy.tail_gain ht ha hp h.rate j hx (mul_pos hb (pow_pos h.L_pos i.val))
      (hσ.trans_le (mul_le_mul_of_nonneg_left
        (le_mul_of_one_le_right hb.le (one_le_pow₀ h.L_one)) hp.le)))
  rw [Fintype.card_fin, Nat.cast_add, Nat.cast_one] at buys
  exact buys.imp (fun _ hs i hi => hs ⟨i,Nat.lt_succ_of_le hi⟩)

omit [Fintype ι] in
private theorem group {I : Type} [Finite I] {pred : I → Prop}
    {n : ℕ} (hn : Nat.card {i // pred i} ≤ n)
    {Q : I → Future X → Prop} {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ i, Buy μ a X b (Q i)) :
    Buy μ a X (n*b) (fun s => ∀ i, pred i → Q i s) := by
  let := Fintype.ofFinite {i // pred i}
  refine ((Buy.all (fun i : {i // pred i} => h i)).relax ?_).imp
    (fun _ hs i hi => hs ⟨i,hi⟩)
  rw [Nat.card_eq_fintype_card] at hn
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hb

variable {c}

private theorem ordinary_jobs [Finite Atom] (r : c.Active X s p u G)
    (ht : Temperate μ p.e M) (ha : 0 < a) (j : Face ι) :
    Buy μ a X ((L:ℝ)^120 * p.stairs L M + (L:ℝ)^203 * p.passenger M)
      (fun s =>
        (∀ i : Atom, c.passenger i = false →
          s.Z.Stair s.c p L (normal p.e j) p.D (s.f (G (.inl i)))) ∧
        ∀ i : Atom, c.passenger i = true →
          s.Z.Tick s.c (-p.d)
            (s.Z.strip (normal p.e j) p.P (p.P+2*p.g) (s.f (G (.inl i))))) := by
  have hp := ht.pos
  rw [← Nat.cast_pow, ← Nat.cast_pow]
  apply Buy.add
  · refine group c.drivers (by unfold Dial.stairs; positivity) (fun i => ?_)
    exact stairs r.tune ht ha j r.tune.D (r.base _) (r.tune.gain.trans_le r.tune.driver)
  · have := r.tune.g
    have := r.tune.P
    refine group c.passengers (by unfold Dial.passenger; positivity) (fun i => ?_)
    have buy := Buy.strip_gain ht ha r.tune.d (r.base (.inl i)) r.tune.gain
      (u := p.P+2*p.g) (j := j) (by linarith) r.tune.P (.inl le_rfl)
      (fun _ => r.tune.floor)
    rw [add_sub_cancel_left] at buy
    exact buy

private theorem special_job (r : c.Active X s p u G)
    (ht : Temperate μ p.e M) (ha : 0 < a) (j : Face ι) (t : wide) :
    Buy μ a X (p.stairs L M + p.wideShell M)
      (fun s =>
        let b := caption B K p.η t j
        s.Z.Stair s.c p L (normal p.e j) p.W (s.f (G (.inr t))) ∧
        s.Z.Tick s.c (-(p.η/4))
          (s.Z.strip (normal p.e j) (b-2*p.γ) b (s.f (G (.inr t))))) := by
  let b := caption B K p.η t j
  have hp := r.tune.eta
  have lt : p.η/8 < p.η/4 := by linarith
  apply Buy.add (stairs r.tune ht ha j r.tune.W (r.base (.inr t)) (lt.trans_le r.tune.far))
  have hg := r.tune.γ
  have gap : p.ζ ≤ b-2*p.γ ∨ b ≤ -p.ζ := by
    have hc : p.ζ + 2*p.γ ≤ |b| := r.tune.clearance _ _
    rcases le_abs.mp hc with h | h
    · left; linarith
    · right; linarith
  have hr : j.1 = none → 2*(p.η/4) ≤ b-2*p.γ := by
    have eq : j.1 = none → b = p.η := by
      rcases j with ⟨_|_, _|_⟩ <;> simp [b,caption,edges]
    intro hj
    rw [eq hj]
    linarith [r.tune.shell]
  have buy := Buy.strip_gain ht ha (by positivity) (r.base (.inr t)) lt
    (by linarith) r.tune.ζ gap hr
  rw [sub_sub_cancel] at buy
  exact buy

theorem jobs [Finite Atom] [Finite wide] (r : c.Active X s p u G)
    (ht : Temperate μ p.e M) (ha : 0 < a) :
    Buy μ a X (p.cost ι wide L M)
      (fun s => ∀ j, c.Guard s.Z s.c p (s.f ∘ G) j) := by
  let := Fintype.ofFinite wide
  rw [Dial.cost,Nat.card_eq_fintype_card]
  exact Buy.all (fun j => ((r.ordinary_jobs ht ha j).add (Buy.all (r.special_job ht ha j))).imp
    (fun _ h => ⟨h.1.1,h.1.2,h.2⟩))

end Active
end Cert
end OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE
