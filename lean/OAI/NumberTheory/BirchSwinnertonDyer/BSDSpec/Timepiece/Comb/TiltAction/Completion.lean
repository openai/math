module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Filtered
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Enamel

/-!
# Extending layerwise actions on filtered operator rings

Interpolation gives these first on the layers of the inertia tower;
pass to the tilt by density.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb

namespace TiltAction

variable {p : Nat.Primes} {E : Enamel p}

open Filter Topology

def rad (p : Nat.Primes) (a : ℝ) : ℝ := Real.exp (-(a * Real.log (p : ℕ)))

lemma rad_pos (p : Nat.Primes) (a : ℝ) : 0 < rad p a := Real.exp_pos _

lemma v_iff {x : E.T} {a : ℝ} : (a : WithTop ℝ) ≤ E.v x ↔ ‖x‖ ≤ rad p a := by
  unfold Caliber.v val rad
  split
  next hx => simp [hx, (Real.exp_pos _).le]
  next hx =>
    have l : 0 < Real.log (p : ℕ) := Real.log_pos (by exact_mod_cast p.2.one_lt)
    rw [WithTop.coe_le_coe, le_div_iff₀ l, ← Real.log_le_iff_le_exp (by positivity)]
    constructor <;> intro <;> linarith

lemma v_inv {x : E.T} {a : ℝ} (e : E.v x = a) : E.v x⁻¹ = ((-a : ℝ) : WithTop ℝ) := by
  unfold Caliber.v val at *
  split at e
  · simp at e
  · rw [norm_inv, _root_.ite_eq_right (inv_ne_zero ‹_›), Real.log_inv, ← WithTop.coe_eq_coe.mp e]
    rw [← neg_div]

variable {R : Type*} [Ring R] [Filtered R]

def Timely (E : Enamel p) (f : E.T →+* R) : Prop :=
  ∀ ⦃x : E.T⦄ ⦃a : ℝ⦄, (a : WithTop ℝ) ≤ E.v x → Fil a (f x)

lemma Timely.lim {f : E.T →+* R} (hf : Timely E f)
    {x : E.T} {u : ℕ → E.T} (hu : Tendsto u atTop (𝓝 x)) :
    Fil.Lim (fun n => f (u n)) (f x) := by
  intro a
  refine (Metric.tendsto_nhds.mp hu _ (rad_pos p a)).mono fun n hn => ?_
  rw [← map_sub]
  apply hf
  rw [v_iff, ← dist_eq_norm_sub]; exact hn.le

lemma Timely.strong {f : E.T →+* R} (hf : Timely E f)
    {x : E.T} {a : ℝ} (e : E.v x = a) : Strong a (f x) := by
  have hx : x ≠ 0 := by
    rintro rfl
    simp [Caliber.v, val] at e
  exact ⟨hf e.ge, f x⁻¹, by rw [← map_mul, mul_inv_cancel₀ hx, map_one],
    by rw [← map_mul, inv_mul_cancel₀ hx, map_one], hf (v_inv e).ge⟩

variable (E) in
def Exhaustive : Prop := ∀ x ∈ E.L, ∃ H, x ∈ E.layer H

lemma Timely.ext {f g : E.T →+* R} (hf : Timely E f) (hg : Timely E g)
    (cyc : E.Cyclotomic) (ex : Exhaustive E)
    (h : ∀ H, ∀ x : E.layer H, f x = g x) : f = g := by
  ext x
  obtain ⟨u, mem, hu⟩ := mem_closure_iff_seq_limit.mp (cyc.dense x)
  have eq : (fun n => f (u n)) = (fun n => g (u n)) := by
    funext n
    obtain ⟨H, e⟩ := ex _ (mem n)
    exact h H ⟨_, e⟩
  exact (hf.lim hu).unique (eq.symm ▸ hg.lim hu)

lemma mem_mono {H K : E.Level} (e : K ≤ H) : E.layer H ≤ E.layer K := by
  intro x hx
  rw [E.mem] at *
  exact ⟨hx.1, fun g hg => hx.2 g (e hg)⟩

lemma extend [Filtered.Complete R] (cyc : E.Cyclotomic) (ex : Exhaustive E)
    (f : ∀ H, E.layer H →+* R)
    (order : ∀ H n x, E.Order H n x.val → Fil (E.h H * n) (f H x))
    (transition : ∀ H K, K ≤ H → ∀ (x : E.layer H) (y : E.layer K),
      y.val = x.val → f H x = f K y) :
    ∃ g : E.T →+* R, Timely E g ∧ ∀ H (x : E.layer H), g x = f H x := by
  let P (x : E.T) (r : R) := ∃ H, ∃ m : x ∈ E.layer H, f H ⟨x, m⟩ = r
  have submul {x y : E.T} {r s : R} (px : P x r) (py : P y s) :
      P (x-y) (r-s) ∧ P (x*y) (r*s) := by
    obtain ⟨H, m, rfl⟩ := px
    obtain ⟨K, n, rfl⟩ := py
    let x' : E.layer (H ⊓ K) := ⟨_, mem_mono inf_le_left m⟩
    let y' : E.layer (H ⊓ K) := ⟨_, mem_mono inf_le_right n⟩
    rw [transition _ _ inf_le_left _ x' rfl, transition _ _ inf_le_right _ y' rfl]
    exact ⟨⟨H⊓K, (x'-y').2, map_sub (f _) x' y'⟩, ⟨H⊓K, (x'*y').2, map_mul (f _) x' y'⟩⟩
  have pf {x r} (px : P x r) {a} (e : ‖x‖ ≤ rad p a) : Fil a r := by
    obtain ⟨H, m, rfl⟩ := px
    by_cases h : x = 0
    · subst x; change Fil _ (f H 0); rw [map_zero]; exact Fil.zero
    obtain ⟨n, v⟩ := cyc.discrete H x m h
    exact (order H n _ v).mono (WithTop.coe_le_coe.mp ((v_iff.mpr e).trans (le_of_eq v)))
  let Q (x : E.T) (r : R) := ∃ u v, (∀ n, P (u n) (v n)) ∧ Tendsto u atTop (𝓝 x) ∧ Fil.Lim v r
  have any (x) : ∃ r, Q x r := by
    obtain ⟨u, mem, hu⟩ := mem_closure_iff_seq_limit.mp (cyc.dense x)
    have step (n) : ∃ r, P (u n) r := by
      obtain ⟨H, m⟩ := ex _ (mem n)
      exact ⟨_, H, m, rfl⟩
    choose v hv using step
    have c : Fil.Cauchy v := by
      intro a
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu.cauchySeq _ (rad_pos p a)
      exact ⟨N, fun i hi j hj => pf (submul (hv i) (hv j)).1
        (by rw [← dist_eq_norm_sub]; exact (hN i hi j hj).le)⟩
    obtain ⟨r, l⟩ := c.lim
    exact ⟨r, u, v, hv, hu, l⟩
  have qsm {x y r s} (qx : Q x r) (qy : Q y s) :
      Q (x-y) (r-s) ∧ Q (x*y) (r*s) := by
    obtain ⟨_, _, a, b, c⟩ := qx
    obtain ⟨_, _, a', b', c'⟩ := qy
    exact ⟨⟨_, _, fun n => (submul (a n) (a' n)).1, b.sub b', c.sub c'⟩,
      ⟨_, _, fun n => (submul (a n) (a' n)).2, b.mul b', c.mul c'⟩⟩
  have qf {x r} (q : Q x r) {a} (e : ‖x‖ ≤ rad p a) : Fil a r := by
    obtain ⟨u, v, m, l, h⟩ := q
    refine h.fil ((Metric.tendsto_nhds.mp l _ (rad_pos p a)).mono fun n hn => pf (m n) ?_)
    rw [dist_eq_norm_sub] at hn
    simpa using (IsUltrametricDist.norm_add_le_max (u n-x) x).trans (max_le hn.le e)
  choose g good using any
  have uniq {x r} (q : Q x r) : g x = r :=
    Fil.eq fun a => qf (qsm (good _) q).1 (by simpa using (rad_pos p a).le)
  have sg (x y) := uniq (qsm (good x) (good y)).1
  have extendsF (H) (x : E.layer H) : g x = f H x :=
    uniq ⟨_, _, fun _ => ⟨H, x.2, rfl⟩, tendsto_const_nhds, Fil.Lim.const _⟩
  exact ⟨{
    toFun := g
    map_zero' := by simpa using extendsF ⊤ 0
    map_one' := by simpa using extendsF ⊤ 1
    map_add' := fun x y => by rw [← sub_eq_iff_eq_add, ← sg, add_sub_cancel_right]
    map_mul' := fun x y => uniq (qsm (good x) (good y)).2
    }, fun {x _} e => qf (good x) (v_iff.mp e), extendsF⟩

lemma Timely.intertwine {f : E.T →+* R} (hf : Timely E f)
    (cyc : E.Cyclotomic) (ex : Exhaustive E)
    {τ : E.T → E.T} (ht : Continuous τ) (φ : R →+* R)
    (cont : ∀ a, ∃ b, ∀ x, Fil b x → Fil a (φ x))
    (layer : ∀ H, ∀ x : E.layer H, φ (f x) = f (τ x)) (x : E.T) :
    φ (f x) = f (τ x) := by
  obtain ⟨u, m, h⟩ := mem_closure_iff_seq_limit.mp (cyc.dense x)
  refine Fil.Lim.unique ?_ (hf.lim (ht.continuousAt.tendsto.comp h))
  intro a
  obtain ⟨b, k⟩ := cont a
  refine (hf.lim h b).mono fun n hn => ?_
  obtain ⟨H, t⟩ := ex _ (m n)
  change Fil a (f (τ (⟨u n, t⟩ : E.layer H)) - _)
  rw [← layer, ← map_sub]
  exact k _ hn

open Polynomial in
lemma const_mem {n : ℕ} (hn : 0 < n) {x : E.T} (hx : x ^ ((p : ℕ)^n) = x) :
    x ∈ E.L := by
  apply (E.sep _).mpr
  have s : Polynomial.Separable (X ^ ((p : ℕ)^n) - X : Polynomial E.F) := by
    refine ⟨0, -1, ?_⟩
    rw [map_sub, derivative_X_pow, Nat.cast_pow, CharP.cast_eq_zero E.F p,
      zero_pow hn.ne']
    simp; ring
  apply s.of_dvd
  exact minpoly.dvd _ _ (by simp [hx])

end TiltAction
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb
