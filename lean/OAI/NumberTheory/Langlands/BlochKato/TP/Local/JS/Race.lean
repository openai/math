module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS.Clash
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS.Lag
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS.Tape
import OAI.NumberTheory.Langlands.BlochKato.TP.Point.RankStone

/-!
# Capacity test with unequal speeds
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS

open DuoLight Real LinearMap

variable {p : ℕ} [Fact p.Prime] {E : Point} (T : Tape E)

abbrev Play (T : Tape E) (A : Type) [Ring A] :=
  ∀ ⦃a b⦄, a ≤ b → A →+* Module.End E.R (T.V a b)

structure Play.Law {A} [Ring A] (R : Play T A) : Prop where
  comm {a b} (h : a ≤ b) (x : A) (s) : s ∈ T.shift h → Commute (R h x) s
  inc {a b c} (h : a ≤ b) (k : b ≤ c) (x : A) :
    R (h.trans k) x ∘ₗ T.inc h k = T.inc h k ∘ₗ R k x
  cut {a b c} (h : a ≤ b) (k : b ≤ c) (x : A) :
    R h x ∘ₗ T.cut h k = T.cut h k ∘ₗ R (h.trans k) x

variable {T}

def Play.Law.sig {A} [Ring A] {R : Play T A} (law : Law T R) (x : A) : T.Signal where
  f h := R h x
  comm h := law.comm h x
  past_inc h k := law.inc h k x
  past_cut h k := law.cut h k x

lemma Play.Law.idem {A} [Ring A] {R : Play T A} (law : Law T R) {x : A} (hx : x*x=x) :
    (law.sig x).Idem :=
  fun h => (map_mul (R h) x x).symm.trans (congrArg (R h) hx)

/-- Depth speed bounds for both lights acting on x-windows. -/
structure Race (R : Play T (DuoLight p)) (l h fx fy : ℝ) : Prop extends Play.Law T R where
  stone {a b} (h : a ≤ b) : E.Stone (T.V a b)
  stop_x {S} (s : 0 ≤ S) (U : Sector p) {c : TiltO p} (hc : c ≠ 0)
    (slow : ∀ r ∈ U, S+1 ≤ r.h * tv c) : R s (X c * beamX U.ind) = 0
  stop_y {S} (s : 0 ≤ S) (V : Sector p) {c : TiltO p} (hc : c ≠ 0)
    (slow : ∀ r ∈ V, fy + exp h * S+1 ≤ r.h * tv c) : R s (Y c * beamY V.ind) = 0
  pass_x {S S'} (s' : 0 ≤ S') (k : S' ≤ S) (U : Sector p) {c : TiltO p} (hc : c ≠ 0)
    (fast : ∀ r ∈ U, r.h * tv c ≤ S'-1) {z} (hz : T.cut s' k z = 0) :
    R (s'.trans k) (beamX U.ind) z ∈ range (R (s'.trans k) (X c))
  pass_y {S S'} (s' : 0 ≤ S') (k : S' ≤ S) (V : Sector p) {c : TiltO p} (hc : c ≠ 0)
    {t : ℝ} (ht : 1 ≤ t) (bound : fx + exp (-l) * t ≤ S')
    (fast : ∀ r ∈ V, r.h * tv c ≤ t-1) {z} (hz : T.cut s' k z = 0) :
    R (s'.trans k) (beamY V.ind) z ∈ range (R (s'.trans k) (Y c))

namespace Race

private lemma swap {M : Type} [AddCommGroup M] [Module E.R M]
    {ρ : DuoLight p →+* Module.End E.R M}
    {x y u v m : DuoLight p} {z : M}
    (xm : u*m = m) (ym : v*m = m)
    (reach : ρ u z ∈ range (ρ x)) (stop : ρ (y*v) = 0) :
    ρ m z ∈ range (ρ ((x-y)*m)) := by
  have zero : ρ (y*m) = 0 := by
    rw [← ym, ← mul_assoc, map_mul, stop, zero_mul]
  obtain ⟨w,hw⟩ := reach
  refine ⟨w, ?_⟩
  rw [sub_mul, map_sub, zero, sub_zero, mul_comm x, map_mul, Module.End.mul_apply, hw,
    ← Module.End.mul_apply, ← map_mul, mul_comm, xm]

variable {R : Play T (DuoLight p)} {l h fx fy : ℝ} (r : Race R l h fx fy)
  {α : ClosureHom ℚ ℚ_[p]} {K : GField} {f : ℕ} {U V : Sector p} {bad : ℤ → Prop} {C : ℝ}
include r

private lemma reach {S} (hs : 0 ≤ S-1) (k : S-1 ≤ S) {x y : TiltO p} (nx : x ≠ 0) (ny : y ≠ 0)
    (clash : Clash U V l h fx fy S (tv x) (tv y)) {m} (sub : pane U V * m = m)
    (z) (hz : T.cut hs k z = 0) :
    R (hs.trans k) m z ∈ range (R (hs.trans k) ((X x - Y y)*m)) := by
  have ux : beamX U.ind * m = m := by conv_lhs => rw [← sub, ← mul_assoc, pane_x, sub]
  have vy : beamY V.ind * m = m := by conv_lhs => rw [← sub, ← mul_assoc, pane_y, sub]
  rcases clash with ⟨lo,t,ht,hi,le⟩|⟨hi,lo⟩
  · rw [← neg_sub _ (X x),neg_mul,map_neg,range_neg]
    exact swap vy ux (r.pass_y hs k V ny ht le hi hz) (r.stop_x _ U nx lo)
  · exact swap ux vy (r.pass_x hs k U nx (by rwa [show S-1-1=S-2 by ring]) hz)
      (r.stop_y _ V ny lo)


theorem vanished
    (prepared : Prepared α K U V l h fx fy bad C f)
    (hq : 4 ≤ p^f)
    (m : DuoLight p) (hm : m*m = m) (sub : pane U V * m = m) (g : Gp p)
    (capacity : ∀ {S} (s : 0 ≤ S) {n}, n*n = n → m*n = n →
      ∀ {i}, Locked (R s) n g i f →
      ∀ {c}, Lift α K c → ∀ {j : ℕ}, C * (S+1) ≤ (p:ℝ)^j →
        (p:ℝ)^f * E.rk (R s (diff g i c ^ p^(j+f) * n)) ≤
          C * (p:ℝ)^i.natAbs * E.rk (R s n))
    (z : DuoLight p)
    -- Error vanishes on good lags
    (ok : ∀ {n}, n*n = n → m*n = n → ∀ {i}, ¬bad i →
      Locked (.id _) n g i f → z*n = 0)
    {a b} (s : a ≤ b) : R s (z*m) = 0 := by
  refine lag_split (R s) hq g z hm fun n id mn i small lock => ?_
  by_cases good : ¬bad i
  · rw [ok id mn good lock, map_zero]
  obtain ⟨S,j,c,big,size,lim,lift,nz,clash⟩ := prepared i small (not_not.mp good)
  have s₀ : 0 ≤ S-1 := by linarith only [big]
  have k := sub_le_self S zero_le_one
  let D := R (s₀.trans k) (diff g i c ^ p^(j+f) * n)
  have zero : R s n = 0 := by
    refine (E.rk_eq_zero _ (r.stone s) (T.finite s)).mp ?_
    refine (r.toLaw.sig n).kill (r.toLaw.idem id) s₀ k D ?_ (by positivity) size
      (capacity _ id mn (lock.map _) lift lim) s
    unfold D
    rw [diff_pow, ← map_pow X, ← map_pow (castBy g), ← map_pow Y]
    apply r.reach s₀ k
    · rw [← norm_ne_zero_iff, norm_castBy]
      exact norm_ne_zero_iff.mpr (pow_ne_zero _ nz)
    · exact pow_ne_zero _ nz
    · rwa [tv_castBy]
    · conv_lhs => rw [← mn, ← mul_assoc, sub, mn]
  rw [map_mul,zero,mul_zero]

end Race
end OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS
