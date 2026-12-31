module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveMachineEngineAD
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastAdd
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Cone correction with a scale of wallets

A range of widths, with permitted corrections and residuals increasing
with width. We allow a step to a strictly larger width at each correction.
Thus even if one can only approximately right-invert the leading
linearization with *some* widening, we can still solve exactly over
the field. We also allow a (closed convex) cone constraint on increments.

* `Advances`: the linear advance hypothesis. Includes costs and gains.
* `Advances.solve`: solve a nonlinear equation with small residual.
* `Advances.solve_pair`: solve in parallel for an operator and its small
  perturbation, controlling *relative* differences even in the cone.
* `OnBall.interp`: estimate residual for a third operator at an
  interpolated solution.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Engine

set_option autoImplicit false

public section
noncomputable section

open scoped RealArith

open scoped FastAdd
open ZoomCalc Filter Set
variable [Zoom]
variable {E F : Type}
variable [AddCommGroup E] [Module K E] [Prices E]
variable [AddCommGroup F] [Module K F] [Prices F]

/-- Cone closed also for ambient price convergence. -/
structure Cone (C : Set E) : Prop where
  zero : 0 ∈ C
  add {x y} : x ∈ C → y ∈ C → x+y ∈ C
  smul {c : K} {x} : 0 ≤ c → x ∈ C → c • x ∈ C
  limit {s x} : Convs s x → (∀ n, s n ∈ C) → x ∈ C

theorem Cone.univ : Cone (univ : Set E) :=
  ⟨trivial, fun _ _ => trivial, fun _ _ => trivial, fun _ _ => trivial⟩

theorem Cone.prod {C : Set E} {D : Set F} (hC : Cone C) (hD : Cone D) : Cone (C ×ˢ D) where
  zero := ⟨hC.zero, hD.zero⟩
  add hx hy := ⟨hC.add hx.1 hy.1, hD.add hx.2 hy.2⟩
  smul hc hx := ⟨hC.smul hc hx.1, hD.smul hc hx.2⟩
  limit {s _} hs h := ⟨hC.limit (s := fun n => (s n).1)
      (fun p => (hs p).mono fun _ f => f.1) (fun n => (h n).1),
    hD.limit (s := fun n => (s n).2) (fun p => (hs p).mono fun _ f => f.2) (fun n => (h n).2)⟩

/-- Approximate right inverse at cost `d` with gain `g`, with cone
and with width increment. -/
@[expose] def Advances (W : ℝ → Wallet E) (V : ℝ → Wallet F)
    (C : Set E) (l h d g : ℝ) (L : E → F) : Prop :=
  ∀ r s, l ≤ r → r < s → s ≤ h → ∀ y, V r 0 y →
    ∃ v ∈ C, W s (-d) v ∧ V s g (L v - y)

variable {W : ℝ → Wallet E} {V : ℝ → Wallet F} {C : Set E}
variable {l h d g a b : ℝ} {L : E → F}

namespace Advances

theorem weaken (H : Advances W V C l h d g L) {d' g'} (hd : d ≤ d') (hg : g' ≤ g) :
    Advances W V C l h d' g' L := by
  intro _ _ hr hrs hs _ hy
  obtain ⟨v, hc, hv, he⟩ := H _ _ hr hrs hs _ hy
  exact ⟨v, hc, hv.mono (neg_le_neg hd), he.mono hg⟩

theorem restrict (H : Advances W V C l h d g L) {l' h'} (hl : l ≤ l') (hh : h' ≤ h) :
    Advances W V C l' h' d g L :=
  fun _ _ hr hrs hs => H _ _ (hl.trans hr) hrs (hs.trans hh)

theorem cone (H : Advances W V C l h d g L) {D : Set E} (hD : C ⊆ D) :
    Advances W V D l h d g L := by
  intro _ _ hr hrs hs _ hy
  obtain ⟨v, hc, hv, he⟩ := H _ _ hr hrs hs _ hy
  exact ⟨v, hD hc, hv, he⟩

theorem transfer (H : Advances W V C l h d g L) {L'}
    (hd : ∀ s ∈ Icc l h, ∀ v, W s (-d) v → V s g (L' v - L v)) :
    Advances W V C l h d g L' := by
  intro _ _ hr hrs hs _ hy
  obtain ⟨v, hc, hv, he⟩ := H _ _ hr hrs hs _ hy
  exact ⟨v, hc, hv, (hd _ ⟨hr.trans hrs.le, hs⟩ v hv).sub_trans he⟩

/-- Same approximation on arbitrary residual sizes, by homogeneity. -/
theorem at_price (H : Advances W V C l h d g L) (hc : Cone C)
    {r s : ℝ} (hr : l ≤ r) (hrs : r < s) (hs : s ≤ h)
    (hd : ∀ v, (W s).Has v → ∀ c : K, L (c • v) = c • L v)
    {p : ℝ} {y : F} (hy : V r p y) :
    ∃ v ∈ C, W s (p-d) v ∧ V s (p+g) (L v - y) := by
  have hy' := hy.smul (.mon (-p))
  rw [neg_add_cancel, mon_neg] at hy'
  obtain ⟨v, hm, hv, he⟩ := H _ _ hr hrs hs _ hy'
  refine ⟨_, hc.smul (mon_pos p).le hm, hv.smul (.mon p), ?_⟩
  have e := he.smul (.mon p)
  rwa [smul_sub, smul_inv_smul₀ (mon_pos _).ne', ← hd v hv.has] at e

end Advances

/-! ## Passing to a limit -/

-- We need wallet-tail summation for arbitrary positive gain.

private theorem series {U : Wallet E} [PriceGroup E] [PriceComplete E] {z : ℕ → E}
    {P : ℕ → ℝ} (hm : Monotone P) (ht : Tendsto P atTop atTop)
    (hs : ∀ n, U (P n) (z (n+1)-z n)) :
    ∃ x, Convs z x ∧ ∀ n, U (P n) (x-z n) := by
  obtain ⟨x, hx⟩ := (priceCauchy_of_succ fun p =>
    (ht.eventually (eventually_ge_atTop p)).mono fun n h => (hs n).price.mono h).complete
  refine ⟨x, hx, fun n => .limit (hx.limZ.sub (.const (z n))).convs ?_⟩
  filter_upwards [eventually_ge_atTop n] with k hk
  induction k, hk using Nat.le_induction with
  | base => rw [sub_self]; exact .zero
  | succ k hk ih => exact ((hs k).mono (hm hk)).sub_trans ih

variable [Arcs E] [Gauze E] [Arcs F] [Gauze F] [ArcTheory]
variable {f : E → F} {o x : E} {y : F} {r s p q : ℝ}

omit [Zoom] [ArcTheory] in
private theorem chain {α : Type} (P : ℕ → α → Prop) (R : ℕ → α → α → Prop)
    {x : α} (hx : P 0 x)
    (step : ∀ n z, P n z → ∃ w, P (n+1) w ∧ R n z w) :
    ∃ z : ℕ → α, z 0 = x ∧ (∀ n, P n (z n)) ∧ ∀ n, R n (z n) (z (n+1)) := by
  choose w hw hr using step
  let z (n) : {y // P n y} := Nat.rec (motive := fun n => {y // P n y}) ⟨x, hx⟩
    (fun n y => ⟨w n y.1 y.2, hw n y.1 y.2⟩) n
  exact ⟨fun n => (z n).1, rfl, fun n => (z n).2, fun n => hr n _ _⟩

private theorem solve_limit {U : Wallet E} {V : Wallet F}
    (hc : Cone C) (hf : OnBall U V a b f o)
    {P : ℕ → ℝ} (hm : Monotone P) (ht : Tendsto P atTop atTop)
    {z : ℕ → E} (hz : ∀ n, z n ∈ U.ball a o)
    (he : ∀ n, V (P n) (f (z n)-y))
    (hs : ∀ n, z (n+1)-z n ∈ C ∧ U (P n-d) (z (n+1)-z n)) :
    ∃ x, f x = y ∧ x-z 0 ∈ C ∧ U (P 0-d) (x-z 0) := by
  obtain ⟨x, hx, hp⟩ := series (fun _ _ h => sub_le_sub_right (hm h) d)
    (tendsto_atTop_add_const_right _ (-d) ht) (fun n => (hs n).2)
  have hx' : x ∈ U.ball a o := Wallet.mem_ball.mpr
    (.limit (hx.limZ.sub (.const o)).convs (.of_forall hz))
  refine ⟨x, eq_of_price fun q => ?_, hc.limit (hx.limZ.sub (.const (z 0))).convs ?_, hp 0⟩
  · obtain ⟨n, hn, hn'⟩ := ((ht.eventually (eventually_ge_atTop q)).and
      (ht.eventually (eventually_ge_atTop (q-b+d+a)))).exists
    exact (((hf.lip hx' (hz n) (hp n)).mono (by rarith [hn'])).sub_trans
      ((he n).mono hn)).price
  · intro n
    induction n with
    | zero => rw [sub_self]; exact hc.zero
    | succ n ih => simpa only [sub_add_sub_cancel] using hc.add (hs n).1 ih

/-! ## Solver -/

namespace Advances

theorem step
    (H : Advances W V C l h d g (difZ f o))
    (hc : Cone C)
    (hw : MonotoneOn W (Icc l h))
    (hf : ∀ u ∈ Icc l h, OnBall (W u) (V u) a b f o)
    (ha : a ≤ p) (hg : g ≤ b+p-2*a-d) (hp : p ≤ q-d)
    (hr : l ≤ r) (hrs : r < s) (hs : s ≤ h)
    (hx : W r p (x-o)) (he : V r q (f x-y)) :
    ∃ x', (W s p (x'-o) ∧ V s (q+g) (f x'-y)) ∧ x'-x ∈ C ∧ W s (q-d) (x'-x) := by
  have hs' : s ∈ Icc l h := ⟨hr.trans hrs.le, hs⟩
  have f' := hf s hs'
  obtain ⟨v, hvc, hv, hv'⟩ := H.at_price hc hr hrs hs
    (fun _ => f'.difZ_smul Wallet.ball_self) he.sub_symm
  replace hx := hx.incl (hw ⟨hr, hrs.le.trans hs⟩ hs' hrs.le)
  have hv'' : W s (q-d) (x+v-x) := by rwa [add_sub_cancel_left]
  refine ⟨_, ⟨(hv''.mono hp).sub_trans hx, ?_⟩, by rwa [add_sub_cancel_left], hv''⟩
  have ht := (f'.secant ha hp hx hv'').mono (show q+g ≤ _ by rarith [hg])
  rw [add_sub_cancel_left] at ht
  have h := ht.sub_trans hv'
  rwa [sub_sub_sub_cancel_right] at h

/-- Solve starting from `x` with residual price `q`. -/
theorem solve
    (H : Advances W V C l h d g (difZ f o))
    (hc : Cone C) (hg0 : 0 < g)
    (hw : MonotoneOn W (Icc l h)) (hv : MonotoneOn V (Icc l h))
    (hf : ∀ u ∈ Icc l h, OnBall (W u) (V u) a b f o)
    (ha : a ≤ p) (hg : g ≤ b+p-2*a-d) (hp : p ≤ q-d)
    (hr : l ≤ r) (hrs : r < s) (hs : s ≤ h)
    (hx : W r p (x-o)) (he : V r q (f x-y)) :
    ∃ x', f x' = y ∧ x'-x ∈ C ∧ W s (q-d) (x'-x) := by
  obtain ⟨w, hw', hwi, _⟩ := exists_seq_strictMono_tendsto' hrs
  have hri : r ∈ Icc l h := ⟨hr, hrs.le.trans hs⟩
  have hsi : s ∈ Icc l h := ⟨hr.trans hrs.le, hs⟩
  have hi (n) : w n ∈ Icc l h := ⟨hr.trans (hwi n).1.le, (hwi n).2.le.trans hs⟩
  let P (n : ℕ) := q+n*g
  have h0 : P 0 = q := by simp [P]
  have hm : Monotone P := fun _ _ h => add_le_add_right
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) hg0.le) q
  have ht : Tendsto P atTop atTop := tendsto_atTop_add_const_left _ _
    (tendsto_natCast_atTop_atTop.atTop_mul_const hg0)
  obtain ⟨z, heq, hz, hd⟩ := chain
    (fun n u => W (w n) p (u-o) ∧ V (w n) (P n) (f u-y))
    (fun n u v => v-u ∈ C ∧ W (w (n+1)) (P n-d) (v-u))
    ⟨hx.incl (hw hri (hi _) (hwi 0).1.le),
      (h0.symm ▸ he.incl (hv hri (hi _) (hwi 0).1.le))⟩ (by
      intro n u hu
      rw [show P (n+1) = P n+g by simp only [P, Nat.cast_add, Nat.cast_one]; rarith]
      apply H.step hc hw hf ha hg _ (hi n).1 (hw' (Nat.lt_succ_self n)) (hi _).2 hu.1 hu.2
      exact hp.trans (sub_le_sub_right (h0.ge.trans (hm (Nat.zero_le n))) d))
  rw [← heq, ← h0]
  exact solve_limit hc (hf s hsi) hm ht
    (fun n => ((hz n).1.mono ha).incl (hw (hi n) hsi (hwi n).2.le))
    (fun n => (hz n).2.incl (hv (hi n) hsi (hwi n).2.le))
    (fun n => ⟨(hd n).1, (hd n).2.incl (hw (hi _) hsi (hwi _).2.le)⟩)

/-- Solve with starting point the center and target zero. -/
theorem solve_zero
    (H : Advances W V C l h d g (difZ f o))
    (hc : Cone C) (hg0 : 0 < g)
    (hw : MonotoneOn W (Icc l h)) (hv : MonotoneOn V (Icc l h))
    (hf : ∀ u ∈ Icc l h, OnBall (W u) (V u) a b f o)
    (ha : a ≤ q-d) (hg : g ≤ b+(q-d)-2*a-d)
    (hr : l ≤ r) (hrs : r < s) (hs : s ≤ h)
    (he : V r q (f o)) :
    ∃ v ∈ C, W s (q-d) v ∧ f (o+v) = 0 := by
  obtain ⟨x', hx', hc, hw⟩ := H.solve hc hg0 hw hv hf ha hg le_rfl hr hrs hs
    (x := o) (by rw [sub_self]; exact .zero) (y := 0) (by rw [sub_zero]; exact he)
  exact ⟨_, hc, hw, by rwa [add_sub_cancel]⟩

theorem perturb {f' : E → F}
    (H : Advances W V C l h d g (difZ f o))
    (hf : ∀ r ∈ Icc l h, OnBall (W r) (V r) a b f o)
    (hp : ∀ r ∈ Icc l h, OnBall (W r) (V r) p q (fun x => f' x-f x) o)
    (hg : g ≤ q-p-d) :
    Advances W V C l h d g (difZ f' o) := by
  refine H.transfer fun u hu v hv => ?_
  have hd := ((hp u hu).hasDifZ Wallet.ball_self hv.has).add
    ((hf u hu).hasDifZ Wallet.ball_self hv.has)
  simp only [sub_add_cancel] at hd
  rw [hd.difZ, add_sub_cancel_right]
  exact ((hp u hu).derivative Wallet.ball_self hv).mono (by rarith [hg])

/-- Transfer via derivative estimate on unit directions. -/
theorem transfer_difZ {f' : E → F} {o' : E}
    (H : Advances W V C l h d g (difZ f o))
    (hf : ∀ r ∈ Icc l h, OnBall (W r) (V r) a b f o)
    (hf' : ∀ r ∈ Icc l h, OnBall (W r) (V r) p q f' o')
    (he : ∀ r ∈ Icc l h, ∀ v, W r 0 v → V r (d+g) (difZ f' o' v - difZ f o v)) :
    Advances W V C l h d g (difZ f' o') := by
  refine H.transfer fun u hu v hv => ?_
  apply (Wallet.smul_iff (.mon d)).mp
  rw [smul_sub, ← (hf u hu).difZ_smul Wallet.ball_self hv.has,
    ← (hf' u hu).difZ_smul Wallet.ball_self hv.has]
  exact he u hu _ ((add_neg_cancel d) ▸ hv.smul (.mon d))

end Advances

/-! ## Interpolation -/

namespace OnBall
variable {U : Wallet E} {V : Wallet F} {x y : E} {c : K}

theorem interp_remainder (hf : OnBall U V a b f o) (hc : Price 0 c)
    (hx : x ∈ U.ball a o) (hy : y ∈ U.ball a o)
    (hp : U p (y-x)) :
    V (b+2*(p-a)) (f (x+c • (y-x)) - f x - c • (f y-f x)) := by
  have hz := Wallet.add_mem_ball hx ((Wallet.diff_mem hy hx).smul0 hc)
  have hr := hf.remainder hz hx (by rw [add_sub_cancel_left]; exact hp.smul0 hc)
  rw [add_sub_cancel_left, hf.difZ_smul hx hp.has] at hr
  have hv := (hf.remainder hy hx hp).smul0 hc
  rw [smul_sub] at hv
  exact hr.sub_trans hv.sub_symm

/-- Interpolate solutions of `f` and its perturbation `f₁` for a third
operator `f₂`. Here `q` is any price satisfying the three bounds. -/
theorem interp {f₁ f₂ : E → F} {t : ℝ}
    (hf : OnBall U V a b f o) (hc : Price 0 c)
    (hf₁ : OnBall U V a t (fun z => f₁ z - f z) o)
    (hf₂ : ∀ z ∈ U.ball a o, V q (f₂ z - f z - c • (f₁ z-f z)))
    (hx : x ∈ U.ball a o) (hy : y ∈ U.ball a o)
    (hx' : f x = 0) (hy' : f₁ y = 0)
    (hp : U p (y-x)) (ht : q ≤ t+(p-a)) (hb : q ≤ b+2*(p-a)) :
    V q (f₂ (x+c • (y-x))) := by
  have hz := Wallet.add_mem_ball hx ((Wallet.diff_mem hy hx).smul0 hc)
  have hz' : U p (x+c • (y-x)-x) := by rw [add_sub_cancel_left]; exact hp.smul0 hc
  have h₁ := ((hf₁.lip hz hy (hz'.sub_trans hp.sub_symm)).mono ht).smul0 hc
  rw [smul_sub, hy', zero_sub, smul_neg] at h₁
  have h₂ := (hf₂ _ hz).sub_trans h₁
  rw [sub_sub, ← sub_eq_add_neg] at h₂
  have h := (hf.interp_remainder hc hx hy hp).mono hb
  rw [hx', sub_zero, sub_zero] at h
  have hh := h₂.add h
  rwa [sub_add_cancel] at hh

end OnBall

/-! ## The paired solve

In variables `u,v` in the cone we solve the two equations at

`x=o+(u+v)`, `y=x+θ•u`, respectively,

where `θ` is a small parameter. This enforces a tight relationship:
not only `x-o` but also `θ⁻¹•(y-x)` and `(x-o)-θ⁻¹•(y-x)` are
constrained to the cone.

Taking a scaled difference of equations, at zero perturbation we have
a diagonal system to first order, and can use the same advance. Only
the actual operator perturbation pays a division by `θ`.
-/

namespace Pair

section

-- Auxiliary expressions independent of regularity.

private def one (f : E → F) (o : E) (z : E × E) :=
  f (o+(z.1+z.2))

private def two (f : E → F) (o : E) (θ : K) (z : E × E) :=
  f (o+((z.1+z.2)+θ • z.1))

private def obj (f f' : E → F) (o : E) (θ : K) (z : E × E) :=
  let d := θ⁻¹ • (two f' o θ z - one f o z)
  (d, one f o z - d)
end

variable {U : Wallet E} {V : Wallet F} {θ : K} {t : ℝ} {f' : E → F}

private theorem base_deriv (hf : OnBall U V a b f o) (hne : θ ≠ 0)
    {u v : E} (hu : U.Has u) (hv : U.Has v) :
    difZ (obj f f o θ) 0 (u,v) = (difZ f o u, difZ f o v) := by
  have h1 : HasDifZ (one f o) 0 (u,v) (difZ f o (u+v)) :=
    (hf.hasDifZ Wallet.ball_self (hu.add hv)).congr_line (.of_forall fun c => by
      rw [one, zero_add, smul_add]; rfl)
  have h2 : HasDifZ (two f o θ) 0 (u,v) (difZ f o (u+v+θ • u)) :=
    (hf.hasDifZ Wallet.ball_self ((hu.add hv).add (hu.smul θ))).congr_line
      (.of_forall fun c => by
        rw [two, zero_add, smul_add, smul_add, smul_comm c θ]; rfl)
  have hd := (h2.sub h1).const_smul θ⁻¹
  rw [hf.difZ_add Wallet.ball_self (hu.add hv) (hu.smul θ), add_sub_cancel_left,
    hf.difZ_smul Wallet.ball_self hu, inv_smul_smul₀ hne] at hd
  have he := h1.sub hd
  rw [hf.difZ_add Wallet.ball_self hu hv, add_sub_cancel_left] at he
  exact (hd.pair he).difZ

section
omit [ArcTheory]

omit [Arcs E] [Gauze E] in
private theorem mem (hh : Price 0 θ) {z} (hz : z ∈ (U.prod U).ball a 0) :
    o+(z.1+z.2) ∈ U.ball a o ∧ o+(z.1+z.2+θ • z.1) ∈ U.ball a o ∧ U a z.1 := by
  rw [Wallet.mem_ball, sub_zero, Wallet.prod_iff] at hz
  have hu := hz.1.add hz.2
  exact ⟨Wallet.add_mem_ball Wallet.ball_self hu,
    Wallet.add_mem_ball Wallet.ball_self (hu.add (hz.1.smul0 hh)), hz.1⟩

private theorem hol_obj (hf : Hol f (U.ball a o)) (hf' : Hol f' (U.ball a o)) (hh : Price 0 θ) :
    Hol (obj f f' o θ) ((U.prod U).ball a 0) := by
  intro z hz hm
  have h1 := hf ((Arc.const o).gadd (hz.fst.gadd hz.snd)) fun _ ht =>
    (mem hh (hm ht)).1
  have h2 := hf' ((Arc.const o).gadd ((hz.fst.gadd hz.snd).gadd
    ((Arc.const θ).gsmul hz.fst))) fun _ ht => (mem hh (hm ht)).2.1
  have h := (Arc.const θ⁻¹).gsmul (h2.gsub h1)
  exact h.pair (h1.gsub h)

private theorem pert
    (hf : Hol f (U.ball a o)) (hf' : Hol f' (U.ball a o))
    (hh : ExactPrice t θ) (ht : 0 ≤ t)
    (hd : ∀ x ∈ U.ball a o, V (t+q) (f' x-f x)) :
    OnBall (U.prod U) (V.prod V) a q (fun z => obj f f' o θ z - obj f f o θ z) 0 := by
  have hh' := hh.price.mono ht
  refine .of_bound ((hol_obj hf hf' hh').gsub (hol_obj hf hf hh')) fun z hz => ?_
  rw [Wallet.prod_iff, obj, obj, Prod.fst_sub, Prod.snd_sub]
  have h : V q (θ⁻¹ • (two f' o θ z - one f o z) -
      θ⁻¹ • (two f o θ z - one f o z)) := by
    rw [← smul_sub, sub_sub_sub_cancel_right]
    have g := (hd _ (mem hh' hz).2.1).smul hh.inv.price
    rwa [neg_add_cancel_left] at g
  exact ⟨h, by rw [sub_sub_sub_cancel_left]; exact h.sub_symm⟩

omit [Arcs E] [Gauze E] [Prices E] [Arcs F] [Gauze F] in
private theorem price_obj_zero
    (hh : ExactPrice t θ) (hf : V q (f o)) (hd : V (t+q) (f' o-f o)) :
    V.prod V q (obj f f' o θ 0) := by
  have h := hd.smul hh.inv.price
  rw [neg_add_cancel_left] at h
  simp only [obj, one, two, Prod.fst_zero, Prod.snd_zero, add_zero, smul_zero]
  exact ⟨h, hf.sub h⟩

omit [Arcs E] [Gauze E] [Prices E] [Arcs F] [Gauze F] [Prices F] in
private theorem solved (hne : θ ≠ 0) {z : E × E} (hz : obj f f' o θ z = 0) :
    f (o+(z.1+z.2)) = 0 ∧ f' (o+(z.1+z.2)+θ • z.1) = 0 := by
  rw [obj, Prod.mk_eq_zero] at hz
  obtain ⟨h1, h2⟩ := hz
  rw [h1, sub_zero] at h2
  rw [h2, sub_zero] at h1
  rw [add_assoc]
  exact ⟨h2, (smul_eq_zero.mp h1).resolve_left (inv_ne_zero hne)⟩

end

private theorem base (hf : OnBall U V a b f o) (hh : ExactPrice t θ) (ht : 0 ≤ t) :
    OnBall (U.prod U) (V.prod V) a b (obj f f o θ) 0 := by
  refine ⟨hol_obj hf.hol hf.hol (hh.price.mono ht), fun z hz => ?_⟩
  obtain ⟨h1, h2, hu⟩ := mem (o := o) (hh.price.mono ht) hz
  have hd : V b (θ⁻¹ • (two f o θ z - one f o z)) := by
    have h := (hf.lip h2 h1 (p := t+a) (by
      rw [← add_assoc, add_sub_cancel_left]
      exact hu.smul hh.price)).smul hh.inv.price
    rwa [add_sub_cancel_right, add_comm b t, neg_add_cancel_left] at h
  have he : obj f f o θ 0 = (0, f o) := by
    simp [obj, one, two]
  rw [he, Wallet.prod_iff, obj, Prod.fst_sub, Prod.snd_sub, sub_zero, sub_right_comm]
  exact ⟨hd, (hf.bound _ h1).sub hd⟩

end Pair

namespace Advances
open Pair

/-- Solve in parallel for a perturbation, coupling the solutions so even
their normalized difference is in the cone. -/
theorem solve_pair {θ : K} {t : ℝ} {f' : E → F}
    (H : Advances W V C l h d g (difZ f o))
    (hc : Cone C) (hg0 : 0 < g)
    (hw : MonotoneOn W (Icc l h)) (hv : MonotoneOn V (Icc l h))
    (hf : ∀ u ∈ Icc l h, OnBall (W u) (V u) a b f o)
    (hf' : ∀ u ∈ Icc l h, Hol f' ((W u).ball a o))
    (hd : ∀ u ∈ Icc l h, ∀ x ∈ (W u).ball a o, V u (t+q) (f' x-f x))
    (hθ : ExactPrice t θ) (ht : 0 ≤ t)
    (hb : b ≤ q)
    (hg : g ≤ b+(q-d)-2*a-d) (hq : g ≤ q-a-d)
    (hr : l ≤ r) (hrs : r < s) (hs : s ≤ h) (he : V r q (f o)) :
    ∃ u ∈ C, ∃ v ∈ C, W s (q-d) u ∧ W s (q-d) v ∧
      f (o+(u+v)) = 0 ∧ f' (o+(u+v)+θ • u) = 0 := by
  let U t := (W t).prod (W t)
  let B t := (V t).prod (V t)
  have H₀ : Advances U B (C ×ˢ C) l h d g (difZ (obj f f o θ) 0) := by
    intro r s hr hrs hs y hy
    obtain ⟨u, huc, hu, h₁⟩ := H _ _ hr hrs hs y.1 hy.1
    obtain ⟨v, hvc, hv, h₂⟩ := H _ _ hr hrs hs y.2 hy.2
    refine ⟨(u,v), ⟨huc,hvc⟩, ⟨hu,hv⟩, ?_⟩
    rw [base_deriv (hf s ⟨hr.trans hrs.le, hs⟩) hθ.ne_zero hu.has hv.has]
    exact ⟨h₁,h₂⟩
  have hu : MonotoneOn U (Icc l h) :=
    fun _ hi _ hj hij _ _ hx => ⟨hw hi hj hij hx.1, hw hi hj hij hx.2⟩
  have hb' : MonotoneOn B (Icc l h) :=
    fun _ hi _ hj hij _ _ hx => ⟨hv hi hj hij hx.1, hv hi hj hij hx.2⟩
  have G i hi := base (hf i hi) hθ ht
  have D i hi := pert (hf i hi).hol (hf' i hi) hθ ht (hd i hi)
  have G' i (hi : i ∈ Icc l h) : OnBall (U i) (B i) a b (obj f f' o θ) 0 := by
    simpa only [sub_add_cancel] using ((D i hi).weaken hb).add (G i hi)
  have h₀ := price_obj_zero hθ he (hd r ⟨hr, hrs.le.trans hs⟩ _ Wallet.ball_self)
  obtain ⟨z, hc, hz, he⟩ := (H₀.perturb G D hq).solve_zero (hc.prod hc)
    hg0 hu hb' G' (by rarith [hq, hg0]) hg hr hrs hs h₀
  rw [zero_add] at he
  exact ⟨z.1, hc.1, z.2, hc.2, hz.1, hz.2, solved hθ.ne_zero he⟩

end Advances

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Engine
