module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonRMicroCapsLocalPW
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Optimal.APIPair
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Energy.Grades
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Long energy estimate for the doubled Dirac evolution

Proof of `ArenaAPI` via `PairAPI`. Compare the machinery used in §19 of ADP.

* `Fields`: time commutation and box bounds, via parity grading.
* `Balance`: commuted energy, gain on pairing two times, and the
  long estimate, isolating the top-order cancellation.
* `Keep`: slice estimates; parity and top-order cancellation
  via `PairAPI`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Optimal.Tide

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section
section
open scoped Ultra.Grow

open Ultra Set Filter MeasureTheory
open scoped ContDiff InnerProductSpace
open scoped FastInstances FastInstances.Normed FastInstances.Euclidean
open Complex (I)

section Fields

/-! ## Helpers for smooth side fields -/

section

variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {u u' : Side E} {v : Side F} {x : Side Fiber} {A B : Side Endo}

def act (A : Side Endo) (x : Side Fiber) : Side Fiber := fun s p => A s p (x s p)

def evaluate : Endo →L[ℝ] Fiber →L[ℝ] Fiber :=
  (ContinuousLinearMap.id ℂ Endo).bilinearRestrictScalars ℝ

def compose : Endo →L[ℝ] Endo →L[ℝ] Endo :=
  ContinuousLinearMap.mul ℝ Endo

/-- Half-period translate: opposite side, time ahead by π. -/
def back {V : Type} (u : Side V) : Side V := fun s => u (!s) ∘ ahead

def Sm (u : Side E) : Prop := ∀ s, Cm ESU ∞ (u s)

namespace Sm

lemma jet (h : Sm u) (k : ℕ) (s p) : CmAt ESU k (u s) p :=
  (h s p).of_le (by rw [← WithTop.coe_natCast]; exact WithTop.coe_le_coe.mpr le_top)

lemma dt (h : Sm u) (s t q) :
    HasDerivAt (fun a => u s (a, q)) (diff 0 u s (t, q)) t :=
  hasDerivAt_Ederiv ((h s _).of_le (by simp))

lemma diff (h : Sm u) (i) : Sm (diff i u) :=
  fun s => (h s).Ederiv i

lemma back (h : Sm u) : Sm (back u) :=
  fun _ => (h _).comp (ESU.cd_shift Real.pi)

lemma const (e : E) : Sm (fun _ _ => e) := fun _ => cm_const

lemma zero : Sm (0 : Side E) := const _

lemma add (h : Sm u) (g : Sm u') : Sm (u + u') :=
  fun s => (h s).add (g s)

lemma sub (h : Sm u) (g : Sm u') : Sm (u - u') :=
  fun s => (h s).sub (g s)

lemma sum {ι : Type} [Fintype ι] {w : ι → Side E} (h : ∀ i, Sm (w i)) :
    Sm (∑ i, w i) :=
  Finset.sum_induction w Sm (fun _ _ => add) zero (fun i _ => h i)

lemma lin (h : Sm u) (L : E →L[ℝ] F) : Sm (fun s p => L (u s p)) :=
  fun s => (h s).postcomp L.contDiff

lemma smul {R : Type} [NormedRing R] [NormedAlgebra ℝ R]
    [Module R E] [IsScalarTower ℝ R E] [IsBoundedSMul R E] (h : Sm u) (a : R) :
    Sm (a • u) :=
  h.lin (ContinuousLinearMap.lsmul ℝ R a)

lemma bilin (h : Sm u) (g : Sm v) (L : E →L[ℝ] F →L[ℝ] G) :
    Sm (fun s p => L (u s p) (v s p)) :=
  fun s p => (h s p).bilin (g s p) L

lemma act (h : Sm A) (g : Sm x) : Sm (act A x) := h.bilin g evaluate

lemma freq (h : Sm x) (i) : Sm (freq i x) := (h.diff _).smul _

lemma turn (h : Sm u) : Sm (Δ u) := h.add h.back

end Sm

lemma dw_add (h : Sm u) (g : Sm u') (w) :
    dw w (u + u') = dw w u + dw w u' :=
  funext fun s => funext fun p => ESU.isDFrame.frDs_add w (h.jet _ s p) (g.jet _ s p)

lemma dw_lin (h : Sm u) (L : E →L[ℝ] F) (w) :
    dw w (fun s p => L (u s p)) = fun s p => L (dw w u s p) :=
  funext fun s => funext fun p => ESU.isDFrame.frDs_clm w (h.jet _ s p) L

lemma dw_back (u : Side E) (w) : dw w (back u) = back (dw w u) :=
  funext fun _ => funext fun p => Ederivs_shift Real.pi w _ p

lemma dw_turn (h : Sm u) (w) : dw w (Δ u) = Δ (dw w u) := by
  change dw w (u + back u) = _ + back (dw w u)
  rw [dw_add h h.back, dw_back]

lemma diff_const (e : E) (i) : diff i (fun _ _ => e) = 0 :=
  funext fun _ => funext fun p => frD_const _ _ _ p

lemma diff_add (h : Sm u) (g : Sm u') (i) :
    diff i (u + u') = diff i u + diff i u' := dw_add h g _

lemma diff_sub (h : Sm u) (g : Sm u') (i) :
    diff i (u - u') = diff i u - diff i u' :=
  funext fun s => funext fun p => ESU.isDFrame.frDs_sub _ (h.jet _ s p) (g.jet _ s p)

lemma diff_smul {R : Type} [NormedRing R] [NormedAlgebra ℝ R]
    [Module R E] [IsScalarTower ℝ R E] [IsBoundedSMul R E] (h : Sm u) (a : R) (i) :
    diff i (a • u) = a • diff i u :=
  dw_lin h (ContinuousLinearMap.lsmul ℝ R a) _

lemma diff_sum {ι : Type} [Fintype ι] {w : ι → Side E} (h : ∀ i, Sm (w i)) (j) :
    diff j (∑ i, w i) = ∑ i, diff j (w i) := by
  have e : ∑ i, w i = fun s p => ∑ i, w i s p := by
    funext s p; simp only [Finset.sum_apply]
  rw [e]
  funext s p
  rw [Finset.sum_apply, Finset.sum_apply]
  exact ESU.isDFrame.frDs_sum _ (fun i _ => (h i).jet _ s p)

lemma Sm.one (h : Sm u) (s p) : CmAt ESU 1 (u s) p := (h s p).of_le (by simp)

lemma diff_act (h : Sm A) (g : Sm x) (i) :
    diff i (act A x) = act (diff i A) x + act A (diff i x) :=
  funext fun s => funext fun p => frD_bilin (h.one s p) (g.one s p) evaluate i

lemma diff_mul (h : Sm A) (g : Sm B) (i) :
    diff i (A * B) = diff i A * B + A * diff i B :=
  funext fun s => funext fun p => frD_bilin (h.one s p) (g.one s p) compose i

lemma dt_freq (h : Sm x) (i) : diff 0 (freq i x) = freq i (diff 0 x) := by
  rw [freq, diff_smul (h.diff _)]
  have e : diff 0 (diff i.succ x) = diff i.succ (diff 0 x) :=
    funext fun s => funext fun p => Ederiv_time_comm (h.jet 2 s p) i.succ
  rw [e]; rfl

/-! ## Stitching at the equator -/

abbrev Joined := Stitched (E := E)

variable {J J' : Set ℝ}

namespace Joined

variable {k : ℕ}

lemma sm (h : Joined k J u) : Sm u := h.smooth

lemma seam (h : Joined k J u) : Seam J u := h.seam_dw [] (Nat.zero_le _)

lemma of_seam (h : Sm u) (g : Seam J u) : Joined 0 J u where
  smooth := h
  seam_dw w hw := by
    have : w = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hw)
    subst w; exact g

lemma mono (h : Joined k J u) (g : J' ⊆ J) : Joined k J' u :=
  ⟨h.sm, fun w hw s p hp => h.seam_dw w hw s p (g hp)⟩

lemma down (h : Joined k J u) {l : ℕ} (hl : l ≤ k) : Joined l J u :=
  ⟨h.sm, fun w hw => h.seam_dw w (hw.trans hl)⟩

lemma const (e : E) : Joined k J (fun _ _ => e) where
  smooth := Sm.const e
  seam_dw w _ _ p _ _ := by
    by_cases hw : w = []
    · subst w; rfl
    · change frDs ESU _ w (fun _ => e) p = frDs ESU _ w (fun _ => e) _
      rw [frDs_const _ hw]; rfl

lemma add (h : Joined k J u) (g : Joined k J u') : Joined k J (u + u') where
  smooth := h.sm.add g.sm
  seam_dw w hw := by
    rw [dw_add h.sm g.sm]
    exact fun s p hp e => congrArg₂ (· + ·) (h.seam_dw w hw s p hp e) (g.seam_dw w hw s p hp e)

lemma sum {ι : Type} [Fintype ι] {w : ι → Side E} (h : ∀ i, Joined k J (w i)) :
    Joined k J (∑ i, w i) :=
  Finset.sum_induction _ (Joined k J) (fun _ _ => add) (const _) (fun i _ => h i)

lemma lin (h : Joined k J u) (L : E →L[ℝ] F) : Joined k J (fun s p => L (u s p)) where
  smooth := h.sm.lin L
  seam_dw w hw := by
    rw [dw_lin h.sm]
    exact fun s p hp e => congrArg L (h.seam_dw w hw s p hp e)

lemma smul {R : Type} [NormedRing R] [NormedAlgebra ℝ R]
    [Module R E] [IsScalarTower ℝ R E] [IsBoundedSMul R E] (h : Joined k J u) (a : R) :
    Joined k J (a • u) :=
  h.lin (ContinuousLinearMap.lsmul ℝ R a)

lemma bilin (h : Joined k J u) (g : Joined k J v) (L : E →L[ℝ] F →L[ℝ] G) :
    Joined k J (fun s p => L (u s p) (v s p)) where
  smooth := h.sm.bilin g.sm L
  seam_dw w hw s p hp e := by
    have f (a q) :
        dw w (fun b r => L (u b r) (v b r)) a q =
          ∑ m : FrSplit w, L (dw m.left u a q) (dw m.right v a q) :=
      ESU.isDFrame.frDs_bilin w (h.sm.jet _ _ _) (g.sm.jet _ _ _) L
    rw [f, f]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [h.seam_dw _ (m.left_sub.length_le.trans hw) s p hp e,
      g.seam_dw _ (m.right_sub.length_le.trans hw) s p hp e]

lemma act (h : Joined k J A) (g : Joined k J x) : Joined k J (act A x) :=
  h.bilin g evaluate

lemma mul (h : Joined k J A) (g : Joined k J B) : Joined k J (A * B) :=
  h.bilin g compose

lemma deriv (h : Joined (k + 1) J u) (i) : Joined k J (diff i u) where
  smooth := h.sm.diff i
  seam_dw w hw := by
    have e : dw (w ++ [i]) u = dw w (diff i u) :=
      funext fun _ => frDs_append _ _ _ _
    rw [← e]
    exact h.seam_dw _ (by simpa)

end Joined

lemma dt_congr (h : Sm u) (g : Sm u') (hJ : UniqueDiffOn ℝ J) {s s' t q q'} (ht : t ∈ J)
    (e : ∀ r ∈ J, u s (r, q) = u' s' (r, q')) :
    diff 0 u s (t, q) = diff 0 u' s' (t, q') :=
  (hJ t ht).eq_deriv J (h.dt s t q).hasDerivWithinAt
    ((g.dt s' t q').hasDerivWithinAt.congr_of_mem e ht)

lemma Joined.dt (h : Joined 0 J u) (hJ : UniqueDiffOn ℝ J) : Joined 0 J (diff 0 u) := by
  refine .of_seam (h.sm.diff _) fun s p hp e =>
    dt_congr h.sm h.sm hJ hp (fun r hr => ?_)
  exact h.seam s (r, p.2) hr e

/-! ## Commuted equations -/

section

variable (c : Clifford) (P : Play)

def y (j : ℕ) := time j P.z

def w (j : ℕ) := (j : ℝ) • y P (j - 1)

def hamilton (x : Side Fiber) :=
  (∑ i, act (P.G c i) (freq i x)) - x

/-- Lower order commutator terms; smoother than the top. -/
def tail : ℕ → Side Fiber
  | 0 => 0
  | j + 1 => diff 0 (tail j) + act (diff 0 P.f) (y P j) +
      ∑ i, act (diff 0 (diff 0 (P.g i))) (freq i (w P j))

/-- Lower order terms after time commutation. -/
def force (j : ℕ) :=
  act P.f (y P j) + (∑ i, act (diff 0 (P.g i)) (freq i (w P j))) + tail P j

/-! ### Coefficients for energy identity -/

def flux (i) := P.S * P.G c i

def divergence (i : Fin 3) :=
  diff i.succ P.s * P.G c i + P.S * diff i.succ (P.g i)

def lead :=
  diff 0 P.s + (∑ i, divergence c P i) + (-2 * I) • (P.S * P.f)

def edge (i) :=
  (-2 * I) • (P.S * diff 0 (P.g i))

def low (j : ℕ) :=
  (-2 * I) • act P.S (tail P j)

def high (j : ℕ) :=
  act (lead c P) (y P j) + ∑ i, act (edge P i) (freq i (w P j))

def source (j : ℕ) :=
  high c P j + low P j

lemma dt_y (j) : diff 0 (y P j) = y P (j + 1) := by
  unfold y time; rw [List.replicate_succ]; rfl

lemma w_zero : w P 0 = 0 := by simp [w]

lemma low_zero : low P 0 = 0 := by
  have : act P.S 0 = 0 := funext fun _ => funext fun _ => map_zero _
  rw [low, tail, this, smul_zero]

end

variable {c : Clifford} {P : Play}

abbrev LiveOn (c : Clifford) (J : Set ℝ) (P : Play) := Plays c J P

namespace LiveOn

variable (h : LiveOn c J P)
include h

lemma mono (g : J' ⊆ J) : LiveOn c J' P where
  g i := Joined.mono (h.g i) g
  s := Joined.mono h.s g
  r i := Joined.mono (h.r i) g
  e i j := Joined.mono (h.e i j) g
  f := Joined.mono h.f g
  z := Joined.mono h.z g
  herm s p hp := h.herm s p ⟨g hp.1, hp.2⟩
  symm i s p hp := h.symm i s p ⟨g hp.1, hp.2⟩
  square i k s p hp := h.square i k s p ⟨g hp.1, hp.2⟩
  wave s p hp := h.wave s p ⟨g hp.1, hp.2⟩

lemma js : Joined 2 J P.s := h.s
lemma jg (i) : Joined 2 J (P.g i) := h.g i
lemma jf : Joined 1 J P.f := h.f

lemma jS : Joined 2 J P.S := .add (.const 1) h.js

lemma jG (i) : Joined 2 J (P.G c i) := .add (.const (c.γ i)) (h.jg i)

lemma jflux (i) : Joined 2 J (flux c P i) := .mul h.jS (h.jG i)

lemma diff_S (i) : diff i P.S = diff i P.s := by
  change diff i ((fun _ _ => 1) + P.s) = _
  rw [diff_add (.const _) h.js.sm, diff_const, zero_add]

lemma diff_G (i k) : diff k (P.G c i) = diff k (P.g i) := by
  change diff k ((fun _ _ => c.γ i) + P.g i) = _
  rw [diff_add (.const _) (h.jg i).sm, diff_const, zero_add]

lemma div (i : Fin 3) : diff i.succ (flux c P i) = divergence c P i := by
  rw [flux, diff_mul h.jS.sm (h.jG i).sm, h.diff_S, h.diff_G]; rfl

lemma jdiv (i) : Joined 1 J (divergence c P i) := by
  rw [← h.div]
  exact (h.jflux i).deriv _

lemma jlead : Joined 1 J (lead c P) :=
  .add (.add (h.js.deriv _) (.sum h.jdiv))
    (.smul (.mul (h.jS.down (by decide)) h.jf) _)

lemma jedge (i) : Joined 1 J (edge P i) :=
  .smul (.mul (h.jS.down (by decide)) ((h.jg i).deriv _)) _

lemma jy (hJ : UniqueDiffOn ℝ J) (j : ℕ) : Joined 0 J (y P j) := by
  induction j with
  | zero => exact h.z
  | succ j ih => rw [← dt_y]; exact ih.dt hJ

lemma sy (j) : Sm (y P j) := fun s => (h.z.smooth s).Ederivs _

lemma sw (j) : Sm (w P j) := (h.sy _).smul _

lemma s_hamilton (g : Sm x) : Sm (hamilton c P x) :=
  .sub (.sum fun i => .act (h.jG i).sm (g.freq i)) g

lemma s_tail (j : ℕ) : Sm (tail P j) := by
  induction j with
  | zero => rw [tail]; exact .zero
  | succ j ih =>
    rw [tail]
    exact .add (.add (ih.diff _) (.act (h.jf.sm.diff _) (h.sy j)))
      (.sum fun i => .act (((h.jg i).sm.diff _).diff _) ((h.sw j).freq _))

lemma s_low (j) : Sm (low P j) := (h.jS.sm.act (h.s_tail j)).smul _

lemma s_force (j) : Sm (force P j) :=
  .add (.add (.act h.jf.sm (h.sy j))
    (.sum fun i => .act ((h.jg i).sm.diff _) ((h.sw j).freq _))) (h.s_tail j)

lemma s_high (j) : Sm (high c P j) :=
  .add (.act h.jlead.sm (h.sy j))
    (.sum fun i => .act (h.jedge i).sm ((h.sw j).freq _))

lemma dt_w (j : ℕ) : diff 0 (w P j) = (j : ℝ) • y P j := by
  rw [w, diff_smul (h.sy _), dt_y]
  cases j with
  | zero => simp
  | succ => rfl

lemma w_next (j) : w P (j + 1) = y P j + diff 0 (w P j) := by
  rw [h.dt_w, w, Nat.cast_add, Nat.cast_one, add_smul, one_smul, add_comm]; rfl

end LiveOn

lemma act_add (A : Side Endo) (x x' : Side Fiber) :
    act A (x + x') = act A x + act A x' := funext fun _ => funext fun _ => map_add _ _ _

lemma act_zero (A : Side Endo) : act A 0 = 0 := funext fun _ => funext fun _ => map_zero _

lemma act_rsmul (A : Side Endo) (a : ℝ) (x : Side Fiber) :
    act A (a • x) = a • act A x :=
  funext fun s => funext fun p => (A s p).map_smul_of_tower a (x s p)

lemma freq_zero (i) : freq i 0 = 0 := by
  change (-I) • diff _ (fun _ _ => 0) = _
  rw [diff_const, smul_zero]

lemma freq_add {x' : Side Fiber} (h : Sm x) (g : Sm x') (i) :
    freq i (x + x') = freq i x + freq i x' := by
  unfold freq; rw [diff_add h g, smul_add]

lemma freq_rsmul (h : Sm x) (a : ℝ) (i) :
    freq i (a • x) = a • freq i x := by
  unfold freq; rw [diff_smul h, smul_comm]

lemma hamilton_rsmul (c : Clifford) (P : Play) (h : Sm x) (a : ℝ) :
    hamilton c P (a • x) = a • hamilton c P x := by
  simp only [hamilton, freq_rsmul h, act_rsmul, smul_sub, Finset.smul_sum]

namespace LiveOn

variable (h : LiveOn c J P)
include h

lemma dt_hamilton (g : Sm x) :
    diff 0 (hamilton c P x) = hamilton c P (diff 0 x) +
      ∑ i, act (diff 0 (P.g i)) (freq i x) := by
  have hg i := (h.jG i).sm
  have f i := (hg i).act (g.freq i)
  rw [hamilton, diff_sub (.sum f) g, diff_sum f]
  simp only [diff_act (hg _) (g.freq _), h.diff_G, dt_freq g, Finset.sum_add_distrib, hamilton]
  abel

lemma dt_force (j) :
    (∑ i, act (diff 0 (P.g i)) (freq i (y P j))) + diff 0 (force P j) =
      force P (j + 1) := by
  have g i := (h.jg i).sm.diff 0
  have r i := (g i).act ((h.sw j).freq i)
  have f := h.jf.sm.act (h.sy j)
  rw [force, diff_add (f.add (.sum r)) (h.s_tail j),
    diff_add f (.sum r), diff_sum r, diff_act h.jf.sm (h.sy j), dt_y,
    force, tail, h.w_next]
  simp only [diff_act (g _) ((h.sw j).freq _), dt_freq (h.sw j),
    freq_add (h.sy j) ((h.sw j).diff _), act_add, Finset.sum_add_distrib]
  abel

/-- The commuted equation through each temporal order. -/
lemma commuted (hJ : UniqueDiffOn ℝ J) (j : ℕ) (s) {p} (hp : p ∈ iSlab J) :
    (I • diff 0 (y P j)) s p = (hamilton c P (y P j) + force P j) s p := by
  induction j generalizing p with
  | zero =>
    have g : y P 0 = P.z := rfl
    rw [force, tail, w_zero]
    simp only [g, freq_zero, act_zero, Finset.sum_const_zero, add_zero, hamilton,
      Pi.add_apply, Pi.sub_apply, Finset.sum_apply]
    exact h.wave s p hp
  | succ j ih =>
    have e := dt_congr (((h.sy j).diff 0).smul I)
      ((h.s_hamilton (h.sy j)).add (h.s_force j)) hJ
      (s := s) (s' := s) (q := p.2) (q' := p.2) hp.1 (fun r hr => ih ⟨hr, hp.2⟩)
    rw [diff_smul ((h.sy j).diff _),
      diff_add (h.s_hamilton (h.sy j)) (h.s_force j),
      h.dt_hamilton (h.sy j), dt_y, add_assoc, h.dt_force] at e
    exact e

end LiveOn

end

/-! ## Box bounds: the parity grading

Along with a box bound we propagate a conditional parity bound,
one degree cheaper, one derivative weaker. "Conditional" since
we need some box bounds already *before* knowing parity; such
bounds trigger the parity estimate of `PairAPI`, needed for
the gate in `Setup`.
-/

open Action.Energy (Big Cost Box)

structure Scene where
  c : Clifford
  d : ℕ
  ε : Hy ℝ
  a : Hy ℝ
  b : Hy ℝ
  P : Hy Play
  game : Setup c d ε a b P

abbrev Scene.p (r : Scene) [UIdx] : Play := r.P

lemma Scene.live (r : Scene) : Ev (LiveOn r.c (Icc r.a r.b) r.p) := r.game.plays

abbrev Scene.fit (r : Scene) (t : Hy ℝ) := Ev (Fits r.a r.b t)
abbrev Scene.turn (r : Scene) (t : Hy ℝ) := TurnsOver r.d t r.ε r.P

abbrev slab (t : Hy ℝ) : Box := ⟨t, t + 1⟩

lemma wide (t : Hy ℝ) : (slab t).Wide := by
  show Ev ((t : ℝ) + 1 / 4 ≤ t + 1)
  exact .of_forall (by intro; linarith)

lemma short (t : Hy ℝ) : (slab t).Short := by
  show (t + 1) - t ≲ 1
  simp only [add_sub_cancel_left]
  exact .refl _

variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Budget on a unit box, `k` derivatives. -/
def Tab (t : Hy ℝ) (k : ℕ) (u : Hy (Side E)) (a : Hy ℝ) : Prop :=
  ∀ s : Bool, Big (slab t) k (u s) a

variable {t : Hy ℝ} {j k : ℕ} {r : Scene} {u u' : Hy (Side E)} {v : Hy (Side F)}

namespace Tab

variable {a b : Hy ℝ}

lemma pay (h : Tab t k u a) (g : a ≲ b) : Tab t k u b := fun s => (h s).pay g

lemma down (h : Tab t k u a) (hj : j ≤ k) : Tab t j u a := fun s => (h s).down hj

lemma sm (h : Tab t k u a) : Ev (Sm u) :=
  eventually_all.mpr (fun s => (h s).sm)

lemma of_pay (sm : Ev (Sm u)) (h : Pay k t a u) : Tab t k u a :=
  fun s => ⟨sm.mono (fun h => h s), h s⟩

lemma congr (h : Tab t k u a) (e : Ev (u = u')) : Tab t k u' a :=
  fun s => (h s).congr (by filter_upwards [e] with _ he; rw [he])

lemma add (h : Tab t k u a) (g : Tab t k u' a) : Tab t k (u + u') a :=
  fun s => (h s).add (g s)

lemma sub (h : Tab t k u a) (g : Tab t k u' a) : Tab t k (u - u') a :=
  fun s => (h s).sub (g s)

lemma zero : Tab (E := E) t k 0 a := fun _ => .zero

lemma lin (h : Tab t k u a) (L : E →L[ℝ] F) :
    Tab t k (fun s p => L (u s p)) a :=
  fun s => (h s).clm L

lemma dw (h : Tab t k u a) (w) (hj : j + w.length ≤ k) :
    Tab t j (dw w u) a := fun s => (h s).eds w hj

lemma bilin [Action.Height.System] [Action.Height.API]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]
    (h : Tab t k u a) (g : Tab t j v b) (hk : 6 ≤ k) (hj : j ≤ k)
    (L : E →L[ℝ] F →L[ℝ] G) :
    Tab t j (fun s p => L (u s p) (v s p)) (a * b) :=
  fun s => (h s).mult (g s) (wide t) hk hj L

end Tab

/-- Parity defect for formal degree `n`. -/
def blemish (n : ℕ) (u : Side E) :=
  u - (-1 : ℝ) ^ n • back u

lemma blemish_one (u : Side E) : blemish 1 u = Δ u := by
  rw [blemish, pow_one, neg_one_smul, sub_neg_eq_add]; rfl

lemma blemish_two (u : Side E) : blemish 2 u = u - back u := by
  rw [blemish, neg_one_sq, one_smul]

/-- Budget of degree `n`, `k` derivatives. -/
structure Grade (r : Scene) (t : Hy ℝ) (n k : ℕ) (u : Hy (Side E)) : Prop where
  raw : Tab t k u (r.ε ^ n)
  blem : r.turn t → ∀ {l : ℕ}, l + 1 ≤ k →
    Tab t l (blemish n u) (r.ε ^ (n + 1))

lemma finite_endo : FiniteDimensional ℝ Endo := FiniteDimensional.trans ℝ ℂ Endo
attribute [local instance] finite_endo

namespace Grade

variable {n m : ℕ}

lemma down (h : Grade r t n k u) (hj : j ≤ k) : Grade r t n j u :=
  ⟨h.raw.down hj, fun ht _ hl => h.blem ht (hl.trans hj)⟩

lemma add (h : Grade r t n k u) (g : Grade r t n k u') :
    Grade r t n k (u + u') where
  raw := h.raw.add g.raw
  blem ht _ hl := by
    refine ((h.blem ht hl).add (g.blem ht hl)).congr ?_
    apply Ev.of_forall; intro
    unfold blemish
    rw [show back (u + u') = back u + back u' from rfl, smul_add]
    abel

lemma zero : Grade (E := E) r t n k 0 where
  raw := .zero
  blem _ _ _ := by
    refine Tab.zero.congr ?_
    apply Ev.of_forall; intro
    rw [blemish, show back (0 : Side E) = 0 from rfl, smul_zero, sub_zero]

lemma sum {ι : Type} [Fintype ι] {w : Hy (ι → Side E)} (h : ∀ i : ι, Grade r t n k (w i)) :
    Grade r t n k (∑ i, w i) := by
  classical
  suffices ∀ s : Finset ι, Grade r t n k (∑ i ∈ s, w i) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .zero
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a).add ih

lemma const (e : E) : Grade r t 0 k (fun _ _ => e) where
  raw := by
    simp only [pow_zero]
    exact fun _ => Cost.const (short t) k e
  blem _ _ _ := by
    refine Tab.zero.congr ?_
    apply Ev.of_forall; intro
    rw [blemish, pow_zero, one_smul]
    exact (sub_self _).symm

lemma lin (h : Grade r t n k u) (L : E →L[ℝ] F) :
    Grade r t n k (fun s p => L (u s p)) where
  raw := h.raw.lin L
  blem ht _ hl := by
    refine ((h.blem ht hl).lin L).congr ?_
    apply Ev.of_forall; intro
    funext s p
    rw [blemish, Pi.sub_apply, Pi.sub_apply, map_sub, Pi.smul_apply, Pi.smul_apply, map_smul]
    rfl

lemma smul {R : Type} [NormedRing R] [NormedAlgebra ℝ R]
    [Module R E] [IsScalarTower ℝ R E] [IsBoundedSMul R E] (h : Grade r t n k u) (a : R) :
    Grade r t n k (a • u) :=
  h.lin (ContinuousLinearMap.lsmul ℝ R a)

lemma deriv (h : Grade r t n k u) (i) (hj : j + 1 ≤ k) :
    Grade r t n j (diff i u) where
  raw := h.raw.dw [i] hj
  blem ht l hl := by
    refine ((h.blem ht (show l + 1 + 1 ≤ k by omega)).dw [i] le_rfl).congr ?_
    filter_upwards [h.raw.sm] with _ hu
    change diff i (blemish n u) = _
    rw [blemish, diff_sub hu (hu.back.smul _), diff_smul hu.back,
      show diff i (back u) = _ from dw_back u [i]]
    rfl

lemma base (sm : Ev (Sm u)) (h : Pay k t r.ε u)
    (g : r.turn t → Pay (k - 1) t (r.ε ^ 2) (Δ u)) :
    Grade r t 1 k u where
  raw := by simp only [pow_one]; exact .of_pay sm h
  blem ht _ hl := by
    simp only [blemish_one]
    exact (Tab.of_pay (sm.mono Sm.turn) (g ht)).down (by omega)

lemma odd (h : Grade r t 1 k u) : Tab t k u r.ε := by simpa only [pow_one] using h.raw

lemma turn (h : Grade r t 1 k u) (ht : r.turn t) (hj : j + 1 ≤ k) :
    Tab t j (Δ u) (r.ε ^ 2) := by simpa only [blemish_one] using h.blem ht hj

lemma relax (h : Grade r t 1 k u) : Grade r t 0 k u where
  raw := h.odd.pay (by simp only [pow_zero]; ugrow [r.game.tiny])
  blem ht l hl := by
    simp only [zero_add, pow_one]
    have a := h.odd.down (show l ≤ k by omega)
    have b := (h.turn ht hl).pay (show r.ε ^ 2 ≲ r.ε by ugrow [r.game.tiny])
    refine (a.sub (b.sub a)).congr ?_
    apply Ev.of_forall; intro
    rw [blemish, pow_zero, one_smul]
    change u - ((u + back u) - u) = _
    abel

lemma split (n m : ℕ) (u : Side E) (v : Side F) (L : E →L[ℝ] F →L[ℝ] G) :
    (fun s p => L (blemish n u s p) (v s p)) +
      (fun s p => L ((u - blemish n u) s p) (blemish m v s p)) =
    blemish (n + m) (fun s p => L (u s p) (v s p)) := by
  unfold blemish
  rw [sub_sub_cancel, pow_add]
  funext s p
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, map_sub, map_smul,
    sub_apply, smul_apply,
    back, Function.comp_apply]
  module

variable [Action.Height.System] [Action.Height.API]

lemma bilin [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]
    (h : Grade r t n k u) (g : Grade r t m j v)
    (hk : 7 ≤ k) (hj : j ≤ k) (L : E →L[ℝ] F →L[ℝ] G) :
    Grade r t (n + m) j (fun s p => L (u s p) (v s p)) where
  raw := by
    simp only [pow_add]
    exact h.raw.bilin g.raw (by omega) hj L
  blem ht l hl := by
    have a := h.blem ht (show k - 1 + 1 ≤ k by omega)
    have b := a.bilin (g.raw.down (show l ≤ j by omega)) (by omega) (by omega) L
    have ae : r.ε ^ (n + 1) ≲ r.ε ^ n := by
      simp only [pow_succ]
      ugrow [r.game.tiny]
    have c := ((h.raw.down (by omega)).sub (a.pay ae)).bilin (g.blem ht hl)
      (by omega) (by omega) L
    simp only [← pow_add, show n + 1 + m = n + m + 1 by omega, ← add_assoc] at b c
    exact (b.add c).congr (.of_forall (split _ _ _ _ _))

lemma act {A : Hy (Side Endo)} {x : Hy (Side Fiber)}
    (h : Grade r t n k A) (g : Grade r t m j x)
    (hk : 7 ≤ k) (hj : j ≤ k) :
    Grade r t (n + m) j (act A x) :=
  h.bilin g hk hj evaluate

lemma mul {A B : Hy (Side Endo)}
    (h : Grade r t n k A) (g : Grade r t m k B)
    (hk : 7 ≤ k) :
    Grade r t (n + m) k (A * B) :=
  h.bilin g hk le_rfl compose

end Grade

/-! ## Box bounds for the fields -/

namespace Scene.fit

variable (h : r.fit t)
include h

lemma gentle : Gentle r.d t r.ε r.P := r.game.gentle t h

lemma s : Grade r t 1 (r.d + 1) r.p.s :=
  .base (r.live.mono fun h => h.js.sm) h.gentle.s (fun ht => ht.s)

lemma g (i) : Grade r t 1 (r.d + 1) (r.p.g i) :=
  .base (r.live.mono fun h => (h.jg i).sm) (h.gentle.g i) (fun ht => ht.g i)

lemma f : Grade r t 1 (r.d + 1) r.p.f :=
  .base (r.live.mono fun h => h.jf.sm) h.gentle.f (fun ht => ht.f)

lemma S : Grade r t 0 (r.d + 1) r.p.S :=
  .add (.const 1) h.s.relax

lemma bigG (i) : Grade r t 0 (r.d + 1) (r.p.G r.c i) :=
  .add (.const (r.c.γ i)) (h.g i).relax

lemma y_cost (hj : j ≤ r.d) : Grade r t 1 (r.d - j) (y r.p j) := by
  induction j with
  | zero =>
    exact Grade.base (r.live.mono fun g => g.sy 0)
      h.gentle.z (fun ht => ht.z)
  | succ j ih =>
    simp only [← dt_y]
    exact (ih (by omega)).deriv _ (by omega)

lemma freq_w (hj : j ≤ r.d) (i) :
    Grade r t 1 (r.d - j) (freq i (w r.p j)) := by
  cases j with
  | zero =>
    simp only [w_zero, freq_zero]
    exact .zero
  | succ j =>
    have g : Grade r t 1 (r.d - j) (w r.p (j + 1)) :=
      (h.y_cost (show j ≤ r.d by omega)).smul _
    exact (g.deriv _ (show (r.d - (j + 1)) + 1 ≤ _ by omega)).smul _

variable [Action.Height.System] [Action.Height.API]

lemma lead_cost : Grade r t 1 r.d (lead r.c r.p) := by
  have d : 7 ≤ r.d := le_trans (by decide) r.game.high
  have v : r.d ≤ r.d + 1 := by omega
  have dv (i) : Grade r t 1 r.d (divergence r.c r.p i) :=
    .add ((h.s.deriv _ le_rfl).mul ((h.bigG i).down v) d)
      ((h.S.down v).mul ((h.g i).deriv _ le_rfl) d)
  exact .add (.add (h.s.deriv _ le_rfl) (.sum dv))
    (((h.S.down v).mul (h.f.down v) d).smul _)

lemma edge_cost (i) : Grade r t 1 r.d (edge r.p i) :=
  ((h.S.down (Nat.le_succ _)).mul ((h.g i).deriv _ le_rfl)
    (le_trans (by decide) r.game.high)).smul _

lemma tail_cost (hj : j ≤ r.d) :
    Grade r t 2 (r.d + 1 - j) (tail r.p j) := by
  have d := r.game.high
  induction j with
  | zero =>
    simp only [tail]
    exact .zero
  | succ j ih =>
    have jle : j ≤ r.d := by omega
    simp only [tail, Nat.add_sub_add_right]
    refine .add (.add ((ih jle).deriv _ (by omega))
      ((h.f.deriv _ le_rfl).act (h.y_cost jle) (by omega) (by omega))) ?_
    by_cases e : j = 0
    · simp only [e, w_zero, freq_zero, act_zero, Finset.sum_const_zero]
      exact .zero
    · exact .sum fun i =>
        (((h.g i).deriv _ le_rfl).deriv _ (show (r.d - 1) + 1 ≤ r.d by omega)).act
          (h.freq_w jle i) (by omega) (by omega)

lemma low_cost (hj : j ≤ r.d) :
    Grade r t 2 (r.d + 1 - j) (low r.p j) :=
  (h.S.act (h.tail_cost hj) (by have := r.game.high; omega) (by omega)).smul _

lemma source_cost (hj : j ≤ r.d) :
    Grade r t 2 (r.d - j) (source r.c r.p j) :=
  have d : 7 ≤ r.d := le_trans (by decide) r.game.high
  .add (.add (h.lead_cost.act (h.y_cost hj) d (by omega))
    (.sum fun i => (h.edge_cost i).act (h.freq_w hj i) d (by omega)))
    ((h.low_cost hj).down (by omega))

end Scene.fit

end Fields

section Balance

open Action.Height (north)

/-! ## Real slice bracket -/

abbrev μ := area3.restrict north

lemma closed_north : IsClosed north :=
  isClosed_le continuous_const (S3.cm_z (k := 0)).continuous

lemma meas_north : MeasurableSet north := closed_north.measurableSet

def pair (x y : Side Fiber) (t : ℝ) :=
  ∑ s, ∫ q, (⟪x s (t, q), y s (t, q)⟫_ℂ).re ∂μ

def primitive (x y : Side Fiber) (t : ℝ) :=
  ∫ r in 0..t, pair x y r

section

variable {u v w : Side Fiber}

lemma Sm.viable (h : Sm u) (s t) : MemLp (fun q => u s (t, q)) 2 μ :=
  ((h s).continuous.comp (continuous_const.prodMk continuous_id)).memLp_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

lemma Sm.intComplex (h : Sm u) (g : Sm v) (s t) :
    Integrable (fun q => ⟪u s (t, q), v s (t, q)⟫_ℂ) μ :=
  (((h s).continuous.inner (g s).continuous).comp
    (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

lemma Sm.int (h : Sm u) (g : Sm v) (s t) :
    Integrable (fun q => (⟪u s (t, q), v s (t, q)⟫_ℂ).re) μ :=
  (h.intComplex g s t).re

lemma dt_pair (h : Sm u) (g : Sm v) (t) :
    HasDerivAt (pair u v) (pair (diff 0 u) v t + pair u (diff 0 v) t) t := by
  rw [add_comm]
  unfold pair
  rw [← Finset.sum_add_distrib]
  apply HasDerivAt.fun_sum
  intro s _
  rw [← integral_add (h.int (g.diff _) _ _) ((h.diff _).int g _ _)]
  let D (p : ℝ × S3) :=
    (⟪u s p, diff 0 v s p⟫_ℂ).re + (⟪diff 0 u s p, v s p⟫_ℂ).re
  have c : Continuous D :=
    (Complex.continuous_re.comp ((h s).continuous.inner (g.diff _ s).continuous)).add
      (Complex.continuous_re.comp ((h.diff _ s).continuous.inner (g s).continuous))
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := t - 1) (b := t + 1)).prod isCompact_univ)
    |>.exists_bound_of_continuousOn c.continuousOn
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun r q => (⟪u s (r, q), v s (r, q)⟫_ℂ).re)
    (F' := fun r q => D (r, q)) (Icc_mem_nhds ?_ ?_)
    (.of_forall fun _ => (h.int g s _).1) (h.int g s t)
    ((c.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (.of_forall fun _ _ hr => hC _ ⟨hr, trivial⟩) (integrable_const C)
    (.of_forall fun q r _ => Complex.reCLM.hasFDerivAt.comp_hasDerivAt r
      ((h.dt s r q).inner ℂ (g.dt s r q)))).2 <;> linarith

lemma cont_pair (h : Sm u) (g : Sm v) : Continuous (pair u v) :=
  continuous_iff_continuousAt.mpr (fun _ => (dt_pair h g _).continuousAt)

lemma dt_primitive (h : Sm u) (g : Sm v) (t) :
    HasDerivAt (primitive u v) (pair u v t) t :=
  intervalIntegral.integral_hasDerivAt_right ((cont_pair h g).intervalIntegrable _ _)
    ((cont_pair h g).stronglyMeasurableAtFilter _ _) (cont_pair h g).continuousAt

lemma pair_congr {x y : Side Fiber} {t : ℝ}
    (e : ∀ s, ∀ q ∈ north, (⟪u s (t, q), v s (t, q)⟫_ℂ).re =
      (⟪x s (t, q), y s (t, q)⟫_ℂ).re) :
    pair u v t = pair x y t :=
  Finset.sum_congr rfl fun s _ => integral_congr_ae <|
    (ae_restrict_mem meas_north).mono (fun q hq => e s q hq)

lemma pair_symm (u v : Side Fiber) (t) : pair u v t = pair v u t :=
  pair_congr fun s q _ => inner_re_symm (𝕜 := ℂ) (u s (t, q)) (v s (t, q))

lemma pair_right (u : Side Fiber) {t} (e : ∀ s, ∀ q ∈ north, v s (t, q) = w s (t, q)) :
    pair u v t = pair u w t :=
  pair_congr fun s q hq => by rw [e s q hq]

lemma pair_add (h : Sm u) (g : Sm v) (f : Sm w) (t) :
    pair u (v + w) t = pair u v t + pair u w t := by
  simp only [pair, Pi.add_apply, inner_add_right, Complex.add_re,
    integral_add (h.int g _ _) (h.int f _ _), Finset.sum_add_distrib]

lemma pair_sub (h : Sm u) (g : Sm v) (f : Sm w) (t) :
    pair u (v - w) t = pair u v t - pair u w t :=
  (eq_sub_iff_add_eq).mpr (by rw [← pair_add h (g.sub f) f, sub_add_cancel])

lemma pair_add_left (h : Sm u) (g : Sm v) (f : Sm w) (t) :
    pair (u + v) w t = pair u w t + pair v w t := by
  rw [pair_symm, pair_add f h g, pair_symm w u, pair_symm w v]

lemma pair_zero (u : Side Fiber) (t) : pair u 0 t = 0 := by simp [pair]

lemma pair_neg (u v : Side Fiber) (t) : pair u (-v) t = -pair u v t := by
  simp only [pair, Pi.neg_apply, inner_neg_right, Complex.neg_re, integral_neg,
    Finset.sum_neg_distrib]

lemma pair_real (u v : Side Fiber) (a : ℝ) (t) : pair u (a • v) t = a * pair u v t := by
  have e (x y : Fiber) : (⟪x, a • y⟫_ℂ).re = a * (⟪x, y⟫_ℂ).re := by
    rw [← Complex.coe_smul a, inner_smul_right]; simp
  simp only [pair, Pi.smul_apply, e, integral_const_mul, Finset.mul_sum]

lemma pair_back (u v : Side Fiber) (t) :
    pair (back u) (back v) t = pair u v (t + Real.pi) := by
  simp only [pair, back, Fintype.sum_bool]
  rw [add_comm]; rfl

lemma pair_sum_three {x : Fin 3 → Side Fiber} (h : Sm u) (g : ∀ i, Sm (x i)) (t) :
    pair u (∑ i, x i) t = ∑ i, pair u (x i) t := by
  rw [Fin.sum_univ_three, Fin.sum_univ_three, pair_add h ((g _).add (g _)) (g _),
    pair_add h (g _) (g _)]

def Herm (t : ℝ) (A : Side Endo) : Prop :=
  ∀ s, ∀ q ∈ north, IsSelfAdjoint (A s (t, q))

lemma Herm.swap {t A} (h : Herm t A) (u v : Side Fiber) :
    pair u (act A v) t = pair v (act A u) t := by
  rw [pair_symm v]
  exact pair_congr fun s q hq => congrArg Complex.re
    ((h s q hq).isSymmetric (u s (t, q)) (v s (t, q))).symm

lemma Herm.skew {t A} (h : Herm t A) (u v : Side Fiber) :
    pair u (I • act A v) t = -pair v (I • act A u) t := by
  rw [← pair_neg, pair_symm v]
  refine pair_congr fun s q hq => congrArg Complex.re ?_
  simp only [Pi.smul_apply, Pi.neg_apply, act, inner_smul_right, inner_neg_left,
    inner_smul_left, Complex.conj_I, neg_mul, neg_neg]
  exact congrArg (I * ·)
    ((h s q hq).isSymmetric (u s (t, q)) (v s (t, q))).symm

lemma Herm.pure {t A} (h : Herm t A) (u : Side Fiber) :
    pair u (I • act A u) t = 0 :=
  eq_zero_of_neg_eq (h.skew u u).symm

-- As for RM.lpNorm_two_sq_integral.

lemma lp_sq {α : Type} [MeasurableSpace α] {m : Measure α} {f : α → Fiber}
    (h : AEStronglyMeasurable f m) :
    lpNorm f 2 m ^ 2 = ∫ x, (⟪f x, f x⟫_ℂ).re ∂m := by
  have e (x) : (⟪f x, f x⟫_ℂ).re = ‖f x‖^2 := inner_self_eq_norm_sq (𝕜 := ℂ) (f x)
  simp only [e]
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) h]
  norm_num
  rw [← Real.sqrt_eq_rpow, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]

lemma Sm.square (h : Sm u) (t) :
    pair u u t = ∑ s, slice t (u s) ^ 2 :=
  Finset.sum_congr rfl (fun s _ => (lp_sq (h.viable s t).aestronglyMeasurable).symm)

lemma pair_nn (u : Side Fiber) (t) : 0 ≤ pair u u t :=
  Finset.sum_nonneg fun s _ => integral_nonneg fun q =>
    inner_self_nonneg (𝕜 := ℂ) (x := u s (t, q))

lemma poly (h : Sm u) (g : Sm v) (x t) :
    0 ≤ (x * x) * pair u u t + (2 * x) * pair u v t + pair v v t := by
  have p := pair_nn (x • u + v) t
  have a := h.smul x
  rw [pair_add_left a g (a.add g), pair_add a a g, pair_add g a g,
    pair_real, pair_real, pair_symm (x • u), pair_real,
    pair_symm (x • u), pair_real, pair_symm v u] at p
  linarith

lemma by_poly {A B C : ℝ} (h : ∀ x, 0 ≤ (x * x) * A + (2 * x) * B + C) :
    B ^ 2 ≤ A * C := by
  have d : discrim A (2 * B) C ≤ 0 := discrim_le_zero (fun x => by linarith [h x])
  unfold discrim at d; linarith

lemma pair_sq (h : Sm u) (g : Sm v) (t) :
    pair u v t ^ 2 ≤ pair u u t * pair v v t :=
  by_poly (fun x => poly h g x t)

lemma pair_interval (h : Sm u) (g : Sm v) (a b : ℝ) :
    IntervalIntegrable (pair u v) volume a b :=
  (cont_pair h g).intervalIntegrable _ _

lemma difference_sq (h : Sm u) (g : Sm v) {a b : ℝ} (hab : a ≤ b) :
    (primitive u v b - primitive u v a) ^ 2 ≤
      (∫ t in a..b, pair u u t) * ∫ t in a..b, pair v v t := by
  unfold primitive
  rw [intervalIntegral.integral_interval_sub_left (pair_interval h g _ _) (pair_interval h g _ _)]
  apply by_poly
  intro x
  have hu := (pair_interval h h a b).const_mul (x * x)
  have hv := (pair_interval h g a b).const_mul (2 * x)
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add hu hv,
    ← intervalIntegral.integral_add (hu.add hv) (pair_interval g g _ _)]
  exact intervalIntegral.integral_nonneg hab (fun t _ => poly h g x t)

/-- Squared magnitude on the box. -/
def mass (u : Side Fiber) (t : ℝ) := ∑ s, cost 0 t (u s) ^ 2

lemma mass_eq (h : Sm u) (t) :
    mass u t = ∫ a in t..t + 1, pair u u a := by
  have hi (s) : Integrable (fun p : ℝ × S3 => (⟪u s p, u s p⟫_ℂ).re)
      ((volume.restrict (Icc t (t + 1))).prod μ) := by
    rw [μ, Measure.prod_restrict]
    have c := Complex.continuous_re.comp ((h s).continuous.inner (h s).continuous)
    exact c.continuousOn.integrableOn_compact (isCompact_Icc.prod closed_north.isCompact)
  have he : iSlabVol (box t) = (volume.restrict (Icc t (t + 1))).prod μ :=
    by rw [μ, Measure.prod_restrict]; rfl
  rw [intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc]
  unfold mass pair cost
  rw [integral_finsetSum _ (fun s _ => (hi s).integral_prod_left)]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [he, dNorm_zero, lp_sq (h s).continuous.aestronglyMeasurable]
  exact integral_prod _ (hi s)

lemma box_point (h : Sm u) (t) : ∃ a ∈ box t, pair u u a = mass u t := by
  obtain ⟨a, ha, e⟩ := exists_hasDerivAt_eq_slope _ _ (show t < t + 1 by linarith)
    (fun x _ => (dt_primitive h h x).continuousAt.continuousWithinAt)
    (fun x _ => dt_primitive h h x)
  refine ⟨a, Ioo_subset_Icc_self ha, ?_⟩
  rw [e, add_sub_cancel_left, div_one, mass_eq h]
  exact intervalIntegral.integral_interval_sub_left (pair_interval h h _ _) (pair_interval h h _ _)

lemma drift_sq (h : Sm u) (g : Sm v) {a b t} (ha : a ∈ box t) (hb : b ∈ box t) :
    (primitive u v b - primitive u v a) ^ 2 ≤ mass u t * mass v t := by
  wlog hab : a ≤ b generalizing a b
  · rw [sub_sq_comm]; exact this hb ha (le_of_not_ge hab)
  rw [mass_eq h, mass_eq g]
  refine (difference_sq h g hab).trans (mul_le_mul
    (intervalIntegral.integral_mono_interval ha.1 hab hb.2 (.of_forall (pair_nn u))
      (pair_interval h h _ _))
    (intervalIntegral.integral_mono_interval ha.1 hab hb.2 (.of_forall (pair_nn v))
      (pair_interval g g _ _)) ?_ ?_)
  · exact intervalIntegral.integral_nonneg hab fun _ _ => pair_nn _ _
  · exact intervalIntegral.integral_nonneg (by linarith) fun _ _ => pair_nn _ _

end

/-! ## Commuted energy

Use spatial IBP (provided by `PairAPI`). The symmetric
flux eliminates all uncommuted spatial derivatives. -/

lemma pair_eq {u v} (h : Sm u) (g : Sm v) (t) : pair u v t = (Song.bracket t u v).re := by
  rw [Song.bracket, Complex.re_sum]
  exact Finset.sum_congr rfl fun s _ => integral_re (h.intComplex g s t)

lemma ibp [PairAPI] {J : Set ℝ} {u v} (h : Joined 0 J u) (g : Joined 0 J v)
    {t} (ht : t ∈ J) (i) :
    pair (freq i u) v t = pair u (freq i v) t := by
  rw [pair_eq (h.sm.freq i) g.sm, pair_eq h.sm (g.sm.freq i), PairAPI.ibp h g ht]

/-- Commuted energy. -/
def charge (P : Play) (j : ℕ) := pair (y P j) (act P.S (y P j))

section

variable {c : Clifford} {P : Play} {J : Set ℝ}

/-- Total-divergence contribution when paired with `x`. -/
def nullTerm (c : Clifford) (P : Play) (i : Fin 3) (x : Side Fiber) :=
  act (divergence c P i) x + (2 : ℝ) • (I • act (flux c P i) (freq i x))

namespace LiveOn

variable (h : LiveOn c J P)
include h

lemma snull {x} (g : Sm x) (i) : Sm (nullTerm c P i x) :=
  .add (.act (h.jdiv i).sm g)
    (.smul (.smul (.act (h.jflux i).sm (g.freq _)) _) _)

lemma product {x} (g : Sm x) (i) :
    freq i (I • act (flux c P i) x) =
      act (divergence c P i) x + I • act (flux c P i) (freq i x) := by
  have f := (h.jflux i).sm
  rw [freq, diff_smul (f.act g), diff_act f g, h.div, smul_smul,
    neg_mul, Complex.I_mul_I, neg_neg, one_smul, freq]
  congr 1
  funext s p
  simp only [act, Pi.smul_apply, map_smul, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]

lemma vanishes [PairAPI] {x} (g : Joined 0 J x) {t} (ht : t ∈ J) (i) :
    pair x (nullTerm c P i x) t = 0 := by
  have f := (h.jflux i).down (Nat.zero_le _)
  have d := (h.jdiv i).sm.act g.sm
  have a := (f.sm.act (g.sm.freq i)).smul I
  have hm : Herm t (flux c P i) := fun s q hq => h.symm i s (t, q) ⟨ht, hq⟩
  have e := ibp g ((f.act g).smul I) ht i
  rw [hm.skew, h.product g.sm, pair_add g.sm d a] at e
  rw [nullTerm, pair_add g.sm d (a.smul _), pair_real]
  linarith

lemma point (hJ : UniqueDiffOn ℝ J) (j s) {p} (hp : p ∈ iSlab J) :
    source c P j s p = (act (diff 0 P.s) (y P j) +
      (2 : ℝ) • act P.S (diff 0 (y P j)) - (2 : ℝ) • (I • act P.S (y P j)) +
      ∑ i, nullTerm c P i (y P j)) s p := by
  have dt : diff 0 (y P j) s p =
      (-I) • ((hamilton c P (y P j) + force P j) s p) := by
    rw [← h.commuted hJ j s hp, Pi.smul_apply, Pi.smul_apply,
      smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
  simp only [source, high, low, lead, edge, act, nullTerm, flux, Pi.add_apply,
    Pi.sub_apply, Pi.smul_apply, Pi.mul_apply, Finset.sum_apply,
    dt, force, hamilton]

  simp only [add_apply, smul_apply, sum_apply, mul_apply_eq_comp,
    map_smul, map_add, map_sub, map_sum, Finset.sum_add_distrib, ← Finset.smul_sum, two_smul ℝ]
  module

lemma balance [PairAPI] (hJ : UniqueDiffOn ℝ J) (j) {t} (ht : t ∈ J) :
    HasDerivAt (charge P j) (pair (y P j) (source c P j) t) t := by
  have x := h.sy j
  have m := h.jS.sm
  have a := (h.js.sm.diff 0).act x
  have b := m.act (x.diff 0)
  have f := (m.act x).smul I
  have e := a.add (b.smul (2 : ℝ))
  have g := h.snull x
  have herm : Herm t P.S := fun s q hq => h.herm s (t, q) ⟨ht, hq⟩
  rw [pair_right _ (fun s q hq => h.point hJ j s (p := (t, q)) ⟨ht, hq⟩),
    pair_add x (e.sub (f.smul _)) (.sum g), pair_sum_three x g,
    Finset.sum_eq_zero (fun i _ => h.vanishes (h.jy hJ j) ht i), add_zero,
    pair_sub x e (f.smul _), pair_real, herm.pure, mul_zero, sub_zero,
    pair_add x a (b.smul _), pair_real, two_mul]
  have d := dt_pair x (m.act x) t
  rw [herm.swap, diff_act m x, h.diff_S, pair_add x a b,
    add_left_comm] at d
  exact d

end LiveOn

end

/-! ## Pricing slices -/

lemma slice_mono {u v : Side Fiber} (h : Sm u) (g : Sm v)
    {s t} {c : ℝ}
    (e : ∀ q ∈ north, ‖u s (t, q)‖ ≤ c * ‖v s (t, q)‖) :
    slice t (u s) ^ 2 ≤ c ^ 2 * slice t (v s) ^ 2 := by
  rw [slice, slice, lp_sq (h.viable s t).aestronglyMeasurable, lp_sq (g.viable s t).aestronglyMeasurable, ← integral_const_mul]
  refine integral_mono_ae (h.int h s t) ((g.int g s t).const_mul (c ^ 2)) ?_
  have eq (x : Fiber) : (⟪x, x⟫_ℂ).re = ‖x‖^2 := inner_self_eq_norm_sq (𝕜 := ℂ) x
  filter_upwards [ae_restrict_mem meas_north] with q hq
  rw [eq, eq, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (e _ hq) _

/-- Budget on a spatial slice. -/
structure Pic (t : Hy ℝ) (u : Hy (Side Fiber)) (a : Hy ℝ) : Prop where
  sm : Ev (Sm u)
  size (s : Bool) : slice t (u s) ≲ a

variable {t z z' a b : Hy ℝ} {u v : Hy (Side Fiber)}

lemma pay_eq (h : a ≲ b) (e : Ev (a = (z : ℝ))) : z ≲ b :=
  h.congr e (.of_forall (by intro; rfl))

lemma pay_sq (h : a ^ 2 ≲ b ^ 2) : a ≲ b := by ugrow [h]

lemma pay_le_sq (h : a ≲ b ^ 2) (e : Ev (z ^ 2 ≤ a)) : z ≲ b :=
  pay_sq ((Bound.of_le (.of_forall (by intro; exact sq_nonneg _)) e).trans h)

namespace Pic

lemma pay (h : Pic t u a) (p : a ≲ b) : Pic t u b :=
  ⟨h.sm, fun s => (h.size s).trans p⟩

lemma add (h : Pic t u a) (g : Pic t v a) : Pic t (u + v) a where
  sm := by filter_upwards [h.sm, g.sm] using fun _ => Sm.add
  size s := by
    refine Bound.trans (.of_le (.of_forall (by intro; exact lpNorm_nonneg)) ?_)
      ((h.size s).add (g.size s))
    filter_upwards [h.sm] with _ hu
    exact lpNorm_add_le (g := fun q => v s (t, q)) (hu.viable s t) (by norm_num)

lemma zero : Pic t 0 a where
  sm := .of_forall (by intro; exact .zero)
  size _ := by
    show lpNorm (0 : S3 → Fiber) 2 μ ≲ a
    simp only [lpNorm_zero]
    exact .zero

lemma mono_aux (h : Pic t u a) (g : Ev (Sm v)) (s : Bool) (p : z ≲ b)
    (e : Ev (∀ q ∈ north, ‖v s (t, q)‖ ≤ z * ‖u s (t, q)‖)) :
    slice t (v s) ≲ b * a := by
  have d : z ^ 2 * slice t (u s) ^ 2 ≲ (b * a) ^ 2 := by
    simp only [mul_pow]
    exact (p.pow _).mul ((h.size s).pow _)
  apply pay_le_sq d
  filter_upwards [g, h.sm, e] with _ hv hu he
  exact slice_mono hv hu he

lemma mono (h : Pic t u a) (g : Ev (Sm v)) (c : ℝ)
    (e : Ev (∀ s, ∀ q ∈ north, ‖v s (t, q)‖ ≤ c * ‖u s (t, q)‖)) :
    Pic t v a :=
  ⟨g, fun s => (h.mono_aux g s (show c ≲ 1 by ugrow []) (e.mono fun e => e s)).trans
    (by ugrow [])⟩

lemma eq_on (h : Pic t u a) (g : Ev (Sm v))
    (e : Ev (∀ s, ∀ q ∈ north, u s (t, q) = v s (t, q))) :
    Pic t v a := by
  apply h.mono g 1
  filter_upwards [e] with _ h s q hq
  rw [one_mul, h s q hq]

lemma congr (h : Pic t u a) (e : Ev (u = v)) : Pic t v a := by
  apply h.eq_on
  · filter_upwards [h.sm, e] with _ hu he; rwa [← he]
  · filter_upwards [e] with _ he s q _; rw [he]

lemma cmul (h : Pic t u a) (c : ℂ) : Pic t (c • u) a :=
  h.mono (h.sm.mono (fun g => g.smul c)) ‖c‖
    (.of_forall (by intro _ _ _ _; simp only [Pi.smul_apply, norm_smul, le_refl]))

lemma real (h : Pic t u a) (c : ℝ) : Pic t (c • u) a :=
  h.mono (h.sm.mono (fun g => g.smul c)) ‖c‖
    (.of_forall (by intro _ _ _ _; simp only [Pi.smul_apply, norm_smul, le_refl]))

lemma sub (h : Pic t u a) (g : Pic t v a) : Pic t (u - v) a := by
  simpa only [neg_one_smul, sub_eq_add_neg] using h.add (g.real (-1))

lemma sum {x : Hy (Fin 3 → Side Fiber)} (h : ∀ i : Fin 3, Pic t (x i) a) :
    Pic t (∑ i, x i) a := by
  simp only [Fin.sum_univ_three]
  exact ((h _).add (h _)).add (h _)

lemma back (h : Pic (t + Real.pi) u a) : Pic t (back u) a :=
  ⟨h.sm.mono Sm.back, fun s => h.size (!s)⟩

lemma cash (h : Pic t u a) : pair u u t ≲ a ^ 2 := by
  have e : Ev (pair u u t = ∑ s, slice t (u s) ^ 2) := h.sm.mono fun x => x.square t
  exact pay_eq (.sum fun s _ => (h.size s).pow _) (e.mono Eq.symm)

lemma of_cash (sm : Ev (Sm u)) (h : pair u u t ≲ a ^ 2) : Pic t u a where
  sm := sm
  size s := by
    apply pay_le_sq h
    filter_upwards [sm] with _ g
    rw [g.square]
    exact Finset.single_le_sum (fun s _ => sq_nonneg (slice t (u s))) (Finset.mem_univ s)

lemma bracket (h : Pic t u a) (g : Pic t v b) :
    pair u v t ≲ a * b := by
  have d : pair u u t * pair v v t ≲ (a * b) ^ 2 := by
    simp only [mul_pow]
    exact h.cash.mul g.cash
  apply pay_le_sq d
  filter_upwards [h.sm, g.sm] with _ x y
  exact pair_sq x y t

end Pic

abbrev InBox (z t : Hy ℝ) := Ev ((z : ℝ) ∈ box t)

namespace Tab

variable {k : ℕ}

attribute [local instance] finite_endo

lemma action [RM.LocalPWAPI] {A : Hy (Side Endo)}
    (h : Tab t k A b) (hk : 3 ≤ k) (hz : InBox z t) (g : Pic z u a) :
    Pic z (act A u) (b * a) := by
  have sm : Ev (Sm (act A u)) := by
    filter_upwards [h.sm, g.sm] using fun _ => Sm.act
  refine ⟨sm, fun s => ?_⟩
  obtain ⟨p, hp, e⟩ := (h s).cap (wide t) hk
  apply g.mono_aux sm s hp
  filter_upwards [hz, e] with _ hz he q hq
  exact ((A s (z, q)).le_opNorm (u s (z, q))).trans
    (mul_le_mul_of_nonneg_right (he _ ⟨hz, hq⟩) (norm_nonneg _))

lemma cash (h : Tab t k u a) : mass u t ≲ a ^ 2 :=
  Bound.sum fun s _ => (h.down (Nat.zero_le _) s).ample.pow _

lemma of_cash (sm : Ev (Sm u)) (h : mass u t ≲ a ^ 2) : Tab t 0 u a :=
  .of_pay sm fun s => pay_le_sq h (.of_forall (by
    intro
    exact Finset.single_le_sum (fun s _ => sq_nonneg (cost 0 t (u s))) (Finset.mem_univ s)))

lemma drift {j : ℕ} (h : Tab t k u a) (g : Tab t j v b)
    (hz : InBox z t) (hz' : InBox z' t) :
    primitive u v z - primitive u v z' ≲ a * b := by
  apply pay_le_sq (show mass u t * mass v t ≲ _ by ugrow [h.cash, g.cash])
  filter_upwards [h.sm, g.sm, hz', hz] using fun _ x y => drift_sq x y

end Tab

lemma point (h : Ev (Sm u)) (t : Hy ℝ) :
    ∃ z : Hy ℝ, InBox z t ∧ Ev (pair u u z = mass u t) := by
  have e : Ev (∃ z ∈ box t, pair u u z = mass u t) :=
    h.mono fun g => box_point g t
  simpa only [ev_exists, ev_and] using e

lemma Tab.of_pic (h : Ev (Sm u)) (g : ∀ z : Hy ℝ, InBox z t → Pic z u a) :
    Tab t 0 u a := by
  obtain ⟨z, hz, e⟩ := point h t
  exact .of_cash h (pay_eq (g z hz).cash e)

lemma match_drift {t z z' : ℝ} {f g d : ℝ → ℝ}
    (hf : ∀ x ∈ box t, HasDerivAt f (d x) x)
    (hg : ∀ x, HasDerivAt g (d x) x)
    (hz : z ∈ box t) (hz' : z' ∈ box t) :
    g z - g z' = f z - f z' := by
  have h := (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x hx => ((hf x hx).sub (hg x)).hasDerivWithinAt)
    (C := 0) (fun _ _ => by simp) hz' hz
  simp only [Pi.sub_apply, zero_mul, norm_le_zero_iff, sub_eq_zero] at h
  linarith

lemma change_of_pair {k j : ℕ} {f : Hy (ℝ → ℝ)}
    (h : Tab t k u a) (g : Tab t j v b)
    (d : Ev (∀ x ∈ box t, HasDerivAt f (pair u v x) x))
    (hz : InBox z t) (hz' : InBox z' t) :
    f z - f z' ≲ a * b := by
  apply pay_eq (h.drift g hz hz')
  filter_upwards [h.sm, g.sm, d, hz, hz'] with _ x y hf hz hz'
  exact match_drift hf (dt_primitive x y) hz hz'

lemma Tab.trace (h : Tab t 1 u a) (hz : InBox z t) : Pic z u a := by
  have hd : Tab t 0 (diff 0 u) a := h.dw [0] le_rfl
  have d : Ev (∀ x ∈ box t, HasDerivAt (pair u u)
      (pair u (diff 0 u + diff 0 u) x) x) := by
    filter_upwards [h.sm] with _ hu x _
    have he := dt_pair hu hu x
    rw [pair_symm] at he
    rw [pair_add hu (hu.diff _) (hu.diff _)]
    exact he
  obtain ⟨w, hw, e⟩ := point h.sm t
  apply Pic.of_cash h.sm
  ugrow [change_of_pair h (hd.add hd) d hz hw, e, h.cash]

lemma nn_pair (t : Hy ℝ) (u : Hy (Side Fiber)) : Ev (0 ≤ pair u u t) :=
  .of_forall (by intro; exact pair_nn _ _)

lemma Pic.full (sm : Ev (Sm u)) : Pic t u (Real.sqrt (pair u u t)) := by
  apply Pic.of_cash sm
  ugrow [nn_pair t u]

/-! ## First energy estimate on a box -/

variable {r : Scene} {j : ℕ}

lemma Scene.reg (r : Scene) : Ev (UniqueDiffOn ℝ (Icc (r.a : ℝ) r.b)) := by
  filter_upwards [r.game.wide] with _ h
  exact uniqueDiffOn_Icc (by linarith)

namespace Scene.fit

variable (h : r.fit t)
include h

lemma coercive [RM.LocalPWAPI] (hz : InBox z t) (j) :
    (charge r.p j z ≐ pair (y r.p j) (y r.p j) z) ∧ Ev (0 ≤ charge r.p j z) := by
  have hp := Pic.full (t := z) (u := y r.p j) (r.live.mono fun g => g.sy j)
  have hg := hp.bracket (h.s.odd.action (by have := r.game.high; omega) hz hp)
  have e : Ev (charge r.p j z = pair (y r.p j) (y r.p j) z +
      pair (y r.p j) (act r.p.s (y r.p j)) z) := by
    filter_upwards [r.live] with _ g
    rw [← pair_add (g.sy j) (g.sy j) (g.js.sm.act (g.sy j))]
    rfl
  constructor <;> ugrow [nn_pair z (y r.p j), hg, e, r.game.tiny]

variable [Action.Height.System] [Action.Height.API]

lemma drift [PairAPI] (hz : InBox z t) (hz' : InBox z' t) (hj : j ≤ r.d) :
    charge r.p j z - charge r.p j z' ≲ r.ε * r.ε ^ 2 := by
  refine change_of_pair (h.y_cost hj).odd (h.source_cost hj).raw ?_ hz hz'
  filter_upwards [r.live, r.reg, h] with _ g hr ht x hx
  exact g.balance hr j (ht.sub hx)

variable [RM.LocalPWAPI]

lemma pic [PairAPI] (hz : InBox z t) (hj : j ≤ r.d) : Pic z (y r.p j) r.ε := by
  have c := (h.y_cost hj).odd
  obtain ⟨q, hq, e⟩ := point c.sm t
  have p := (h.coercive hq j).1.1.trans (pay_eq c.cash (e.mono Eq.symm))
  apply Pic.of_cash c.sm
  exact (h.coercive hz j).1.2.trans (by ugrow [p, h.drift hz hq hj, r.game.tiny])

lemma initial [PairAPI] (hs : Small r.d t r.ε r.p.z)
    (hz : InBox z t) (hj : j ≤ r.d) : charge r.p j z ≺ r.ε ^ 2 := by
  obtain ⟨q, hq, e⟩ := point (h.y_cost hj).raw.sm t
  have m : mass (y r.p j) t ≺₀ r.ε ^ 2 := Little.sum fun s _ => by
    have b : cost 0 t (y r.p j s) ≺ r.ε := hs j hj s
    ugrow [b]
  ugrow [m, e, (h.coercive hq j).1, h.drift hz hq hj, r.game.tiny, r.game.pos]

end Scene.fit

lemma Scene.fit.small [RM.LocalPWAPI] (h : r.fit t)
    (g : ∀ j ≤ r.d, ∀ z : Hy ℝ, InBox z t → charge r.p j z ≺ r.ε ^ 2) :
    Small r.d t r.ε r.p.z := by
  intro j hj s
  obtain ⟨q, hq, e⟩ := point (h.y_cost hj).raw.sm t
  have b : cost 0 t (y r.p j s) ^ 2 ≲ mass (y r.p j) t :=
    Bound.of_le (.of_forall (by intro; exact sq_nonneg _)) (.of_forall (by
      intro
      exact Finset.single_le_sum (fun s _ => sq_nonneg (cost 0 t (y r.p j s)))
        (Finset.mem_univ s)))
  show cost 0 t (y r.p j s) ≺ r.ε
  ugrow [g j hj q hq, (h.coercive hq j).1, b, e]

/-! ## Cancellation

Pair charges a half-period apart. Correct for the lower-order
terms by a temporal integration by parts. After correction the
charge has derivative solely given by the top-order observable.
We estimate drift on a box assuming that observable "averages",
soon provided by `PairAPI`.

The field `low` has an extra derivative; but its derivative
is estimated in box, not at slice level. So we give the
integration by parts explicitly, adding two remainders in primitive
form.
-/

section

variable (c : Clifford) (P : Play) (j : ℕ)

/-- Top observable. -/
def trend := pair (y P j) (high c P j)

/-- Charge plus its half-period translate. -/
def double (x : ℝ) := charge P j x + charge P j (x + Real.pi)

/-- Defect at the previous level, with harmless convention at zero. -/
def prior := Δ (y P (j - 1))

/-- Lower-order correction subtracted from `double`. -/
def discount (x : ℝ) :=
  pair (prior P j) (low P j) x -
    primitive (prior P j) (diff 0 (low P j)) x -
    primitive (back (y P j)) (blemish 2 (low P j)) x

end

namespace LiveOn

variable {c : Clifford} {P : Play} {J : Set ℝ} (h : LiveOn c J P) (n : ℕ)
include h

lemma prior_sm : Sm (prior P n) := (h.sy _).turn

lemma cont_double : Continuous (double P n) :=
  have co := cont_pair (h.sy n) (h.jS.sm.act (h.sy n))
  co.add (co.comp (continuous_id.add continuous_const))

lemma dt_discount (x : ℝ) : HasDerivAt (discount P n)
    (pair (y P n) (low P n) x + pair (y P n) (low P n) (x + Real.pi)) x := by
  have e : pair (diff 0 (prior P n)) (low P n) x =
      pair (y P n + back (y P n)) (low P n) x := by
    cases n with
    | zero => rw [low_zero, pair_zero, pair_zero]
    | succ n =>
      have d : diff 0 (prior P (n + 1)) = Δ (diff 0 (y P n)) :=
        dw_turn (h.sy n) _
      rw [d, dt_y]; rfl
  have u := h.sy n
  have l := h.s_low n
  have v := h.prior_sm n
  unfold discount; rw [blemish_two]
  have g := ((dt_pair v l x).sub (dt_primitive v (l.diff 0) x)).sub
    (dt_primitive u.back (l.sub l.back) x)
  rw [e, pair_add_left u u.back l, add_sub_cancel_right,
    pair_sub u.back l l.back, pair_back,
    sub_sub_eq_add_sub, add_right_comm, add_sub_cancel_right] at g
  exact g

lemma adjusted [PairAPI] (hJ : UniqueDiffOn ℝ J)
    {x} (hx : x ∈ J) (hx' : x + Real.pi ∈ J) :
    HasDerivAt (double P n - discount P n) (trend c P n x + trend c P n (x + Real.pi)) x := by
  have c' {s} (hs : s ∈ J) := h.balance hJ n hs
  have e := ((c' hx).add ((c' hx').comp_add_const x Real.pi)).sub (h.dt_discount n x)
  simp only [source, pair_add (h.sy _) (h.s_high _) (h.s_low _)] at e
  rw [add_add_add_comm, add_sub_cancel_right] at e
  exact e

end LiveOn

lemma InBox.shift (h : InBox z t) : InBox (z + Real.pi) (t + Real.pi) := by
  filter_upwards [h] with _ hz
  constructor
  · exact add_le_add_left hz.1 _
  · linarith [hz.2]

lemma discount_drift [Action.Height.System] [Action.Height.API] [RM.LocalPWAPI] [PairAPI]
    (ht : r.fit t) (ht' : r.fit (t + Real.pi))
    (turn : r.turn t) (hj : j ≤ r.d)
    (parity : ∀ x : Hy ℝ, InBox x t → Pic x (prior r.p j) (r.ε ^ 2))
    (hz : InBox z t) (hz' : InBox z' t) :
    discount r.p j z - discount r.p j z' ≲ r.ε ^ 4 := by
  have yp : Tab t 0 (prior r.p j) (r.ε ^ 2) :=
    .of_pic (r.live.mono fun g => g.prior_sm j) parity
  have yb : Tab t 0 (back (y r.p j)) r.ε :=
    .of_pic (r.live.mono fun g => (g.sy j).back)
      (fun _ h => (ht'.pic h.shift hj).back)
  have l := (ht.low_cost hj).down (show 1 ≤ _ by omega)
  have d : Tab t 0 (diff 0 (low r.p j)) (r.ε ^ 2) := l.raw.dw [0] le_rfl
  have pp := (((parity z hz).bracket (l.raw.trace hz)).sub
    ((parity z' hz').bracket (l.raw.trace hz'))).sub (yp.drift d hz hz')
  have qq := yb.drift (l.blem turn le_rfl) hz hz'
  simp only [← pow_add, show 2 + 2 = 4 from rfl] at pp
  simp only [← pow_succ', show 2 + 1 + 1 = 4 from rfl] at qq
  exact pay_eq (pp.sub qq) (.of_forall (by intro; unfold discount; abel))

/-- The top observable has small drift in the following sense. -/
def Suppressed (r : Scene) (j : ℕ) (t : Hy ℝ) : Prop :=
  ∃ f : Hy (ℝ → ℝ), ∀ x : Hy ℝ, InBox x t →
    Ev (DifferentiableAt ℝ f (x : ℝ)) ∧ f x ≲ r.ε ^ 4 ∧
    trend r.c r.p j x + trend r.c r.p j (x + Real.pi) - deriv f x ≲ r.ε ^ 4

lemma mvt {f d : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (h : ∀ x ∈ Icc a b, HasDerivAt f (d x) x) :
    ∃ x ∈ Icc a b, f b - f a = d x * (b - a) := by
  rcases hab.eq_or_lt with rfl | hab
  · exact ⟨a, ⟨le_rfl, le_rfl⟩, by ring⟩
  obtain ⟨x, hx, e⟩ := exists_hasDerivAt_eq_slope f d hab
    (fun x hx => (h x hx).continuousAt.continuousWithinAt)
    (fun x hx => h x (Ioo_subset_Icc_self hx))
  exact ⟨x, Ioo_subset_Icc_self hx, ((eq_div_iff (sub_pos.mpr hab).ne').mp e).symm⟩

lemma InBox.left (t) : InBox t t :=
  .of_forall (by intro; exact ⟨le_rfl, by linarith⟩)

lemma delta_local {f d : Hy (ℝ → ℝ)} (hz : InBox z t)
    (h : ∀ x : Hy ℝ, InBox x t → Ev (HasDerivAt f (d x) x) ∧ d x ≲ a) :
    f z - f t ≲ a := by
  have he : Ev (∀ x ∈ box t, HasDerivAt f (d x) x) :=
    ev_forall.mpr (fun x => ev_imp.mpr fun hx => (h x hx).1)
  have hx : Ev (∃ x ∈ box t, f z - f t = d x * (z - t)) := by
    filter_upwards [he, hz] with _ he hz
    have sub := Icc_subset_Icc (le_refl (t : ℝ)) hz.2
    obtain ⟨x, hx, e⟩ := mvt hz.1 (fun x hx => he x (sub hx))
    exact ⟨x, sub hx, e⟩
  simp only [ev_exists, ev_and] at hx
  obtain ⟨x, hx, e⟩ := hx
  have l : z - t ≲ 1 := Bound.of_abs_le (hz.mono fun h => by
    rw [abs_of_nonneg (sub_nonneg.mpr h.1), abs_one]
    linarith [h.2])
  ugrow [l, e, (h x hx).2]

/-- Step on a good box. -/
lemma step [Action.Height.System] [Action.Height.API] [RM.LocalPWAPI] [PairAPI]
    (ht : r.fit t) (ht' : r.fit (t + Real.pi))
    (turn : r.turn t) (hj : j ≤ r.d)
    (parity : ∀ x : Hy ℝ, InBox x t → Pic x (prior r.p j) (r.ε ^ 2))
    (quiet : Suppressed r j t) (hz : InBox z t) :
    double r.p j z - double r.p j t ≲ r.ε ^ 4 := by
  have l := discount_drift ht ht' turn hj parity hz (.left _)
  obtain ⟨f, hf⟩ := quiet
  let v : Hy (ℝ → ℝ) := double r.p j - discount r.p j - f
  let d : Hy (ℝ → ℝ) := fun x =>
    trend r.c r.p j x + trend r.c r.p j (x + Real.pi) - deriv f x
  have dv : v z - v t ≲ r.ε ^ 4 := by
    refine delta_local (f := v) (d := d) hz fun x hx => ⟨?_, (hf x hx).2.2⟩
    filter_upwards [r.live, r.reg, ht, ht', hx, hx.shift, (hf x hx).1]
      with _ g reg w w' x x' y
    exact (g.adjusted j reg (w.sub x) (w'.sub x')).sub y.hasDerivAt
  exact pay_eq ((dv.add l).add ((hf z hz).2.1.sub (hf t (.left _)).2.1))
    (.of_forall (by intro; simp only [v, Pi.sub_apply]; abel))

/-! ## Accumulating the step

Rather than discrete telescoping, use the mean value theorem for
the unit-box average: its derivative is the step. -/

lemma rolling {f : ℝ → ℝ} (h : Continuous f) {x y : ℝ} (xy : x ≤ y) :
    ∃ s ∈ box x, ∃ t ∈ box y, ∃ m ∈ Icc x y,
      f t - f s = (f (m + 1) - f m) * (y - x) := by
  let g t := ∫ a in 0..t, f a
  have d (a) : HasDerivAt g (f a) a :=
    intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable _ _)
      (h.stronglyMeasurableAtFilter _ _) h.continuousAt
  obtain ⟨s, hs, es⟩ := mvt (show x ≤ x + 1 by linarith) (fun a _ => d a)
  obtain ⟨t, ht, et⟩ := mvt (show y ≤ y + 1 by linarith) (fun a _ => d a)
  obtain ⟨m, hm, em⟩ := mvt (d := fun a => f (a + 1) - f a) (f := fun a => g (a + 1) - g a)
    xy (fun a _ => ((d _).comp_add_const a 1).sub (d a))
  exact ⟨s, hs, t, ht, m, hm, by linarith⟩

/-- Interior boxes on which to apply the step. -/
abbrev Scene.lane (r : Scene) (t : Hy ℝ) :=
  Ev (Fits (r.a + 2000) (r.b - 2000) t)

abbrev Scene.left (r : Scene) :=
  ∀ t : Hy ℝ, Ev (Fits r.a (r.a + 5000) t) → Small r.d t r.ε r.p.z

lemma Scene.lane.fit (h : r.lane t) : r.fit t := by
  filter_upwards [h] with _ w
  exact w.mono (by linarith) (by linarith)

lemma Scene.lane.fit' (h : r.lane t) : r.fit (t + Real.pi) := by
  filter_upwards [h] with _ w
  exact ⟨by linarith [w.1, Real.pi_pos], by linarith [w.2, Real.pi_le_four]⟩

lemma finish [Action.Height.System] [Action.Height.API] [RM.LocalPWAPI] [PairAPI]
    (left : r.left)
    (go : ∀ j ≤ r.d, ∀ m : Hy ℝ, r.lane m →
      double r.p j (m + 1) - double r.p j m ≲ r.ε ^ 4)
    (ht : r.lane t) :
    Small r.d t r.ε r.p.z := by
  let l : Hy ℝ := r.a + 2000
  have hl : r.lane l := by
    filter_upwards [r.game.wide] with _ w
    exact ⟨le_rfl, by dsimp [l]; linarith⟩
  have h0 : Small r.d l r.ε r.p.z :=
    left l (.of_forall (by intro; unfold l; constructor <;> linarith))
  have h1 : Small r.d (l + Real.pi) r.ε r.p.z :=
    left _ (.of_forall (by
      intro
      unfold l; constructor
      · linarith [Real.pi_pos]
      · linarith [Real.pi_le_four]))
  apply ht.fit.small
  intro j hj x hx
  have pts : Ev (∃ s ∈ box l, ∃ q ∈ box t, ∃ m ∈ Icc l t,
      double r.p j q - double r.p j s =
        (double r.p j (m + 1) - double r.p j m) * (t - l)) := by
    filter_upwards [r.live, ht] with _ g w
    exact rolling (g.cont_double j) w.1
  simp only [ev_exists, ev_and] at pts
  obtain ⟨s, hs, q, hq, m, hm, e⟩ := pts
  have start : double r.p j s ≺ r.ε ^ 2 :=
    (hl.fit.initial h0 hs hj).add (hl.fit'.initial h1 (InBox.shift hs) hj)
  have mov := go j hj m (by
    filter_upwards [ht, hm] with _ w p
    exact ⟨p.1, by linarith [p.2, w.2]⟩)
  have dur : t - l ≲ r.b - r.a :=
    Bound.of_abs_le (by
      filter_upwards [ht] with _ w
      dsimp [l]
      rw [abs_of_nonneg (sub_nonneg.mpr w.1)]
      exact (show _ ≤ (r.b : ℝ) - r.a by linarith [w.2]).trans (le_abs_self _))
  have endpt : double r.p j q ≺ r.ε ^ 2 := by
    ugrow [mov, dur, e, start, r.game.duration]
  unfold double at endpt
  ugrow [endpt, (ht.fit.coercive hq j).2, (ht.fit'.coercive (InBox.shift hq) j).2,
    ht.fit.drift hx hq hj, r.game.tiny]

end Balance

section Keep

open Song
open scoped Real

/-! ## Matching notation with `Song` -/

section

variable {J : Set ℝ} {P : Play} {c : Clifford} {u : Side Fiber}

lemma LiveOn.trend_eq (h : LiveOn c J P) (j) :
    trend c P j = obs (w P j) (y P j) (lead c P) (edge P) := by
  funext t
  rw [trend, pair_eq (h.sy j) (h.s_high j), obs]
  have e : high c P j = fun s p => lead c P s p (y P j s p) +
      ∑ i, edge P i s p (freq i (w P j) s p) := by
    funext s p
    simp only [high, Pi.add_apply, Finset.sum_apply, act]
  rw [e]

lemma defect_eq (c P u) :
    defect c P u = I • diff 0 u - hamilton c P u := by
  funext s p
  simp only [defect, hamilton, act, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply]

lemma defect_real (c P) (g : Sm u) (a : ℝ) :
    defect c P (a • u) = a • defect c P u := by
  rw [defect_eq, defect_eq, hamilton_rsmul _ _ g, diff_smul g, smul_sub, smul_comm]

lemma live_free (c P u) :
    hamilton c P u - ∑ i, act (P.g i) (freq i u) = free c u := by
  funext s p
  simp only [hamilton, free, Pi.sub_apply, Finset.sum_apply, act, Play.G,
    add_apply, Finset.sum_add_distrib]
  abel

end

/-! ## Uniform slice bounds for the equation

For a field below top order we also need slice control on one
spatial derivative. Apply free ellipticity on the slice, absorbing the
small coefficient times spatial derivative.
-/

variable {r : Scene} {j : ℕ} {t z : Hy ℝ}

section

variable [PairAPI] [RM.LocalPWAPI]

lemma freq_pic {u : Hy (Side Fiber)} (h : r.fit t) (hz : InBox z t)
    (se : Ev (Joined 0 (Icc r.a r.b) u))
    (ham : Pic z (hamilton r.c r.p u) r.ε) :
    ∀ i : Fin 3, Pic z (freq i u) r.ε := by
  let L : Hy ℝ := ∑ s, slice z (free r.c u s)
  have nn : Ev (0 ≤ (L : ℝ)) := .of_forall (by
    intro
    exact Finset.sum_nonneg fun _ _ => lpNorm_nonneg)

  have p (i : Fin 3) : Pic z (freq i u) L := by
    refine ⟨se.mono (fun se => se.sm.freq i), fun s =>
      Bound.of_le (.of_forall (by intro; exact lpNorm_nonneg)) ?_⟩
    filter_upwards [se, h, hz] with _ se h hz
    exact PairAPI.elliptic r.c se (h.sub hz) i s
  have a : Pic z (∑ i, act (r.p.g i) (freq i u)) (r.ε * L) :=
    .sum fun i => (h.g i).odd.action (by have := r.game.high; omega) hz (p i)
  have b : Pic z (free r.c u) (r.ε + r.ε * L) :=
    ((ham.pay (by ugrow [nn])).sub (a.pay (by ugrow [nn]))).congr
      (.of_forall (by intro; exact live_free _ _ _))
  have d : L ≲ r.ε + r.ε * L := Bound.sum fun s _ => b.size s
  exact fun i => (p i).pay (by ugrow [d, r.game.tiny])

end

lemma Scene.jy (r : Scene) (j : ℕ) : Ev (Joined 0 (Icc r.a r.b) (y r.p j)) := by
  filter_upwards [r.live, r.reg] with _ g reg
  exact g.jy reg j

section

namespace Scene.fit

variable [PairAPI] [RM.LocalPWAPI] [Action.Height.System] [Action.Height.API]
    (h : r.fit t) (hz : InBox z t)
include h hz

lemma defect_of_freq (hj : j ≤ r.d)
    (fq : ∀ i : Fin 3, Pic z (freq i (w r.p j)) r.ε) :
    Pic z (defect r.c r.p (y r.p j)) (r.ε ^ 2) := by
  have d := r.game.high
  have a := h.f.odd.action (by omega) hz (h.pic hz hj)
  have b : Pic z (∑ i, act (diff 0 (r.p.g i)) (freq i (w r.p j))) (r.ε * r.ε) :=
    .sum fun i => ((h.g i).deriv _ le_rfl).odd.action (by omega) hz (fq i)
  simp only [← sq] at a b
  have f : Pic z (force r.p j) (r.ε ^ 2) :=
    (a.add b).add (((h.tail_cost hj).raw.down (by omega)).trace hz)
  simp only [defect_eq]
  apply f.eq_on
  · exact r.live.mono fun g => (((g.sy j).diff _).smul _).sub (g.s_hamilton (g.sy j))
  filter_upwards [r.live, r.reg, h, hz] with _ g reg w p s q hq
  rw [Pi.sub_apply, Pi.sub_apply, g.commuted reg j s ⟨w.sub p, hq⟩,
    Pi.add_apply, Pi.add_apply, add_sub_cancel_left]

lemma defect_pic (hj : j ≤ r.d) : Pic z (defect r.c r.p (y r.p j)) (r.ε ^ 2) := by
  induction j with
  | zero =>
    apply h.defect_of_freq hz hj
    intro i
    simp only [w_zero, freq_zero]
    exact .zero
  | succ j ih =>
    have de := ih (by omega)
    simp only [defect_eq, dt_y] at de
    have ham := ((h.pic hz hj).cmul I).sub (de.pay (by ugrow [r.game.tiny]))
    simp only [sub_sub_cancel] at ham
    have fq := freq_pic h hz (r.jy j) ham
    apply h.defect_of_freq hz hj
    intro i
    exact ((fq i).real ((j.succ : ℕ) : ℝ)).congr
      (r.live.mono (fun g => (freq_rsmul (g.sy j) _ i).symm))

lemma wp (hj : j ≤ r.d) : Pic z (w r.p j) r.ε :=
  (h.pic hz (by omega)).real _

lemma w_defect (hj : j ≤ r.d) :
    Pic z (defect r.c r.p (w r.p j)) (r.ε ^ 2) :=
  ((h.defect_pic hz (show j - 1 ≤ r.d by omega)).real (j : ℝ)).congr
    (r.live.mono (fun g => (defect_real _ _ (g.sy _) _).symm))

end Scene.fit

end

/-! ## Tempo and notes on subintervals -/

attribute [local instance] finite_endo

variable {a b : Hy ℝ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma Tab.here [FiniteDimensional ℝ E] [RM.LocalPWAPI] {u : Hy (Side E)}
    (h : Tab t 3 u a) (s : Bool) {q : Hy S3}
    (hq : Ev (q ∈ Action.Height.north)) :
    ‖u s (t, q)‖ ≲ a := by
  obtain ⟨c, hc, g⟩ := (h s).cap (wide t) le_rfl
  refine Bound.trans (.of_le (.of_forall (by intro; exact norm_nonneg _)) ?_) hc
  filter_upwards [hq, g, InBox.left t] with _ hq hg ht
  exact hg _ ⟨ht, hq⟩

namespace Scene

abbrev Crop (r : Scene) (a b : Hy ℝ) :=
  Ev ((r.a : ℝ) ≤ a ∧ b + 1 ≤ (r.b : ℝ))

lemma early (r : Scene) : r.Crop r.a (r.b - 1) :=
  .of_forall (by intro; constructor <;> linarith)

lemma inner (r : Scene) : r.Crop (r.a + 1500) (r.b - 1500) :=
  .of_forall (by intro; constructor <;> linarith)

namespace Crop

variable (h : r.Crop a b)
include h

lemma sub : Ev (Icc (a : ℝ) b ⊆ Icc (r.a : ℝ) r.b) := by
  filter_upwards [h] with _ w
  exact Icc_subset_Icc w.1 (by linarith [w.2])

lemma fit (ht : Ev ((t : ℝ) ∈ Icc a b)) : r.fit t := by
  filter_upwards [h, ht] with _ w ht
  exact ⟨w.1.trans ht.1, by linarith [w.2, ht.2]⟩

lemma stitch {u : Hy (Side E)} {k : ℕ} (g : Ev (Joined k (Icc r.a r.b) u)) :
    Ev (Stitched k (Icc a b) u) := by
  filter_upwards [g, h.sub] using fun _ => Joined.mono

variable [RM.LocalPWAPI]

lemma rate [FiniteDimensional ℝ E] {u : Hy (Side E)}
    (g : ∀ t : Hy ℝ, r.fit t → Tab t r.d u r.ε) :
    Rate a b r.ε u := by
  intro w hw s p hp
  have ht := h.fit (t := (p : ESU).1) (hp.mono fun hp => hp.1)
  exact ((g _ ht).dw w (by have := r.game.high; omega)).here s
    (q := (p : ESU).2) (hp.mono fun hp => hp.2)

lemma rate' [FiniteDimensional ℝ E] {u : Hy (Side E)}
    (sm : Ev (Sm u)) (g : ∀ t : Hy ℝ, r.fit t → Pay (r.d + 1) t r.ε u) :
    Rate a b r.ε u :=
  h.rate fun t ht => (Tab.of_pay sm (g t ht)).down (by omega)

lemma tempo : Tempo r.c r.P a b r.ε where
  pos := r.game.pos
  tiny := r.game.tiny
  plays := by filter_upwards [r.live, h.sub] using fun _ => LiveOn.mono
  g i := h.rate' (r.live.mono fun g => (g.g i).smooth) (fun _ ht => ht.gentle.g i)
  s := h.rate' (r.live.mono fun g => g.s.smooth) (fun _ ht => ht.gentle.s)
  r i := h.rate' (r.live.mono fun g => (g.r i).smooth) (fun _ ht => ht.gentle.r i)
  e i j := h.rate' (r.live.mono fun g => (g.e i j).smooth) (fun _ ht => ht.gentle.e i j)

variable [PairAPI] [Action.Height.System] [Action.Height.API]

lemma ynote (hj : j ≤ r.d) : Note r.c r.P a b r.ε (y r.p j) where
  stitch := h.stitch (r.jy j)
  size _ _ ht := ((h.fit ht).pic (.left _) hj).size _
  error _ _ ht := ((h.fit ht).defect_pic (.left _) hj).size _

lemma wnote (hj : j ≤ r.d) : Note r.c r.P a b r.ε (w r.p j) where
  stitch := h.stitch ((r.jy (j - 1)).mono fun g => g.smul _)
  size _ _ ht := ((h.fit ht).wp (.left _) hj).size _
  error _ _ ht := ((h.fit ht).w_defect (.left _) hj).size _

end Crop

/-! ## Triggering parity -/

abbrev Roomy (r : Scene) (t : Hy ℝ) :=
  Ev (Fits (r.a + 100) (r.b - 100) t)

lemma lane.roomy (h : r.lane t) : r.Roomy t :=
  h.mono fun w => w.mono (by linarith) (by linarith)

variable [RM.LocalPWAPI] [PairAPI] [Action.Height.System] [Action.Height.API]

lemma Roomy.parity (h : r.Roomy t) (hz : InBox z t) (hj : j < r.d) :
    Pic z (Δ (y r.p j)) (r.ε ^ 2) where
  sm := r.live.mono (fun g => (g.sy j).turn)
  size s := by
    apply PairAPI.parity r.early.tempo (r.early.ynote hj.le)
    · simp only [dt_y]
      exact r.early.ynote hj
    · filter_upwards [h, hz] with _ w hz
      have q := w.sub hz
      exact ⟨by linarith [q.1], by linarith [q.2, Real.pi_le_four]⟩

lemma Roomy.trigger (h : r.Roomy t) (hj : j < r.d) :
    Pay 0 t (r.ε ^ 2) (time j (Δ r.p.z)) := by
  have p : Tab t 0 (Δ (y r.p j)) (r.ε ^ 2) :=
    .of_pic (r.live.mono fun g => (g.sy j).turn) (fun _ hz => h.parity hz hj)
  have e : Ev (Δ (y r.p j) = time j (Δ r.p.z)) :=
    r.live.mono fun g => (dw_turn g.z.smooth _).symm
  exact fun s => (p.congr e s).ample

lemma turns (h : Ev ((t : ℝ) ∈ Icc (r.a + 1500) (r.b - 1500))) :
    r.turn t := by
  apply r.game.gate (fun _ ht _ => Roomy.trigger ht)
  filter_upwards [h] with _ ht
  exact ⟨by linarith [ht.1], by linarith [ht.2]⟩

lemma accent {v : Hy (Side Endo)} (st : Ev (Joined 1 (Icc r.a r.b) v))
    (g : ∀ t : Hy ℝ, r.fit t → Grade r t 1 r.d v) :
    Accent (r.a + 1500) (r.b - 1500) r.ε v where
  stitch := r.inner.stitch st
  rate := r.inner.rate fun t ht => (g t ht).odd
  odd t ht s _ hq := by
    have hz : Ev ((t : ℝ) ∈ Icc (r.a + 1500) (r.b - 1500)) :=
      ht.mono fun h => ⟨h.1, by linarith [h.2, Real.pi_pos]⟩
    exact ((g t (r.inner.fit hz)).turn (turns hz)
      (le_trans (by decide) r.game.high)).here s hq

/-! ## Suppressing the top observable -/

lemma lane.quiet (h : r.lane t) (hj : j ≤ r.d) : Suppressed r j t := by
  have hk := accent (r.live.mono fun g => g.jlead) (fun _ hz => hz.lead_cost)
  have hn (i : Fin 3) := accent (r.live.mono fun g => g.jedge i) (fun _ hz => hz.edge_cost i)
  obtain ⟨f, hf⟩ := PairAPI.correct r.inner.tempo (r.inner.wnote hj)
      (r.inner.ynote hj) j (r.live.mono fun g => g.dt_w j) hk (N := edge r.p) hn
  refine ⟨f, fun x hx => ?_⟩
  have b : Ev (both (r.a + 1500) (r.b - 1500) x) := by
    filter_upwards [h, hx] with _ ht hx
    have q := ht.sub hx
    exact ⟨by linarith [q.1], by linarith [q.2, Real.pi_le_four]⟩
  obtain ⟨d, p, e⟩ := hf x b
  refine ⟨d, by ugrow [p], ?_⟩
  have m : obs (w r.p j) (y r.p j) (lead r.c r.p) (edge r.p) x +
      obs (w r.p j) (y r.p j) (lead r.c r.p) (edge r.p) (x + π) - deriv f x ≲ r.ε ^ 4 := by
    ugrow [e]
  apply pay_eq m
  filter_upwards [r.live] with _ g
  rw [g.trend_eq]

lemma lane.move (h : r.lane t) (hj : j ≤ r.d) :
    double r.p j (t + 1) - double r.p j t ≲ r.ε ^ 4 := by
  have a : r.turn t :=
    turns (h.mono (fun w => ⟨by linarith [w.1], by linarith [w.2]⟩))
  have lt : j - 1 < r.d := by have := r.game.high; omega
  exact step h.fit h.fit' a hj (fun _ hz => h.roomy.parity hz lt) (h.quiet hj)
    (.of_forall (by intro; exact ⟨by linarith, le_rfl⟩))

lemma result (l : r.left) (h : Ev (Fits (r.a + 5000) (r.b - 5000) t)) :
    Small r.d t r.ε r.p.z :=
  finish l (fun _ hj _ g => g.move hj) (h.mono fun w => w.mono (by linarith) (by linarith))

end Scene

end Keep

/-- Long energy estimate via paired cancellation. -/
public theorem makeArenaAPI [RM.LocalPWAPI] [PairAPI] [Action.Height.System] [Action.Height.API] :
    ArenaAPI where
  keep game l _ h := Scene.result (r := ⟨_, _, _, _, _, _, game⟩) l h

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Optimal.Tide.makeArenaAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Optimal.Tide
