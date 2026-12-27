module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Drama.Batten
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Boards
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Ramp.Cert
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Ramp.Goods

/-!
# The finite leaf complement on a general triple state
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Timepiece.Escapement

open Refinement Cast Ramp P2

variable {R : Realization} {p c : Nat.Primes} {z : ℝ} {n : ℕ}
variable {I : Type}
variable {s : Act → State p I} {i j : I} {w : Wet R p}

/-- Physical-to-cell conversion at a rate. -/
structure Truss (w : Wet R p) (y : Duration p) (convert : Seg → Seg) : Prop where
  nonneg : 0 ≤ y
  depth (Y) : (Rim.roll w (convert Y)).depth = Y.w • y
  pole (Y Y') :
    (Rim.roll w (convert Y)).pole + RefinedPole.ofDuration (Y.lo • y) =
    (Rim.roll w (convert Y')).pole + RefinedPole.ofDuration (Y'.lo • y)
  pre {Z Y} : Z.Pre Y → (convert Z).Pre (convert Y)

variable {x y : Duration p} {convert : Seg → Seg}

namespace Vertical
variable (v : Vertical s j w)

include v in
theorem cross_le {t : Act → State p I} (u : Vertical t j w) {r : Act} (h : s r ≤ t r) :
    s ≤ t := by
  intro q
  refine ⟨fun k => ?_, ?_⟩
  · by_cases e : k = j
    · rw [e, v.rim, u.rim]
    rw [(v.solo q r).rim e, (u.solo q r).rim e]
    exact h.rim k
  rw [(v.solo q r).seam, (u.solo q r).seam]
  exact h.seam

include v in
theorem truss (hc : Truss w y convert) (hij : i ≠ j) (hx : 0 ≤ x)
    {r : Act} (hi : (s r).Live i) {a : ℝ} (ha : 0 ≤ a)
    (dx : ((s r).rim i).depth = a • x) :
    ∃ (t : Seg → Act → State p I) (X : Seg),
      t X = s ∧ X.w = a ∧ (∀ U, Vertical (t U) j w) ∧
      Board (fun Q => t Q.x (win (convert Q.y))) i j x y := by
  classical
  let X : Seg := ⟨0, a, ha⟩
  let g (U : Seg) : Rim p :=
    { pole := ((s r).rim i).pole - RefinedPole.ofDuration (U.lo • x)
      live := True
      depth := U.w • x
      nonneg := smul_nonneg U.w_nonneg hx
      good := fun h => (h trivial).elim }
  let t (U : Seg) (q : Act) : State p I :=
    { rim := fun k => if k = i then g U else (s q).rim k
      seam := (s q).seam
      good := by
        intro k h
        split at h
        · exact (h trivial).elim
        exact (s q).good k h }
  have vu (U : Seg) : Vertical (t U) j w := by
    refine ⟨fun q => by simp [t, hij.symm, v.rim], fun q q' => ⟨(v.solo q q').seam, ?_⟩⟩
    intro k ne
    simp [t, (v.solo q q').rim ne]
  have xw : X.w = a := sub_zero _
  have gx : g X = (s r).rim i :=
    Rim.ext (by simp [g, X]) (propext (iff_of_true trivial hi)) (by simp [g, xw, dx])
  refine ⟨t, X, ?_, xw, vu,
    ⟨hij, hx, hc.nonneg, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · funext q
    refine State.ext (funext fun k => ?_) rfl
    by_cases h : k = i
    · simpa [t, h, gx] using (v.solo r q).rim hij
    simp [t, h]
  · simp [t, g, State.Live]
  · exact fun Q => (vu _).live.mpr trivial
  · simp [t, g]
  · intro Q; rw [(vu _).rim]; exact hc.depth _
  · simp [t, g]
  · intro Q Q'; rw [(vu _).rim, (vu _).rim]; exact hc.pole _ _
  · exact fun _ _ => (v.solo _ _).seam
  · intro k ne ne' Q Q'
    simp only [t, _root_.ite_eq_right ne]
    exact (v.solo _ _).rim ne'

end Vertical

namespace Drama

variable [R.World] [Fintype I] [LinearOrder I]
variable (A : Drama R z c p n) (B : Block z I)
variable (v : Vertical s j w)

/-- A uniform bill on `(i,j)`-boards, with `j` as the tall direction. -/
def Trussed (i j : I) (x y : Duration p)
    (D : ∀ u, Subobject (A.obj B u)) (r : ℝ) : Prop :=
  ∀ {u} (b : Board u i j x y), (∀ Q, (u Q).AllLive) →
    (A.windows B u b.antitone).Billed (b.factor R c n) (fun Q => D (u Q)) r

variable {D : ∀ u, Subobject (A.obj B u)} {r : ℝ}

/-- Lift the shelf complement along a free leaf. -/
theorem isCompl_batten (bill : A.Trussed B i j x y D r) (hc : Truss w y convert)
    (hij : i ≠ j) (hx : 0 ≤ x) {Y Z : Seg} (pre : Z.Pre Y) (wz : Z.w = r)
    {a : ℝ} (ha : 0 ≤ a) (tall : a + r < Y.w)
    (live : (s (win (convert Y))).AllLive)
    (dx : ((s (win (convert Y))).rim i).depth = a • x) :
    IsCompl (A.batten B v (convert Y) (convert Z).lo (convert Z).hi)
      (D (s (win (convert Y)))) := by
  obtain ⟨t, X, rfl, xw, vu, b⟩ := v.truss hc hij hx (live i) ha dx
  have allLive := fun Q => b.allLive ⟨X, Y⟩ Q live
  have tl : (Quad.mk X Y).Tall r := by simpa [Quad.Tall, xw] using tall
  let bands := fun U => A.batten B (vu U) (convert Y) (convert Z).lo (convert Z).hi
  refine (bill b allLive).shelf (B := bands) (A.windows_exact B b) ?_ wz tl
  refine ⟨pre, fun U => A.batten_compl B (vu U) (hc.pre pre), ?_⟩
  intro U V h
  exact A.batten_push B (vu U) (vu V)
    ((vu U).cross_le (vu V) (b.antitone (Quad.leX Y h))) ..

end Drama

private theorem truss_div (R : Realization) (Y : Fob p) :
    Truss (Y.wet R) Y.rate (fun s => s.div _ (Y.kappa_pos R)) :=
  ⟨Y.rate_nonneg, Rim.depth_roll_div R Y,
   fun _ _ => (Rim.pole_roll_div ..).trans (Rim.pole_roll_div ..).symm,
   fun h => ⟨by simp [h.1], (Seg.div_mono _ _ h.le).2⟩⟩

namespace Drama.Trussed

variable [R.World] [Fintype I] [LinearOrder I]
variable {A : Drama R z c p n} {B : Block z I}
variable {X Y : Fob p} {D : ∀ s, Subobject (A.obj B s)} {r : ℝ}

variable (h : A.Trussed B i j X.rate Y.rate D r) (hij : i ≠ j) (nonneg : 0 ≤ r)
variable (v : Vertical s j (Y.wet R)) {a : ℝ}

include h hij nonneg

private theorem compl_div {t : Seg} (ha : 0 ≤ a) (tall : a + r < t.w)
    (live : (s (win (t.div _ (Y.kappa_pos R)))).AllLive)
    (dx : ((s (win (t.div _ (Y.kappa_pos R)))).rim i).depth = a • X.rate) :
    IsCompl (A.batten B v (t.div _ (Y.kappa_pos R))
      (t.lo / Y.kappa R) ((t.lo + r) / Y.kappa R))
      (D (s (win (t.div _ (Y.kappa_pos R))))) := by
  let u : Seg := ⟨t.lo, t.lo + r, le_add_of_nonneg_right nonneg⟩
  have pre : u.Pre t := ⟨rfl, by dsimp [u]; unfold Seg.w at tall; linarith⟩
  have result := A.isCompl_batten B v h (truss_div R Y) hij X.rate_nonneg pre
    (by simp [Seg.w, u]) ha tall live dx
  exact result

theorem compl (t : Seg) (ha : 0 ≤ a) (tall : a + r < Y.kappa R * t.w)
    (live : (s (win t)).AllLive) (dx : ((s (win t)).rim i).depth = a • X.rate) :
    IsCompl (A.batten B v t t.lo (t.lo + r / Y.kappa R)) (D (s (win t))) := by
  have H := h.compl_div hij nonneg v (t := t.scale _ (Y.kappa_pos R)) ha (by simpa)
  rw [Seg.scale_div, Seg.scale_lo, add_div, mul_div_cancel_left₀ _ (Y.kappa_pos R).ne'] at H
  exact H live dx

end Drama.Trussed

end BSD.P3.Timepiece.Escapement

end OAI.NumberTheory.BirchSwinnertonDyer
