module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SystemBasic
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.State.SystemRadial
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SystemRadialLemmas

/-! # Triangular algebra for the radial hierarchy -/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Prep.Axis

set_option autoImplicit false

noncomputable section

open scoped ComplexConjugate SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

/-! ## Levels in the AP transport hierarchy

Each complex slot of the state has a level 0 to 5. Except for ψ₄ and
the identically zero slots, the level is one plus the exponent for
stretch scaling. Radial transport order:

* level 0 is free data ψ₄;
* level 1 is a Jacobi block (b, t, angular components);
* levels 2 to 5 evolve ψ₃, ψ₂, ψ₁, ψ₀ respectively, in general
  coupled to connection components of the same level.

We implement level projections (`mask`). -/

inductive Slot where
| a (i : Fin 4)
| b (i : Fin 4)
| c (i : Fin 4)
| t (i : Fin 4)
| q (i : Fin 4)
| ψ (j : ℕ)

/-- A one-level delay on v components relative to angular. -/
def lag (i : Fin 4) : ℕ := if i = 0 then 1 else 0

lemma lag_flip (i) : lag (flip i) = lag i := by fin_cases i <;> rfl

@[expose] public def psiLevel (j : ℕ) : ℕ := if j < 4 then 5 - j else 0

def Slot.level : Slot → ℕ
| .a i | .q i => lag i + 2
| .b i | .t i => lag i + 1
| .c i => lag i + 3
| .ψ j => psiLevel j

lemma Slot.level_le (a : Slot) : a.level ≤ 5 := by
  cases a with
  | ψ j => rw [level, psiLevel]; split <;> omega
  | a | b | c | t | q => rw [level, lag]; split <;> decide

def Slot.get : Slot → (State →L[ℝ] ℂ)
| .a i => (ContinuousLinearMap.proj i).comp State.aL
| .b i => (ContinuousLinearMap.proj i).comp State.bL
| .c i => (ContinuousLinearMap.proj i).comp State.cL
| .t i => (ContinuousLinearMap.proj i).comp State.tL
| .q i => (ContinuousLinearMap.proj i).comp State.qL
| .ψ j => State.ψL j

section

variable {s t : State}

lemma conn_ext (h : ∀ a : Slot, a.level ≠ 0 → a.get s = a.get t) : s.conn = t.conn :=
  Conn.ext
    (funext fun i => h (.a i) (Nat.succ_ne_zero _))
    (funext fun i => h (.b i) (Nat.succ_ne_zero _))
    (funext fun i => h (.c i) (Nat.succ_ne_zero _))
    (funext fun i => h (.t i) (Nat.succ_ne_zero _))
    (funext fun i => h (.q i) (Nat.succ_ne_zero _))

lemma ext (h : ∀ a : Slot, a.get s = a.get t) : s = t :=
  State.ext_ψ (conn_ext fun a _ => h a) (fun j _ => h (.ψ j))

def cut (k : ℕ) (a : Slot) : State →L[ℝ] ℂ :=
  if a.level = k then a.get else 0

lemma cut_apply (k a s) : cut k a s = if a.level = k then a.get s else 0 := by
  unfold cut; split <;> rfl

/-- Keep only one level. -/
public def mask (k : ℕ) : State →L[ℝ] State :=
  let row (a : Fin 4 → Slot) : State →L[ℝ] Row := .pi (fun i => cut k (a i))
  State.mkL.comp <| (row .a).prod <| (row .b).prod <| (row .c).prod <|
    (row .t).prod <| (row .q).prod <| .pi (fun j => cut k (.ψ j.val))

set_option backward.isDefEq.respectTransparency.types false in
lemma get_mask (k s) (a : Slot) :
    a.get (mask k s) = if a.level = k then a.get s else 0 := by
  let r (a : Fin 4 → Slot) : Row := fun i => cut k (a i) s
  have z (a : Fin 4 → Slot) (h : (a 3).get s = 0) : r a 3 = 0 := by simp [r, cut_apply, h]
  have real : rc (r .q) = r .q := by
    funext i
    simp only [rc_apply, r, cut_apply, Slot.level, lag_flip]
    split
    · exact congrFun s.rc_q i
    · exact map_zero _
  let m := State.mk (r .a) (r .b) (r .c) (r .t) (r .q) (fun j => cut k (.ψ j.val) s)
  change a.get m = _
  rw [← cut_apply]
  cases a with
  | a i => exact show m.a i = _ from congrFun (State.mk_a (z .a rfl)) i
  | b i => exact show m.b i = _ from congrFun (State.mk_b (z .b rfl)) i
  | c i => exact show m.c i = _ from congrFun (State.mk_c (z .c rfl)) i
  | t i => exact show m.t i = _ from congrFun (State.mk_t (z .t rfl)) i
  | q i => exact show m.q i = _ from congrFun (State.mk_q (z .q rfl) real) i
  | ψ j =>
    change m.ψ j = _
    unfold m
    rcases lt_or_ge j 5 with h | h
    · rw [State.mk_ψ h]
    · rw [State.ψ_of_ge _ h, cut_apply]; split
      · exact (s.ψ_of_ge h).symm
      · rfl

lemma mask_eq_iff (k s t) : mask k s = mask k t ↔
    ∀ a : Slot, a.level = k → a.get s = a.get t := by
  constructor
  · intro h a ha
    simpa only [get_mask, ite_eq_left ha] using congrArg a.get h
  · intro h
    apply ext
    intro a
    rw [get_mask, get_mask]
    split
    · exact h _ ‹_›
    · rfl

lemma mask_congr (a : Slot) (h : mask a.level s = mask a.level t) :
    a.get s = a.get t := (mask_eq_iff ..).mp h _ rfl

lemma mask_mask_ne {k j : ℕ} (h : k ≠ j) (s) : mask k (mask j s) = 0 := by
  apply ext
  intro a
  rw [get_mask, get_mask, map_zero]
  split
  · rw [ite_eq_right (by omega)]
  · rfl

lemma z_congr (w : ℝ) (i : Fin 4)
    (h : mask (lag i + 1) s = mask (lag i + 1) t) : s.z w i = t.z w i := by
  have b : s.b i = t.b i := mask_congr (.b i) h
  have r : s.t i = t.t i := mask_congr (.t i) h
  simp only [State.z, b, r]

public section

lemma psi_congr (j : ℕ) : mask (psiLevel j) s = mask (psiLevel j) t → s.ψ j = t.ψ j :=
  mask_congr (.ψ j)

lemma det_congr (w : ℝ) (h : mask 1 s = mask 1 t) : s.det w = t.det w := by
  rw [State.det, State.det, z_congr w 1 h, z_congr w 2 h]

lemma mask_large {k : ℕ} (hk : 5 < k) (s t : State) : mask k s = mask k t :=
  (mask_eq_iff ..).mpr fun i hi => (hk.not_ge (hi ▸ i.level_le)).elim

lemma mask_ext (h : ∀ k ≤ 5, mask k s = mask k t) : s = t :=
  ext fun a => mask_congr a (h _ a.level_le)

@[simp] lemma mask_mask (k s) : mask k (mask k s) = mask k s := by
  apply (mask_eq_iff ..).mpr
  intro a ha
  rw [get_mask, ite_eq_left ha]

lemma mask_zero_eq (s t) : mask 0 s = mask 0 t ↔ s.ψ 4 = t.ψ 4 := by
  refine ⟨mask_congr (.ψ 4), fun h => (mask_eq_iff ..).mpr ?_⟩
  intro a ha
  cases a with
  | a | b | c | t | q => exact (Nat.succ_ne_zero _ ha).elim
  | ψ j =>
    change s.ψ j = t.ψ j
    change psiLevel j = 0 at ha
    unfold psiLevel at ha
    split at ha
    · omega
    rcases eq_or_ne j 4 with rfl | hj
    · exact h
    rw [s.ψ_of_ge (by omega), t.ψ_of_ge (by omega)]

/-- The level-zero free datum. -/
def free : ℂ →L[ℝ] State :=
  (mask 0).comp <| State.ofConnL.comp (.prod 0 (.pi fun _ => .id ℝ ℂ))

lemma psi4_free (x) : (free x).ψ 4 = x :=
  psi_congr 4 (mask_mask 0 (.ofConn 0 fun _ => x))

lemma mask_pos_eq (x y : State) :
    (∀ k, k ≠ 0 → mask k x = mask k y) ↔
    x.conn = y.conn ∧ ∀ j, j < 4 → x.ψ j = y.ψ j := by
  constructor
  · intro h
    have slot (a : Slot) (ha : a.level ≠ 0) := mask_congr a (h _ ha)
    exact ⟨conn_ext slot, fun j hj => slot (.ψ j) (by rw [Slot.level, psiLevel, ite_eq_left hj]; omega)⟩
  · rintro ⟨hc, hψ⟩ k hk
    rw [mask_eq_iff]
    intro a ha
    cases a with
    | a i => exact congrArg (fun c => Conn.a c i) hc
    | b i => exact congrArg (fun c => Conn.b c i) hc
    | c i => exact congrArg (fun c => Conn.c c i) hc
    | t i => exact congrArg (fun c => Conn.t c i) hc
    | q i => exact congrArg (fun c => Conn.q c i) hc
    | ψ j =>
      rw [Slot.level, psiLevel] at ha
      exact hψ j (by split at ha; assumption; omega)

variable {k : ℕ}

/-- Override one level, retaining all others. -/
@[expose] def put (k : ℕ) (s y : State) : State := s + mask k (y - s)

@[simp] lemma mask_put (k s y) : mask k (put k s y) = mask k y := by
  rw [put, map_add, mask_mask, map_sub, add_sub_cancel]

lemma mask_put_ne {n} (h : n ≠ k) (s y) : mask n (put k s y) = mask n s := by
  rw [put, map_add, mask_mask_ne h, add_zero]

end

end

/-! ## Triangularity calculation in the axis transport system

Our one key algebraic property is as follows: for level k≥1,
fixing the lower levels, that piece of the source

* uses derivatives only from lower levels (and only tangentially),
* is affine in level k at order zero,
* doesn't depend on higher levels.

We prove this by testing three inputs (two endpoints, and an interpolant
through the current level) and tracking intermediate expressions. The
nonpolynomial factor det⁻¹, whenever needed, is already the same for
all three. See `source_congr` and `source_affine`. -/

@[expose] public section

def psiSource (w : ℝ) (s : State) (d : ℕ → Row) (j : ℕ) : ℂ :=
  pair (d (j+1) + s.nabLow w (j+1)) (s.Z w)

/-- Source for the radial transport equations. d is to be filled with
the arrays Dψ; the level-0 output is irrelevant. -/
def source (w l : ℝ) (s : State) (d : ℕ → Row) : State :=
  .ofConn (s.radial w l) (fun j => psiSource w s d j.val)

lemma source_ψ (w l s d) {j : ℕ} (hj : j < 5) :
    (source w l s d).ψ j = psiSource w s d j :=
  State.ψ_of_lt _ hj

lemma nabLow_w (s : State) (w) (j) : s.nabLow w j 3 = 0 := by
  simp [State.nabLow]

lemma mask_source_one (w l s d) : mask 1 (source w l s d) =
    mask 1 (.ofConn (s.radial w l) 0) := by
  rw [mask_eq_iff]
  intro a ha
  cases a with
  | ψ j =>
    change psiLevel j = 1 at ha
    unfold psiLevel at ha; split at ha <;> omega
  | a | b | c | q | t => rfl

end

namespace Tri

inductive I where | x | y | m

def Same {α : Type} (f : I → α) := ∀ i j, f i = f j

def Mix {α : Type} [AddCommGroup α] [Module ℝ α] (r : ℝ) (f : I → α) :=
  f .m = r • (f .x - f .y) + f .y

variable {r : ℝ}

lemma Same.mix {α : Type} [AddCommGroup α] [Module ℝ α]
    {f : I → α} (h : Same f) : Mix r f := by
  simp only [Mix]
  rw [h .m .y, h .x .y, sub_self, smul_zero, zero_add]

lemma same (z : ℂ) : Same (fun _ => z) := fun _ _ => rfl

namespace Mix

variable {f g : I → ℂ}

lemma neg (hf : Mix r f) : Mix r (fun t => - f t) := by
  simp only [Mix]
  rw [hf, neg_add, ← smul_neg, neg_sub, neg_sub_neg]

lemma add (hf : Mix r f) (hg : Mix r g) : Mix r (fun t => f t + g t) := by
  simp only [Mix]
  rw [hf, hg, add_sub_add_comm, smul_add, add_add_add_comm]

lemma star (hf : Mix r f) : Mix r (fun t => conj (f t)) := by
  simp only [Mix]
  rw [hf, map_add]
  simp [Complex.real_smul]

lemma mulR (hf : Mix r f) (hg : Same g) : Mix r (fun t => f t * g t) := by
  simp only [Mix]
  rw [hf, hg .m .y, hg .x .y, add_mul, smul_mul_assoc, sub_mul]

lemma mulL (hf : Mix r f) (hg : Same g) : Mix r (fun t => g t * f t) := by
  simp only [mul_comm (g _)]
  exact hf.mulR hg

lemma scale (z : ℂ) (hf : Mix r f) : Mix r (fun t => z * f t) := hf.mulL (same z)

lemma sub (hf : Mix r f) (hg : Mix r g) : Mix r (fun t => f t - g t) := by
  simp only [sub_eq_add_neg]
  exact hf.add hg.neg

end Mix

lemma psiLevel_next (j : ℕ) : psiLevel (j+1) ≤ 4 - j := by
  unfold psiLevel; split <;> omega

variable {k : ℕ}

/-- Three states: lower levels fixed, mixing at k, unrestricted above. -/
structure Probe (k : ℕ) (r : ℝ) (s : I → State) : Prop where
  pos : k ≠ 0
  lower : ∀ n < k, Same (fun t => mask n (s t))
  mix : Mix r (fun t => mask k (s t))

namespace Probe

variable {s : I → State} (H : Probe k r s)
include H

lemma fixed (a : Slot) (h : a.level < k) : Same (fun t => a.get (s t)) :=
  fun i j => mask_congr a (H.lower _ h i j)

lemma slot (a : Slot) (h : a.level ≤ k) : Mix r (fun t => a.get (s t)) := by
  rcases h.lt_or_eq with h | rfl
  · exact (H.fixed a h).mix
  · simpa only [Mix, map_add, map_smul, map_sub, get_mask, ite_true] using congrArg a.get H.mix

lemma psi {j} (h : psiLevel j ≤ k) : Mix r (fun t => (s t).ψ j) :=
  H.slot (.ψ j) h

lemma psi_fixed {j} (h : psiLevel j < k) : Same (fun t => (s t).ψ j) :=
  H.fixed (.ψ j) h

lemma z (w i) (h : lag i + 1 ≤ k) : Mix r (fun t => (s t).z w i) :=
  (H.slot (.b i) h).neg.add ((H.slot (.t i) h).scale w)

lemma z_fixed (w i) (h : lag i + 1 < k) : Same (fun t => (s t).z w i) :=
  fun _ _ => z_congr w i (H.lower _ h _ _)

lemma krow (w i) (h : lag i + 2 ≤ k) : Mix r (fun t => (s t).k w i) :=
  have hf : (Slot.a (flip i)).level ≤ k := by rw [Slot.level, lag_flip]; exact h
  ((H.slot (.a i) h).add (H.slot _ hf).star).add ((H.slot (.q i) h).scale w)

-- L: v-component gets ψ j; all components also get ψ (j+1) times
-- rc z. For j = 3 we use that ψ₄ is fixed throughout;
-- otherwise the rc z factor is at an earlier level.

lemma L (w l) (j) (hj : j < 4) (i) (hk : lag i + (4 - j) ≤ k) :
    Mix r (fun t => (s t).L w l j i) := by
  unfold State.L
  apply Mix.add
  · by_cases hi : i = 0
    · subst i
      change 1 + _ ≤ k at hk
      exact (H.psi (by rw [psiLevel, ite_eq_left hj]; omega)).mulR (same _)
    · have e : y l i = 0 := by fin_cases i; exact (hi rfl).elim; all_goals rfl
      simp only [e, mul_zero]
      exact (same _).mix
  · by_cases h : j = 3
    · subst j
      exact (H.z w (flip i) (by rw [lag_flip]; exact hk)).star.mulL
        (H.psi_fixed (show 0 < k by omega))
    · refine (H.psi ((psiLevel_next j).trans (by omega))).mulR ?_
      intro t u
      exact congrArg conj (H.z_fixed w (flip i) (by rw [lag_flip]; omega) t u)

lemma Z_ang (w) (hk : 2 ≤ k) :
    Same (fun t => (s t).Z w 1) ∧ Same (fun t => (s t).Z w 2) := by
  constructor <;> intro i j <;>
    simp only [State.Z, State.det, quad_1, quad_2, H.z_fixed w 1 hk i j, H.z_fixed w 2 hk i j]

lemma Z_w (w) (hk : 2 ≤ k) : Mix r (fun t => (s t).Z w 3) :=
  let z := H.Z_ang w hk
  (((H.krow w 1 hk).mulR z.1).add ((H.krow w 2 hk).mulR z.2)).scale _

lemma nabLow (w) (j) (hj : j < 4) (hk : 5 - j ≤ k) (i) (hi : lag i = 0) :
    Mix r (fun t => (s t).nabLow w (j+1) i) := by
  have h : lag i + 2 ≤ k := by omega
  have u := H.psi_fixed ((psiLevel_next j).trans_lt (by omega))
  unfold State.nabLow
  apply Mix.sub
  · apply Mix.sub
    · exact (((H.slot (.a i) h).scale _).mulR u).sub (((H.krow w i h).scale _).mulR u)
    · rcases lt_or_ge (j+1) 4 with h | h
      · have c := H.slot (.c i) (show lag i + 3 ≤ k by omega)
        exact (c.scale _).mulR (H.psi_fixed ((psiLevel_next (j+1)).trans_lt (by omega)))
      · simp only [State.ψ_of_ge _ (show 5 ≤ j+1+1 by omega), mul_zero]
        exact (same _).mix
  · apply (H.psi (j := j) (by rw [psiLevel, ite_eq_left hj]; exact hk)).mulL
    intro t t'
    exact congrArg _ (H.fixed (.t i) h t t')

-- Only tangential derivatives of earlier ψ are involved:
-- Z has no v component. In the depth slot, Z can vary at our
-- level, but there is no lower-order connection term.

lemma psiSource_mix (w) (d : I → ℕ → Row) (j) (hj : j < 4) (hk : 5 - j ≤ k)
    (hd : ∀ i, i ≠ 0 → Same (fun t => d t (j+1) i)) :
    Mix r (fun t => psiSource w (s t) (d t) j) := by
  have hf (i) (hi : i ≠ 0) :=
    (hd i hi).mix.add (H.nabLow w j hj hk i (ite_eq_right hi))
  have h : 2 ≤ k := by omega
  have hz := H.Z_ang w h
  simp only [psiSource, pair, State.Z_0, mul_zero, zero_add, Pi.add_apply, nabLow_w, add_zero]
  exact (((hf 1 (by decide)).mulR hz.1).add ((hf 2 (by decide)).mulR hz.2)).add
    ((H.Z_w w h).mulL (hd 3 (by decide)))

lemma source_mix (w l) (d : I → ℕ → Row)
    (hd : ∀ j, psiLevel j < k → ∀ i, i ≠ 0 → Same (fun t => d t j i)) :
    Mix r (fun t => mask k (source w l (s t) (d t))) := by
  apply ext
  intro a
  simp only [map_add, map_smul, map_sub, get_mask]
  split
  swap
  · simp
  rename_i ha
  change Mix r (fun t => a.get (source w l (s t) (d t)))
  cases a with
  | ψ j =>
    change psiLevel j = k at ha
    unfold psiLevel at ha
    split at ha
    next hj =>
      change Mix _ (fun t => (source w l (s t) (d t)).ψ j)
      simp only [source_ψ _ _ _ _ (show j < 5 by omega)]
      exact H.psiSource_mix w d j hj ha.le (hd _ ((psiLevel_next j).trans_lt (by omega)))
    next => exact (H.pos ha.symm).elim
  | a i =>
    change Mix _ (fun t => ((s t).radial w l).a i)
    simp only [State.radial_a, Pi.smul_apply, Complex.real_smul]
    exact (H.L w l 2 (by decide) i ha.le).scale _
  | b i =>
    change Mix _ (fun t => ((s t).radial w l).b i)
    simp only [State.radial_b, Pi.smul_apply, Complex.real_smul]
    exact (H.L w l 3 (by decide) i ha.le).scale _
  | t i =>
    change Mix _ (fun t => ((s t).radial w l).t i)
    simp only [State.radial_t, Pi.smul_apply, Complex.real_smul]
    exact (H.L w l 3 (by decide) i ha.le).scale _
  | c i =>
    change Mix _ (fun t => ((s t).radial w l).c i)
    simp only [State.radial_c, Pi.neg_apply]
    exact (H.L w l 1 (by decide) i ha.le).neg
  | q i =>
    change Mix _ (fun t => ((s t).radial w l).q i)
    simp only [State.radial_q, Pi.sub_apply, Pi.neg_apply, rc_apply]
    have h : lag (flip i) + 2 ≤ k := by rw [lag_flip]; exact ha.le
    exact (H.L w l 2 (by decide) i ha.le).neg.sub (H.L w l 2 (by decide) _ h).star

end Probe

def I.two {α : Type} (x y : α) : I → α
| .x | .y => x
| .m => y

lemma same_map_two {α β : Type} (g : α → β) {x y} (h : g x = g y) :
    Same (fun t => g (I.two x y t)) := by
  intro i j
  cases i <;> cases j <;> simp [I.two, h]

end Tri

open Tri

public section

variable {k : ℕ}

theorem source_congr (w l : ℝ) (hk : k ≠ 0) {s t : State} {d e : ℕ → Row}
    (h : ∀ n ≤ k, mask n s = mask n t)
    (hd : ∀ j, psiLevel j < k → ∀ i, i ≠ 0 → d j i = e j i) :
    mask k (source w l s d) = mask k (source w l t e) := by
  have sm n hn := same_map_two (mask n) (h n hn)
  have H : Probe k 0 (I.two s t) := ⟨hk, fun n hn => sm n hn.le, (sm k le_rfl).mix⟩
  have f := H.source_mix w l (I.two d e) fun j hj i hi =>
    same_map_two (x := d) (y := e) (fun d => d j i) (hd j hj i hi)
  symm
  simpa only [Mix, I.two, zero_smul, zero_add] using f

/-- The affine identity with one endpoint zero in the current level;
this is all we will need. -/
theorem source_affine (w l) (hk : k ≠ 0) (s : State) (d : ℕ → Row)
    (r : ℝ) (x : State) :
    let f y := mask k (source w l (put k s y) d)
    f (r • x) = r • (f x - f 0) + f 0 := by
  let m : I → State
    | .x => x
    | .y => 0
    | .m => r • x
  have H : Probe k r (fun t => put k s (m t)) :=
    { pos := hk
      lower := by intro n hn i j; simp only [mask_put_ne hn.ne]
      mix := by simp only [Mix, m, mask_put, map_smul, map_zero, sub_zero, add_zero] }
  simpa only [Mix, m] using H.source_mix w l (fun _ => d) (fun _ _ _ _ => same _)

end

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Prep.Axis
