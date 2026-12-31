module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Tide.Polynomial
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Tip.Tilt
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.SS.ExteriorEllSSMark
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMore

/-!
# Harmonic indicial modes in degrees zero and one

The constant and linear stationary modes, with inversion symmetry, are
pure gauge apart from lapse and rotation terms.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Tide

set_option autoImplicit false

@[expose] public section
noncomputable section

section

open ZoomCalc Screen AxK
open Screen.SS hiding D
open scoped Matrix

open Screen.Tip

variable [Zoom]

variable {I : Type} {τ : Traffic I} {c w : ℝ} {k : ℤ}

/-- A constant packet, with loss c. -/
structure Packet {E R : Type} [Add E] [Prices E] [Reps E R]
    (τ : Traffic I) (c : ℝ) (a : I → E) : Prop where
  price (i) : Price (τ.rate i - c) (a i)
  sent : Sent τ a

namespace Packet

section
variable {E R : Type} [AddCommGroup E] [Module K E] [Prices E] [Arcs E]
  [Cart E] [AddCommGroup R] [Module ℝ R] [Reps E R] [RepsCart E R]
   {a b : I → E}

omit [AddCommGroup R] [Module ℝ R] [RepsCart E R] in
lemma zero : Packet τ c (fun _ => (0:E)) where
  price _ := .zero
  sent := ⟨fun _ => (add_zero _).symm, fun _ => .const _⟩

lemma scale (h : Packet τ c a) {t : K} (ht : Price 0 t) :
    Packet τ c (fun i => t • a i) where
  price i := (ht.smul (h.price i)).mono (zero_add _).ge
  sent := ⟨fun e => by rw [h.sent.plus e, smul_add], fun e =>
    .smul (.const _) (h.sent.lifts e)⟩

lemma sub (h : Packet τ c a) (g : Packet τ c b) :
    Packet τ c (fun i => a i - b i) where
  price i := (h.price i).sub (g.price i)
  sent := ⟨fun e => by rw [h.sent.plus e, g.sent.plus e, add_sub_add_comm],
    fun e => (h.sent.lifts e).sub (g.sent.lifts e)⟩

lemma add (h : Packet τ c a) (g : Packet τ c b) :
    Packet τ c (fun i => a i + b i) where
  price i := (h.price i).add (g.price i)
  sent := ⟨fun e => by rw [h.sent.plus e, g.sent.plus e, add_add_add_comm],
    fun e => (h.sent.lifts e).add (g.sent.lifts e)⟩

lemma mix [EarTheory] (h : Packet τ c a) (w : ℝ) :
    Mix τ w 0 c (fun i _ => a i) where
  note _ := .const _
  price i := inTune_iff.mpr fun _ _ _ _ => (h.price i).mono (by simp)
  travels := h.sent.field

end

section
omit [Zoom]
variable {E R α β : Type} [Add E] [Prices E] [Reps E R]

lemma eval {a : I → α → E} (h : Packet τ c a) (x : α) : Packet τ c (fun i => a i x) where
  price i := (h.price i).apply x
  sent := ⟨fun e => congrFun (h.sent.plus e) x, fun e => (h.sent.lifts e).apply x⟩

lemma pi {a : I → α → E} (h : ∀ x, Packet τ c (fun i => a i x)) :
    Packet τ c a where
  price i := fun x => (h x).price i
  sent := ⟨fun e => funext fun x => (h x).sent.plus e, fun e => .pi fun x => (h x).sent.lifts e⟩

lemma entry {a : I → Matrix α β E} (h : Packet τ c a) (x : α) (y : β) :
    Packet τ c (fun i => a i x y) where
  price i := (h.price i).entry x y
  sent := ⟨fun e => Matrix.ext_iff.mpr (h.sent.plus e) x y,
    fun e => (h.sent.lifts e).entry x y⟩

end
end Packet

open EE hiding raise
local notation "I3" => Fin 3

namespace Mix

section
variable {E R : Type} [AddCommGroup E] [Module K E] [Prices E] [Arcs E]
  [Cart E] [AddCommGroup R] [Module ℝ R] [Reps E R] [RepsCart E R] [EarTheory]
  {f : I → X4 → E}

lemma packet (h : Mix τ w k c f) {x} (hx : x ∈ punctured) (hr : ExactPrice 0 (srad x)) :
    Packet τ c (fun i => f i x) where
  price i := (inTune_iff.mp (h.price i) x hx 0 (by rwa [neg_zero])).mono (by simp)
  sent := h.travels.value hx

lemma coord [AxK.Theory] (h : Mix τ w k c f) (j : I3) :
    Mix τ w (1+k) c (fun i x => x j.succ • f i x) where
  note i := (Note.coord j).smul (h.note i)
  price i := inTune_iff.mpr fun x hx _ hr =>
    (((price_srad_iff.mp hr.price).apply j).smul (inTune_iff.mp (h.price i) x hx _ hr)).mono
      (by push_cast; linarith)
  travels := h.travels.smul (.apply .id _)

lemma zero : Mix τ w k c (fun _ _ => (0:E)) where
  note _ := .zero
  price _ := inTune_iff.mpr fun _ _ _ _ => .zero
  travels := .zero

end

end Mix

def slot (k : ℤ) (v : X4) : Prop :=
  (k = 0 ∧ ksp v = 0) ∨ (k = 1 ∧ v 0 = 0)

def clasps (g : T4) (y : X4) : T4 :=
  EE.sym dt (g *ᵥ y)

def slate (v : X4) : Ten :=
  fun x => clasps (keta 4) (kill v x)

namespace Mode

open Cal

variable {x : X4} {d : Ten}

lemma t0 : dt 0 = 1 := rfl
lemma ts (i : I3) : dt i.succ = 0 := by fin_cases i <;> rfl

lemma slate_tt (v x : X4) : slate v x 0 0 = -(v 0) - v 0 := by
  simp [slate, clasps, EE.sym, t0, Matrix.mulVec_diagonal, keta, kill, sub_eq_add_neg]

lemma slate_ts (v x : X4) (i : I3) :
    slate v x 0 i.succ = cross3 (ksp v) (ksp x) i := by
  simp [slate, clasps, EE.sym, t0, ts, Matrix.mulVec_diagonal, keta, kill]

lemma slate_ss (v x : X4) (i j : I3) : slate v x i.succ j.succ = 0 := by
  simp [slate, clasps, EE.sym, ts]

lemma slate_symm (v x : X4) : (slate v x).IsSymm :=
  Matrix.ext fun i j => by simp only [slate, clasps, Matrix.transpose_apply, sym, Matrix.of_apply]; ring

lemma cross_zero (a : KV 3) : cross3 0 a = 0 := by
  simp [cross3]; ext i; fin_cases i <;> rfl

lemma verify [Cal.ZoomTheory] (v : X4) (u : Vec) (hs : (d x).IsSymm)
    (r : StationaryAt u x)
    (a : d x 0 0 = -v 0 - v 0)
    (b : ∀ i : I3, d x 0 i.succ =
      - D i.succ (fun y => u y 0) x + cross3 (ksp v) (ksp x) i)
    (c : ∀ i j : I3, d x i.succ j.succ =
      D i.succ (fun y => u y j.succ) x + D j.succ (fun y => u y i.succ) x) :
    d x = LFlat u x + slate v x := by
  have t i : D 0 (fun y => u y i) x = 0 := D_zero fun z => congrFun (r z) i
  ext i j
  rw [Matrix.add_apply, lFlat_apply]
  cases i using Fin.cases <;> cases j using Fin.cases
  · rw [a, t, slate_tt]; ring
  · rw [b, t, slate_ts, sgn_zero]; ring
  · rename_i i
    rw [hs.apply 0 i.succ, (slate_symm v x).apply 0 i.succ, b, t, slate_ts, sgn_zero]; ring
  · rw [c, slate_ss, sgn_succ, sgn_succ]; ring

def clock (q : T4) : X4 :=
  ktx (-(2:K)⁻¹ * q 0 0) 0

def drift (q : T4) : Vec :=
  fun x => ktx 0 fun i =>
    VacuumPoly.raise (fun j _ => 2⁻¹ * q i.succ j.succ) x

structure Form (k : ℤ) (d : Ten) (u : Vec) (v : X4) : Prop where
  slot_ok : slot k v
  even (x : X4) : u (parity x) = parity (u x)
  eqn : Set.EqOn d (LFlat u + slate v) punctured

lemma form0 [Cal.ZoomTheory] (h : Chord w 0 d) (q : T4) (r : ∀ x ∈ punctured, d x = q) :
    Form 0 d (drift q) (clock q) where
  slot_ok := .inl ⟨rfl, ksp_ktx _ _⟩
  even x := by
    simp [drift, VacuumPoly.raise, parity, Finset.sum_neg_distrib]
    rfl
  eqn := by
    intro x hx
    apply verify _ _ (h.symm x hx)
    · intro a; simp [drift, VacuumPoly.raise, shiftT]
    · rw [r x hx, clock, ktx_zero]; ring
    · intro i
      have e := even_iff.mp (h.even x hx) 0 i.succ
      rw [r _ (punct_dom.stable hx), r x hx] at e
      simp [signP, sgn_zero, sgn_succ] at e
      change _ = - D _ (fun _ => 0) _ + _
      rw [clock, ksp_ktx, cross_zero, D_const, r x hx, Pi.zero_apply]
      linear_combination e/2
    · have slope (i j : I3) : D i.succ (fun y => drift q y j.succ) x =
          2⁻¹ * q j.succ i.succ := by
        simp only [drift, ktx_succ]
        change D i.succ (VacuumPoly.raise fun i _ => 2⁻¹ * q j.succ i.succ) x = _
        rw [VacuumPoly.diff (fun _ => nice_const _)]
        simp [D_const]
      intro i j
      rw [slope, slope, ← r x hx, (h.symm x hx).apply i.succ j.succ]; ring

def line (q : I3 → T4) (x : X4) : T4 := ∑ i, ksp x i • q i

def skew (q : I3 → T4) (i j : I3) : K :=
  2⁻¹ * (q j 0 i.succ - q i 0 j.succ)

def wheel (q : I3 → T4) : X4 :=
  ktx 0 ![skew q 2 1, skew q 0 2, skew q 1 0]

open VacuumPoly (raise)

def swing (q : I3 → T4) : Vec :=
  fun x => ktx (raise (fun i => raise (fun j _ => -2⁻¹ * q j 0 i.succ)) x) 0

lemma skew_cross (q : I3 → T4) (a : KV 3) (i : I3) :
    cross3 (ksp (wheel q)) a i = ∑ j, a j * skew q i j := by
  rw [wheel, ksp_ktx, Fin.sum_univ_three]
  fin_cases i <;> simp [cross3, skew] <;> ring

lemma swing_diff [Cal.ZoomTheory] (q : I3 → T4) (x : X4) (i : I3) :
    line q x 0 i.succ = - D i.succ (fun y => swing q y 0) x +
      cross3 (ksp (wheel q)) (ksp x) i := by
  let f (j : I3) := raise (fun b _ => -2⁻¹ * q b 0 j.succ)
  simp only [swing, ktx_zero]
  change _ = - D i.succ (raise f) _ + _
  have n j : nice (f j) x := VacuumPoly.smooth fun _ => nice_const _
  rw [VacuumPoly.diff n, skew_cross]
  simp only [f, VacuumPoly.diff (fun _ => nice_const _), D_const, mul_zero,
    Finset.sum_const_zero, add_zero]
  simp only [line, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, raise,
    ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib, skew]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma form1 [Cal.ZoomTheory] (h : Chord w 1 d) (q : I3 → T4)
    (r : ∀ x ∈ punctured, d x = line q x) :
    Form 1 d (swing q) (wheel q) where
  slot_ok := .inr ⟨rfl, rfl⟩
  even x := by simp [swing, raise, parity, Finset.sum_neg_distrib]
  eqn := by
    intro x hx
    have p : d (parity x) = -d x := by
      rw [r (parity x) (punct_dom.stable hx), r x hx]
      simp [line, parity, Finset.sum_neg_distrib]
    have e := even_iff.mp (h.even x hx)
    rw [p] at e
    apply verify _ _ (h.symm x hx)
    · intro a; simp [swing, raise, shiftT]
    · have t := e 0 0
      simp [signP, sgn_zero] at t
      rw [wheel, ktx_zero]
      linear_combination -t/2
    · intro i; rw [r x hx, swing_diff]
    · intro i j
      have t := e i.succ j.succ
      simp [signP, sgn_succ] at t
      simp only [swing, ktx_succ, Pi.zero_apply, D_const]
      linear_combination -t/2

lemma bean_cost (j : I3) : ExactPrice 0 (srad (bean j)) := by
  have e : ksp (bean j) = Pi.single j 1 := by ext; simp [bean, ksp_apply, Pi.single_apply]
  rw [srad, e]
  simpa using (ExactPrice.one (A := K))

lemma half_price : Price 0 (2:K)⁻¹ := (exact_inv_num 2).price

lemma packet_clock {q : I → T4} (h : Packet τ c q) :
    Packet τ c (fun i => clock (q i)) := by
  refine .pi fun a => ?_
  cases a using Fin.cases
  · exact (h.entry 0 0).scale half_price.neg
  · exact Packet.zero

lemma packet_wheel {q : I → I3 → T4} (h : ∀ a, Packet τ c (fun i => q i a)) :
    Packet τ c (fun i => wheel (q i)) := by
  have p a b : Packet τ c (fun i => skew (q i) a b) :=
    (((h b).entry 0 a.succ).sub ((h a).entry 0 b.succ)).scale half_price
  refine .pi fun a => ?_
  fin_cases a
  · exact Packet.zero
  · exact p 2 1
  · exact p 0 2
  · exact p 1 0

variable [AxK.Theory] [EarTheory]

lemma drift_mix {q : I → T4} (h : Packet τ c q) :
    Mix τ w 1 c (fun i => drift (q i)) := by
  refine .pi fun a => ?_
  cases a using Fin.cases
  · exact Mix.zero
  · rename_i a
    simp only [drift, ktx_succ, raise]
    refine Mix.sum fun j _ => ?_
    exact (((h.entry a.succ j.succ).scale half_price).mix w).coord j

lemma swing_mix {q : I → I3 → T4} (h : ∀ a, Packet τ c (fun i => q i a)) :
    Mix τ w 2 c (fun i => swing (q i)) := by
  refine .pi fun a => ?_
  cases a using Fin.cases
  · simp only [swing, ktx_zero, raise, Finset.mul_sum]
    refine Mix.sum fun a _ => Mix.sum fun b _ => ?_
    exact (((((h b).entry 0 a.succ).scale half_price.neg).mix w).coord b).coord a
  · exact Mix.zero

variable [PoissonTheory] [Cal.ZoomTheory]

lemma split {f : I → Ten} (hk : k = 0 ∨ k = 1) (hw : 0 ≤ w)
    (m : Mix τ w k c f) (h : ∀ i, Chord w k (f i)) (d : ∀ i, Harmonic (f i)) :
    ∃ u v, Mix τ w (k+1) c u ∧ Packet τ c v ∧ ∀ i, Form k (f i) (u i) (v i) := by
  have g j := m.packet (bean_mem j) (bean_cost j)
  rcases hk with rfl|rfl
  · refine ⟨_, _, drift_mix (g 0), packet_clock (g 0), fun i => form0 (h i) _ ?_⟩
    obtain ⟨_, p⟩ := (d i).degree_zero (m.note i) hw
    intro x hx; rw [p _ (bean_mem 0), p _ hx]
  · refine ⟨_, _, swing_mix g, packet_wheel g, fun i => form1 (h i) _ ?_⟩
    obtain ⟨q, p⟩ := (d i).degree_one (m.note i) hw
    have e : (fun a => f i (bean a)) = q := by
      funext a
      rw [p _ (bean_mem a)]
      simp [bean, Pi.single_apply, ite_smul]
    rw [e]; exact p

end Mode

def Echo (s : Set X4) (Z : Vec) : Prop :=
  ∀ x ∈ s, Z (parity x) = parity (Z x)

lemma parity_add (x y : X4) : parity (x + y) = parity x + parity y := by
  ext i; cases i using Fin.cases
  · rfl
  · simp [parity, ksp_apply]; ring

lemma Echo.add {s} {Z W} (h : Echo s Z) (g : Echo s W) : Echo s (Z + W) := by
  intro x hx
  rw [Pi.add_apply, h _ hx, g _ hx, ← parity_add]; rfl

structure Unlace (w : ℝ) (k : ℤ) (f r : Ten) (Z : Vec) (v : X4) : Prop where
  slot_ok : slot k v
  even : Echo punctured Z
  rem : Chord w k r
  eqn : Set.EqOn f (LFlat Z + slate v + r) punctured
  bound : ∀ {p}, InTune (k-2) p (AFlat f) → BoundAF w 2 (-(k:ℝ)) p r

open Cal

lemma wet (hw : 0 ≤ w) : extAF w ⊆ punctured :=
  fun _ hx => lt_trans (by norm_num) (outside hw hx)

section

variable [EarTheory] [Cal.ZoomTheory] [NoteElliptic]

lemma Unlace.combine (hw : 0 ≤ w) {f r d : Ten} {X Z : Vec} {v}
    (p : FlatRemainder w k f X r d)
    (q : Mode.Form k d Z v)
    (n : Note w (k+1) Z) :
    Unlace w k f r (X + Z) v where
  slot_ok := q.slot_ok
  even := Echo.add p.even_X (fun x _ => q.even x)
  rem := ⟨p.note_r, p.symm_r, p.even_r⟩
  eqn := by
    intro x hx
    have m := lFlat_sub (niceV_zoom.mpr ((p.note_X.add n).holAt _ hx))
      (niceV_zoom.mpr (n.holAt _ hx))
    change LFlat (X+Z-Z) x = LFlat (X+Z) x - _ at m
    rw [add_sub_cancel_right] at m
    rw [p.eqn hx, Pi.add_apply, Pi.add_apply, m, q.eqn hx]
    simp only [Pi.add_apply]
    abel
  bound h := by
    obtain ⟨g, k⟩ := p.price_r h
    exact fun x hx => p.note_r.jet hw g k _ (wet hw hx)

variable [AxK.Theory] [PoissonTheory] [TransferTheory] [FilterTheory]

lemma Mix.unlace {f : I → Ten}
    (m : Mix τ w k c f) (h : ∀ i, Chord w k (f i))
    (hw : 0 ≤ w) (hk : k = 0 ∨ k = 1) :
    ∃ r Z v, Mix τ w k (c + 4*w) r ∧ Mix τ w (k+1) (c + 4*w) Z ∧
      Packet τ (c + 4*w) v ∧ ∀ i, Unlace w k (f i) (r i) (Z i) (v i) := by
  have p i := Peel.split hw (m.note i) (h i).symm (h i).even
  obtain ⟨u, v, n, s, t⟩ := Mode.split hk hw (Peel.d_mix m hw)
    (fun i => ⟨(p i).note_d, (p i).symm_d, (p i).even_d⟩) (fun i => (p i).harmonic)
  exact ⟨_, _, v, Peel.r_mix m hw, ((Peel.X_mix m hw).mono (by linarith)).add n, s,
    fun i => Unlace.combine hw (p i) (t i) (n.note i)⟩

end

/-- The trivial protocol for applying packet arguments to a singleton. -/
def single (p : ℝ) : Traffic Unit where
  rate _ := p
  sum _ _ _ := False
  path _ _ := False
  bound h := h.elim

omit [Zoom] in
lemma Packet.single {E R : Type} [Add E] [Prices E] [Reps E R] {a : E} {p}
    (h : Price p a) : Packet (single p) 0 (fun _ => a) :=
  ⟨fun _ => h.mono (sub_zero _).le, fun e => False.elim e, fun e => False.elim e⟩

lemma cubic_even (v : Ten) (x : X4) : cubic v (parity x) = parity (cubic v x) := by
  have z : cubic v x 0 = 0 := by simp [cubic, cubicCoeff]
  have m : cubic v (parity x) = -cubic v x := by
    simp [cubic, parity, Finset.sum_neg_distrib]
  rw [m]
  ext i
  cases i using Fin.cases
  · simp [parity, z]
  · rfl

section
variable [AxK.Theory] [EarTheory]

lemma cube_mix {f : I → Ten}
    (h : ∀ a b, Packet τ c (fun i => stencil (f i) a b)) :
    Mix τ w 3 c (fun i => cubic (f i)) := by
  unfold cubic
  simp only [mul_smul]
  refine Mix.sum fun a _ => Mix.sum fun b _ => Mix.sum fun d _ => ?_
  have t : Packet τ c (fun i => cubicCoeff (stencil (f i)) a b d) := by
    refine .pi fun j => ?_
    cases j using Fin.cases
    · exact Packet.zero
    · rename_i j
      simp only [cubicCoeff, ktx_succ, div_eq_inv_mul]
      exact ((((h a d).entry _ _).add ((h b d).entry _ _)).sub
        ((h j d).entry _ _)).scale (exact_inv_num 6).price
  exact (((t.mix w).coord d).coord b).coord a

lemma cube_price {f : Ten} {p}
    (h : ∀ a b, Price p (stencil f a b)) : InTune 3 p (cubic f) := by
  have m := (cube_mix (w := 0) (fun a b => Packet.single (h a b))).price ()
  rw [sub_zero] at m
  exact m

lemma Mix.cube {f : I → Ten}
    (m : Mix τ w 2 c (fun i => Ear.top 1 2 (f i))) :
    Mix τ w 3 c (fun i => cubic (f i)) := by
  let t i := Ear.top 1 2 (f i)
  have g {x} (hx : x ∈ punctured) (hp : Price 0 x) :
      Packet τ c (fun i => t i x) := by
    refine ⟨fun i => ?_, m.travels.value hx⟩
    obtain ⟨s, hs⟩ := exists_exact (ne_of_gt hx)
    have nn : 0 ≤ s := hs.price_iff.mp (price_srad_iff.mpr (fun j => hp j.succ))
    exact (inTune_iff.mp (m.price i) x hx (-s) (by rwa [neg_neg])).mono
      (by push_cast; linarith)
  refine cube_mix fun a b => ?_
  have k j := g (bean_mem j) (bean_price j)
  have d := g (beans_mem a b) ((bean_price a).add (bean_price b))
  exact ((d.sub (k a)).sub (k b)).scale Mode.half_price

end

/-! ## Frame slots -/

def shaft (v : X4) : X4 :=
  ktx (v 0) ![0, 0, v 3]

def oar (v : X4) : KV 2 := ![v 1, v 2]

lemma shaft_add (v : X4) : shaft v + lift2 (oar v) = v := by
  ext i; fin_cases i <;> simp [shaft, lift2, oar] <;> rfl

lemma oar_zero {v : X4} (h : slot 0 v) : oar v = 0 := by
  obtain r | r := h
  · ext i; fin_cases i
    · exact congrFun r.2 0
    · exact congrFun r.2 1
  · cases r.1

lemma slot_shaft {v : X4} (h : slot k v) : slot k (shaft v) := by
  rcases h with h|h
  · have t : v 3 = 0 := congrFun h.2 2
    refine .inl ⟨h.1, ?_⟩
    rw [shaft, t, ksp_ktx]
    ext i; fin_cases i <;> rfl
  · exact .inr ⟨h.1, h.2⟩

lemma Packet.shaft_packet {v : I → X4} (p : Packet τ c v) :
    Packet τ c (fun i => shaft (v i)) := by
  refine .pi fun j => ?_
  fin_cases j
  · exact p.eval 0
  · exact Packet.zero
  · exact Packet.zero
  · exact p.eval 3

lemma Packet.oar_packet {v : I → X4} (p : Packet τ c v) :
    Packet τ c (fun i => oar (v i)) := by
  refine .pi fun j => ?_
  fin_cases j
  · exact p.eval 1
  · exact p.eval 2

lemma kill_zero : kill 0 = 0 := by
  funext x
  have e : ksp (0:X4) = 0 := rfl
  rw [kill, e, Mode.cross_zero]
  ext j; cases j using Fin.cases <;> rfl

lemma kill_add (v u x : X4) : kill (v+u) x = kill v x + kill u x := by
  ext j
  cases j using Fin.cases
  · rfl
  · rename_i j
    simp only [kill, Pi.add_apply, ktx_succ]
    fin_cases j <;> simp [cross3, ksp_apply] <;> ring

lemma kill_even (v x : X4) : kill v (parity x) = parity (kill v x) := by
  simp only [kill, parity, ksp_ktx, ktx_zero]
  congr 1
  ext j; fin_cases j <;> simp [cross3] <;> ring

lemma kill_shaft (v x : X4) :
    kill (shaft v) x = v 0 • dt + v 3 • axis x := by
  ext j; cases j using Fin.cases
  · simp [kill, shaft, dt, axis]
  · rename_i j
    simp only [kill, shaft, ksp_ktx, ktx_succ]
    fin_cases j <;> simp [cross3, ksp_apply, dt, axis]

lemma kill_clock {v : X4} (h : slot 0 v) : kill v = fun _ => ktx (v 0) 0 := by
  rcases h with h|h
  · funext; rw [kill, h.2, Mode.cross_zero]
  · cases h.1

section

variable [AxK.Theory] [EarTheory]

lemma Packet.mix_kill {v : I → X4} (p : Packet τ c v) (hk : k = 0 ∨ k = 1)
    (hs : ∀ i, slot k (v i)) (w : ℝ) :
    Mix τ w k c (fun i => kill (v i)) := by
  rcases hk with rfl|rfl
  · simp only [kill_clock (hs _)]
    refine Mix.pi fun j => ?_
    cases j using Fin.cases
    · exact (p.eval 0).mix w
    · exact Mix.zero
  have z i : v i 0 = 0 := by
    rcases hs i with h|h
    · cases h.1
    · exact h.2
  refine Mix.pi fun j => ?_
  cases j using Fin.cases
  · simp only [kill, ktx_zero, z]
    exact Mix.zero
  · rename_i j
    have r (a b : I3) : Mix τ w 1 c (fun i x => ksp (v i) a * ksp x b) := by
      have e : (fun i x => ksp (v i) a * ksp x b) =
          (fun i x => x b.succ • v i a.succ) := funext fun _ => funext fun _ => mul_comm ..
      rw [e]
      exact ((p.eval a.succ).mix w).coord b
    fin_cases j
    · exact (r 1 2).sub (r 2 1)
    · exact (r 2 0).sub (r 0 2)
    · exact (r 0 1).sub (r 1 0)

end

end

/-!
# Bundles and price recovery for two peels

Family bookkeeping through subtraction of indicial terms.
-/

section

open ZoomCalc Screen AxK
open Screen.SS hiding D
open scoped Matrix

open Screen.Tip

variable [Zoom]

local notation "I3" => Fin 3

variable {I : Type} {τ : Traffic I} {c w p : ℝ} {k : ℤ}
variable {E R : Type}

abbrev Page [AddCommGroup E] [Module K E] [Prices E] [Arcs E] [Reps E R]
    (w : ℝ) (k : ℤ) : (X4 → E) → Prop :=
  Ear w w 1 k

abbrev Toll [Sub E] [SMul K E] [Prices E] (w : ℝ) (k : ℤ) (p : ℝ) :=
  BoundAF (E := E) w 0 (-(k:ℝ)) p

structure Bundle [AddCommGroup E] [Module K E] [Prices E] [Arcs E] [Reps E R]
    (τ : Traffic I) (w : ℝ) (k : ℤ) (c : ℝ) (f : I → X4 → E) : Prop where
  ear (i) : Page w k (f i)
  cost (i) : Toll w k (τ.rate i - c) (f i)
  travels : Travels τ (extAF w) f

section
variable [AddCommGroup E] [Module K E] [Prices E] [Arcs E] [Cart E]
  [AddCommGroup R] [Module ℝ R] [Reps E R] [RepsCart E R]

lemma exact_zpow {a : K} (h : ExactPrice p a) (k : ℤ) :
    ExactPrice (k*p) (a ^ k) := by
  cases k
  · simpa using h.pow _
  · rename_i n
    convert (h.pow (n+1)).inv using 1; push_cast; ring
    simp

variable [AFTheory] [EarTheory]

/-- Recover pricing across a growth-degree drop. -/
lemma retoll {f : X4 → E} (h : Page w k f) (hw : 0 ≤ w) {d}
    (g : BoundAF w 0 d p f) : Toll w k p f := by
  apply h.sentinel (tuned hw)
  intro q hq
  obtain ⟨δ, o, l⟩ := exists_pos_mul_lt (sub_pos.mpr hq) |-(k+d : ℝ)|
  refine ⟨δ, o, fun x hx hr => ?_⟩
  rw [div_one] at hr
  obtain ⟨s, n, e⟩ := exists_cost hw hx
  have m := neg_le_neg_iff.mp (e.price_iff.mp hr)
  have b := mul_le_mul (le_abs_self (-(k+d : ℝ))) m n (abs_nonneg _)
  exact ((exact_zpow e (-k)).price.smul (g.val hx e)).mono (by push_cast; linarith)

omit [EarTheory] in
lemma bounded_srad {x} (hw : 0 ≤ w) (hx : x ∈ extAF w) {s}
    (e : ExactPrice (-s) (srad x)) (h : srad x ≤ 10) : s = 0 := by
  have a := e.price_iff.mp ((exact_num 10).price.of_le (srad_pos hw hx).le h)
  obtain ⟨t, n, f⟩ := exists_cost hw hx
  linarith [f.price_iff.mp e.price]

lemma compact_drop {f : X4 → E} (h : Page w k f) (hw : 0 ≤ w)
    (g : ∀ x ∈ extAF w, 10 ≤ srad x → f x = 0) (l : ℤ) : Page w l f := by
  obtain ⟨q, b⟩ := h.bounded
  have a : Toll w l q f := by
    refine BoundAF.of_val fun x hx s e => ?_
    rcases le_total 10 (srad x) with m|m
    · rw [g x hx m]; exact .zero
    obtain rfl := bounded_srad hw hx e m
    simpa using b.val hx e
  exact h.improve (tuned hw) a (by linarith)

namespace Bundle

variable {f g : I → X4 → E}

omit [EarTheory] in
lemma relax (h : Bundle τ w k c f) {d} (e : c ≤ d) : Bundle τ w k d f :=
  ⟨h.ear, fun i => (h.cost i).mono (by linarith), h.travels⟩

lemma sub (h : Bundle τ w k c f) (b : Bundle τ w k c g) : Bundle τ w k c (f-g) where
  ear i := (h.ear i).sub (b.ear i)
  cost i := (h.cost i).sub (b.cost i) (h.ear i).reg (b.ear i).reg
  travels := h.travels.sub b.travels

omit [AFTheory] in
lemma top (h : Bundle τ w k c f) (hw : 0 ≤ w) :
    Mix τ w k c (fun i => Ear.top 1 k (f i)) where
  note i := (h.ear i).note_top (tuned hw)
  price i := (h.ear i).price_top (tuned hw) (h.cost i)
  travels := by
    refine ⟨?_, ?_⟩
    · intro i j l e
      exact ((h.ear i).top_congr (tuned hw) (h.travels.plus e)).trans
        ((h.ear j).top_add (h.ear l) (tuned hw))
    · intro B R' _ t b e
      exact Ear.lifts_top (f := fun y => f (b y)) (tuned hw) (fun _ _ => h.ear _) (h.travels.lifts e)

lemma drop (h : Bundle τ w k c f) (hw : 0 ≤ w) {l}
    (b : ∀ i, Page w l (f i)) : Bundle τ w l c f :=
  ⟨b, fun i => retoll (b i) hw (h.cost i), h.travels⟩

end Bundle

omit [AFTheory] in
lemma Mix.bundle {f : I → X4 → E} (h : Mix τ w k c f) (hw : 0 ≤ w) :
    Bundle τ w k c f where
  ear i := (h.note i).ear (tuned hw)
  cost i := (h.price i).bound hw
  travels := h.travels.mono (wet hw)

end

/-- Radial cutoff. -/
def veil (x : X4) : K := K.smoothTransition (srad x - 9)

def crop [SMul K E] (f : X4 → E) (x : X4) : E :=
  veil x • f x

def Away [Zero E] (w : ℝ) (f : X4 → E) : Prop :=
  ∀ x ∈ extAF w, srad x ≤ 9 → f x = 0

lemma veil_one {x} (h : 10 ≤ srad x) : veil x = 1 :=
  K.smoothTransition.one_of_one_le (by linarith)

lemma crop_away [AddCommGroup E] [Module K E] (w) (f : X4 → E) : Away w (crop f) := by
  intro x _ hx
  rw [crop, veil, K.smoothTransition.zero_of_nonpos (by linarith), zero_smul]

lemma lifts_veil (s) : LiftsOn veil s :=
  ((lift_srad.mono (Set.subset_univ _)).sub (.const _)).smoothTransition

section
variable [AFTheory]

lemma veil_coarse (w) : BoundAF w 0 0 0 veil := by
  refine BoundAF.of_val fun _ _ _ _ => ?_
  rw [zero_mul, zero_add]
  exact .smoothTransition _

variable [AxK.Theory] [ElemTheory]

lemma reg_veil : RegAF 0 veil where
  lifts := lifts_veil _
  hol x hx := by
    obtain ⟨s, _, e⟩ := exists_cost le_rfl hx
    by_cases z : s = 0
    · subst s
      rw [discAF_eq e, sub_zero]
      refine (hol_smoothTransition (srad x - 9)).comp
        ((hol_srad (srad_low le_rfl hx)).sub (.const 9)) ?_
      intro y hy
      obtain ⟨q, hq, h⟩ := mem_disc.mp hy
      rw [mem_disc, sub_sub_sub_cancel_right]
      exact (price_srad_sub h).high hq
    · refine (Hol.const (1:K)).congr fun y hy => (veil_one ?_).symm
      by_contra! l
      exact z (bounded_srad le_rfl (discAF_subset le_rfl hx hy)
        (cost_discAF e le_rfl hy) l.le)

lemma veil_bound (n) : BoundAF 0 n 0 0 veil := by
  simpa using (veil_coarse 0).more reg_veil le_rfl n

variable [EarTheory]

lemma page_veil (hw : 0 ≤ w) : Page w 0 veil where
  reg := reg_veil.mono hw
  sta _ _ := by intro t; rw [veil, srad_shiftT]; rfl
  wide x hx _ := (reg_veil.mono hw).hol x hx
  bounded := ⟨0, by simpa using veil_coarse w⟩
  neck n := by
    have m : Page w 0 (fun _ => (1:K)) := .const _
    refine (m.neck n).congr ?_
    intro y hy
    obtain ⟨hp, hq⟩ := Neck.mem_belt_zero.mp hy
    rw [Ear.ray, Ear.ray, veil_one]
    rw [(Infinity.coords_sphere n (one_div_pos.mpr hp)).1, le_div_iff₀ hp]
    exact ((le_abs_self _).trans (((exact_num 10).price.mul_high hq).abs_lt
      (by rw [add_zero]; exact ExactPrice.one.low)).le).trans (by simp)

variable [AddCommGroup E] [Module K E] [Prices E] [Arcs E] [Cart E]
  [AddCommGroup R] [Module ℝ R] [Reps E R] [RepsCart E R]

variable {f : X4 → E}

lemma page_crop (h : Page w k f) (hw : 0 ≤ w) : Page w k (crop f) := by
  have b := (page_veil hw).smul h
  rw [zero_add] at b
  exact b

lemma crop_drop (h : Page w k f) (hw : 0 ≤ w) (l : ℤ) : Page w l (crop f - f) := by
  refine compact_drop ((page_crop h hw).sub h) hw ?_ _
  intro x _ r
  rw [crop, veil_one r, one_smul, sub_self]

omit [EarTheory] in
lemma crop_bound {n d} (hw : 0 ≤ w) (h : RegAF w f) (b : BoundAF w n d p f) :
    BoundAF w n d p (crop f) := by
  unfold crop
  simpa only [zero_add] using ((veil_bound n).width hw).smul b (reg_veil.mono hw) h

lemma Bundle.cropped {g : I → X4 → E} (h : Bundle τ w k c g) (hw : 0 ≤ w) :
    Bundle τ w k c (fun i => crop (g i)) where
  ear i := page_crop (h.ear i) hw
  cost i := crop_bound hw (h.ear i).reg (h.cost i)
  travels := h.travels.smul (lifts_veil _)

end

structure Crew (τ : Traffic I) (w : ℝ) (k : ℤ) (c : ℝ) (f : I → Ten) : Prop
    extends Bundle τ w k c f where
  ok (i) : TenOK w (f i)

lemma Crew.pipe {f : I → Ten} (h : Crew τ w k c f) (i) : Pipe w w 1 k (f i) :=
  ⟨h.ear i, (h.ok i).symm, (h.ok i).even⟩

lemma symmetry_sub {f g : Ten} {x} (a : EvenAt f x) (b : EvenAt g x) :
    EvenAt (f-g) x := by
  rw [EvenAt, Pi.sub_apply, Pi.sub_apply, a, b, mul_sub, sub_mul]

lemma ten_sub [AFTheory] {f g : Ten} (h : TenOK w f) (b : TenOK w g) :
    TenOK w (f-g) :=
  ⟨h.toRegAF.sub b.toRegAF, fun x hx t => congrArg₂ (· - ·) (h.sta x hx t) (b.sta x hx t),
    fun x hx => (h.symm x hx).sub (b.symm x hx), fun _ hx =>
    symmetry_sub (h.even _ hx) (b.even _ hx)⟩

namespace Crew
variable [AFTheory] {f g : I → Ten}

lemma relax (h : Crew τ w k c f) {d} (e : c ≤ d) : Crew τ w k d f :=
  ⟨h.toBundle.relax e, h.ok⟩

variable [EarTheory]

lemma sub (h : Crew τ w k c f) (b : Crew τ w k c g) :
    Crew τ w k c (f-g) :=
  ⟨h.toBundle.sub b.toBundle, fun i => ten_sub (h.ok i) (b.ok i)⟩

lemma drop (h : Crew τ w k c f) (hw : 0 ≤ w) {l}
    (b : ∀ i, Page w l (f i)) : Crew τ w l c f :=
  ⟨h.toBundle.drop hw b, h.ok⟩

omit [AFTheory] in
lemma chord (h : Crew τ w k c f) (hw : 0 ≤ w) (i) : Chord w k (Ear.top 1 k (f i)) :=
  ⟨(h.top hw).note i, top_symm (h.ear i) (tuned hw) (h.ok i).symm,
    top_even (h.ear i) (tuned hw) (h.ok i).even⟩

end Crew

section

variable [AxK.Theory]

lemma symmetry_crop {f} {x} (a : EvenAt f x) : EvenAt (crop f) x := by
  unfold EvenAt at a
  simp only [EvenAt, crop, veil, srad_parity, a, Matrix.mul_smul, Matrix.smul_mul]

lemma echo_crop {Z : Vec} (h : Echo punctured Z) : Echo punctured (crop Z) := by
  intro x hx
  simp only [crop, veil, srad_parity, h x hx]
  simp only [← parityM_mulVec, Matrix.mulVec_smul]

variable [AFTheory] [EarTheory] [ElemTheory]

lemma Mix.crop_tensor {f : I → Ten} (m : Mix τ w k c f) (s : ∀ i, Chord w k (f i))
    (hw : 0 ≤ w) : Crew τ w k c (fun i => crop (f i)) := by
  have b := (m.bundle hw).cropped hw
  exact ⟨b, fun i => ⟨(b.ear i).reg, (b.ear i).sta,
    fun _ hx => ((s i).symm _ (wet hw hx)).smul _,
    fun _ hx => symmetry_crop ((s i).even _ (wet hw hx))⟩⟩

end

variable {P : Pilot}

/-- Pilot assumptions with linear family property for Lie corrections. -/
structure Ferry (P : Pilot) : Prop where
  good : P.Good
  lie {I : Type} {τ : Traffic I} {Z : I → Vec} :
    (∀ i, VecOK P.width (Z i)) → Travels τ (extAF P.width) Z →
    Travels τ (extAF P.width) (fun i => L P (Z i))

/-- A family of gauge vectors. -/
structure Rope (τ : Traffic I) (w : ℝ) (k : ℤ) (c : ℝ) (Z : I → Vec) : Prop where
  ok (i) : VecOK w (Z i)
  face (i) (x) : srad x = 3 → Z i x = 0
  cost (i) : Toll w k (τ.rate i - c) (Z i)
  travels : Travels τ (extAF w) Z

namespace Ferry
variable (F : Ferry P)
include F

lemma ok : Okay P P.width := ⟨F.good, le_rfl⟩

lemma nn : 0 ≤ P.width := F.good.width

lemma tune : Tuned P.width P.width 1 := tuned F.nn

variable [EarOpsTheory]

lemma ops : EarOps P P.width P.width 1 :=
  EarOpsTheory.ops F.ok F.nn le_rfl le_rfl

variable [AFTheory] [AxK.Theory] [EarTheory] [ElemTheory]

open Cal in
lemma crop_lie_drop [Cal.ZoomTheory] {Z : Vec} (n : Note P.width (k+1) Z) :
    Page P.width (k-1) (L P (crop Z) - LFlat Z) := by
  have b := n.ear F.tune
  have d := page_crop b F.nn
  have g := (F.ops.L_ear d).2
  rw [show k+1-2 = k-1 by omega] at g
  rw [← sub_add_sub_cancel _ (LFlat (crop Z))]
  apply g.add
  have a := ear_lFlat (crop_drop b F.nn k) F.tune
  exact a.congr F.tune (fun _ hx =>
    lFlat_sub (niceV_zoom.mpr (d.reg.holAt hx)) (niceV_zoom.mpr (b.reg.holAt hx)))

lemma crop_lie [ToolsTheory] {Z : I → Vec}
    (m : Mix τ P.width (k+1) c Z) (e : ∀ i, Echo punctured (Z i)) :
    Rope τ P.width (k+1) c (fun i => crop (Z i)) ∧
      Crew τ P.width k (c + P.width) (fun i => L P (crop (Z i))) := by
  have b := (m.bundle F.nn).cropped F.nn
  have z i : VecOK P.width (crop (Z i)) :=
    ⟨(b.ear i).reg, (b.ear i).sta, fun _ hx => echo_crop (e i) _ (wet F.nn hx)⟩
  have face i x (hx : srad x = 3) :=
    crop_away P.width (Z i) x (Or.inl hx.ge) (by rw [hx]; norm_num)
  refine ⟨⟨z, face, b.cost, b.travels⟩, ⟨⟨?_, ?_, F.lie z b.travels⟩, fun i =>
    F.ok.facts.L_ok (z i)⟩⟩
  · intro i
    simpa using (F.ops.L_ear (b.ear i)).1
  · intro i
    have n := (b.ear i).reg
    have p := (b.cost i).more n F.nn 1
    have q := F.ok.facts.L_bound n p (by decide)
    unfold Toll
    push_cast at q
    rw [show -((k:ℝ)+1)+1 = -(k:ℝ) by ring, one_mul, sub_sub] at q
    exact q

end Ferry

def skim (v : Ten) : Ten :=
  v - crop (Ear.top 1 2 v)

def tug (v : Ten) : Vec :=
  crop (cubic v)

def hoist (P : Pilot) (v : Ten) : Ten :=
  skim (v - L P (tug v))

def Perfect (v : Ten) : Prop :=
  Set.EqOn (Ear.top 1 2 v) (LFlat (cubic v)) punctured

section

variable [EarTheory]

lemma skim_id {v : Ten} (hw : 0 ≤ w) (h : Page w 1 v) : skim v = v := by
  have n := tuned hw
  have e : Set.EqOn (Ear.top 1 2 v) 0 punctured :=
    (h.up n (by decide : (1:ℤ) ≤ 2)).top_eq n (show Note w 2 0 from .zero)
      (by rw [sub_zero]; exact h)
  funext x
  rw [skim, Pi.sub_apply, crop]
  rcases le_or_gt (srad x) 9 with l|l
  · rw [veil, K.smoothTransition.zero_of_nonpos (by linarith), zero_smul, sub_zero]
  · rw [e (show 0 < srad x by linarith), Pi.zero_apply, smul_zero, sub_zero]

variable [AFTheory] [AxK.Theory] [ElemTheory]

lemma page_skim {v : Ten} (hw : 0 ≤ w) (h : Page w 2 v) :
    Page w 1 (skim v) := by
  have n := tuned hw
  have p := crop_drop ((h.note_top n).ear n) hw 1
  rw [skim, ← sub_sub_sub_cancel_right v _ (Ear.top 1 2 v)]
  exact (h.remainder n).sub p

lemma Crew.skimmed {v : I → Ten} (h : Crew τ w 2 c v) (hw : 0 ≤ w) :
    Crew τ w 1 c (fun i => skim (v i)) :=
  (h.sub ((h.top hw).crop_tensor (h.chord hw) hw)).drop hw fun i => page_skim hw (h.ear i)

omit [ElemTheory] in
lemma tug_cost {v : Ten} (hw : 0 ≤ w) (hp : ∀ i j, Price p (stencil v i j)) :
    Toll w 3 p (tug v) := by
  have h := (cube_price hp).bound hw
  refine BoundAF.of_val fun x hx s e => ?_
  have m : Price 0 (veil x) := .smoothTransition _
  exact (m.smul (h.val hx e)).mono (zero_add _).ge

variable [EarOpsTheory] [ToolsTheory] [Cal.ZoomTheory]

/-- First peeling step: restore degree one by subtracting a Lie derivative
(provided the leading term is perfect). -/
lemma Ferry.hoisted (F : Ferry P) {v : I → Ten} (h : Crew τ P.width 2 c v) :
    Rope τ P.width 3 c (fun i => tug (v i)) ∧
    Crew τ P.width 1 (c + P.width) (fun i => hoist P (v i)) ∧
    ∀ i, Perfect (v i) → hoist P (v i) = v i - L P (tug (v i)) := by
  have m := (h.top F.nn).cube
  obtain ⟨b, u⟩ := F.crop_lie (k := 2) m (fun _ _ _ => cubic_even _ _)
  have y := (h.relax (by linarith [F.nn] : c ≤ c + P.width)).sub u
  refine ⟨b, y.skimmed F.nn, fun i e => skim_id F.nn ?_⟩
  have g := F.crop_lie_drop (k := 2) (m.note i)
  apply (((h.ear i).remainder F.tune).sub g).congr F.tune
  intro x hx
  simp only [Pi.sub_apply, e (wet F.nn hx), sub_sub_sub_cancel_right]
  rfl

end

/-- A frame term given a generator (time shift and/or rotation). -/
def tideway (g : Ten) (Y : Vec) : Ten :=
  fun x => clasps (g x) (Y x)

lemma tideway_entry (g : Ten) (Y : Vec) (x : X4) (i j : I4) :
    tideway g Y x i j = ∑ a, (dt i * g x j a + dt j * g x i a) * Y x a := by
  simp only [tideway, clasps, EE.sym, Matrix.of_apply, Matrix.mulVec, dotProduct,
    Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma tideway_symm (g : Ten) (Y : Vec) (x : X4) : (tideway g Y x).IsSymm :=
  Matrix.ext fun i j => by
    rw [Matrix.transpose_apply, tideway_entry, tideway_entry]
    simp only [add_comm]

lemma page_tideway [EarTheory] {g Y} {l}
    (hg : Page w l g) (hY : Page w k Y) : Page w (l + k) (tideway g Y) := by
  refine Ear.matrix fun i j => ?_
  simp only [tideway_entry]
  refine Ear.sum (a := fun a x => (dt i * g x j a + dt j * g x i a) * Y x a)
    (fun a _ => ?_)
  exact (((hg.entry j a).const_smul _).add ((hg.entry i a).const_smul _)).mul
    (hY.apply a)

lemma Travels.tideway_fields {g : Ten} {Y : I → Vec} {s}
    (h : Travels τ s Y) (hg : LiftsOn g s) :
    Travels τ s (fun i => tideway g (Y i)) := by
  refine .matrix fun i j => ?_
  simp only [tideway_entry]
  exact .sum fun a _ => (h.eval a).smul
    (.add (.mul (.const _) (hg.entry j a)) (.mul (.const _) (hg.entry i a)))

lemma tideway_sub (g h : Ten) (Y : Vec) :
    tideway (g-h) Y = tideway g Y - tideway h Y := by
  ext x i j
  simp only [tideway_entry, Pi.sub_apply, Matrix.sub_apply, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

namespace Cabin

def Light (w : ℝ) (m : ℕ) (d p : ℝ) (f : X4 → K) : Prop :=
  RegAF w f ∧ BoundAF w m d p f

variable [AFTheory] {m : ℕ} {d : ℝ}

namespace Light
variable {f g : X4 → K}

lemma zero : Light w m d p (fun _ => 0) := ⟨.zero, .zero⟩

lemma scale (h : Light w m d p f) {a : K} (ha : Price 0 a) :
    Light w m d p (fun x => a * f x) :=
  ⟨h.1.const_smul _, (h.2.const_smul ha h.1).mono (zero_add _).ge⟩

lemma add (h : Light w m d p f) (b : Light w m d p g) :
    Light w m d p (fun x => f x + g x) :=
  ⟨h.1.add b.1, h.2.add b.2 h.1 b.1⟩

lemma mul {d' q} (h : Light w m d p f) (b : Light w m d' q g) :
    Light w m (d+d') (p+q) (fun x => f x * g x) :=
  ⟨h.1.smul b.1, h.2.smul b.2 h.1 b.1⟩

lemma sum {f : X4 → I4 → K} (h : ∀ i, Light w m d p (fun x => f x i)) :
    Light w m d p (fun x => ∑ i, f x i) := by
  generalize (Finset.univ : Finset I4) = s
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | insert _ _ hi ih => simp only [Finset.sum_insert hi]; exact (h _).add ih

end Light

variable [ArcTheory]

lemma matrix {f : Ten} (h : RegAF w f) :
    BoundAF w m d p f ↔ ∀ i j, BoundAF w m d p (fun x => f x i j) := by
  have e x (hx : x ∈ extAF w) i j n v :
      iterZ n (fun x => f x i j) x v = iterZ n f x v i j :=
    (h.holAt hx).iterZ_linear (Matrix.entryLinearMap K K i j) n v
  constructor
  · intro b i j x hx s hs n hn v hv
    rw [e x hx]; exact (b x hx s hs n hn v hv).entry i j
  · intro b x hx s hs n hn v hv
    rw [price_matrix_iff]
    intro i j
    rw [← e x hx]; exact b i j x hx s hs n hn v hv

variable [EarTheory]

lemma entries {g : Ten} (h : Page w k g) (b : BoundAF w m d p g) (i j) :
    Light w m d p (fun x => g x i j) :=
  ⟨(h.entry i j).reg, (matrix h.reg).mp b i j⟩

lemma vector {Y : Vec} (h : Page w k Y) (b : BoundAF w m d p Y) (i) :
    Light w m d p (fun x => Y x i) := by
  refine ⟨(h.apply i).reg, ?_⟩
  intro x hx s hs n hn v hv
  rw [(h.reg.holAt hx).iterZ_apply]
  exact b x hx s hs n hn v hv i

end Cabin

namespace Ferry

variable (F : Ferry P)
include F

variable [EarOpsTheory] [EarTheory]

lemma metric : Page P.width 0 P.g := by
  have h := F.ops.metric.up F.tune (by decide : (-1:ℤ) ≤ 0)
  have e : P.g - level + level = P.g := sub_add_cancel _ _
  rw [← e]
  exact h.add (.const _)

lemma tideway_page {Y : Vec} (h : Page P.width k Y) :
    Page P.width k (tideway P.g Y) := by simpa using page_tideway F.metric h

lemma tideway_drop {v : X4} (h : Page P.width k (kill v)) :
    Page P.width (k-1) (tideway P.g (kill v) - slate v) := by
  have b := page_tideway F.ops.metric h
  rw [show -1+k = k-1 by omega, tideway_sub] at b
  exact b

open Cabin in
lemma tideway_bound [AFTheory] [ToolsTheory] [ArcTheory] [AxK.Theory]
    {Y : Vec} (h : Page P.width k Y)
    {m : ℕ} {d} (b : BoundAF P.width m d p Y) (hm : m ≤ 2) :
    BoundAF P.width m d p (tideway P.g Y) := by
  apply (matrix (F.tideway_page h).reg).mpr
  intro i j
  suffices Light P.width m (0+d) (0+p) (fun x => tideway P.g Y x i j) by
    simpa using this.2
  have g := entries F.metric (F.ok.facts.g.order hm)
  simp only [tideway_entry]
  exact Light.sum fun a => (((g _ a).scale (price_dt i)).add
    ((g _ a).scale (price_dt j))).mul (vector h b a)

end Ferry

lemma clasps_eq (g : T4) (Y : X4) :
    clasps g Y = Matrix.vecMulVec dt (g *ᵥ Y) + Matrix.vecMulVec (g *ᵥ Y) dt := rfl

lemma tideway_heave {g : Ten} {x} (h : (g x).IsSymm) (v : X4) :
    tideway g (kill (shaft v)) x = Kin.heave g (v 0) (v 3) x := by
  rw [Kin.heave, Kin.rate, tideway, clasps_eq, kill_shaft, Matrix.transpose_vecMulVec,
    Matrix.vecMulVec_mul, Matrix.mul_vecMulVec, ← Matrix.mulVec_transpose, h.eq]

lemma tideway_even [AxK.Theory] {g : Ten} {x} (h : EvenAt g x) (v : X4) :
    EvenAt (tideway g (kill v)) x := by
  have pd : parityM *ᵥ dt = dt := by
    rw [parityM_mulVec]
    ext j; cases j using Fin.cases
    · rfl
    · simp [parity, ksp_apply, Mode.ts]
  rw [EvenAt, tideway, tideway, h, kill_even, ← parityM_mulVec, clasps_eq, clasps_eq,
    Matrix.mulVec_mulVec, mul_assoc, parityM_mul_self, mul_one, ← Matrix.mulVec_mulVec]
  simp only [mul_add, add_mul, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul,
    ← Matrix.mulVec_transpose, transpose_parityM, pd]

lemma clasps_add (g : T4) (v u : X4) : clasps g (v + u) = clasps g v + clasps g u := by
  ext i j
  simp only [clasps, EE.sym, Matrix.of_apply, Matrix.mulVec_add, Pi.add_apply, Matrix.add_apply]
  ring

lemma clasps_zero (g : T4) : clasps g 0 = 0 := by simp [clasps_eq]

end

/-!
# Two indicial peels

We decompose a stationary field of growth degree one into:
* Lie derivatives in vector fields zero on the screen,
* frame terms (lapse and axial-rate shifts, and a transverse tilt),
* terms supported far from the screen and controlled by bulk residuals,
* a decaying remainder.

Only the tilt costs an interior residual, of decay degree three; it is not
yet controlled, but its presence does not obstruct either peel at leading order.
-/

open ZoomCalc Screen AxK
open Screen.SS hiding D
open scoped Matrix

open Screen.Tip

variable [Zoom]

local notation "I3" => Fin 3

variable {I : Type} {τ : Traffic I} {w c p : ℝ} {P : Pilot} {k : ℤ} {v : X4}

def helm (P : Pilot) (v : X4) : Ten :=
  tideway P.g (kill (shaft v))

def wing (P : Pilot) (v : X4) : Ten :=
  transom P (oar v)

lemma helm_wing_far {x} (h : 10 ≤ srad x) :
    helm P v x + wing P v x = tideway P.g (kill v) x := by
  have y : yCut x = 1 := K.smoothTransition.one_of_one_le (by linarith)
  change clasps _ _ + clasps _ (Y _ _) = clasps _ _
  rw [Y, y, one_smul, ← clasps_add, ← kill_add, shaft_add]

lemma wing_off (h : slot 0 v) : wing P v = 0 := by
  funext x
  have d : lift2 0 = 0 := by ext i; fin_cases i <;> rfl
  change clasps _ (Y _ _) = 0
  rw [Y, oar_zero h, d, kill_zero, Pi.zero_apply, smul_zero, clasps_zero]

lemma slot.range (h : slot k v) : k = 0 ∨ k = 1 := h.imp And.left And.left

namespace slot
variable [AxK.Theory] [EarTheory]

lemma priced {v : X4} (h : slot k v) (hp : Price p v) :
    Note w k (kill v) ∧ InTune k p (kill v) := by
  have m := (Packet.single hp).mix_kill h.range (fun _ => h) w
  have b := m.price ()
  rw [sub_zero] at b
  exact ⟨m.note (), b⟩

lemma page (h : slot k v) (hw : 0 ≤ w) : Page w k (kill v) := by
  obtain ⟨_, hp⟩ := exists_price v
  exact (h.priced hp).1.ear (tuned hw)

lemma bound [AFTheory] (h : slot k v) (hw : 0 ≤ w) (hp : Price p v) :
    BoundAF w 2 (-(k:ℝ)) p (kill v) := by
  have g := h.priced (w := 0) hp
  have b := (g.2.bound le_rfl).more (h.page le_rfl).reg le_rfl 2
  simpa using b.width hw

end slot

namespace Ferry
variable (F : Ferry P)
include F

section
variable [TiltTheory] [AFTheory]

omit [AFTheory] in
lemma thrust : Thrust 1 (transom P) := (gimbal F.good).transom_thrust

omit [AFTheory] in
lemma wing_ok (v : X4) : TenOK P.width (wing P v) := (F.thrust.pipe F.tune _).tenOK

lemma wing_bound (h : slot k v) (hp : Price p (oar v)) :
    BoundAF P.width 2 (-(k:ℝ)) p (wing P v) := by
  rcases h.range with rfl|rfl
  · rw [wing_off h]; exact .zero
  · exact (F.thrust.bound hp 2).width F.nn

omit [AFTheory] in
lemma wing_page [EarTheory] (h : slot k v) : Page P.width k (wing P v) := by
  rcases h.range with rfl|rfl
  · rw [wing_off h]; exact .zero
  · exact (F.thrust.pipe F.tune _).toEar

lemma wing_crew [EarTheory] {v : I → X4} (h : ∀ i, slot k (v i)) (p : Packet τ c v) :
    Crew τ P.width k c (fun i => wing P (v i)) where
  ok _ := F.wing_ok _
  ear i := F.wing_page (h i)
  cost i := (F.wing_bound (h i) (p.oar_packet.price i)).order (by decide)
  travels := {
    plus := by
      intro i j l e x hx
      rw [wing, p.oar_packet.sent.plus e]
      exact (F.thrust.linear _ (extAF_mono F.nn hx)).map_add _ _
    lifts := by
      intro B R _ t b e
      have a : LiftsOn (fun z : B × X4 => (oar (v (b z.1)), z.2)) (t ×ˢ extAF P.width) :=
        .pair ((p.oar_packet.sent.lifts e).comp (.fst .id) fun _ h => h.1) (.snd .id)
      have g := F.thrust.lifts.comp a fun _ h => ⟨trivial, extAF_mono F.nn h.2⟩
      exact g
  }

end

variable [AxK.Theory] [EarTheory] [EarOpsTheory]

lemma helm_page (h : slot k v) : Page P.width k (helm P v) :=
  F.tideway_page ((slot_shaft h).page F.nn)

lemma helm_ok (h : slot k v) : TenOK P.width (helm P v) :=
  ⟨(F.helm_page h).reg, (F.helm_page h).sta, fun _ _ => tideway_symm _ _ _,
    fun x hx => tideway_even (F.good.even x hx) _⟩

variable [AFTheory]

lemma frame_drop [TiltTheory] (h : slot k v) :
    Page P.width (k-1) (helm P v + wing P v - slate v) := by
  rw [← sub_add_sub_cancel _ (tideway P.g (kill v))]
  refine Ear.add ?_ (F.tideway_drop (h.page F.nn))
  have g := ((F.helm_page h).add (F.wing_page h)).sub (F.tideway_page (h.page F.nn))
  refine compact_drop g F.nn ?_ _
  intro x _ hx
  rw [helm_wing_far hx, sub_self]

variable [ToolsTheory] [ArcTheory]

lemma helm_bound (h : slot k v) (hp : Price p (shaft v)) :
    BoundAF P.width 2 (-(k:ℝ)) p (helm P v) :=
  F.tideway_bound ((slot_shaft h).page F.nn) ((slot_shaft h).bound F.nn hp) le_rfl

lemma helm_crew {v : I → X4} (hk : k = 0 ∨ k = 1) (h : ∀ i, slot k (v i))
    (p : Packet τ c v) :
    Crew τ P.width k c (fun i => helm P (v i)) where
  ok i := F.helm_ok (h i)
  ear i := F.helm_page (h i)
  cost i := (F.helm_bound (h i) (p.shaft_packet.price i)).order (by decide)
  travels :=
    let m := p.shaft_packet.mix_kill hk (fun i => slot_shaft (h i)) P.width
    (m.travels.mono (wet F.nn)).tideway_fields F.good.reg.lifts

end Ferry

/-- The term left one degree down. -/
def keel (P : Pilot) (f : Ten) (Z : Vec) (v : X4) (u : Ten) : Ten :=
  f - L P Z - helm P v - wing P v - u

/-- One peeling step. -/
structure Reef (P : Pilot) (k : ℤ) (f : Ten) (Z : Vec) (r : Ten) : Prop where
  result : ∃ v u,
    r = keel P f Z v u ∧ slot k v ∧
    TenOK P.width u ∧ Away P.width u ∧
    ∀ {p}, InTune (k-2) p (Ear.top 1 (k-2) (A P f)) →
      BoundAF P.width 2 (-(k:ℝ)) p u

namespace Ferry
variable (F : Ferry P)
include F

variable [EarTheory] [AFTheory] [AxK.Theory] [ElemTheory] [EarOpsTheory]
  [TiltTheory] [Cal.ZoomTheory]

lemma keel_drop {f r : Ten} (hf : Page P.width k f)
    {Z : Vec} (hZ : Note P.width (k+1) Z)
    (h : Unlace P.width k (Ear.top 1 k f) r Z v) :
    Page P.width (k-1) (keel P f (crop Z) v (crop r)) := by
  have a := hf.remainder F.tune
  have b := F.crop_lie_drop hZ
  have c := F.frame_drop h.slot_ok
  have d := crop_drop (h.rem.toNote.ear F.tune) F.nn (k-1)
  refine (((a.sub b).sub c).sub d).congr F.tune fun x hx => ?_
  simp only [keel, Pi.sub_apply, Pi.add_apply, h.eqn (wet F.nn hx)]
  abel

variable [ToolsTheory] [ArcTheory] [PoissonTheory] [NoteElliptic] [TransferTheory] [FilterTheory]

lemma reef {f : I → Ten} (hk : k = 0 ∨ k = 1)
    (a : Crew τ P.width k c f) :
    ∃ X r,
      Rope τ P.width (k+1) (c + 4*P.width) X ∧
      Crew τ P.width (k-1) (c + 5*P.width) r ∧
      ∀ i, Reef P k (f i) (X i) (r i) := by
  obtain ⟨r, Z, v, m, n, b, h⟩ := (a.top F.nn).unlace (a.chord F.nn) F.nn hk
  obtain ⟨rope, lie⟩ := F.crop_lie n fun i => (h i).even
  have slots i := (h i).slot_ok
  have e : c + 4*P.width ≤ c + 5*P.width := by linarith [F.nn]
  have rc := m.crop_tensor (fun i => (h i).rem) F.nn
  rw [show c + 4*P.width + P.width = c + 5*P.width by ring] at lie
  have crew : Crew τ P.width k (c + 5*P.width)
      (fun i => keel P (f i) (crop (Z i)) (v i) (crop (r i))) :=
    ((((a.relax (by linarith [F.nn])).sub lie).sub
      ((F.helm_crew hk slots b).relax e)).sub
      ((F.wing_crew slots b).relax e)).sub (rc.relax e)
  have boat := crew.drop F.nn (fun i => F.keel_drop (a.ear i) (n.note i) (h i))
  refine ⟨_, _, rope, boat, fun i => ⟨v i, _, rfl, slots i, rc.ok i, crop_away _ _, ?_⟩⟩
  intro p hp
  have q := hp.congr (top_A (a.ear i) F.tune F.ok)
  exact crop_bound F.nn ((m.note i).ear F.tune).reg ((h i).bound q)

end Ferry

/-- Linearity and infinitesimal-gauge properties to be used with the decomposition. -/
structure Gust (P : Pilot) : Prop extends Ferry P where
  L_add {X Y} : RegAF P.width X → RegAF P.width Y →
    Set.EqOn (L P (X+Y)) (L P X + L P Y) (extAF P.width)
  A_L {X} : RegAF P.width X → Set.EqOn (A P (L P X)) 0 (extAF P.width)
  A_helm (v : X4) : Set.EqOn (A P (helm P v)) 0 (extAF P.width)

def Cheap (w p : ℝ) (f : Ten) : Prop :=
  ∀ x ∈ extAF w, Price p (f x)

structure Scrap (w p : ℝ) (u : Ten) : Prop where
  ok : TenOK w u
  away : Away w u
  price : BoundAF w 2 (-2) p u

/-- Decomposition with estimated far-field scrap. -/
structure Planks (P : Pilot) (p : ℝ) (f : Ten) (X : Vec) (v t : X4) (u r : Ten) :
    Prop where
  angle : slot 1 v
  clock : slot 0 t
  scrap : Scrap P.width p u
  field : Set.EqOn f (L P X + helm P v + helm P t + wing P v + u + r) (extAF P.width)
  loads : Set.EqOn (A P f) (A P (wing P v) + A P r + A P u) (extAF P.width)

variable {f g : Ten}

lemma Cheap.sub (h : Cheap w p f) (b : Cheap w p g) : Cheap w p (f-g) :=
  fun x hx => (h x hx).sub (b x hx)

lemma Cheap.same (h : Cheap w p f) (e : Set.EqOn g f (extAF w)) : Cheap w p g :=
  fun _ hx => (e hx).symm ▸ h _ hx

section

variable [AFTheory]

lemma Cheap.toll [EarTheory] (h : Cheap w p f) (hw : 0 ≤ w) (e : Page w k f) :
    Toll w k p f :=
  retoll e hw (d := 0) (.of_val fun x hx s _ => by simpa using h x hx)

lemma ten_add (h : TenOK w f) (b : TenOK w g) : TenOK w (f+g) :=
  ⟨h.toRegAF.add b.toRegAF, fun x hx t => congrArg₂ (· + ·) (h.sta x hx t) (b.sta x hx t),
    fun x hx => (h.symm x hx).add (b.symm x hx), fun x hx => by
      rw [EvenAt, Pi.add_apply, Pi.add_apply, h.even x hx, b.even x hx, mul_add, add_mul]⟩

lemma vec_add {X Y} (h : VecOK w X) (b : VecOK w Y) : VecOK w (X+Y) :=
  ⟨h.toRegAF.add b.toRegAF, fun x hx t => congrArg₂ (· + ·) (h.sta x hx t) (b.sta x hx t),
    Echo.add h.even b.even⟩

lemma Scrap.add (h : Scrap w p f) (b : Scrap w p g) : Scrap w p (f+g) where
  ok := ten_add h.ok b.ok
  away x hx l := by rw [Pi.add_apply, h.away x hx l, b.away x hx l, add_zero]
  price := h.price.add b.price h.ok.toRegAF b.ok.toRegAF

namespace Rope
variable {X Y : I → Vec}

lemma add (h : Rope τ w k c X) (b : Rope τ w k c Y) : Rope τ w k c (X+Y) where
  ok i := vec_add (h.ok i) (b.ok i)
  face i x hx := by simp [h.face i x hx, b.face i x hx]
  cost i := (h.cost i).add (b.cost i) (h.ok i).toRegAF (b.ok i).toRegAF
  travels := h.travels.add b.travels

lemma up (h : Rope τ w k c X) (hw : 0 ≤ w) {l d} (hl : k ≤ l) (hd : c ≤ d) :
    Rope τ w l d X :=
  ⟨h.ok, h.face, fun i =>
    ((h.cost i).decay hw (neg_le_neg (by exact_mod_cast hl))).mono (by linarith),
    h.travels⟩

end Rope

open Cal EE

variable [Cal.ZoomTheory]

omit [AFTheory] in
lemma A_local (P : Pilot) : Spot.LocalLinear (A P) := Spot.linEinstein_linear _ _

lemma A_sub (P : Pilot) (h : RegAF w f) (b : RegAF w g) {x} (hx : x ∈ extAF w) :
    A P (f-g) x = A P f x - A P g x :=
  (A_local P).sub (niceM_zoom.mpr (h.holAt hx)) (niceM_zoom.mpr (b.holAt hx))

lemma A_add (P : Pilot) (h : RegAF w f) (b : RegAF w g) {x} (hx : x ∈ extAF w) :
    A P (f+g) x = A P f x + A P g x :=
  (A_local P).add (niceM_zoom.mpr (h.holAt hx)) (niceM_zoom.mpr (b.holAt hx))

end

namespace Ferry
variable (F : Ferry P)
include F

lemma cheap [ToolsTheory] [AFTheory] {u} (h : Scrap P.width p u) :
    Cheap P.width p (A P u) := by
  have b := F.ok.facts.A_bound h.ok.toRegAF h.price
  intro x hx
  obtain ⟨_, _, e⟩ := exists_cost F.nn hx
  simpa using b.val hx e

lemma wing_load [TiltTheory] (v : X4) :
    Page P.width (-3) (A P (wing P v)) :=
  ((gimbal F.good).A_thrust.pipe F.tune (oar v)).toEar

variable [EarOpsTheory] [EarTheory] [AFTheory]

lemma top_one (hf : Page P.width 1 f) (h : Cheap P.width p (A P f)) :
    InTune (1-2) p (Ear.top 1 (1-2) (A P f)) :=
  let g := (F.ops.A_ear hf).1
  g.price_top F.tune (h.toll F.nn g)

lemma top_zero [TiltTheory] (hf : Page P.width 0 f)
    (h : Cheap P.width p (A P f + A P (wing P v))) :
    InTune (0-2) p (Ear.top 1 (0-2) (A P f)) := by
  have a := (F.ops.A_ear hf).1
  have b := F.wing_load v
  have c : Page P.width (0-2) (A P f + A P (wing P v)) := a.add (b.up F.tune (by decide))
  refine (c.price_top F.tune (h.toll F.nn c)).congr (c.top_eq F.tune (a.note_top F.tune) ?_)
  rw [add_sub_right_comm]
  exact (a.remainder F.tune).add b

end Ferry

namespace Gust

variable [AFTheory] [ToolsTheory] [Cal.ZoomTheory]
variable (G : Gust P)
include G

lemma lee (hf : RegAF P.width f) {X} (hX : RegAF P.width X) :
    Set.EqOn (A P (f - L P X)) (A P f) (extAF P.width) := by
  intro x hx
  rw [A_sub P hf (G.ok.facts.L_reg hX) hx, G.A_L hX hx, Pi.zero_apply, sub_zero]

variable [TiltTheory] [EarTheory] [EarOpsTheory] [AxK.Theory]

lemma keel_load (hf : RegAF P.width f) {X} (hX : RegAF P.width X)
    (hv : slot k v) {u} (hu : RegAF P.width u) :
    Set.EqOn (A P (keel P f X v u))
      (A P f - A P (wing P v) - A P u) (extAF P.width) := by
  have a := hf.sub (G.ok.facts.L_reg hX)
  have b := (G.helm_page hv).reg
  have c := (G.wing_ok v).toRegAF
  intro x hx
  rw [keel, A_sub P ((a.sub b).sub c) hu hx, A_sub P (a.sub b) c hx,
    A_sub P a b hx, G.lee hf hX hx, G.A_helm v hx, Pi.zero_apply, sub_zero]
  rfl

omit [ToolsTheory] G [TiltTheory] [EarTheory] [EarOpsTheory] [AxK.Theory] in
lemma wing_load_off (hv : slot 0 v) :
    Set.EqOn (A P (wing P v)) 0 (extAF P.width) := by
  rw [wing_off hv]
  intro x hx
  simpa using A_sub P .zero .zero hx

lemma pair (hf : Page P.width 1 f) (h : Cheap P.width p (A P f))
    {X Y} (hX : RegAF P.width X) (hY : RegAF P.width Y)
    (hg : Page P.width 0 g) {r}
    (a : Reef P 1 f X g) (b : Reef P 0 g Y r) :
    ∃ v t u, Planks P p f (X+Y) v t u r := by
  obtain ⟨v, u, d, hv, ok, away, bound⟩ := a.result
  have s : Scrap P.width p u :=
    ⟨ok, away, (bound (G.top_one hf h)).decay G.nn (by norm_num)⟩
  have l : Set.EqOn (A P g) _ (extAF P.width) := d.symm ▸ G.keel_load hf.reg hX hv ok.toRegAF
  have m : Cheap P.width p (A P g + A P (wing P v)) := by
    refine (h.sub (G.cheap s)).same (fun x hx => ?_)
    simp only [Pi.add_apply, l hx, Pi.sub_apply]
    rw [sub_right_comm, sub_add_cancel]
  obtain ⟨t, u', d', ht, ok', away', bound'⟩ := b.result
  have s' : Scrap P.width p u' :=
    ⟨ok', away', (bound' (G.top_zero hg m)).decay G.nn (by norm_num)⟩
  refine ⟨v, t, _, hv, ht, s.add s', ?_, ?_⟩
  · intro x hx
    rw [d', d]
    simp only [keel, wing_off ht, sub_zero, Pi.add_apply, G.L_add hX hY hx, Pi.sub_apply]
    abel
  · intro x hx
    simp only [Pi.add_apply, d', G.keel_load hg.reg hY ht ok'.toRegAF hx, l hx,
      A_add P ok.toRegAF ok'.toRegAF hx, Pi.sub_apply, wing_load_off ht hx, Pi.zero_apply]
    abel

omit [TiltTheory] [EarTheory] [EarOpsTheory] [AxK.Theory] in
lemma back (hf : RegAF P.width f) {X Y} (hX : RegAF P.width X) (hY : RegAF P.width Y)
    {t u r} (s : Planks P p (f - L P X) Y v t u r) :
    Planks P p f (X + Y) v t u r where
  angle := s.angle
  clock := s.clock
  scrap := s.scrap
  field := by
    intro x hx
    calc
      f x = L P X x + (f - L P X) x := (add_sub_cancel ..).symm
      _ = _ := by
        rw [s.field hx]
        simp only [Pi.add_apply, G.L_add hX hY hx, add_assoc]
  loads := (G.lee hf hX).symm.trans s.loads

end Gust

structure Rig (τ : Traffic I) (P : Pilot) (f : I → Ten) (X : I → Vec)
    (r : I → Ten) : Prop where
  cube : Rope τ P.width 3 0 (fun i => tug (f i))
  strip : Rope τ P.width 2 (11*P.width) X
  crew : Crew τ P.width (-1) (11*P.width) r
  boards (i) {p} : Perfect (f i) → Cheap P.width p (A P (f i)) →
    ∃ v t u, Planks P p (f i) (tug (f i) + X i) v t u (r i)

section
variable [EarTheory] [AFTheory] [AxK.Theory] [ElemTheory] [EarOpsTheory]
  [TiltTheory] [Cal.ZoomTheory] [ToolsTheory] [ArcTheory] [PoissonTheory] [NoteElliptic]
  [TransferTheory] [FilterTheory]

theorem Gust.rig (G : Gust P) {f : I → Ten} (hf : Crew τ P.width 2 0 f) :
    ∃ X r, Rig τ P f X r := by
  obtain ⟨c, v, d⟩ := G.hoisted hf
  obtain ⟨X, g, a, hg, e⟩ := G.reef (Or.inr rfl) v
  obtain ⟨Y, r, b, hr, t⟩ := G.reef (Or.inl rfl) hg
  have q : Rope τ P.width 2 (11 * P.width) (X + Y) := by
    apply Rope.add
    · exact a.up G.nn (by decide) (by linarith [G.nn])
    · exact b.up G.nn (by decide) (by linarith [G.nn])
  refine ⟨_, r, c, q, hr.relax (by linarith), ?_⟩
  intro i p u k
  have cr := (c.ok i).toRegAF
  have cp : Cheap P.width p (A P (hoist P (f i))) := by
    rw [d i u]
    exact k.same (G.lee (hf.ear i).reg cr)
  obtain ⟨v, t, u', s⟩ := G.pair (v.ear i) cp (a.ok i).toRegAF (b.ok i).toRegAF
    (hg.ear i) (e i) (t i)
  rw [d i u] at s
  exact ⟨_, _, _, G.back (hf.ear i).reg cr (q.ok i).toRegAF s⟩

end

/-! ## Paying for the tilt by torque -/

variable [AFTheory]

open Filter

lemma stays_below [AxK.Theory] {x} {r : K} (hw : 0 ≤ w) (hx : x ∈ extAF w)
    (l : srad x + 1 ≤ r) :
    ∀ᶠ y in nhdsZ x, y ∈ extAF w ∧ srad y ≤ r := by
  filter_upwards [extAF_mem hw hx, disc_mem_nhdsZ (x := x) 0] with y hy d
  obtain ⟨q, hq, h⟩ := mem_disc.mp d
  have s := ((price_srad_sub h).high hq).abs_lt ExactPrice.one.low
  rw [abs_one, abs_lt] at s
  exact ⟨hy, by linarith⟩

lemma Away.fades [AxK.Theory] (h : Away w f) (hw : 0 ≤ w) {x}
    (hx : x ∈ extAF w) (l : srad x ≤ 8) :
    f =ᶠ[nhdsZ x] 0 :=
  (stays_below hw hx (by linarith : srad x + 1 ≤ 9)).mono (fun y hy => h y hy.1 hy.2)

open Cal EE in
lemma Away.zero [AxK.Theory] [Cal.ZoomTheory] (h : Away w f) (hw : 0 ≤ w)
    (hf : RegAF w f) {x} (hx : x ∈ extAF w) (l : srad x ≤ 8) : A P f x = 0 := by
  rw [(A_local P).congr (niceM_zoom.mpr (hf.holAt hx)) (h.fades hw hx l)]
  simpa using A_sub P .zero .zero hx

lemma mark_add (M : MarkWorks P w) (hw : 0 ≤ w) (hf : Page w (-3) f)
    (hg : Page w (-3) g) :
    mark P (f + g) = mark P f + mark P g := by
  obtain ⟨p, b⟩ := hf.bounded
  obtain ⟨q, c⟩ := hg.bounded
  exact M.add hf.reg ((b.decay hw (by norm_num)).mono (min_le_left p q))
    hg.reg ((c.decay hw (by norm_num)).mono (min_le_right p q))

lemma mark_zero (M : MarkWorks P w) (hw : 0 ≤ w)
    (hf : Pipe w w 1 (-1) f) (v) : mark P (A P f) v = 0 := by
  obtain ⟨_, b⟩ := hf.bounded
  exact M.annuls hf.tenOK (b.decay hw (by norm_num)) v

variable {s : ℝ}

omit [AFTheory] in
lemma oar_price [TiltTheory] (F : Ferry P) (hs : ExactPrice s P.spin)
    (h : ∀ z : X4, z 0 = 0 → Price 0 z → Price (p+s) (mark P (A P (wing P v)) z)) :
    Price p (oar v) := by
  have c : ExactPrice s (16*K.pi*P.spin) := by
    have d : ExactPrice 0 K.pi := ExactPrice.real Real.pi_ne_zero
    simpa using ((exact_num 16).mul d).mul hs
  have k (z : X4) (hz : z 0 = 0) (hp : Price 0 z) : Price p (oar v 0 * z 2 - oar v 1 * z 1) := by
    have b := h z hz hp
    rw [wing, (gimbal F.good).torque] at b
    have a := c.inv.price.mul b
    rw [inv_mul_cancel_left₀ c.ne_zero] at a
    exact a.mono (by linarith)
  intro i; fin_cases i
  · convert k (bean 1) rfl (bean_price 1) using 1
    change _ = _ * (1:K) - _ * 0
    rw [mul_one, mul_zero, sub_zero]; rfl
  · convert (k (bean 0) rfl (bean_price 0)).neg using 1
    change _ = - (_ * (0:K) - _ * 1)
    rw [mul_zero, mul_one, zero_sub, neg_neg]; rfl

variable [TiltTheory] [EarOpsTheory] [MarkTheory]

namespace Planks
variable {X : Vec} {t : X4} {u r : Ten}

lemma mark_eq (F : Ferry P) (r₀ : Pipe P.width P.width 1 (-1) r) (z : X4) :
    mark P (A P (wing P v)) z =
      mark P (A P (wing P v) + A P r) z := by
  have m := MarkTheory.works F.ok
  rw [mark_add m F.nn (F.wing_load v) (F.ops.A_ear r₀.toEar).1,
    Pi.add_apply, mark_zero m F.nn r₀ z, add_zero]

variable [EarTheory] [ToolsTheory] [Cal.ZoomTheory] [AxK.Theory]

theorem tilt_price (h : Planks P p f X v t u r)
    (F : Ferry P) (r₀ : Pipe P.width P.width 1 (-1) r)
    (hs : ExactPrice s P.spin) (a : Calm P p s f) :
    Price p (oar v) ∧ BoundAF P.width 0 2.8 p (A P r) := by
  have g := F.wing_load v
  have r' : Page P.width (-3) (A P r) := (F.ops.A_ear r₀.toEar).1
  let load := A P (wing P v) + A P r
  have l : Page P.width (-3) load := g.add r'
  have b : Cheap P.width p load :=
    (Cheap.sub a.bulk (F.cheap h.scrap)).same fun x hx => by
      rw [Pi.sub_apply, h.loads hx, Pi.add_apply, add_sub_cancel_right]
  have d := b.toll F.nn l
  have tip : Price p (oar v) := by
    refine oar_price F hs fun z hz hp => ?_
    rw [mark_eq F r₀ z]
    apply (MarkTheory.works F.ok).price l.reg (d.decay F.nn (by norm_num))
    intro t ht n
    let x := SS.ring t n
    have e : srad x = t := (Infinity.coords_sphere n (by linarith : 0 < t)).1
    have hx : x ∈ extAF P.width := Or.inl (by linarith)
    change Price _ (t^3 * charge P load _ x)
    rw [← e]
    refine a.torque x (by linarith) load ?_ ?_ z hz hp
    · intro hr
      rw [h.loads hx, Pi.add_apply, h.scrap.away.zero F.nn h.scrap.ok.toRegAF hx hr,
        add_zero]
    · simpa only [neg_neg, zpow_ofNat] using (boundAF_iff F.nn).mp d x hx
  refine ⟨tip, ?_⟩
  have k : Toll P.width (-3) p (A P (wing P v)) :=
    ((gimbal F.good).A_thrust.bound tip 0).width F.nn
  rw [show A P r = load - A P (wing P v) by dsimp [load]; abel]
  exact (d.sub k l.reg g.reg).decay F.nn (by norm_num)

end Planks

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Tide
