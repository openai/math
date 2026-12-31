module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Axial.Model.ProofRule
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Frame equations on an exact model

Intrinsic null-frame operators on the module. The physical frame
metric is Fη. Here h denotes covariant components of a metric
variation in this frame, divided by F to put it in box units. We
work with its covariant derivatives, also divided by F.

The three geometric operators `lie`, `gauge`, `ric` are the scaled Lie
derivative, divergence after trace reversal, and twice Ricci variation
respectively. The latter uses a pure covariant second derivative formula
with mixed derivative order. We derive the form
`-□h + ∇Z + curvature` directly in frame components by commuting two
derivatives, using explicit algebraic remainders instead of curvature.

Main application: shear and auxiliary wave reduction by an excess
count. See the two sections "Excess count for equations" and
"Extracting axial blocks", culminating in `Null.pack` and `Aux.pack`
respectively for the shear and auxiliary systems. These say: a field
is a solution of the forced system iff its main variables solve a
forced Block equation, and the remaining variables are obtained by
a certain circuit. Both are theorems in one fixed model; we'll pick
that model later to get a universal design.

Internal.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Axial.Model

set_option autoImplicit false
open scoped Accelerate FastAdditive

noncomputable section
section

@[expose] public section

open Coef

abbrev Pairing (M : Type) := I → I → M

namespace Null
open scoped Tensor TensRing

variable {M : Type} [AddCommGroup M] [Module Coef M] [Model M]

local notation "Γ" => spacetime.conn
local notation "r" => spacetime.rate

/-- Gradient of an ordinary covector in frame components. -/
def grad (z : I → M) (a b) := der a (z b) - ∑ i, Γ a b i • z i

/-- Scaled Lie derivative of the metric. Input is the lowered
vector, also divided by F. -/
def lie (v : I → M) (a b) :=
  (grad v a b + r a • v b) + (grad v b a + r b • v a)

def corr (h : Pairing M) (a b c) :=
  r a • h b c -
    ∑ i, (Γ a b i • h i c + Γ a c i • h b i)

def first (h : Pairing M) (a b c) := der a (h b c) + corr h a b c

def second (h : Pairing M) (a b c d) :=
  first (first h b) a c d - ∑ i, Γ a b i • first h i c d

/-- Divergence minus half derivative of trace (Z). -/
def gauge (h : Pairing M) (c) :=
  ∑ a, ∑ b, η a b • (first h a b c - half • first h c a b)

/-- Doubled linearized Ricci components. -/
def ric (h : Pairing M) (i j) :=
  ∑ a, ∑ b, η a b •
    (second h a i b j + second h a j b i - second h a b i j -
      half • (second h i j a b + second h j i a b))

/-- Scalar wave operator in box units (F times the physical one). -/
def wave (x : M) :=
  (∑ a, ∑ b, η a b • der a (der b x)) -
    ∑ c, spacetime.trace c • der c x

lemma first_symm {h : Pairing M} (sym : ∀ i j, h i j = h j i) (a b c) :
    first h a b c = first h a c b := by
  unfold first corr
  rw [sym b c]
  mtens [sym]

lemma second_symm {h : Pairing M} (sym : ∀ i j, h i j = h j i) (a b c d) :
    second h a b c d = second h a b d c := by
  unfold second
  rw [first_symm (first_symm sym b) a c d]
  mtens [first_symm sym]

lemma ric_symm {h : Pairing M} (sym : ∀ i j, h i j = h j i) (i j) :
    ric h i j = ric h j i := by
  unfold ric
  mtens [second_symm sym]

/-! ## Commutation -/

lemma der_eta (a b c) (x : M) :
    der a (η b c • x) = η b c • der a x := by
  rw [der_smul, Coef.der_eta, zero_smul, zero_add]

lemma der_half (a) (x : M) :
    der a (half • x) = half • der a x := by
  rw [der_smul, Coef.der_half, zero_smul, zero_add]

lemma metricity (a b c) :
    r a * η b c =
    ∑ i, (Γ a i b * η i c + Γ a i c * η b i) := by
  have e := spacetime.metricity
  -- Raise indices.
  simp_rw [spacetime.raise]
  tens_ring [e, eta_identity, η_swap]

lemma grad_gauge (h : Pairing M) (i j) :
    grad (gauge h) i j =
    ∑ a, ∑ b, η a b • (second h i a b j - half • second h i j a b) := by
  have sx i a b c :
      second h i a b c = der i (first h a b c) + corr (first h a) i b c -
        ∑ k, Γ i a k • first h k b c := rfl
  simp only [grad, gauge, map_sum, der_eta, map_sub, der_half, sx]
  unfold corr
  mtens [metricity]

def corrD (h : Pairing M) (a b c d) :=
  Coef.der a (r b) • h c d -
    ∑ i, (Coef.der a (Γ b c i) • h i d + Coef.der a (Γ b d i) • h c i)

def lower (h : Pairing M) (a b c d) :=
  corrD h a b c d + corr (corr h b) a c d -
    ∑ i, Γ a b i • corr h i c d

lemma der_corr (h : Pairing M) (a b c d) :
    der a (corr h b c d) =
    corr (fun i j => der a (h i j)) b c d + corrD h a b c d := by
  simp only [corr, corrD, map_sub, der_smul, map_sum, map_add]
  mtens

lemma corr_first (h : Pairing M) (a b c d) :
    corr (first h b) a c d = corr (fun i j => der b (h i j)) a c d + corr (corr h b) a c d := by
  have plus (x y : Pairing M) :
      corr (fun i j => x i j + y i j) a c d = corr x a c d + corr y a c d := by
    unfold corr
    mtens
  exact plus _ _

lemma second_expansion (h : Pairing M) (a b c d) :
    second h a b c d =
    (der a (der b (h c d)) - ∑ i, Γ a b i • der i (h c d)) +
    (corr (fun i j => der a (h i j)) b c d + corr (fun i j => der b (h i j)) a c d) +
    lower h a b c d := by
  rw [second, first, corr_first]
  unfold first lower
  rw [map_add, der_corr]
  mtens

lemma commute (h : Pairing M) (a b c d) :
    second h a b c d - second h b a c d = lower h a b c d - lower h b a c d := by
  rw [second_expansion, second_expansion]
  mtens [bracket a b (h c d), ← spacetime.torsion]

def box (h : Pairing M) (i j) :=
  ∑ a, ∑ b, η a b • second h a b i j

def curvature (h : Pairing M) (i j) :=
  ∑ a, ∑ b, η a b • (lower h a i b j - lower h i a b j)

lemma ric_grouped (h : Pairing M) (i j) :
    ric h i j = -box h i j + grad (gauge h) i j + grad (gauge h) j i +
      curvature h i j + curvature h j i := by
  rw [grad_gauge, grad_gauge]
  unfold ric box curvature
  mtens [commute h]

def cross (h : Pairing M) (i j) :=
  ∑ a, ∑ b, η a b • corr (fun c d => der a (h c d)) b i j

lemma box_wave (h : Pairing M) (i j) :
    box h i j = wave (h i j) + (cross h i j + cross h i j) +
      ∑ a, ∑ b, η a b • lower h a b i j := by
  unfold box cross wave Geometry.trace
  mtens [second_expansion h, η_swap]

def drift (c) := br 0 1 c - spacetime.trace c

omit [Model M] in
lemma null_trace (f : Pairing M) :
    ∑ a, ∑ b, η a b • f a b = -f 0 1 + -f 1 0 + ∑ a, f (screen a) (screen a) := by
  simp_rw [eta_action]
  rw [sum_frame]
  simp

/-- Negative principal wave part in characteristic order. -/
def principal (x : M) := D (L x) + D (L x) - (ops M).lap x

lemma wave_eq (x : M) :
    wave x = -principal x + ∑ c, drift c • der c x := by
  rw [wave, null_trace (fun a b => der a (der b x))]
  change _ = -(der 0 (der 1 x) + der 0 (der 1 x) -
    ∑ a, der (screen a) (der (screen a) x)) + ∑ c, _
  unfold drift
  mtens [bracket 0 1 x]

lemma drift_bill {n} (c) : Bill n .shift (1 - wt c) (drift c) :=
  (Bill.DL c).sub (Bill.trace_conn c)

/-! ## Axial components -/

local notation "p" => screen 0
local notation "s" => screen 1

section
omit [Model M]

/-- Shear (screen trace-free components). -/
def tt (h : Pairing M) (k : Scr) :=
  if k = 0 then half • (h p p - h s s) else h p s

@[simp] lemma tt0 (h : Pairing M) : tt h 0 = half • (h p p - h s s) := rfl
@[simp] lemma tt1 (h : Pairing M) : tt h 1 = h p s := rfl

lemma tt_sub (h k : Pairing M) : tt (h-k) = tt h - tt k := by
  funext i
  simp only [tt, Pi.sub_apply]
  split
  · rw [sub_sub_sub_comm, smul_sub]
  · rfl

lemma tt_smul (c : Coef) (h : Pairing M) : tt (c • h) = c • tt h := by
  funext i
  simp only [tt, Pi.smul_apply]
  split
  · rw [← smul_sub, smul_comm]
  · rfl

@[simp] lemma tt_zero : tt (0 : Pairing M) = 0 := by funext i; simp [tt]

/-- Remaining axial components: half-trace, F and V. -/
def rest (h : Pairing M) (i : I) :=
  if i = 0 then half • (h p p + h s s) else h 1 i

variable (q : Scr → M) (t : I → M)

section
omit [Module Coef M]

/-- Axial-gauge tensor. -/
def field (i j : I) :=
  if i = 0 ∨ j = 0 then 0
  else if i = 1 then t j
  else if j = 1 then t i
  else if i = j then (if i = p then t 0 + q 0 else t 0 - q 0)
  else q 1

lemma field_symm (i j) : field q t i j = field q t j i := by
  fin_cases i <;> fin_cases j <;> rfl

@[simp] lemma field_zero (j) : field q t 0 j = 0 := by simp [field]

@[simp] lemma field_right (i) : field q t i 0 = 0 := by simp [field]

lemma field_L {i} (hi : i ≠ 0) : field q t 1 i = t i := by simp [field, hi]

lemma field_pp : field q t p p = t 0 + q 0 := rfl
lemma field_ss : field q t s s = t 0 - q 0 := rfl

end

@[simp] lemma tt_field : tt (field q t) = q := by
  funext i
  fin_cases i
  · change tt _ 0 = _
    rw [tt0, field_pp, field_ss]
    mtens!
  · rfl

@[simp] lemma rest_field : rest (field q t) = t := by
  funext i
  unfold rest
  split
  · subst i
    rw [field_pp, field_ss]
    mtens
  · exact field_L _ _ (by assumption)

lemma field_read (h : Pairing M) (sym : ∀ i j, h i j = h j i)
    (hz : ∀ j, h 0 j = 0) :
    field (tt h) (rest h) = h := by
  funext i j
  unfold field
  split
  · rename_i he
    rcases he with rfl | rfl
    · rw [hz]
    · rw [sym, hz]
  rename_i he
  have hi := (not_or.mp he).1
  have hj := (not_or.mp he).2
  split
  · subst i; simp [rest, hj]
  split
  · subst j; rw [sym i]; simp [rest, hi]
  have screen_only : ∀ i : I, i ≠ 0 → i ≠ 1 → i = p ∨ i = s := by decide
  rcases screen_only _ hi (by assumption) with rfl | rfl <;>
    rcases screen_only _ hj (by assumption) with rfl | rfl
  · simp only [ite_eq_left, rest, tt0]; mtens
  · rfl
  · exact sym _ _
  · simp only [ite_eq_left, ite_eq_right (by decide : s ≠ p), rest, tt0]; mtens

omit [Module Coef M] in
lemma field_zz : field (M := M) 0 0 = 0 := by funext i j; simp [field]

end

/-! ## The leading longitudinal term in the gauge -/

def gaugeLower (h : Pairing M) (i) :=
  ∑ a, ∑ b, η a b • (corr h a b i - half • corr h i a b)

lemma gauge_expand (h : Pairing M) (i) :
    gauge h i =
    (∑ a, ∑ b, η a b • der a (h b i)) -
      der i (half • (∑ a, ∑ b, η a b • h a b)) +
      gaugeLower h i := by
  simp only [der_half, map_sum, der_eta]
  unfold gauge first gaugeLower
  mtens

variable (q : Scr → M) (t : I → M)

/-- D-free part of the gauge. -/
def gaugeTail (i) :=
  (∑ a, E a (field q t (screen a) i)) -
    (if i = 0 then 0 else der i (t 0)) +
    gaugeLower (field q t) i

omit [Model M] in
lemma halfTrace :
    half • (∑ a, ∑ b, η a b • field q t a b) = t 0 := by
  rw [null_trace, field_zero, field_right, Fin.sum_univ_two, field_pp, field_ss]
  mtens

lemma gauge_lead (i) :
    gauge (field q t) i = -D (t i) + gaugeTail q t i := by
  rw [gauge_expand, halfTrace,
    null_trace (fun a b => der a (field q t b i)), field_zero, map_zero, neg_zero, add_zero]
  unfold gaugeTail
  split
  · subst i
    rw [field_right, map_zero]
    mtens
  rw [field_L _ _ (by assumption)]
  mtens

lemma principal_tt (h : Pairing M) (k) :
    tt (fun i j => principal (h i j)) k = principal (tt h k) := by
  unfold tt
  split
  · simp only [principal, Ops.lap, ops_der, D, L, der_half, map_sub]
    mtens
  · rfl

lemma principal_zero : principal (0 : M) = 0 := by simp [principal, Ops.lap]

/-! ## Linearity -/

variable (h k : Pairing M)

lemma first_sub : first (h-k) = first h - first k := by
  funext i j a
  simp only [first, corr, Pi.sub_apply, map_sub]
  mtens

lemma second_sub : second (h-k) = second h - second k := by
  funext i j a b
  simp only [second, first_sub, Pi.sub_apply]
  mtens

lemma gauge_sub : gauge (h-k) = gauge h - gauge k := by
  funext i
  simp only [gauge, first_sub, Pi.sub_apply]
  mtens

lemma ric_sub : ric (h-k) = ric h - ric k := by
  funext i j
  simp only [ric, second_sub, Pi.sub_apply]
  mtens

/-! ## Pointwise in parameters -/

section

variable {ι : Type}

omit [Module Coef M] [Model M] in
lemma field_apply (q : Scr → ι → M) (t : I → ι → M) (i j w) :
    field q t i j w = field (fun a => q a w) (fun a => t a w) i j := by
  unfold field
  simp only [ite_apply, Pi.zero_apply, Pi.add_apply, Pi.sub_apply]

omit [Model M] in
lemma tt_apply (u : Pairing (ι → M)) (i w) :
    tt u i w = tt (fun a b => u a b w) i := by
  unfold tt
  split <;> rfl

lemma first_apply (u : Pairing (ι → M)) (a b c w) :
    first u a b c w = first (fun i j => u i j w) a b c := by
  simp only [first, corr, Pi.add_apply, der_apply, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply]

lemma second_apply (u : Pairing (ι → M)) (a b c d w) :
    second u a b c d w = second (fun i j => u i j w) a b c d := by
  simp only [second, Pi.sub_apply, first_apply, Finset.sum_apply, Pi.smul_apply]

lemma gauge_apply (u : Pairing (ι → M)) (i w) :
    gauge u i w = gauge (fun a b => u a b w) i := by
  simp only [gauge, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, first_apply]

lemma ric_apply (u : Pairing (ι → M)) (i j w) :
    ric u i j w = ric (fun a b => u a b w) i j := by
  simp only [ric, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, Pi.add_apply, second_apply]

end
end Null
end
end

/-!
# Excess count for equations

A clean expression of a given excess is the result of a good Form on
a specified set of variables. A dirty expression is also allowed to
contain Dq, but its coefficient is more controlled than in the clean
count (even at excess two it must be class b). So we can express the
dirty part also as D of a controlled shift matrix times q (integration
by parts).

We prove that in axial gauge the D-rows and shear rows of Ricci
variation are dirty, apart from explicit principal terms. This is
where we exploit the structural estimates arising from frame choice,
in particular in the Dq coefficient.

This file handles also auxiliary scalar wave systems and the
uniqueness used in recovering omitted rows.
-/

section

@[expose] public section

/-- A set of variables with specified excess. Think of a whiteboard
of symbols you can use when building a clean expression.
Mechanically the set just gives us a bunch of elements in the module;
the membership predicates `Clean`, `Dirty`, ... are relative to those. -/
structure Board (ι M : Type) where
  w : ι → ℤ
  x : ι → M

variable {M ι κ : Type} [AddCommGroup M] [Module Coef M] [Model M] [Fintype ι] [Fintype κ]

def Clean (B : Board ι M) (e : ℤ) (v : M) : Prop :=
  ∃ T : Form ι, T.Good 2 B.w e ∧ v = T.run B.x

/-- An expression that can be used as a clean variable. -/
structure Plain (B : Board ι M) (e : ℤ) (v : M) : Prop where
  reg' {c r} : Bill 2 .reg r c → Clean B (r+e) (c • v)
  other' a : a ≠ 0 → Clean B (e + fee a) (der a v)

variable {B : Board ι M} {e r t : ℤ} {x y : M} {c : Coef}

namespace Clean

lemma mono (h : Clean B e x) (le : e ≤ r) : Clean B r x := by
  obtain ⟨T, g, eq⟩ := h
  exact ⟨T, ⟨fun i => (g.now i).mono (by omega), fun i a => (g.east i a).mono (by omega),
    fun i => (g.last i).mono (by omega)⟩, eq⟩

lemma zero : Clean B e 0 :=
  ⟨⟨0, 0, 0⟩, ⟨fun _ => .zero, fun _ _ => .zero, fun _ => .zero⟩, by simp [Form.run, Form.sub]⟩

lemma add (hx : Clean B e x) (hy : Clean B e y) : Clean B e (x+y) := by
  obtain ⟨T, g, rfl⟩ := hx
  obtain ⟨U, h, rfl⟩ := hy
  refine ⟨⟨T.now+U.now, T.east+U.east, T.last+U.last⟩, ⟨fun i => (g.now i).add (h.now i),
    fun i a => (g.east i a).add (h.east i a), fun i => (g.last i).add (h.last i)⟩, ?_⟩
  simp only [Form.run, Form.sub, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  abel

lemma sum {f : κ → M} (h : ∀ i, Clean B e (f i)) : Clean B e (∑ i, f i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero (fun i _ => h i)

lemma mul (hx : Clean B e x) (hc : Bill 2 .low r c)
    (le : r+e ≤ t := by omega) : Clean B t (c • x) := by
  obtain ⟨T, g, rfl⟩ := hx
  refine ⟨⟨fun i => c*T.now i, fun i a => c*T.east i a, fun i => c*T.last i⟩,
    ⟨fun i => (hc.reg.mul (g.now i)).mono (by omega),
      fun i a => (hc.mul (g.east i a)).mono (by omega),
      fun i => (hc.mul (g.last i)).mono (by omega)⟩, ?_⟩
  simp only [Form.run, Form.sub, Finset.smul_sum, smul_add, mul_smul]

lemma scale (hx : Clean B e x) (hc : Tag 2 .d c) : Clean B e (c • x) :=
  hx.mul (Bill.of_d hc le_rfl)

lemma neg (hx : Clean B e x) : Clean B e (-x) := by simpa using hx.scale Tag.one.neg

lemma sub (hx : Clean B e x) (hy : Clean B e y) : Clean B e (x-y) := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg

lemma eta {a b} (h : wt a + wt b = 0 → Clean B e x) : Clean B e (Coef.η a b • x) := by
  by_cases g : Coef.η a b = 0
  · rw [g, zero_smul]; exact zero
  exact (h (wt_eta g)).scale (.eta ..)

end Clean

namespace Plain

lemma reg (hx : Plain B e x) (hc : Bill 2 .reg r c) (le : r+e ≤ t := by omega) :
    Clean B t (c • x) := (hx.reg' hc).mono le

lemma clean (hx : Plain B e x) : Clean B e x := by
  simpa using hx.reg' (Bill.of_d Tag.one le_rfl)

lemma other (hx : Plain B e x) {a} (ha : a ≠ 0) (le : e + fee a ≤ t := by omega) :
    Clean B t (der a x) := (hx.other' a ha).mono le

lemma zero : Plain B e 0 := by
  refine ⟨?_, ?_⟩ <;> intros <;> simp [Clean.zero]

lemma add (hx : Plain B e x) (hy : Plain B e y) : Plain B e (x+y) :=
  ⟨fun hc => by rw [smul_add]; exact (hx.reg' hc).add (hy.reg' hc),
    fun a ha => by rw [map_add]; exact (hx.other' a ha).add (hy.other' a ha)⟩

lemma sub (hx : Plain B e x) (hy : Plain B e y) : Plain B e (x-y) :=
  ⟨fun hc => by rw [smul_sub]; exact (hx.reg' hc).sub (hy.reg' hc),
    fun a ha => by rw [map_sub]; exact (hx.other' a ha).sub (hy.other' a ha)⟩

lemma sum {f : κ → M} (h : ∀ i, Plain B e (f i)) : Plain B e (∑ i, f i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero (fun i _ => h i)

lemma mul (hx : Plain B e x) (hc : Bill 1 .low r c) (le : r+e ≤ t := by omega) :
    Plain B t (c • x) := by
  have h := hc.raise (by decide : 1 ≤ 2)
  constructor
  · intro d k hd
    rw [← mul_smul]
    exact hx.reg (hd.mul h.reg)
  · intro a ha
    rw [der_smul]
    exact (hx.reg (hc.derive a)).add ((hx.other' a ha).mul h)

lemma var (B : Board ι M) (i) : Plain B (B.w i) (B.x i) := by
  classical
  constructor
  · intro c r hc
    refine ⟨⟨fun j => if i=j then c else 0, 0, 0⟩,
      ⟨?_, fun _ _ => .zero, fun _ => .zero⟩, ?_⟩
    · intro j; dsimp; split
      · subst j; simpa using hc
      · exact .zero
    · simp [Form.run, Form.sub, ite_smul]
  · intro a ha
    cases a using frameCases with
    | d => contradiction
    | l =>
      refine ⟨⟨0, 0, fun j => if i=j then 1 else 0⟩,
        ⟨fun _ => .zero, fun _ _ => .zero, ?_⟩, ?_⟩
      · intro j; dsimp; split
        · subst j; exact .of_d .one (by simp)
        · exact .zero
      · simp [Form.run, Form.sub, ite_smul]
    | e a =>
      refine ⟨⟨0, fun j b => if i=j then (if a=b then 1 else 0) else 0, 0⟩,
        ⟨fun _ => .zero, ?_, fun _ => .zero⟩, ?_⟩
      · intro j b; dsimp; split_ifs
        · subst j; exact .of_d .one (by simp)
        · exact .zero
        · exact .zero
      · simp [Form.run, Form.sub, ite_smul, Finset.sum_ite_irrel]

end Plain

lemma Clean.change (h : Clean B e x) {B' : Board κ M}
    (h' : ∀ i, Plain B' (B.w i) (B.x i)) : Clean B' e x := by
  obtain ⟨T, g, rfl⟩ := h
  exact .sum fun i => .add
    (.add ((h' i).reg (g.now i))
      (.sum fun a => ((h' i).other' _ (screen.ne_zero a)).mul (g.east i a)
        (by rw [fee_screen]; omega)))
    (((h' i).other' 1 (by decide)).mul (g.last i) (by rw [fee_one]; omega))

/-- Linear combination. -/
def dot (a : κ → Coef) (q : κ → M) := ∑ j, a j • q j

omit [Model M] in
lemma dot_apply {α : Type} (a : κ → Coef) (q : κ → α → M) (p) :
    dot a q p = dot a (fun j => q j p) := by simp [dot]

def Slip (e : ℤ) (a : κ → Coef) : Prop := ∀ i, Bill 1 .shift e (a i)

omit [Fintype κ] in
lemma Slip.tag {a : κ → Coef} (h : Slip 2 a) (i) : Tag 2 .b (a i) :=
  ((h i).second le_rfl).raise (by decide)

lemma Slip.plain {a : κ → Coef} (h : Slip e a) {q} (hq : ∀ i, Plain B 0 (q i)) :
    Plain B e (dot a q) :=
  .sum fun i => (hq i).mul (h i).low

def Dirty (B : Board ι M) (q : κ → M) (e : ℤ) (x : M) : Prop :=
  ∃ a, Slip e a ∧ Clean B e (x - dot a (fun i => D (q i)))

variable {q : κ → M}

lemma Clean.dirty (h : Clean B e x) : Dirty B q e x :=
  ⟨0, fun _ => .zero, by simpa [dot] using h⟩

namespace Dirty

lemma zero : Dirty B q e 0 := Clean.zero.dirty

lemma mono (hx : Dirty B q e x) (le : e ≤ t) : Dirty B q t x := by
  obtain ⟨a, s, h⟩ := hx
  exact ⟨a, fun i => (s i).mono le, h.mono le⟩

lemma add (hx : Dirty B q e x) (hy : Dirty B q e y) : Dirty B q e (x+y) := by
  obtain ⟨a, s, h⟩ := hx
  obtain ⟨b, t, g⟩ := hy
  refine ⟨fun i => a i + b i, fun i => (s i).add (t i), ?_⟩
  simp only [dot, add_smul, Finset.sum_add_distrib, add_sub_add_comm]
  exact h.add g

lemma scale (hx : Dirty B q e x) (hc : Tag 1 .d c) : Dirty B q e (c • x) := by
  obtain ⟨a, s, h⟩ := hx
  refine ⟨fun i => c * a i, fun i => .scale hc (s i), ?_⟩
  simp only [dot, mul_smul, ← Finset.smul_sum, ← smul_sub]
  exact h.scale (hc.raise (by decide))

lemma neg (hx : Dirty B q e x) : Dirty B q e (-x) := by simpa using hx.scale Tag.one.neg

lemma sub (hx : Dirty B q e x) (hy : Dirty B q e y) : Dirty B q e (x-y) := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg

lemma sum {σ : Type} [Fintype σ] {f : σ → M} (h : ∀ i, Dirty B q e (f i)) :
    Dirty B q e (∑ i, f i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero (fun i _ => h i)

lemma eta {a b} (h : wt a + wt b = 0 → Dirty B q e x) : Dirty B q e (Coef.η a b • x) := by
  by_cases g : Coef.η a b = 0
  · rw [g, zero_smul]; exact zero
  exact (h (wt_eta g)).scale (.eta ..)

lemma main (hc : Bill 1 .shift e c) (i) : Dirty B q e (c • D (q i)) := by
  classical
  refine ⟨fun j => if i=j then c else 0, fun j => ?_, ?_⟩
  · dsimp; split; exact hc; exact .zero
  · simp [dot, ite_smul, Clean.zero]

lemma shift (hx : Dirty B q e x) (hq : ∀ i, Plain B 0 (q i)) :
    ∃ a, Slip e a ∧ Clean B e (x - D (dot a q)) := by
  obtain ⟨a, s, h⟩ := hx
  refine ⟨a, s, ?_⟩
  simp only [dot, map_sum, D, der_smul, Finset.sum_add_distrib]
  rw [add_comm, ← sub_sub]
  exact h.sub (.sum fun i => (hq i).reg (s i).longitudinal.low.reg)

end Dirty

/-- Condition on longitudinal derivative of an atom. -/
def Flowing (B : Board ι M) (q : κ → M) (e : ℤ) (x : M) : Prop :=
  ∀ ⦃c r⦄, Bill 1 .shift r c → Dirty B q (r+e) (c • D x)

namespace Flowing

lemma of_clean (hx : Clean B e (D x)) : Flowing B q e x :=
  fun _ _ hc => (hx.mul ((hc.raise (by decide)).low)).dirty

lemma main (i) : Flowing B q 0 (q i) := by
  intro c r hc
  rw [add_zero]
  exact .main hc i

lemma zero : Flowing B q e 0 := of_clean (by rw [map_zero]; exact .zero)

lemma add (hx : Flowing B q e x) (hy : Flowing B q e y) : Flowing B q e (x+y) := by
  intro c r hc
  rw [map_add, smul_add]
  exact (hx hc).add (hy hc)

lemma sub (hx : Flowing B q e x) (hy : Flowing B q e y) : Flowing B q e (x-y) := by
  intro c r hc
  rw [map_sub, smul_sub]
  exact (hx hc).sub (hy hc)

lemma der (hx : Flowing B q e x) (px : Plain B e x) (a)
    (hc : Bill 1 .low r c) (hd : a = 0 → Bill 1 .shift r c)
    (le : r + e + (1 + wt a) ≤ t := by omega) :
    Dirty B q t (c • Model.der a x) := by
  by_cases h : a = 0
  · subst a
    rw [wt_zero] at le
    exact (hx (hd rfl)).mono (by omega)
  exact ((px.other' a h).mul (hc.raise (by decide)) (by unfold fee; omega)).dirty

lemma wave (hx : Flowing B q e x) (px : Plain B e x) (le : 2 + e ≤ t := by omega) :
    Dirty B q t (Null.wave x + Null.principal x) := by
  rw [Null.wave_eq, add_right_comm, neg_add_cancel, zero_add]
  exact .sum fun a => hx.der px a (Null.drift_bill a).low (fun _ => Null.drift_bill a)

end Flowing

/-- Negative wave with d first-order and s zeroth-order coefficients. -/
structure Aux (κ : Type) where
  first : κ → κ → I → Coef
  pot : κ → κ → Coef
  d i j a : Tag 1 .d (first i j a)
  s i j : Tag 2 .s (pot i j)

namespace Aux

variable (P : Aux κ)

def run (q : κ → M) (i) :=
  -Null.wave (q i) +
    ∑ j, ((∑ a, P.first i j a • der a (q j)) + P.pot i j • q j)

lemma run_apply {α : Type} (q : κ → α → M) (i p) :
    P.run q i p = P.run (fun j => q j p) i := by
  simp only [run, Null.wave, Pi.add_apply, Pi.neg_apply, Pi.sub_apply, Finset.sum_apply,
    Pi.smul_apply, der_apply]

lemma dirty (hq : ∀ i, Plain B 0 (q i)) (i) :
    Dirty B q 2 (P.run q i - Null.principal (q i)) := by
  have h := (Flowing.main (B := B) (q := q) i).wave (hq i) (t := 2)
  rw [run, add_sub_right_comm, ← neg_add']
  refine h.neg.add (.sum fun j => .add (.sum fun a => ?_) ?_)
  · exact (Flowing.main j).der (hq j) a (.of_d (P.d ..) le_rfl)
      (fun _ => .of_d (P.d ..) le_rfl)
      (by have g := fee_le a; unfold fee at g; omega)
  · exact ((hq j).reg (.of_second (P.s i j) le_rfl)).dirty

end Aux
end
end

/-! ## Ricci variation in axial gauge -/

section
namespace Null

@[expose] public section

variable {M ι : Type} [AddCommGroup M] [Module Coef M] [Model M] [Fintype ι]
  {B : Board ι M} {q : Scr → M} {t : I → M} {h : Pairing M} {e : ℤ}

-- A purely additive count on an axial tensor.

omit [Module Coef M] [Model M] in
lemma field_count (P : ℤ → M → Prop) (zero : ∀ {w}, P w 0)
    (add : ∀ {w x y}, P w x → P w y → P w (x+y))
    (sub : ∀ {w x y}, P w x → P w y → P w (x-y))
    (hq : ∀ i, P 0 (q i)) (ht : ∀ i, P (1 + wt i) (t i))
    (i j) : P (wt i + wt j) (field q t i j) := by
  unfold field
  split
  · exact zero
  split
  · subst i; exact ht _
  split
  · subst j; rw [add_comm]; exact ht _
  rename_i g a b
  obtain ⟨u, v⟩ := not_or.mp g
  have e : wt i + wt j = 0 := by simp [wt, u, v, a, b]
  rw [e]
  split_ifs
  · exact add (ht 0) (hq _)
  · exact sub (ht 0) (hq _)
  · exact hq _

lemma plain_field (hq : ∀ i, Plain B 0 (q i)) (ht : ∀ i, Plain B (1 + wt i) (t i))
    (i j) : Plain B (wt i + wt j) (field q t i j) :=
  field_count (Plain B) .zero Plain.add Plain.sub hq ht i j

lemma corr_preserves {r} (hh : ∀ i j, Clean B (r + wt i + wt j) (h i j)) (a i j)
    (le : 1 + r + wt a + wt i + wt j ≤ e) :
    Clean B e (corr h a i j) :=
  .sub ((hh i j).mul (Bill.rate a).low) (.sum fun k => .add
    ((hh k j).mul (Bill.conn ..)) ((hh i k).mul (Bill.conn ..)))

section
variable (hh : ∀ i j, Plain B (wt i + wt j) (h i j))
include hh

lemma corr_clean (a i j) : Clean B (1 + wt a + wt i + wt j) (corr h a i j) :=
  corr_preserves (r := 0) (fun i j => (hh i j).clean.mono (by omega)) a i j (by omega)

lemma gaugeLower_clean (i) : Clean B (1 + wt i) (gaugeLower h i) :=
  .sum fun a => .sum fun b => .eta fun _ => .sub
    ((corr_clean hh _ _ _).mono (by omega))
    (((corr_clean hh _ _ _).mono (by omega)).scale .half)

lemma lower_clean (a b i j) (le : 2 + wt a + wt b + wt i + wt j ≤ e) :
    Clean B e (lower h a b i j) := by
  refine .sub (.add ?_ (corr_preserves (corr_clean hh b) a i j (by omega)))
    (.sum fun k => (corr_clean hh k i j).mul (Bill.conn ..))
  have ea : fee a = 1 + wt a := rfl
  exact .sub ((hh i j).reg ((Bill.rate b).low.derive a)) (.sum fun k => .add
    ((hh k j).reg ((Bill.conn ..).derive a))
    ((hh i k).reg ((Bill.conn ..).derive a)))

lemma curvature_clean (i j) (le : 2 + wt i + wt j ≤ e) :
    Clean B e (curvature h i j) :=
  .sum fun _ => .sum fun _ => .eta fun _ =>
    .sub (lower_clean hh _ _ _ _ (by omega)) (lower_clean hh _ _ _ _ (by omega))

variable (fh : ∀ i j, Flowing B q (wt i + wt j) (h i j))
include fh

lemma cross_dirty (i j) : Dirty B q (2 + wt i + wt j) (cross h i j) := by
  refine .sum fun a => .sum fun b => .eta fun wt0 => ?_
  -- When the derivative is D, the connection coefficients here
  -- are in shift mode because necessarily b = 1.
  have critical (u v) (ha : a = 0) :
      Bill 1 .shift (1 + wt b + wt u - wt v) (Coef.spacetime.conn b u v) := by
    have : b = 1 := by
      rw [ha, wt_zero] at wt0
      unfold wt at wt0
      split_ifs at wt0 <;> omega
    subst b
    exact Bill.connL ..
  exact .sub ((fh i j).der (hh i j) a (Bill.rate b).low (fun _ => Bill.rate b))
    (.sum fun k => .add
      ((fh k j).der (hh k j) a (Bill.conn ..) (critical _ _))
      ((fh i k).der (hh i k) a (Bill.conn ..) (critical _ _)))

lemma box_dirty (i j) : Dirty B q (2 + wt i + wt j) (box h i j + principal (h i j)) := by
  rw [box_wave, add_right_comm _ _ (principal _), add_right_comm (wave _)]
  have c := cross_dirty hh fh i j
  exact .add (.add ((fh i j).wave (hh i j)) (c.add c))
    (Clean.dirty (.sum fun _ => .sum fun _ => .eta fun _ => lower_clean hh _ _ _ _ (by omega)))

variable (hz : ∀ i, Plain B (1 + wt i) (gauge h i))
include hz

/-- Principal longitudinal term on a Z slot. -/
def zTerm (z : I → M) (i j : I) := if i = 0 then D (z j) else 0

omit hh fh in
lemma grad_clean (i j) (le : 2 + wt i + wt j ≤ e) :
    Clean B e (grad (gauge h) i j - zTerm (gauge h) i j) := by
  rw [grad, sub_right_comm]
  refine .sub ?_ (.sum fun k => (hz k).clean.mul (Bill.conn ..))
  unfold zTerm
  split
  · subst i; rw [D, sub_self]; exact .zero
  · rw [sub_zero]; exact (hz j).other ‹_› (by unfold fee; omega)

lemma ric_dirty (i j) : Dirty B q (2 + wt i + wt j)
    (ric h i j - principal (h i j) - zTerm (gauge h) i j - zTerm (gauge h) j i) := by
  have big := box_dirty hh fh i j
  have g := ((big.neg.add (grad_clean hz i j (by omega)).dirty).add
    (grad_clean hz j i (by omega)).dirty)
  have k := (g.add (curvature_clean hh i j (by omega)).dirty).add
    (curvature_clean hh j i (by omega)).dirty
  rw [ric_grouped]
  convert k using 1
  abel

end

variable (hq : ∀ i, Plain B 0 (q i)) (ht : ∀ i, Plain B (1 + wt i) (t i))
include hq ht

lemma gauge_clean (i) : Clean B (1 + wt i) (gauge (field q t) i + D (t i)) := by
  rw [gauge_lead, add_right_comm (-D _), neg_add_cancel, zero_add]
  have hh := plain_field hq ht
  refine Clean.add (.sub (.sum fun a => (hh _ _).other (screen.ne_zero a) ?_) ?_)
    (gaugeLower_clean hh i)
  · rw [fee_screen, wt_screen]; omega
  · split
    · exact .zero
    · exact (ht 0).other ‹_› (by rw [wt_zero]; unfold fee; omega)

variable (hz : ∀ i, Plain B (1 + wt i) (gauge (field q t) i))
include hz

lemma field_flowing (i j) : Flowing B q (wt i + wt j) (field q t i j) := by
  refine field_count (Flowing B q) (fun {_} => Flowing.zero) Flowing.add Flowing.sub Flowing.main ?_ i j
  intro k
  refine .of_clean ?_
  simpa using (gauge_clean hq ht k).sub (hz k).clean

def rowK (i : I) : Coef := if i = 0 then Coef.half else 1

/-- Selected D-row, normalized to have a single D of Z. -/
def row (h : Pairing M) (i) := rowK i • h 0 i

lemma row_dirty (i) : Dirty B q (1 + wt i)
    (row (ric (field q t)) i - D (gauge (field q t) i)) := by
  have h := ric_dirty (plain_field hq ht) (field_flowing hq ht hz) hz 0 i
  simp only [wt_zero, field_zero, principal_zero, sub_zero, zTerm, ite_true] at h
  unfold row rowK
  split
  · subst i
    rw [ite_eq_left rfl, sub_sub] at h
    have g := h.scale .half
    rw [smul_sub, smul_add, ← add_smul, Coef.half_add, one_smul] at g
    exact g
  · rw [ite_eq_right ‹_›, sub_zero] at h
    rwa [one_smul]

lemma tt_dirty (k) :
    Dirty B q 2 (tt (ric (field q t)) k - principal (q k)) := by
  let p : Pairing M := fun i j => principal (field q t i j)
  have g : tt p k = principal (q k) := by simp [p, principal_tt]
  rw [← g, ← Pi.sub_apply, ← tt_sub]
  have h (a b) : Dirty B q 2 ((ric (field q t) - p) (screen a) (screen b)) := by
    simpa [zTerm] using!
      ric_dirty (plain_field hq ht) (field_flowing hq ht hz) hz (screen a) (screen b)
  unfold tt
  split
  · exact ((h ..).sub (h ..)).scale .half
  · exact h ..

end
end Null
end

/-! ## Uniqueness in the omitted rows -/

section
namespace Null

@[expose] public section

variable {M : Type} [AddCommGroup M] [Module Coef M] [Model M]

omit [Model M] in
lemma row_apply {α : Type} (h : Pairing (α → M)) (i p) :
    row h i p = row (fun a b => h a b p) i := rfl

omit [Model M] in
lemma rowK_inj (i) : Function.Injective (fun x : M => rowK i • x) := by
  unfold rowK
  split
  · intro _ _ e
    simpa only [← add_smul, Coef.half_add, one_smul] using congrArg₂ (· + ·) e e
  · intro _ _ e; simpa using e

-- In axial gauge, TT and Z together determine the field.

lemma gauge_tri (i) :
    Tri fee (fee i) (fun t : I → M => gauge (field 0 t) i + D (t i)) := by
  let x (i : I) (t : I → M) := t i
  let B := (⟨fee, x⟩ : Board I ((I → M) → M))
  obtain ⟨T, g, e⟩ := gauge_clean (B := B) (q := 0) (t := x)
    (fun _ => Plain.zero) (Plain.var B) i
  have a : (fun t => gauge (field 0 t) i + D (t i)) = T.run x := by
    rw [show x = B.x from rfl, ← e]
    funext t
    simp only [Pi.add_apply, D, der_apply, gauge_apply, field_apply]
    rfl
  rw [a]
  exact g.paidBy (triangular fee) (fun j => Tri.var j)
    (fun j => (Tri.var (w := fee) j).lifted L (by change fee j < fee j + 2; omega))

lemma omitted_zero {h : Pairing M} (sym : ∀ i j, h i j = h j i)
    (hd : ∀ i, h 0 i = 0) (ht : tt h = 0) (hg : gauge h = 0) : h = 0 := by
  let F t i := gauge (field 0 t) i + D (t i : M)
  have e := field_read h sym hd
  rw [ht] at e
  have rh : Root F (rest h) := by
    intro i; simp [F, e, hg]
  have gz : gauge (0 : Pairing M) = 0 := by simpa using gauge_sub h h
  have rz : Root F 0 := by
    intro i; simp [F, field_zz, gz]
  have eq := Tri.unique (fun i => ⟨fee_nonneg i, fee_le i⟩) gauge_tri rh rz
  exact e.symm.trans (by rw [eq, field_zz])

end
end Null
end

/-!
# Extracting axial blocks

We now pass through the intermediate normal form (Rule) for the
shear problem and for auxiliary waves. In both cases the input
unknowns are q and t; output has components indexed like t and q.
In the shear problem q is the shear, t the four remaining components
in axial gauge. Output is the selected rows of Ricci variation.
For auxiliary waves t has no components.

The reduction uses only the clean and dirty membership results:
  * A gauge variable z equals −D t plus clean (in q,t).
  * Output rows are D z and the characteristic principal part
    on q, respectively, plus dirty (in q,t,z).

We make the latter equations clean by incorporating longitudinal
terms into shifted variables.
-/

section

@[expose] public section

/-- Shift precursor system with the output rows as operators.
`τ` is for the t rows; the inputs t have excesses `w i`. -/
structure Core (n : ℕ) (τ M : Type) extends SlotCosts n τ where
  z : (Fin n → M) → (τ → M) → τ → M
  out : (Fin n → M) → (τ → M) → Outputs n τ → M

variable {M τ : Type} {n : ℕ}

namespace Core

def readT (y : Slots n τ → M) : τ → M := y ∘ Sum.inl

variable (S : Core n τ M)

def board (q : Fin n → M) (y : Slots n τ → M) : Board (Fin n ⊕ Slots n τ) M :=
  ⟨S.inFee, Sum.elim q y⟩

def pi (α : Type) : Core n τ (α → M) where
  toSlotCosts := S.toSlotCosts
  z q t i p := S.z (fun j => q j p) (fun j => t j p) i
  out q t i p := S.out (fun j => q j p) (fun j => t j p) i

variable [AddCommGroup M] [Module Coef M] [Model M]

def val (q : Fin n → M) (t : τ → M) : Outputs n τ → M :=
  Sum.elim (S.z q t) fun i => L (q i) + L (q i)

def shifted (A : Outputs n τ → Fin n → Coef) (q : Fin n → M) (t : τ → M) (i) :=
  S.val q t i + dot (A i) q

def embed (A : Outputs n τ → Fin n → Coef) (q : Fin n → M) (t : τ → M) : Slots n τ → M :=
  Sum.elim t (S.shifted A q t)

variable [Fintype τ]

lemma plainQ (q y i) : Plain (S.board q y) 0 (q i) :=
  Plain.var (S.board q y) (.inl i)

lemma plainT (q y i) : Plain (S.board q y) (S.w i) (readT y i) :=
  Plain.var (S.board q y) (.inr (.inl i))

lemma plainOut (q y i) : Plain (S.board q y) (S.outFee i) (y (.inr i)) :=
  Plain.var (S.board q y) (.inr (.inr i))

structure Good : Prop where
  clean (q y i) : Clean (S.board q y) (S.w i) (S.z q (readT y) i + D (readT y i))
  dirty (q t i) : Dirty (S.board q (Sum.elim t (S.val q t))) q (S.outFee i)
    (S.out q t i - (D (S.val q t i) - Rule.lap q (.inr i)))

variable {S}

lemma top_clean (G : S.Good) {A} (ha : ∀ i, Slip (S.outFee i) (A i)) (q y i) :
    Clean (S.board q y) (S.w i)
      (D (readT y i) + S.shifted A q (readT y) (.inl i) - y (.inr (.inl i))) := by
  rw [shifted, ← add_assoc, add_comm (D _) (S.val ..)]
  exact ((G.clean q y i).add ((ha (.inl i)).plain (S.plainQ q y)).clean).sub
    (S.plainOut q y (.inl i)).clean

lemma rest_clean (G : S.Good) (q t) :
    ∃ A, (∀ i, Slip (S.outFee i) (A i)) ∧
      ∀ i, Clean (S.board q (S.embed A q t)) (S.outFee i)
        (D (S.shifted A q t i) - Rule.lap q (.inr i) - S.out q t i) := by
  choose A ha hc using fun i => (G.dirty q t i).shift (S.plainQ _ _)
  let y := S.embed A q t
  refine ⟨A, ha, fun i => ?_⟩
  rw [shifted, map_add, add_sub_right_comm, ← neg_sub,
    sub_add_eq_sub_sub]
  refine (hc i).neg.change ?_
  rintro (j | (j | j))
  · exact S.plainQ q y j
  · exact S.plainT q y j
  · have h := (S.plainOut q y j).sub ((ha j).plain (S.plainQ q y))
    change Plain _ _ (S.val q t j + _ - _) at h
    rw [add_sub_cancel_right] at h
    exact h

variable (S)

/-- Rule faithfully representing the operations; sample at q,y,t.

y is *all* slots: the t unknowns and the extra ones for the shifted
quantities. readT is projection, embed builds y from t. The top rows
are the D equations for the t unknowns; they must express *on the nose*
the correct shift constraint (a gauge row), to work backwards from a
solution of the Rule to a solution of the Core. Hence we sample these
at arbitrary y. Remaining rows must be right on consistency; we
sample at embed t. -/
structure Rows (R : Rule n τ) (A : Outputs n τ → Fin n → Coef)
    (q : Fin n → M) (y : Slots n τ → M) (t : τ → M) : Prop where
  slip (i) : R.slip i = A (.inr i)
  top (i) : (R.lower (.inl i)).run (Sum.elim q y) =
    D (readT y i) + S.shifted A q (readT y) (.inl i) - y (.inr (.inl i))
  rest (i) : (R.lower (.inr i)).run (Sum.elim q (S.embed A q t)) =
    D (S.shifted A q t i) - Rule.lap q (.inr i) - S.out q t i

variable {S}

lemma rows_one (G : S.Good) (q y t) : ∃ R A, S.Rows R A q y t := by
  obtain ⟨A, ha, h⟩ := rest_clean G q t
  choose r hr er using h
  choose s hs es using top_clean G ha q y
  let R := Rule.mk S.toSlotCosts (Sum.elim s r)
    (by rintro (i | i); exact hs i; exact hr i)
    (fun i => A (.inr i)) (fun i => (ha (.inr i)).tag)
  exact ⟨R, A, fun _ => rfl, fun i => (es i).symm, fun i => (er i).symm⟩

lemma Rows.point {α : Type} {R A} {q : Fin n → α → M} {y t}
    (h : (S.pi α).Rows R A q y t) (p) :
    S.Rows R A (fun i => q i p) (fun i => y i p) (fun i => t i p) := by
  have shift (u : τ → α → M) (i) :
      (S.pi α).shifted A q u i p = S.shifted A (fun i => q i p) (fun i => u i p) i := by
    rw [shifted, Pi.add_apply, dot_apply, shifted]
    cases i <;> rfl
  have emb (i) :
      (S.pi α).embed A q t i p = S.embed A (fun i => q i p) (fun i => t i p) i := by
    cases i
    · rfl
    · exact shift ..
  refine ⟨h.slip, fun i => ?_, fun i => ?_⟩
  · simpa only [Form.run_apply, Rule.elim_apply, Pi.sub_apply, Pi.add_apply, shift]
      using! congrFun (h.top i) p
  · simpa only [Form.run_apply, Rule.elim_apply, emb, Pi.sub_apply, D, der_apply, shift, Rule.lap_apply]
      using! congrFun (h.rest i) p

-- Obtain *one* Rule correct on all possible samples. This uses
-- rows_one *once*, in a model of families so there's one coordinate
-- per possible sample. Thus the clean/dirty calculus didn't have to
-- track invariance in the witnesses along the way (a reader could
-- nonetheless think of the Board as purely symbolic).

lemma rows_all (G : ∀ α, (S.pi α).Good) :
    ∃ R A, ∀ q y t, S.Rows R A q y t := by
  let α := (Fin n → M) × (Slots n τ → M) × (τ → M)
  obtain ⟨R, A, h⟩ := rows_one (G α)
    (fun i p => p.1 i) (fun i p => p.2.1 i) (fun i p => p.2.2 i)
  exact ⟨R, A, fun q y t => h.point (q, y, t)⟩

lemma Rows.endVal {R A q y t} (h : S.Rows R A q y t) (i) :
    R.endVal q i = S.shifted A q t (.inr i) := by
  rw [Rule.endVal, Rule.shift, h.slip]
  rfl

lemma Rows.solves {R A q t} (h : S.Rows R A q (S.embed A q t) t) :
    R.Solves q (S.out q t) (S.embed A q t) := by
  refine ⟨fun i => ?_, fun i => (h.endVal i).symm⟩
  cases i with
  | inl i =>
    rw [h.top]
    change D (t i) = 0 + (D (t i) + S.shifted A q t _ - S.shifted A q t _) + 0
    simp
  | inr i =>
    rw [h.rest]
    rw [← add_sub_assoc, add_sub_cancel]
    exact (sub_add_cancel _ _).symm

lemma Rows.out {R A q y} (h : S.Rows R A q y (readT y))
    {f} (sol : R.Solves q f y) : S.out q (readT y) = f := by
  have e (i) : y (.inr i) = S.shifted A q (readT y) i := by
    rcases i with i|i
    · have g := sol.1 (.inl i)
      rw [h.top] at g
      change D (readT y i) = 0 + _ + 0 at g
      rw [zero_add, add_zero, eq_sub_iff_add_eq, add_right_inj] at g
      exact g
    · exact (sol.2 i).trans (h.endVal i)
  have ey : S.embed A q (readT y) = y := by
    funext j
    cases j
    · rfl
    · exact (e _).symm
  funext i
  have r := h.rest i
  rw [ey] at r
  have g := sol.1 (.inr i)
  rw [e, r, ← add_sub_assoc, add_sub_cancel, sub_add_eq_add_sub,
    eq_sub_iff_add_eq, add_right_inj] at g
  exact g

end Core

namespace Pack

open Core
variable [AddCommGroup M] [Module Coef M] [Model M]
variable (P : Pack n τ) (q : Fin n → M) (f : Outputs n τ → M)

def Eqn : Prop := P.block.op (ops M) q = fun i => ev f (P.feed i)

def recover (i) := ev (Sum.elim q f) (P.read (.inl i))

end Pack

namespace Core

variable [AddCommGroup M] [Module Coef M] [Model M] [Fintype τ]

theorem pack {S : Core n τ M} (G : ∀ α, (S.pi α).Good) :
    ∃ P : Pack n τ, ∀ q t f, S.out q t = f ↔ P.Eqn q f ∧ t = P.recover q f := by
  obtain ⟨R, A, h⟩ := rows_all G
  obtain ⟨E, hE⟩ := Rule.eliminate M R
  refine ⟨E, fun q t f => ?_⟩
  constructor
  · rintro rfl
    obtain ⟨g, e⟩ := (hE ..).mp (h q _ t).solves
    exact ⟨funext g, congrArg readT (funext e)⟩
  · rintro ⟨g, rfl⟩
    exact (h q _ _).out ((hE q f _).mpr ⟨congrFun g, fun _ => rfl⟩)

end Core
end
end

/-! ## The two instances -/

@[expose] public section
variable {M : Type} [AddCommGroup M] [Module Coef M] [Model M]

open Core

namespace Null

/-- Selected rows. -/
def pick (h : Pairing M) : (I ⊕ Scr) → M := Sum.elim (row h) (tt h)

variable (M)

def core : Core 2 I M where
  w := fee
  bounds i := ⟨fee_nonneg i, fee_le i⟩
  z q t := gauge (field q t)
  out q t := pick (ric (field q t))

lemma good : (core M).Good := by
  constructor
  · intro q y i
    exact gauge_clean ((core M).plainQ q y) ((core M).plainT q y) i
  · intro q t
    let y := Sum.elim t ((core M).val q t)
    have hq := (core M).plainQ q y
    have ht : ∀ i, Plain ((core M).board q y) (1 + wt i) (t i) :=
      (core M).plainT q y
    have hz (i) : Plain ((core M).board q y) (1 + wt i) (gauge (field q t) i) :=
      (core M).plainOut q y (.inl i)
    rintro (i|i)
    · change Dirty _ _ _ (_ - (_ - 0))
      rw [sub_zero]
      exact row_dirty hq ht hz i
    · change Dirty _ _ _ (_ - (D (L (q i) + L (q i)) - _))
      rw [map_add]
      exact tt_dirty hq ht hz i

lemma core_pi (α : Type) : (core M).pi α = core (α → M) := by
  unfold Core.pi core
  refine congrArg₂ (Core.mk _) ?_ ?_
  · funext q t i p; simp only [gauge_apply, field_apply]
  · funext q t i p
    simp only [pick, Rule.elim_apply, row_apply, tt_apply, ric_apply, field_apply]

/-- The selected axial Einstein system reduces to the shear block. -/
theorem pack :
    ∃ P : Pack 2 I, ∀ q t f, pick (ric (field q t : Pairing M)) = f ↔
      P.Eqn q f ∧ t = P.recover q f :=
  Core.pack (S := core M) fun α => by rw [core_pi]; exact good _

end Null

namespace Aux

variable (M) {n : ℕ} (P : Aux (Fin n))

def core : Core n Empty M where
  w := Empty.elim
  bounds i := i.elim
  z _ _ := Empty.elim
  out q _ := Sum.elim Empty.elim (P.run q)

lemma good : (core M P).Good := by
  constructor
  · intro _ _ i; exact i.elim
  · rintro q t (i|i)
    · exact i.elim
    · change Dirty _ _ _ (_ - (D (L (q i) + L (q i)) - _))
      rw [map_add]
      exact P.dirty ((core M P).plainQ q _) i

lemma core_pi (α : Type) : (core M P).pi α = core (α → M) P := by
  unfold Core.pi core
  refine congrArg₂ (Core.mk _) ?_ ?_
  · funext _ _ i; exact i.elim
  · funext q t i p
    rcases i with i|i
    · exact i.elim
    · exact (P.run_apply q i p).symm

theorem pack : ∃ B : Pack n Empty, ∀ q (f : Fin n → M),
    P.run q = f ↔ B.Eqn q (Sum.elim Empty.elim f) := by
  obtain ⟨B, h⟩ := Core.pack (S := core M P) fun α => by rw [core_pi]; exact good ..
  refine ⟨B, fun q f => ?_⟩
  constructor
  · rintro rfl
    exact ((h q Empty.elim _).mp rfl).1
  · intro g
    have e := (h q _ _).mpr ⟨g, rfl⟩
    exact funext fun i => congrFun e (.inr i)

end Aux
end

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Axial.Model
