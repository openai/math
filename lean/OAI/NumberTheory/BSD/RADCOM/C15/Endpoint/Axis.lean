module
public import OAI.NumberTheory.BSD.RADCOM.C15.Endpoint.Patch
public import OAI.NumberTheory.BSD.RADCOM.LitMult.API
import OAI.NumberTheory.BSD.RADCOM.EC.Coord.Mono
import OAI.NumberTheory.BSD.RADCOM.EC.Width.Pad
import OAI.NumberTheory.BSD.RADCOM.EC.Width.Basic
import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Basic
import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Standard
import OAI.NumberTheory.BSD.RADCOM.EC.Metric.Theta
import OAI.NumberTheory.BSD.RADCOM.EC.Ell.Const

/-!
# Axis patch at fixed cost

Work on degree `4*k`, removing a common X factor of degree `2*k`
after discarding terms which vanish on a tube.
Build the split using scaled monomials of the resulting degree;
the finite-place cost then stays bounded, by the sharp
monomial coefficient bound.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C15.Endpoint.Axis
open Filter LitMult Curve AG Space

variable (E : Curve) (k : ℕ)

abbrev H (n : ℕ) := n • E.theta KB

def scale : KB := (normScale E : KB) ^ (2*k)

def head (p : Pole (4*k)) : (E.X KB).Fn :=
  if k ≤ xp p then
    scale E k • (E.sx KB ^ (xp p - k) * E.sy KB ^ yp p * E.sz KB ^ (4*k - p.val))
  else 0

def take (s : (E.X KB).Fn) : (E.X KB).Fn :=
  ∑ p : Pole (4*k), (E.monoFrame (4*k)).coord s p • head E k p

def V : (E.X KB).Fn := (scale E k)⁻¹ • E.sx KB ^ k

lemma V_mem : V E k ∈ (H E (2*k)).sects := by
  rw [V, H, mul_nsmul]
  exact Submodule.smul_of_tower_mem _ _ (Line.pow_mem (E.sx_mem KB) k)

lemma scale_ne : scale E k ≠ 0 :=
  pow_ne_zero _ (Nat.cast_ne_zero.mpr (normScale_pos E).ne')

lemma head_over (F : NF) (p) : (head E k p).Over F := by
  unfold head
  split
  · exact (((E.over_sx.pow _).mul (E.over_sy.pow _)).mul (E.over_sz.pow _)).smul
      (pow_mem (natCast_mem _ _) _)
  · exact .zero

lemma head_eval {R : LR KB} {P : E.X KB R} (h : P.z ^ k = 0) (p) :
    head E k p P * V E k P = E.mono KB p P := by
  unfold head V
  split
  next hp =>
    rw [← Fn.mul_apply, smul_mul_smul_comm, mul_inv_cancel₀ (scale_ne E k), one_smul,
      mul_right_comm, mul_right_comm (_ ^ (_ - _)), ← pow_add, Nat.sub_add_cancel hp]
    rfl
  next hp =>
    have e : k ≤ 4*k - p.val := by
      have := xp_yp p.ne_one
      have := yp_le p
      omega
    rw [Fn.zero_apply, zero_mul, mono_apply, pow_eq_zero_of_le e h, mul_zero]

variable {s : (E.X KB).Fn}

lemma take_over {F : NF} (hm : s ∈ (H E (4*k)).sects) (h : s.Over F) :
    (take E k s).Over F :=
  .sum fun p _ => (head_over E k F p).smul (E.monoFrame_coord_mem hm h p)

lemma split {R : LR KB} {P : E.X KB R} (hm : s ∈ (H E (4*k)).sects) (h : P.z ^ k = 0) :
    s P = take E k s P * V E k P := by
  conv => lhs; rw [← E.sum_monoFrame_coord hm]
  rw [take, Fn.sum_apply, Fn.sum_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Fn.smul_apply, Fn.smul_apply, smul_mul_assoc, head_eval E k h]

/-! ## Estimates -/

section
variable [Arithmetic]

lemma nice_coord (d : Coord) :
    (d.deg • E.theta KB).Nice
      ((normScale E : KB) ^ d.deg • d.num E KB) (pencilCost E) := by
  rw [← labelCost_basic E true, ← Coord.un_zero]
  exact Coord.nice_un ..

lemma head_nice (p) :
    (H E (2*k)).Nice (head E k p) (↑(2*k) * pencilCost E) := by
  unfold head
  split
  swap; exact .zero
  rename_i hp
  have e : 2*(xp p - k) + 3*yp p + (4*k - p.val) = 2*k := by
    have := xp_yp p.ne_one
    have := p.le
    omega
  have wz : wallCost E ≤ pencilCost E := by
    unfold pencilCost; linarith only [wallCost_nonneg E]
  have h := (((nice_coord E .X).pow (xp p - k)).mul
      ((nice_coord E .Y).pow (yp p))).mul (((nice_theta E).mono wz).pow (4*k - p.val))
  simp only [Coord.deg_X, Coord.deg_Y, LitMult.theta, smul_pow,
    ← pow_mul, smul_mul_smul_comm, ← pow_add, ← mul_nsmul,
    ← add_nsmul, e, ← add_mul] at h
  refine h.mono (mul_le_mul_of_nonneg_right ?_ (pencilCost_nonneg E))
  exact_mod_cast (show xp p - k + yp p + (4*k - p.val) ≤ 2*k by omega)

lemma take_mem : take E k s ∈ (H E (2*k)).sects :=
  Submodule.sum_mem _ fun p _ => Submodule.smul_of_tower_mem _ _ (head_nice E k p).mem

lemma take_le : ∃ c : ℝ, ∀ k {s : (E.X KB).Fn},
    s ∈ (H E (4*k)).sects →
    ∀ {r} (v : Abs r) {m}, (H E (4*k)).LE v s (kCost r m) →
    (H E (2*k)).LE v (take E k s)
      (kCost r (m*2) * archLoss r (Real.exp (c * k))) := by
  obtain ⟨C,-,hc⟩ := monoFrame_inf E
  refine ⟨4 + (C*4 + 2*pencilCost E), ?_⟩
  intro k s hm r v m hb
  have coeff (p : Pole (4*k)) :
      v.abs ((E.monoFrame (4*k)).coord s p) ≤
        kCost r (m*2) * archLoss r (Real.exp (C * ↑(4*k))) := by
    rw [kCost_mul]
    cases r with
    | none =>
      rw [archLoss_none]
      exact (hc hm hb p).trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right
        (kCost_nonneg ..) (one_le_kCost _ (by decide))) (Real.exp_pos _).le)
    | some q =>
      simpa [v.kCost_eq, div_eq_mul_inv] using monoFrame_fin E v hm hb p
  have term p := ((head_nice E k p).le v).smul (coeff p)
  have hr := Line.LE.sum (term 0).nonneg (fun p (_ : p ∈ Finset.univ) => term p)
  rw [mul_assoc (kCost ..), mul_left_comm, ← archLoss_mul, ← archLoss_mul] at hr
  refine hr.mono (mul_le_mul_of_nonneg_left (archLoss_mono _ ?_) (kCost_nonneg ..))
  rw [← Real.exp_add, Finset.card_univ, Pole.card]
  have hn : (↑(max (4*k) 1) : ℝ) ≤ Real.exp (↑(4*k)) :=
    ((by exact_mod_cast (show max (4*k) 1 ≤ 4*k+1 by omega)) : _ ≤ (↑(4*k) : ℝ) + 1).trans
      (Real.add_one_le_exp _)
  refine (mul_le_mul_of_nonneg_right hn (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  push_cast
  ring

end

/-! ## Axis transport -/

open CategoryTheory

def p : E.world ⟶ E.X KB := E.axis KB color 0

def q : E.X KB ⟶ E.world :=
  vary (F := fun i => ((color i).curve E).X KB) 0 0

lemma pq : q E ≫ p E = 𝟙 _ :=
  Hom.ext _ _ fun x => vary_same (F := fun i => ((color i).curve E).X KB) 0 0 x

lemma p_add : (p E).Additive := axis_additive ..

lemma p_over (F) : (p E).Over F := E.over_axis color 0

lemma projE_zero : E.projE 0 = p E := E.axisAt_self KB color 0

abbrev L (n) := (H E n).pull (p E)

lemma roundTrip {t : E.world.Fn} (hm : t ∈ (L E k).sects) :
    (p E).comap ((q E).comap t) = t :=
  Line.split_comap (p_add E) (pq E) hm

lemma q_mem {t : E.world.Fn} (hm : t ∈ (L E k).sects) :
    (q E).comap t ∈ (H E k).sects := by
  have := (L E k).comap_mem (q E) hm
  rwa [L, ← Line.pull_comp, pq, Line.pull_id] at this

lemma q_over {t : E.world.Fn} (hm : t ∈ (L E k).sects) {F} (ho : t.Over F) :
    ((q E).comap t).Over F := by
  intro σ hσ
  have h := congrArg (E.world.twist σ) (roundTrip E k hm)
  rw [twist_comap, p_over E F σ hσ, ho σ hσ] at h
  have := congrArg (q E).comap h
  rwa [← comp_comap, pq, id_comap] at this

lemma p_le {r} {v : Abs r} {b} (h : (H E k).LE v s b) :
    (L E k).LE v ((p E).comap s) b := by
  intro x
  rw [(E.theta_canonical.nsmul k).size_pull (p_add E)]
  exact h _

lemma q_le {t : E.world.Fn} {r} {v : Abs r} {b} (h : (L E k).LE v t b) :
    (H E k).LE v ((q E).comap t) b := by
  intro x
  have hx := h ((q E) x)
  rw [Line.size, (E.theta_canonical.nsmul k).gauge_pull (p_add E), ← comp_apply, pq] at hx
  exact hx

variable (a : ℕ)

abbrev d (D : ℕ) := 4*a*D^2

lemma center_std : (center a).Standard True color :=
  (HMat.Standard.diagId _).nsmul _

lemma line (D) : E.dLine D (center a) = L E (2*d a D) := by
  unfold center depth d dLine
  rw [← mul_nsmul, show 8*a*D^2 = 2*(4*a*D^2) by ring,
    E.wLine_nsmul (HMat.Standard.diagId _), wLine, width_diagId_singleton,
    L, H, Line.pull_nsmul]
  rfl

lemma dbl_line (D) : E.dLine D (dbl (center a)) = L E (4*d a D) := by
  rw [dbl, E.dLine_add ((center_std a).nsmul _), line, L,
    ← Line.pull_add, H, ← add_nsmul, ← add_mul]

def shrink (t : LitMult E) : LitMult E :=
  fun D => (p E).comap (take E (d a D) ((q E).comap (t D)))

/-! ## The patch -/

lemma fixed [Arithmetic] :
    ∃ C, ∀ t : LitMult E, LitMult.Good (dbl (center a)) t 0 →
      LitMult.Good (center a) (shrink E a t) C := by
  obtain ⟨c,h⟩ := take_le E
  refine ⟨c * (4*a), fun t g => ?_⟩
  refine ⟨(center_std a).integral.coeff, ?_, ?_, ?_⟩
  · refine .of_forall fun D => ?_
    rw [line]
    exact (H E _).comap_mem _ (take_mem E _)
  · obtain ⟨F,hF⟩ := g.over
    refine ⟨F, ?_⟩
    filter_upwards [hF, g.mem] with D ho hm
    rw [dbl_line] at hm
    exact (take_over E _ (q_mem E _ hm) (q_over E _ hm ho)).comap (p_over E F)
  · obtain ⟨m,hm,hb⟩ := g.bound
    refine ⟨m*2, by positivity, ?_⟩
    filter_upwards [hb, g.mem] with D hb ht
    intro r v
    rw [dbl_line] at ht
    specialize hb v
    rw [dbl_line, zero_mul, Real.exp_zero, archLoss_one, mul_one] at hb
    rw [line, mul_assoc c, show (4*(a:ℝ))*D^2 = d a D by simp only [d]; push_cast; rfl]
    exact p_le E _ (h _ (q_mem E _ ht) v (q_le E _ hb))

lemma pencil (T : Tower) [T.Laws] :
    ∃ φ : Bool → T.A, T.Pencil (dbl (center a)) (φ false) (φ true) := by
  have h := (Tower.sx_pencil (T := T) 0).pow (depth a)
  rw [two_nsmul, smul_add] at h
  exact ⟨fun b => bif b then (T.sz 0 ^ 2)^depth a else T.sx 0 ^ depth a, h⟩

public theorem axisPatch [Arithmetic] [Tower.BaseMultAPI] :
    AxisPatch where
  axis T := by
    intro _ _ _ a _
    obtain ⟨φ, pen⟩ := pencil a T
    have mem : ∀ i, φ i ∈ T.H (dbl (center a))
      | false => pen.left
      | true => pen.right
    let t i := rep T (center a) (φ i)
    obtain ⟨C,h⟩ := fixed T.E a
    refine ⟨C, ⟨⟨φ, pen, fun i => shrink T.E a (t i),
      fun i => h _ (T.good_baseMult pen.allowed (mem i)), ?_⟩⟩⟩
    refine .of_forall fun D => ⟨(p T.E).comap (V T.E (d a D)), ?_, ?_⟩
    · rw [line]
      exact (H T.E _).comap_mem _ (V_mem T.E _)
    intro i R w hw
    rw [Tube, projE_zero] at hw
    have hm : t i D ∈ (L T.E (4*d a D)).sects := by
      rw [← dbl_line]; exact T.levelSection_mem ..
    change t i D w = _
    conv => lhs; rw [← roundTrip T.E _ hm]
    exact split T.E _ (q_mem T.E _ hm) hw

end OAI.NumberTheory.BSD.RADCOM.C15.Endpoint.Axis
