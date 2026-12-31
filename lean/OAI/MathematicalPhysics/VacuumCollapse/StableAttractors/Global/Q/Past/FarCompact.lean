module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDivide
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.Radiation
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.Schwarz.FarSchwarzState
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.DN.CharFace
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.CharRectangle
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.DN.Scale
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.DN.API
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Compact characteristic extensions

[V] Q4.4 and start of Q4.5. Work backwards on rectangles abutting
Scri. From a normalized collar, extend to u = −8 with pulses,
achieving a positive constant mass on [−8,−7]. This quiet interval
gives a seed for further extensions, here also solved on arbitrarily
long finite u intervals (with no control on breadth yet). Prepare
the scaled rectangle geometry and check the component match at
Scri needed to grow these solutions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.Past

set_option autoImplicit false

open scoped Accelerate FastAdditive

@[expose] public section
noncomputable section

open Set Filter Topology

open DN Radiation
open scoped Quaternion

/-! ## Past rectangles and normalized patches -/

def box (a b y : ℝ) : Set Plane := Icc a b ×ˢ Icc 0 y
def rect (a b y : ℝ) : Rect := ⟨b, a, 0, y⟩
def ray (b y : ℝ) := tube ({b} ×ˢ Icc 0 y)

variable {a b c d y z u : ℝ}

lemma rect_ok (hab : a < b) (hy : 0 < y) : (rect a b y).Ok := .inr ⟨hab, hy⟩

lemma region (hab : a < b) (hy : 0 < y) : (rect a b y).region = box a b y := by
  simp [rect, Rect.region, box, uIcc_of_ge hab.le, uIcc_of_le hy.le]

lemma onOut (hab : a < b) (hy : 0 < y) : tube (rect a b y).onOut = ray b y := by
  rw [Rect.onOut, region hab hy, ray]
  congr 1
  ext ⟨p, q⟩
  by_cases hp : p = b <;> simp [rect, box, hp, hab.le]

lemma onIn (hab : a < b) (hy : 0 < y) : tube (rect a b y).onIn = scriSeg a b := by
  rw [Rect.onIn, region hab hy, scriSeg]
  congr 1
  ext ⟨p, q⟩
  by_cases hq : q = 0 <;> simp [rect, box, hq, hy.le]

lemma corner (a b y) : tube {(rect a b y).corner} = scriSeg b b := by
  simp [rect, Rect.corner, scriSeg]

lemma box_mono (ha : c ≤ a) (hb : b ≤ d) (hy : y ≤ z) :
    box a b y ⊆ box c d z :=
  Set.prod_mono (Icc_subset_Icc ha hb) (Icc_subset_Icc_right hy)

lemma box_dense (hab : a < b) (hy : 0 < y) : box a b y ⊆ closure (interior (box a b y)) := by
  simp only [box, interior_prod_eq, closure_prod_eq, interior_Icc,
    closure_Ioo hab.ne, closure_Ioo hy.ne]
  exact Subset.rfl

lemma ray_mono (hy : y ≤ z) : ray b y ⊆ ray b z :=
  tube_mono (Set.prod_mono Subset.rfl (Icc_subset_Icc_right hy))

lemma seg_sub (hy : 0 < y) : scriSeg a b ⊆ tube (box a b y) :=
  tube_mono (Set.prod_mono Subset.rfl (singleton_subset_iff.mpr (left_mem_Icc.mpr hy.le)))

lemma corner_sub (hy : 0 < y) : scriSeg b b ⊆ ray b y := by
  simpa only [scriSeg, ray, Icc_self, box] using (seg_sub (a := b) (b := b) hy)

/-- Normalized past rectangle. -/
structure Patch (n : ℕ) (v : DN.Field) (a b y : ℝ) : Prop extends Sol n v (box a b y) where
  high : 2 ≤ n
  lt : a < b
  pos : 0 < y
  gauge {x} : x ∈ scriSeg a b → Gauge x.1.1 (v x)

variable {n m : ℕ} {v w : DN.Field} {x : Shell}

namespace Patch

variable (h : Patch n v a b y)
include h

lemma restrict (ha : a ≤ c) (hb : d ≤ b) (hy : z ≤ y) (hlt : c < d) (hp : 0 < z) :
    Patch n v c d z :=
  have hs := tube_mono (box_mono ha hb hy)
  ⟨⟨fun _ hx => h.smooth _ (hs hx), fun _ hx => h.perfect _ (hs hx)⟩,
    h.high, hlt, hp, fun hx => h.gauge (seg_mono ha hb hx)⟩

lemma lower (hm : 2 ≤ m) (hle : m ≤ n) : Patch m v a b y :=
  ⟨⟨fun _ hx => (h.smooth _ hx).of_le (by exact_mod_cast hle), h.perfect⟩,
    hm, h.lt, h.pos, h.gauge⟩

lemma reg1 (hx : x ∈ tube (box a b y)) : CAt 1 v x :=
  (h.smooth _ hx).of_le (by exact_mod_cast (show 1 ≤ n from le_trans (by decide) h.high))

lemma incoming : Incoming n v a b :=
  ⟨fun _ hx => h.smooth _ (seg_sub h.pos hx),
    fun hx => (h.perfect _ (seg_sub h.pos hx)).inc, h.gauge⟩

lemma cut (u) (hu : u ∈ Icc a b) : Cut v u :=
  ⟨fun hg => (h.incoming.reg _ (pt_mem hu hg)).of_le (by exact_mod_cast h.high),
    fun hg => h.perfect _ (seg_sub h.pos (pt_mem hu hg)),
    fun hg => h.gauge (pt_mem hu hg)⟩

lemma unique (h' : Patch m w a b y) (ho : EqOn v w (ray b y))
    (hi : ∀ x ∈ scriSeg a b, (v x).2 = (w x).2) :
    EqOn v w (tube (box a b y)) := by
  have hu := @DN.unique _ (rect_ok h.lt h.pos) v w
  rw [region h.lt h.pos, onOut h.lt h.pos, onIn h.lt h.pos] at hu
  exact hu (fun _ => h.reg1) (fun _ => h'.reg1)
    (fun _ hx => (h.perfect _ hx).sat) (fun _ hx => (h'.perfect _ hx).sat)
    (fun _ hx => congrArg Prod.fst (ho hx)) hi

lemma ray_subset : ray b y ⊆ tube (box a b y) :=
  tube_mono (Set.prod_mono (singleton_subset_iff.mpr (right_mem_Icc.mpr h.lt.le)) Subset.rfl)

/-- Incoming data + edge of an old patch as outgoing data. -/
lemma faces (hc : c < b) (hw : Incoming 1 w c b) (he : EqOn w v (scriSeg b b)) :
    Faces (rect c b y) v w := by
  constructor
  · rw [onOut hc h.pos]; exact fun _ hx => h.reg1 (h.ray_subset hx)
  · rw [onIn hc h.pos]; exact hw.reg
  · rw [onOut hc h.pos]; exact fun _ hx => (h.perfect _ (h.ray_subset hx)).out
  · rw [onIn hc h.pos]; exact fun _ => hw.inc
  · rw [corner]; exact he.symm
  · rw [corner]; exact fun _ hx => (h.perfect _ (h.ray_subset (corner_sub h.pos hx))).corner

private lemma grow (hc : c < b)
    (hm : 3 ≤ m) (hn : Char.order m ≤ n)
    (hw : Incoming (Char.order m) w c b) (he : EqOn w v (scriSeg b b)) :
    ∃ z, z ≤ y ∧ ∃ p, Patch m p c b z ∧ EqOn p v (ray b z) ∧
      EqOn p w (scriSeg c b) := by
  have hm₁ : 1 ≤ (Char.order m : ℕ∞) := by
    exact_mod_cast (show 1 ≤ Char.order m by unfold Char.order; omega)
  have hf := h.faces hc (hw.mono hm₁ le_rfl le_rfl) he
  obtain ⟨z, hz, p, _, hok, hd⟩ := exists_on_short_y (rect_ok hc h.pos) hf hm
    (by
      rw [onOut hc h.pos]
      exact fun _ hx => (h.smooth _ (h.ray_subset hx)).of_le (by exact_mod_cast hn))
    (by rw [onIn hc h.pos]; exact hw.reg)
  change z ∈ uIcc 0 y at hz
  rw [uIcc_of_le h.pos.le] at hz
  have hp : 0 < z := hok.elim (fun ho => (hc.asymm ho.1).elim) And.right
  change Development m (rect c b z) v w p at hd
  have hs := hd.toSol
  have ho := hd.onOut
  have hi := hd.onIn
  rw [region hc hp] at hs
  rw [onOut hc hp] at ho
  rw [onIn hc hp] at hi
  refine ⟨z, hz.2, p, ⟨hs, by omega, hc, hp, ?_⟩, ho, hi⟩
  intro x hx
  rw [hi hx]
  exact hw.gauge hx

end Patch

/-! ## The compact construction -/

/-- Quiet patch, the start for tail solutions. -/
structure Seed (v : DN.Field) (y M : ℝ) : Prop extends Patch 18000 v (-8) (-7) y where
  quiet : ∀ u ∈ Icc (-8) (-7), Quiet v M u

/-- Extend from collar via prescribed pulses. Once developed we have a quiet interval
at the past end; on `[c,b]` (slightly trimmed collar), agreement by uniqueness.
`M`: twice the mass. -/
theorem Patch.compact (h : Patch 45000 v a b y) (ha : -3 < a)
    (hac : a < c) (hcb : c < b) :
    ∃ M : ℝ, 0 < M ∧ ∃ z, z ≤ y ∧ ∃ p,
      Patch 18000 p (-8) b z ∧ Seed p z M ∧ EqOn p v (tube (box c b z)) := by
  obtain ⟨M, hM, w, hw, he, hq⟩ := radiate h.incoming ha hac hcb
  have hb : -7 < b := (by norm_num : (-7 : ℝ) < -3).trans (ha.trans h.lt)
  have hc : -8 < c := (by norm_num : (-8 : ℝ) < -3).trans (ha.trans hac)
  obtain ⟨z, hz, p, hp, ho, hi⟩ := h.grow (m := 18000)
    (hc.trans hcb) (by decide) (by decide)
    (hw.mono (by decide) le_rfl le_rfl) (he.mono (seg_mono hcb.le le_rfl))
  refine ⟨M, hM, z, hz, p, hp, ⟨hp.restrict le_rfl hb.le le_rfl (by norm_num) hp.pos,
    hq p hp.cut hi⟩, ?_⟩
  have he' := (hi.mono (seg_mono hc.le le_rfl)).trans he
  exact (hp.restrict hc.le le_rfl le_rfl hcb hp.pos).unique
    (h.restrict hac.le le_rfl hz hcb hp.pos) ho (fun _ hx => congrArg Prod.snd (he' hx))

/-- Tail attached to a seed v at u = −7. -/
structure Tail (v : DN.Field) (M : ℝ) (w : DN.Field) (a z : ℝ) : Prop
    extends Patch 4000 w a (-7) z where
  attach : EqOn w v (ray (-7) z)
  quiet : ∀ u ∈ Icc a (-7), Quiet w M u

variable {M : ℝ}

lemma Seed.tail (h : Seed v y M) : Tail v M v (-8) y :=
  ⟨h.lower (by decide) (by decide), fun _ _ => rfl, h.quiet⟩

lemma Tail.narrow (h : Tail v M w a z) (ha : a ≤ b) (hz : y ≤ z)
    (hb : b < -7) (hy : 0 < y) : Tail v M w b y :=
  ⟨h.restrict ha le_rfl hz hb hy, h.attach.mono (ray_mono hz),
    fun u hu => h.quiet u (Icc_subset_Icc_left ha hu)⟩

lemma seg_forall {P : Shell → Prop}
    (h : ∀ u ∈ Icc a b, ∀ g, ‖g‖ = 1 → P (pt u g)) :
    ∀ x ∈ scriSeg a b, P x := by
  rintro ⟨⟨u, y⟩, g⟩ ⟨⟨hu, hy⟩, hg⟩
  change y = 0 at hy
  subst y
  exact h u hu g hg

lemma Tail.shear_zero (h : Tail v M w a z) : ∀ x ∈ scriSeg a (-7), shear (w x) = 0 :=
  seg_forall (fun u hu _ => (h.quiet u hu).shear_zero)

lemma Seed.mk_tail (h : Seed v y M)
    (hw : Patch 4000 w a (-7) z) (he : EqOn w v (ray (-7) z))
    (hs : ∀ x ∈ scriSeg a (-7), shear (w x) = 0) :
    Tail v M w a z := by
  have hsil := silent_interval hw.lt hw.cut (fun u hu _ hg => hs _ (pt_mem hu hg))
  have hb := right_mem_Icc.mpr hw.lt.le
  refine ⟨hw, he, quiet_interval hsil hb ?_⟩
  intro g hg
  rw [(hsil _ hb).charge_eq hg, he (corner_sub hw.pos (pt_mem (by simp) hg))]
  exact (h.quiet _ (by norm_num)).rho hg

/-- Arbitrarily long tails by again extending incoming data (zero shear) and solving.
No width estimate; we'll use just the data on Scri, but now with all constraints known. -/
theorem Seed.long (h : Seed v y M) (ha : a ≤ -8) :
    ∃ w z, Tail v M w a z := by
  obtain ⟨q, hq, he, hs⟩ :=
    (h.incoming.mono (s := (9000 : ℕ∞) + 20) (by decide) le_rfl le_rfl).extend (k := 9000)
      (by decide) ha h.lt (fun _ _ => Spin.zero) h.tail.shear_zero
  obtain ⟨z, _, w, hw, ho, hi⟩ := h.grow (m := 4000)
    (ha.trans_lt h.lt) (by decide) (by decide) (hq.mono (by decide) le_rfl le_rfl)
    (he.mono (seg_mono h.lt.le le_rfl))
  refine ⟨w, z, h.mk_tail hw ho ?_⟩
  intro x hx
  rw [hi hx]
  exact hs x hx

/-! ## Comparison data on quiet rectangles -/

variable {g : ℍ[ℝ]}

/-- Project onto the Z-block d₁ component. -/
def dOne (s : State) : B
  | .d i a => if i = 0 then s.2 (.d 0 a) else 0
  | _ => 0

lemma part_dx (v : A) (i j) : v (.d i j) = part (dx v i) j := by
  fin_cases j <;> rfl

lemma part_dz (v : B) (i j) : v (.d i j) = part (dz v i) j := by
  fin_cases j <;> rfl

/-- Incoming data error relative to Schwarzschild: at Scri the whole Z block matches
except d₁, which is constant along u. -/
lemma Tail.in_data (h : Tail v M w a z) : ∀ x ∈ scriSeg a (-7),
    (w x).2 - (Schwarz.field M x).2 = dOne (v (pt (-7) x.2)) := by
  apply seg_forall
  intro u hu g hg
  have hf : (Schwarz.field M (pt u g)).2 = Schwarz.mkZ 0 1 (u / 2) (-M) := by
    simp [Schwarz.field, Schwarz.state, pt]
  have q := h.quiet u hu
  have gau := q.gauge hg
  rw [hf, sub_eq_iff_eq_add]
  funext i
  cases i <;> simp only [Pi.add_apply, dOne, Schwarz.mkZ, zero_add]
  case F => exact gau.F_eq
  case b => exact gau.b_eq _
  case E i j => exact gau.E_eq i j
  case chi i =>
    cases i
    · exact q.chi_eq hg 0 0
    · exact q.chi_eq hg 0 1
    · exact q.chi_eq hg 1 1
  case P => exact gau.P_eq _
  case d i j =>
    have he := dz1_const h.quiet hu (right_mem_Icc.mpr h.lt.le) hg
    rw [h.attach (corner_sub h.pos (pt_mem (u := -7) (by simp) hg))] at he
    have h2 : dz (w (pt u g)).2 1 = _ := q.d2 hg
    have h3 : dz (w (pt u g)).2 2 = _ := q.d3 hg
    have h4 : dz (w (pt u g)).2 3 = _ := q.d4 hg
    rw [part_dz (w (pt u g)).2]
    fin_cases i
    · simp [he, ← part_dz, show (pt u g).2 = g from rfl]
    · simp [h2, part]
    · simp [h3, part]
    · simp [h4, part]

/-- Any tails with a common seed agree on overlap. -/
theorem Tail.compat {t : DN.Field} (h : Tail v M w a y) (h' : Tail v M t b z)
    (hx : x ∈ tube (box a (-7) y)) (hx' : x ∈ tube (box b (-7) z)) :
    w x = t x := by
  have hlo := max_lt h.lt h'.lt
  have hpos := lt_min h.pos h'.pos
  have h₁ := h.narrow (le_max_left ..) (min_le_left ..) hlo hpos
  have h₂ := h'.narrow (le_max_right ..) (min_le_right ..) hlo hpos
  refine h₁.unique h₂.toPatch (h₁.attach.trans h₂.attach.symm) ?_ ?_
  · intro p hp
    exact sub_left_inj.mp ((h₁.in_data _ hp).trans (h₂.in_data _ hp).symm)
  · exact ⟨⟨⟨max_le hx.1.1.1 hx'.1.1.1, hx.1.1.2⟩, hx.1.2.1, le_min hx.1.2.2 hx'.1.2.2⟩, hx.2⟩

lemma p_nonneg (i : ix) : 0 ≤ i.p := by
  cases i <;> rw [ix.p] <;> omega

namespace Seed

variable (h : Seed v y M) (hg : ‖g‖ = 1)
include h hg

/-- Outgoing data match Schwarzschild at corner for all X components with p ≤ 1. -/
lemma corner_value (i : ix) (hi : i.p < 2) :
    (v (pt (-7) g)).1 i = (Schwarz.field M (pt (-7) g)).1 i := by
  have q := h.quiet (-7) (by norm_num)
  have hf : (Schwarz.field M (pt (-7) g)).1 =
      Schwarz.mkX (Schwarz.ll (M, -7, 0)) (1 / 2) (-M) := by
    simp [Schwarz.field, Schwarz.state, pt]
  rw [hf]
  cases i <;> rw [Schwarz.mkX]
  case sLL => rw [ix.p] at hi; exact (lt_irrefl _ hi).elim
  case sL => exact q.sL_zero hg _
  case ss i =>
    cases i
    · exact q.ss_eq hg 0 0
    · exact q.ss_eq hg 0 1
    · exact q.ss_eq hg 1 1
  case d i j =>
    rw [ix.p] at hi
    rw [part_dx (v _).1]
    rcases show i = 2 ∨ i = 3 by omega with rfl | rfl
    · simp [q.dx2 hg, part]
    · simp [q.dx3 hg, part]

/-- Also agreement of derivative at corner for p = 0 components. -/
lemma corner_dy (i : ix) (hi : i.p = 0) :
    HasDerivAt (fun t => (v ((-7, t), g)).1 i - (Schwarz.field M ((-7, t), g)).1 i) 0 0 := by
  have hx := seg_sub h.pos (pt_mem (show (-7 : ℝ) ∈ Icc (-8) (-7) by norm_num) hg)
  let s := dy v (pt (-7) g)
  have q := h.quiet (-7) (by norm_num)
  have dv : HasDerivAt (fun t => (v ((-7, t), g)).1 i) (s.1 i) 0 :=
    project_deriv (Xp i) (hasDerivAt_y (q.diff hg))
  suffices HasDerivAt (fun t => (Schwarz.field M ((-7, t), g)).1 i) (s.1 i) 0 from
    (dv.sub this).congr_deriv (sub_self _)
  cases i <;> rw [ix.p] at hi <;> try contradiction
  case ss j =>
    have ds : HasDerivAt (fun t => Schwarz.ss (M, -7, t)) ((-7) / 4 - M / 2) 0 :=
      (Schwarz.ok_scri M (-7)).y_ss.congr_deriv (by
        rw [Schwarz.invR_scri, Schwarz.H_scri, Schwarz.chi_scri]
        ring)
    cases j
    · exact ds.congr_deriv (q.dy_ss hg 0 0).symm
    · exact (hasDerivAt_const 0 (0 : ℝ)).congr_deriv (q.dy_ss hg 0 1).symm
    · exact ds.congr_deriv (q.dy_ss hg 1 1).symm
  case d i j =>
    have hs : agree s := (h.jet_agree (by decide) (box_dense h.lt h.pos) hx).2
    have hd : dx s.1 3 = 0 := (hs 2).trans (q.dy_d3 hg)
    obtain rfl : i = 3 := by omega
    rw [part_dx s.1, hd]
    simpa [part, Schwarz.field, Schwarz.state, Schwarz.mkX]
      using (hasDerivAt_const 0 (0 : ℝ))

end Seed

/-! ## Scaled rectangle -/

/-- Rectangle for PDE comparison. After undoing scaling, this gives
`[−RD, −7] × [0, R/D]`. -/
def chartRect (R D : ℝ) : Rect := rect (-R) (-7 / D) R

structure Window (R D : ℝ) : Prop where
  Rpos : 0 < R
  Dpos : 0 < D
  start : (-R) * D ≤ -8

variable {R D : ℝ}

namespace Window

variable (h : Window R D)
include h

lemma lt : (-R) * D < -7 := h.start.trans_lt (by norm_num)

lemma clt : -R < -7 / D := (lt_div_iff₀ h.Dpos).mpr h.lt

lemma pos : 0 < R / D := div_pos h.Rpos h.Dpos

lemma ok : (chartRect R D).Ok := rect_ok h.clt h.Rpos

lemma region_eq : (chartRect R D).region = box (-R) (-7 / D) R :=
  region h.clt h.Rpos

lemma subset : (chartRect R D).region ⊆ box (-R) 0 R := by
  rw [h.region_eq]
  exact box_mono le_rfl (div_nonpos_of_nonpos_of_nonneg (by norm_num) h.Dpos.le) le_rfl

lemma out_eq : tube (chartRect R D).onOut = ray (-7 / D) R := onOut h.clt h.Rpos

lemma in_eq : tube (chartRect R D).onIn = scriSeg (-R) (-7 / D) := onIn h.clt h.Rpos

lemma u_iff : D * u ∈ Icc ((-R) * D) (-7) ↔ u ∈ Icc (-R) (-7 / D) := by
  rw [mem_Icc, mem_Icc, mul_comm D, mul_le_mul_iff_left₀ h.Dpos, le_div_iff₀ h.Dpos]

lemma y_iff : y / D ∈ Icc 0 (R / D) ↔ y ∈ Icc 0 R := by
  rw [mem_Icc, mem_Icc, le_div_iff₀ h.Dpos, zero_mul, div_le_div_iff_of_pos_right h.Dpos]

lemma region_iff {p} : zoomPlane D p ∈ box ((-R) * D) (-7) (R / D) ↔
    p ∈ (chartRect R D).region := by
  rw [h.region_eq]
  exact and_congr h.u_iff h.y_iff

lemma out_iff : zoomShell D x ∈ ray (-7) (R / D) ↔ x ∈ tube (chartRect R D).onOut := by
  have hu : D * x.1.1 = -7 ↔ x.1.1 = -7 / D := by rw [eq_div_iff h.Dpos.ne', mul_comm]
  rw [h.out_eq]
  exact and_congr (and_congr hu h.y_iff) Iff.rfl

lemma in_iff : zoomShell D x ∈ scriSeg ((-R) * D) (-7) ↔
    x ∈ tube (chartRect R D).onIn := by
  have hy : x.1.2 / D = 0 ↔ x.1.2 = 0 := by rw [div_eq_zero_iff]; simp [h.Dpos.ne']
  rw [h.in_eq]
  exact and_congr (and_congr h.u_iff hy) Iff.rfl

lemma corner_mem (hx : x ∈ tube {(chartRect R D).corner}) :
    zoomShell D x ∈ scriSeg (-7) (-7) := by
  have he : (zoomShell D x).1 = (-7, 0) := by
    change zoomPlane D x.1 = _
    rw [show x.1 = (-7 / D, 0) from hx.1]
    simp [zoomPlane, mul_div_cancel₀ _ h.Dpos.ne']
  exact ⟨by rw [he]; exact ⟨⟨le_rfl, le_rfl⟩, rfl⟩, hx.2⟩

lemma faces (hv : Seed v y M) (hy : R / D ≤ y)
    (hw : Tail v M w ((-R) * D) z) :
    Faces (chartRect R D) (rescale D v) (rescale D w) := by
  have ho {x} (hx : x ∈ tube (chartRect R D).onOut) :
      zoomShell D x ∈ tube (box (-8) (-7) y) :=
    hv.ray_subset (ray_mono hy (h.out_iff.mpr hx))
  have hi {x} (hx : x ∈ tube (chartRect R D).onIn) :
      zoomShell D x ∈ tube (box ((-R) * D) (-7) z) :=
    seg_sub hw.pos (h.in_iff.mpr hx)
  refine ⟨fun _ hx => cAt_rescale (hv.reg1 (ho hx)), fun _ hx => cAt_rescale (hw.reg1 (hi hx)),
    fun _ hx => (hv.perfect _ (ho hx)).out.rescale h.Dpos (hv.reg1 (ho hx)),
    fun _ hx => (hw.perfect _ (hi hx)).inc.rescale h.Dpos (hw.reg1 (hi hx)),
    fun _ hx => congrArg (scale D) (hw.attach.symm (corner_sub hw.pos (h.corner_mem hx))),
    ?_⟩
  intro x hx
  have hx' : zoomShell D x ∈ tube (box (-8) (-7) y) :=
    hv.ray_subset (corner_sub hv.pos (h.corner_mem hx))
  exact (hv.perfect _ hx').corner.rescale h.Dpos (hv.reg1 hx')

/-- A scaled development gives a genuine tail. -/
lemma unscale (hv : Seed v y M) (hw : Tail v M w ((-R) * D) z) {p : DN.Field}
    (hp : Development 4000 (chartRect R D) (rescale D v) (rescale D w) p) :
    Tail v M (rescale D⁻¹ p) ((-R) * D) (R / D) := by
  have hm := mul_inv_cancel₀ h.Dpos.ne'
  have ez (x) : zoomShell D (zoomShell D⁻¹ x) = x := by rw [zoomShell_mul, hm, zoomShell_one]
  have er (v : DN.Field) : rescale D⁻¹ (rescale D v) = v := by
    rw [rescale_mul, mul_comm, hm, rescale_one]
  have em : MapsTo (zoomPlane D⁻¹) (box ((-R) * D) (-7) (R / D)) (chartRect R D).region := by
    intro x hx
    rwa [← h.region_iff, zoomPlane_mul, hm, zoomPlane_one]
  have ei : EqOn (rescale D⁻¹ p) w (scriSeg ((-R) * D) (-7)) := by
    rw [← er w]
    intro x hx
    exact congrArg (scale D⁻¹) (hp.onIn (by rwa [← h.in_iff, ez]))
  have eo : EqOn (rescale D⁻¹ p) v (ray (-7) (R / D)) := by
    rw [← er v]
    intro x hx
    exact congrArg (scale D⁻¹) (hp.onOut (by rwa [← h.out_iff, ez]))
  refine hv.mk_tail ⟨hp.toSol.rescale (inv_pos.mpr h.Dpos) (by decide) em,
    by decide, h.lt, h.pos, ?_⟩ eo ?_
  · intro x hx
    rw [ei hx]
    exact hw.gauge hx
  · intro x hx
    rw [ei hx]
    exact hw.shear_zero _ hx

end Window

/-! ## Quadratic smallness by smooth division -/

section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def quotient1 (f : ℝ × E → F) (p : ℝ × E) : F :=
  slopeAt f (0, p.2) (1, 0) p.1

variable {f : ℝ × E → F} {p : E}

lemma quotient1_reg [CompleteSpace F] {k : ℕ∞}
    (hf : CAt (k + 1) f (0, p)) : CAt k (quotient1 f) (0, p) :=
  contDiffAt_slopeAt (contDiffAt_const.prodMk contDiffAt_snd) contDiffAt_const
    contDiffAt_fst hf (by simpa using! hf)

lemma mul_quotient1 (hz : f (0, p) = 0) (s : ℝ) :
    s • quotient1 f (s, p) = f (s, p) := by
  simp [quotient1, smul_slopeAt, hz]

lemma mul_quotient2 (hz : f (0, p) = 0) (hf : DifferentiableAt ℝ f (0, p))
    (hd : HasDerivAt (fun t => f (t, p)) 0 0) (s : ℝ) :
    (s ^ 2) • quotient1 (quotient1 f) (s, p) = f (s, p) := by
  have hi : HasDerivAt (fun t : ℝ => (t, p)) (1, 0) 0 :=
    (hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const 0 p)
  have hq : quotient1 f (0, p) = 0 := (slopeAt_zero ..).trans
    ((hf.hasFDerivAt.comp_hasDerivAt 0 hi).unique hd)
  rw [pow_two, mul_smul, mul_quotient1 hq, mul_quotient1 hz]

end

/-- Quotient witnessing incoming match (`Window.in_scaled`), in fact independent of scale. -/
def inQ (v : DN.Field) (p : ℝ × Shell) : B := dOne (v (pt (-7) p.2.2))

def anchor (p : ℝ × Shell) : Shell := ((-7, p.2.1.2 * p.1), p.2.2)

def delta (v : DN.Field) (M : ℝ) (p : ℝ × Shell) : A :=
  (v (anchor p)).1 - (Schwarz.field M (anchor p)).1

/-- Outgoing discrepancy in scaled variables: λ = D⁻¹, other parameters `(u,y,g)`
(with u suppressed since face); `anchor` evaluates at `(−7, λ y, g)`. -/
def outDiff (v : DN.Field) (M : ℝ) (p : ℝ × Shell) : A :=
  fun i => p.1 ^ i.p.toNat * delta v M p i

/-- Quotient to witness outgoing match (`Window.out_scaled`). Divide twice by λ;
the representation `out_mul` need hold only for unit g, but we have ambient regularity. -/
def outQ (v : DN.Field) (M : ℝ) := quotient1 (quotient1 (outDiff v M))

lemma dOne_reg : ContDiff ℝ (⊤ : ℕ∞) dOne := by
  apply contDiff_pi.mpr
  intro i
  cases i <;> simp only [dOne] <;> try exact contDiff_const
  rename_i i j
  split_ifs
  · exact (Zp (.d 0 j)).contDiff
  · exact contDiff_const

namespace Seed

variable (h : Seed v y M) (hx : ‖x.2‖ = 1)
include h hx

lemma reg_corner : CAt 18000 v (pt (-7) x.2) :=
  h.incoming.reg _ (pt_mem (by norm_num) hx)

lemma reg_inQ : CAt 9000 (inQ v) (0, x) :=
  have hv := (h.reg_corner hx).of_le (show 9000 ≤ _ by decide)
  (dOne_reg.of_le (by decide)).contDiffAt.comp _
    (hv.comp (f := fun p : ℝ × Shell => pt (-7) p.2.2) (0, x)
      (contDiffAt_const.prodMk contDiffAt_snd.snd))

omit h hx in
lemma anchor0 : anchor (0, x) = pt (-7) x.2 := by simp [anchor, pt]

lemma reg_delta : CAt 18000 (delta v M) (0, x) := by
  have hv : CAt 18000 v (anchor (0, x)) := by rw [anchor0]; exact h.reg_corner hx
  have hs : CAt 18000 (Schwarz.field M) (anchor (0, x)) := by
    rw [anchor0]
    exact (Schwarz.reg_field (Schwarz.ok_scri M (-7))).of_le (by decide)
  have ha : CAt 18000 anchor (0, x) := by unfold CAt anchor; fun_prop
  exact (hv.comp _ ha).fst.sub (hs.comp _ ha).fst

lemma reg_outDiff : CAt 18000 (outDiff v M) (0, x) :=
  contDiffAt_pi.mpr fun i =>
    (contDiffAt_fst.pow _).mul (contDiffAt_pi.mp (h.reg_delta hx) i)

lemma reg_outQ : CAt 9000 (outQ v M) (0, x) :=
  quotient1_reg (quotient1_reg ((h.reg_outDiff hx).of_le (by decide)))

lemma delta_zero (i : ix) (hi : i.p < 2) : delta v M (0, x) i = 0 := by
  rw [delta, anchor0, Pi.sub_apply, h.corner_value hx i hi, sub_self]

lemma outDiff_zero : outDiff v M (0, x) = 0 := by
  funext i
  change 0 ^ i.p.toNat * delta v M (0, x) i = 0
  by_cases hi : i.p < 2
  · rw [h.delta_zero hx i hi, mul_zero]
  · rw [zero_pow (by omega), zero_mul]

lemma outDiff_deriv : HasDerivAt (fun t => outDiff v M (t, x)) 0 0 := by
  apply hasDerivAt_pi.mpr
  intro i
  change HasDerivAt (fun t => t ^ i.p.toNat * delta v M (t, x) i) 0 0
  have hp := p_nonneg i
  by_cases h0 : i.p = 0
  · simp only [h0, Int.toNat_zero, pow_zero, one_mul]
    have hd := h.corner_dy hx i h0
    have dt := (hasDerivAt_id' (0 : ℝ)).const_mul x.1.2
    exact (hd.comp_of_eq 0 dt (mul_zero _).symm).congr_deriv (zero_mul _)
  have hr := (contDiffAt_pi.mp (h.reg_delta hx) i).differentiableAt (by decide)
  have hd : DifferentiableAt ℝ (fun t => delta v M (t, x) i) 0 :=
    hr.comp (f := fun t => (t, x)) 0 (by fun_prop)
  refine ((hasDerivAt_pow i.p.toNat (0 : ℝ)).mul hd.hasDerivAt).congr_deriv ?_
  by_cases hi : i.p < 2
  · simp [zero_pow (by omega : i.p.toNat ≠ 0), h.delta_zero hx i hi]
  · simp [zero_pow (by omega : i.p.toNat ≠ 0), zero_pow (by omega : i.p.toNat - 1 ≠ 0)]

lemma out_mul (s : ℝ) : (s ^ 2) • outQ v M (s, x) = outDiff v M (s, x) :=
  mul_quotient2 (h.outDiff_zero hx) ((h.reg_outDiff hx).differentiableAt (by decide))
    (h.outDiff_deriv hx) s

end Seed

lemma Window.in_scaled (h : Window R D) (hw : Tail v M w ((-R) * D) z)
    (hx : x ∈ tube (chartRect R D).onIn) :
    (rescale D w x).2 - (Schwarz.field (M / D) x).2 =
      (D⁻¹) ^ 2 • inQ v (D⁻¹, x) := by
  unfold inQ
  rw [← Schwarz.rescale_field h.Dpos.ne']
  funext i
  simp only [rescale, scale, Pi.sub_apply, ← mul_sub, Pi.smul_apply, smul_eq_mul]
  have he : _ = dOne (v (pt (-7) x.2)) i := congrFun (hw.in_data _ (h.in_iff.mpr hx)) i
  rw [Pi.sub_apply] at he
  rw [he]
  cases i <;> simp only [dOne, mul_zero]
  case d i j =>
    split_ifs with hi
    · subst i
      rw [show iz.p (.d 0 j) = 2 from rfl, zpow_neg, inv_pow]
      rfl
    · simp

lemma Window.out_scaled (h : Window R D) (hv : Seed v y M)
    (hx : x ∈ tube (chartRect R D).onOut) :
    (rescale D v x).1 - (Schwarz.field (M / D) x).1 =
      (D⁻¹) ^ 2 • outQ v M (D⁻¹, x) := by
  have ha : anchor (D⁻¹, x) = zoomShell D x := by
    have hu := (h.out_iff.mpr hx).1.1
    exact Prod.ext (Prod.ext (Eq.symm hu) (div_eq_mul_inv x.1.2 D).symm) rfl
  rw [← Schwarz.rescale_field h.Dpos.ne', hv.out_mul hx.2]
  funext i
  simp only [outDiff, delta, ha, rescale, scale, Pi.sub_apply, ← mul_sub]
  rw [zpow_neg, inv_pow, ← zpow_natCast, Int.toNat_of_nonneg (p_nonneg i)]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.Past
