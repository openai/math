module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.StdScale
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Global.Packing
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Mask.Axis
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WW.Offset
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Maps
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Seam.Switch


/-!
## Scaled placement on the active axes

A plain high address uses ordinary poles and smooth seams (and *no* legs
in the twist); log-cutoffs. Our seams will be negative, on at most one
edge. In `Address.place`, we use the arc rectangle ("cell") as the new
center; thus widths are exactly homogeneous. The cell side is rational
as needed later for rational placement comparison.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public noncomputable section

namespace BSD.P4.Motion

open P2 hiding Cell
open P3.Global P3.Mask

variable {d : Type}

abbrev Plain (d : Type) := Twist d Pole Seam

def arc (q : Cell d) (i : d) : Arc where
  l := q.lo i
  r := q.hi i
  nonneg := q.lo_nonneg i
  lt := q.lo_lt i
  le_one := q.hi_le i

@[simp] lemma arc_l (q : Cell d) (i) : (arc q i).l = q.lo i := rfl
@[simp] lemma arc_r (q : Cell d) (i) : (arc q i).r = q.hi i := rfl

lemma arc_width (b : ℝ) (q : Cell d) (i) :
    ((arc q i).pole b).width = q.side * b := by
  simp [Arc.pole, dy, Cell.hi]
  ring

def hub (b : ℝ) : Plain d := Twist.rectangle fun _ => b • Pole.H

def podium (b : ℝ) (q : Cell d) : Plain d :=
  Twist.rectangle fun i => (arc q i).pole b

def plant (b : ℝ) (q : Cell d) (D : Plain d) : Plain d :=
  podium b q + q.side • (D - hub b)

lemma podium_le {b : ℝ} (hb : 0 ≤ b) (q : Cell d) : podium b q ≤ hub b :=
  Twist.rectangle_mono (fun _ => Arc.pole_le_ref _ hb)

variable (b : ℝ) (q : Cell d)

@[simp] lemma plant_hub : plant b q (hub b) = podium b q := by simp [plant]

lemma plant_mono : Monotone (plant b q) := by
  intro D E h
  exact add_le_add le_rfl (smul_le_smul_of_nonneg_left (sub_le_sub_right h _) q.side_pos.le)

lemma plant_add (D E : Plain d) : plant b q (D + E) = plant b q D + q.side • E := by
  simp [plant, smul_add, smul_sub]; abel

lemma plant_sub (D E : Plain d) : plant b q (D - E) = plant b q D - q.side • E := by
  simp [plant, smul_sub]; abel

lemma plant_pole (D : Plain d) (i) :
    (plant b q D).pole i = (arc q i).pole b + q.side • (D.pole i - b • Pole.H) := rfl

@[simp] lemma plant_seam (D : Plain d) : (plant b q D).seam = q.side • D.seam := by
  simp [plant, podium, hub]

lemma plant_width [Finite d] (D : Plain d) (i) :
    (plant b q D).width i = q.side * D.width i := by
  simp [plant, podium, hub, Twist.width_smul, arc_width]
  ring

/-- Seam footprint: at most a single negative edge. -/
structure Sparse (s : SeamTuple d Seam) : Prop where
  nonpos : s ≤ 0
  shape : s = 0 ∨ ∃ i j E, s = SeamTuple.pair i j E

@[simp] lemma Sparse.zero : Sparse (0 : SeamTuple d Seam) := ⟨le_rfl, .inl rfl⟩

lemma Sparse.pair (i j : d) {E : Seam} (h : 0 ≤ E) :
    Sparse (- SeamTuple.pair i j E) :=
  ⟨neg_nonpos.mpr (SeamTuple.pair_nonneg _ _ h), .inr ⟨_, _, _, (SeamTuple.pair_neg ..).symm⟩⟩

lemma Sparse.scale {s : SeamTuple d Seam} (h : Sparse s) {a : ℝ} (ha : 0 ≤ a) :
    Sparse (a • s) := by
  refine ⟨smul_nonpos_of_nonneg_of_nonpos ha h.nonpos, ?_⟩
  rcases h.shape with rfl | ⟨_, _, _, rfl⟩
  · exact .inl (smul_zero _)
  · exact .inr ⟨_, _, _, (SeamTuple.pair_smul ..).symm⟩

/-- Physical address before or after scaling. -/
@[ext]
structure Address (d : Type) where
  w : Wrd d
  D : Plain d

namespace Address

variable (x : Address d) (k : Letter → ℝ)

def lower (P : Plain d) : Address d := ⟨x.w, x.D - P⟩

@[instance_reducible]
def place : Address d := ⟨x.w.shift (Real.log q.side), plant b q x.D⟩

@[simp] lemma w_place : (x.place b q).w = x.w.shift (Real.log q.side) := rfl
@[simp] lemma D_place : (x.place b q).D = plant b q x.D := rfl

lemma lower_place (P : Plain d) :
    (x.lower P).place b q = (x.place b q).lower (q.side • P) := by
  simp [place, lower, plant_sub]

def net : d → ℝ := x.D.width - x.w.margin k

lemma net_place [Finite d] (i) :
    (x.place b q).net k i = q.side * x.net k i := by
  simp [net, plant_width, WW.margin_shift, Real.exp_log q.side_pos, mul_sub]

structure Room (k : Letter → ℝ) (x : Address d) : Prop where
  sparse : Sparse x.D.seam
  fits : ∃ b, x.D.seam.Fits Set.univ b ∧ ∀ i, b i < x.net k i

variable {x k}

lemma Room.wide (h : x.Room k) : x.D.WideWith (x.w.margin k) := by
  obtain ⟨_, h₁, h₂⟩ := h.fits
  exact h₁.mono fun i _ => (h₂ i).le

lemma Room.rect (h : x.D.seam = 0) (hpos : ∀ i, x.w.margin k i < x.D.width i) :
    x.Room k :=
  ⟨h ▸ Sparse.zero, 0, h ▸ SeamTuple.Fits.zero, fun i => sub_pos.mpr (hpos i)⟩

lemma Room.place [Finite d] (h : x.Room k) : (x.place b q).Room k where
  sparse := by
    rw [D_place, plant_seam]
    exact h.sparse.scale q.side_pos.le
  fits := by
    rw [D_place, plant_seam]
    obtain ⟨_, h₁, h₂⟩ := h.fits
    exact ⟨_, h₁.smul_real q.side_pos.le, fun i =>
      (mul_lt_mul_of_pos_left (h₂ i) q.side_pos).trans_eq (net_place ..).symm⟩

end Address

open Filter Topology

/-- Perturbations use a *common* cushion below all source twists, measured
relative to the unscaled center. This is useful to transport operations on a
common single edge or pin: all secondary perturbations on a slot at the same
cell can be recognized as the original diagram at a smaller scale followed
by a common translation of twists. -/
structure Pillow (d : Type) where
  L : Plain d
  nonpos : L ≤ 0
  sparse : Sparse L.seam

def cost (b : ℝ) : Plain d := Twist.rectangle fun _ => b • (Pole.H + dy)

lemma cost_nonneg {b : ℝ} (h : 0 ≤ b) : 0 ≤ (cost b : Plain d) :=
  Twist.rectangle_nonneg (fun _ => smul_nonneg h (add_nonneg Pole.H_nonneg dy_nonneg))

namespace Pillow

def shrink (t : ℝ) : ℝ := 1 - 4 * t
def fat (t : ℝ) : ℝ := 1 + 4 * t

def jump (t : ℝ) (a : Letter) : ℝ := Real.log (if a.neg then fat t else shrink t)

@[simp] lemma shrink_zero : shrink 0 = 1 := by simp [shrink]
@[simp] lemma fat_zero : fat 0 = 1 := by simp [fat]
@[simp] lemma jump_zero : jump 0 = 0 := funext fun _ => by simp [jump]

@[fun_prop] lemma continuous_shrink : Continuous shrink := by unfold shrink; fun_prop
@[fun_prop] lemma continuous_fat : Continuous fat := by unfold fat; fun_prop

lemma jump_tends (a : Letter) : Tendsto (jump · a) (𝓝 0) (𝓝 0) := by
  unfold jump
  cases h : a.neg
  · simpa [h] using ((continuous_shrink.tendsto 0).log (by simp))
  · simpa [h] using ((continuous_fat.tendsto 0).log (by simp))

variable (p : Pillow d)

/-- Appropriate pillow for this source twist. -/
structure Fits (D : Plain d) : Prop where
  le : p.L ≤ D - hub b
  shape : D.seam = 0 ∨ D.seam = p.L.seam

@[instance_reducible]
def press (x : Address d) (t : ℝ) : Address d where
  w := x.w.offset (jump t)
  D := hub b + shrink t • (x.D - hub b) + (6 * t) • p.L - t • cost b

variable (x : Address d) (k : Letter → ℝ)

@[simp] lemma press_zero : p.press b x 0 = x := by simp [press, add_sub_cancel]

lemma press_lower (P : Plain d) (t) :
    p.press b (x.lower P) t = (p.press b x t).lower (shrink t • P) := by
  simp [press, Address.lower, smul_sub]; abel

lemma press_seam (t) :
    (p.press b x t).D.seam = shrink t • x.D.seam + (6 * t) • p.L.seam := by
  simp [press, hub, cost]

lemma continuous_width [Finite d] (i) :
    Continuous fun t => (p.press b x t).D.width i := by
  simp only [press, Twist.width_sub, Twist.width_add, Pi.sub_apply, Pi.add_apply, Twist.width_smul]
  fun_prop

lemma offset_tends (w : Wrd d) (i) :
    Tendsto (fun t => (w.offset (jump t)).margin k i) (𝓝 0) (𝓝 (w.margin k i)) := by
  induction w with
  | base => exact tendsto_const_nhds
  | mul x y hx hy => exact hx.add hy
  | ins a j c =>
    simp only [WW.offset_ins, WW.margin_ins]
    split
    · simpa using ((jump_tends a).const_add c).rexp.const_mul (k a)
    · exact tendsto_const_nhds

lemma press_tends [Finite d] (i) :
    Tendsto (fun t => (p.press b x t).net k i) (𝓝 0) (𝓝 (x.net k i)) :=
  (show Tendsto _ _ (𝓝 (x.D.width i)) by
    simpa using (continuous_width b p x i).tendsto 0).sub (offset_tends k x.w i)

open scoped Classical in
def radius (x : Address d) (t : ℝ) :=
  if x.D.seam = 0 then 6 * t else shrink t + 6 * t

lemma continuous_radius : Continuous (radius x) := by
  unfold radius
  by_cases h : x.D.seam = 0
  · simp only [h, ↓reduceIte]; fun_prop
  · simp only [h, ↓reduceIte]; fun_prop

lemma radius_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ radius x t := by
  unfold radius shrink; split <;> linarith

variable {b p x k}

lemma Fits.seam_radius (hp : p.Fits b x.D) (t : ℝ) :
    (p.press b x t).D.seam = radius x t • p.L.seam := by
  rw [press_seam]
  unfold radius
  split
  · rename_i h; simp [h]
  · rename_i h; rw [hp.shape.resolve_left h, add_smul]

/-- Small charges suffice when opening a fresh edge. Otherwise reuse
the original allowances scaled. -/
lemma Fits.eventually_room [Finite d] (hp : p.Fits b x.D) (hx : x.Room k) :
    ∀ᶠ t in 𝓝[>] 0, (p.press b x t).Room k := by
  obtain ⟨c, hc, cl⟩ := hx.fits
  have : ∃ e, p.L.seam.Fits Set.univ e ∧ ∀ i, radius x 0 * e i < x.net k i := by
    by_cases h : x.D.seam = 0
    · obtain ⟨_, he⟩ := p.L.seam.exists_fits
      exact ⟨_, he, fun i => by simpa [radius, h] using
        (hc.nonneg (Set.mem_univ i)).trans_lt (cl i)⟩
    · rw [hp.shape.resolve_left h] at hc
      exact ⟨_, hc, by simpa [radius, h]⟩
  obtain ⟨e, he, h₀⟩ := this
  have lt : ∀ᶠ t in 𝓝 0, ∀ i, radius x t * e i < (p.press b x t).net k i :=
    eventually_all.mpr fun i =>
      (((continuous_radius x).tendsto 0).mul tendsto_const_nhds).eventually_lt
        (press_tends b p x k i) (h₀ i)
  filter_upwards [lt.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
    with t ht (pos : 0 < t)
  constructor
  · rw [hp.seam_radius t]
    exact p.sparse.scale (radius_nonneg x pos.le)
  · rw [hp.seam_radius t]
    exact ⟨_, he.smul_real (radius_nonneg x pos.le), ht⟩

lemma exists_fits (b : ℝ) {s : SeamTuple d Seam} (hs : Sparse s)
    {A : Set (Plain d)} (hA : A.Finite) (h : ∀ D ∈ A, D.seam = 0 ∨ D.seam = s) :
    ∃ p : Pillow d, ∀ D ∈ A, p.Fits b D := by
  obtain ⟨u, hu⟩ := ((hA.image fun D => (D - hub b).pole).insert 0).bddBelow
  refine ⟨⟨⟨u, s⟩, ⟨hu (Set.mem_insert ..), hs.nonpos⟩, hs⟩, fun D hD => ?_⟩
  have hh := h D hD
  refine ⟨⟨hu (.inr ⟨D, hD, rfl⟩), ?_⟩, hh⟩
  simpa [hub] using (show s ≤ D.seam from hh.elim
    (fun he => hs.nonpos.trans_eq he.symm)
    (fun he => he.ge))

lemma exists_one (b : ℝ) (hx : x.Room k) : ∃ p, Pillow.Fits b p x.D := by
  simpa using exists_fits b hx.sparse (A := {x.D}) (by simp) (by simp)

lemma exists_slot (b : ℝ) {P : Plain d} (hs : Sparse (-P.seam))
    {D E : Plain d} (hD : D.seam = 0) (hE : E.seam = 0) :
    ∃ p : Pillow d, p.Fits b D ∧ p.Fits b E ∧ p.Fits b (D - P) ∧ p.Fits b (E - P) := by
  simpa using exists_fits b hs (A := {D, E, D - P, E - P}) (by simp) (by simp [hD, hE])

lemma word_rescale (p : Pillow d) (b : ℝ)
    (plus : x.w.All (fun a _ => a.neg = false))
    {u q : Cell d} {t : ℝ} (pos : 0 < shrink t) (hu : u.side = q.side * shrink t) :
    ((p.press b x t).place b q).w = (x.place b u).w := by
  simp only [Address.w_place, press, WW.shift_eq_offset, WW.offset_offset, hu,
    Real.log_mul q.side_pos.ne' pos.ne']
  refine WW.offset_congr (plus.imp fun a _ h => ?_)
  simp [jump, h, add_comm]

lemma diff_rescale (p : Pillow d) (b : ℝ) (x y : Address d)
    {u q : Cell d} {t : ℝ} (hu : u.side = q.side * shrink t) :
    ((p.press b y t).place b q).D - ((p.press b x t).place b q).D =
      (y.place b u).D - (x.place b u).D := by
  simp only [Address.D_place, plant, press, hu, mul_smul, smul_add, smul_sub]
  abel

end Pillow

end BSD.P4.Motion

end

/-!
## Display geometry with active and spectator axes

Finite sets always in applications. On active axes we apply a common homothety
to all displayed offsets (including seams), frequencies and legs. The active
base rectangle has the corresponding scaled width. Spectator widths are arbitrary.
-/

@[expose] public noncomputable section

open BSD.SharedCat BSD.P2

namespace BSD.P4.Motion

variable {d : Type}

structure Desk (d : Type) where
  A : Set d
  b : ℝ
  k : Letter → ℝ
  tate : ℝ

namespace Desk

open LegTwist

variable (S : Desk d)
-- Keep uniform structure assumptions throughout this part of the API.

/-- An increment or twist offset supported on the active axes. -/
def Focus (D : TT d) : Prop :=
  ∀ i ∉ S.A, D.twist.pole i = 0 ∧ (∀ j, D.twist.seam i j = 0) ∧ D.leg i = 0

/-- A top offset (slot, before lowering any cut). -/
structure Top (D : TT d) : Prop where
  focus : S.Focus D
  seam : D.twist.seam = 0
  leg : D.leg = 0

@[simp] lemma focus_zero : S.Focus 0 := by simp [Focus]
@[simp] lemma top_zero : S.Top 0 := ⟨by simp, rfl, rfl⟩

lemma top_rectangle {p : d → Pole} (hp : ∀ i ∉ S.A, p i = 0) :
    S.Top (rectangle p) :=
  ⟨fun i h => ⟨hp i h, fun _ => rfl, rfl⟩, rfl, rfl⟩

variable {S} {D E : TT d}

lemma Focus.add (h : S.Focus D) (k : S.Focus E) : S.Focus (D + E) := by
  intro i hi
  obtain ⟨a, b, c⟩ := h i hi
  obtain ⟨u, v, w⟩ := k i hi
  simp [a, b, c, u, v, w]

lemma Focus.neg (h : S.Focus D) : S.Focus (-D) := by
  intro i hi
  obtain ⟨a, b, c⟩ := h i hi
  simp [a, b, c]

lemma Focus.sub (h : S.Focus D) (k : S.Focus E) : S.Focus (D - E) :=
  sub_eq_add_neg D E ▸ h.add k.neg

lemma Top.add (h : S.Top D) (k : S.Top E) : S.Top (D + E) :=
  ⟨h.focus.add k.focus, by simp [h.seam, k.seam], by simp [h.leg, k.leg]⟩

variable (S)

def tax (w : Wrd d) (D : TT d) (i : d) :=
  w.margin S.k i + S.tate * (D.leg i).fee

lemma tax_plain (w : Wrd d) (h : D.leg = 0) : S.tax w D = w.margin S.k := by
  funext i; simp [tax, h]

/-- Sufficient displayed strict allowance on the active axes only. -/
def Clear (w : Wrd d) (D : TT d) : Prop :=
  ∃ e, D.twist.seam.Fits S.A e ∧ ∀ i ∈ S.A,
    e i < S.b + D.twist.width i - S.tax w D i

/-- A single sample: homothety on active axes, plus spectator. -/
structure Scale where
  s : ℝ
  pos : 0 < s
  base : d → Pole
  active : ∀ i ∈ S.A, (base i).width = s * S.b
  spectator : ∀ i ∉ S.A, 0 ≤ (base i).width

namespace Scale

variable {S}
variable (r : S.Scale)

@[instance_reducible]
def dilation : TT d →+o TT d where
  toFun x := ⟨r.s • x.twist, Leg.shift (Real.log r.s) ∘ x.leg⟩
  map_zero' := LegTwist.ext (smul_zero _) (funext fun _ => map_zero _)
  map_add' _ _ := LegTwist.ext (smul_add ..) (funext fun _ => map_add _ _ _)
  monotone' := fun _ _ h =>
    ⟨smul_le_smul_of_nonneg_left h.1 r.pos.le, fun i => (Leg.shift _).monotone' (h.2 i)⟩

@[instance_reducible]
def posn : TMap (TT d) (TT d) where
  toFun D := rectangle r.base + r.dilation D
  lin := r.dilation
  add _ _ := by rw [map_add, add_assoc]

@[simp] lemma lin : r.posn.lin = r.dilation := rfl

@[simp] lemma plain_dil (T : Plain d) :
    r.dilation (plain T) = plain (r.s • T) :=
  LegTwist.ext rfl (funext fun _ => map_zero _)

@[simp] lemma unary_dil (i : d) (p : Pole) :
    r.dilation (unary i p) = unary i (r.s • p) := by
  rw [unary_eq_plain, unary_eq_plain, plain_dil, Twist.unary_smul]

@[simp] lemma rect_dil (p : d → Pole) :
    r.dilation (rectangle p) = rectangle (r.s • p) := by
  rw [rectangle_eq_plain, rectangle_eq_plain, plain_dil, Twist.rectangle_smul]

@[simp] lemma pair_dil (i j : d) (p : Seam) :
    r.dilation (pair i j p) = pair i j (r.s • p) := by
  rw [pair_eq_plain, pair_eq_plain, plain_dil, Twist.pair_smul]

@[simp] lemma oneLeg_dil (i : d) (L : Leg) :
    r.dilation (oneLeg i L) = oneLeg i (Leg.shift (Real.log r.s) L) := by
  refine LegTwist.ext (smul_zero _) (funext fun j => ?_)
  change Leg.shift _ ((oneLeg (P := Pole) (S := Seam) i L).leg j) = _
  by_cases h : j = i <;> simp [h]

abbrev word (w : Wrd d) := w.shift (Real.log r.s)

variable (D)

lemma posn_def : r.posn D = rectangle r.base + r.dilation D := rfl
lemma rect_posn (p : d → Pole) :
    r.posn (rectangle p) = rectangle (r.base + r.s • p) := by
  simp [posn_def]

lemma twist : (r.posn D).twist = Twist.rectangle r.base + r.s • D.twist := rfl

lemma leg (i) : (r.posn D).leg i = Leg.shift (Real.log r.s) (D.leg i) :=
  zero_add _

lemma seam : (r.posn D).twist.seam = r.s • D.twist.seam := by simp [twist]

lemma width [Finite d] (i) :
    (r.posn D).twist.width i = (r.base i).width + r.s * D.twist.width i := by
  simp [twist, Twist.width_smul]

lemma tax_eq (w : Wrd d) (i) :
    S.tax (r.word w) (r.posn D) i = r.s * S.tax w D i := by
  simp [word, tax, WW.margin_shift, leg, Leg.fee_shift, Real.exp_log r.pos]
  ring

variable {D} [Finite d]

lemma passive_width (hf : S.Focus D) {i} (hi : i ∉ S.A) :
    (r.posn D).twist.width i = (r.base i).width := by
  obtain ⟨h, k, _⟩ := hf i hi
  rw [width]
  simp [Twist.width, h, k, SeamTuple.offset]

variable {w : Wrd d}

omit [Finite d] in
lemma passive_tax [Finite d] {w : Wrd d}
    (hf : S.Focus D) (hw : w.axes ⊆ S.A) {i} (hi : i ∉ S.A) :
    S.tax (r.word w) (r.posn D) i = 0 := by
  rw [tax_eq]
  simp [tax, (hf i hi).2.2, w.margin_of_notMem S.k i (mt (@hw i) hi)]

omit [Finite d] in
lemma passive_seam [Finite d]
    (hf : S.Focus D) {i} (hi : i ∉ S.A) (j) :
    (r.posn D).twist.seam i j = 0 := by
  simp [seam, (hf i hi).2.1]

lemma wide (hf : S.Focus D) (hw : w.axes ⊆ S.A) (h : S.Clear w D) :
    (r.posn D).twist.WideWith (S.tax (r.word w) (r.posn D)) := by
  obtain ⟨e, he, le⟩ := h
  apply SeamTuple.Fits.enlarge_of_zero _ (Set.subset_univ S.A)
  · intro i _ j hj
    rw [← SeamTuple.symm, passive_seam _ hf hj.2, map_zero]
  · intro i hi
    rw [Pi.sub_apply, passive_width _ hf hi.2, passive_tax _ hf hw hi.2, sub_zero]
    exact r.spectator i hi.2
  · rw [seam]
    apply (he.smul_real r.pos.le).mono
    intro i hi
    rw [Pi.sub_apply, width, r.active i hi, tax_eq, ← mul_add, ← mul_sub]
    exact mul_le_mul_of_nonneg_left (le i hi).le r.pos.le

end Scale

variable {S}

def home (S : Desk d) (D : TT d) : Plain d := hub S.b + D.twist

@[simp] lemma home_seam : (S.home D).seam = D.twist.seam := by simp [home, hub]

lemma Clear.room [Finite d] (hall : S.A = Set.univ)
    {w v : Wrd d} (h : S.Clear w D) (shape : Sparse D.twist.seam)
    (hv : v.margin S.k ≤ S.tax w D) :
    Address.Room S.k ⟨v, S.home D⟩ := by
  obtain ⟨e, he, le⟩ := h
  rw [hall] at he le
  refine ⟨(home_seam).symm ▸ shape, e, by simpa, fun i => ?_⟩
  refine (le i trivial).trans_le (sub_le_sub ?_ (hv i))
  simp [home, hub]

/-! ### Partial ray bumps (active axes only) -/

open SharedCat
open scoped Classical

abbrev raysAll (d : Type) : RayData d ℝ (TT d) :=
  LegTwist.rays ((atlas Pole).rays d Seam) _

def rays (S : Desk d) : RayData d ℝ (TT d) where
  ray i b := if i ∈ S.A then (raysAll d).ray i b else 0

lemma rayAll_eq (i : d) (b : Bool) (x : ℝ) :
    (raysAll d).ray i b x = LegTwist.unary i ((atlas Pole).ray b x) := rfl

lemma Scale.rays (r : S.Scale) : r.posn.Rays S.rays (raysAll d) := by
  intro i x y
  by_cases hi : i ∈ S.A
  · have eq (b : Bool) (x : Cut ℝ) : r.posn.cut (S.rays.rayCut i b x) =
        (raysAll d).rayCut i b ⟨r.s * x, mul_nonneg r.pos.le x.2⟩ := by
      refine Subtype.ext ?_
      change r.dilation (S.rays.ray i b x) = (raysAll d).ray i b (r.s * x)
      simp only [Desk.rays, _root_.ite_eq_left hi, rayAll_eq, r.unary_dil]
      exact congrArg _ (mul_smul ..).symm
    exact ⟨i, _, _, eq _ x, eq _ y⟩
  · have eq (b : Bool) (x : Cut ℝ) : r.posn.cut (S.rays.rayCut i b x) =
        (raysAll d).rayCut i b 0 := by
      refine Subtype.ext ?_
      change r.dilation (S.rays.ray i b x) = (raysAll d).ray i b 0
      simp [Desk.rays, hi]
    exact ⟨i, _, _, eq _ x, eq _ y⟩

lemma top_unary {i} (hi : i ∈ S.A) (p : Pole) : S.Top (unary i p) := by
  refine ⟨fun j hj => ?_, rfl, rfl⟩
  have : j ≠ i := by rintro rfl; contradiction
  simp [this]

variable (S) [Fintype d] (c : Chart d)

lemma top_bump (t : ℝ) : S.Top (S.rays.bump c t) := by
  rw [RayData.bump_eq]
  refine Finset.sum_induction _ _ (fun _ _ => Top.add) S.top_zero fun i _ =>
    Finset.sum_induction _ _ (fun _ _ => Top.add) S.top_zero fun b _ => ?_
  by_cases h : i ∈ S.A
  · simp only [rays, _root_.ite_eq_left h, rayAll_eq, top_unary h]
  · simp [rays, h]

lemma bump_width {i} (hi : i ∈ S.A) {t : ℝ} (ht : 0 ≤ t) :
    t ≤ (S.rays.bump c t).twist.width i := by
  obtain ⟨b, hb⟩ := (c i).2
  have e : t = (S.rays.ray i b t).twist.width i := by
    simp only [rays, _root_.ite_eq_left hi, rayAll_eq]
    simp
  refine e.le.trans (Twist.width_mono (show (S.rays.ray i b t) ≤ S.rays.bump c t from ?_).1 i)
  rw [RayData.bump_eq]
  refine le_trans ?_ (Finset.single_le_sum
    (fun _ _ => Finset.sum_nonneg fun _ _ => map_nonneg _ ht) (Finset.mem_univ i))
  exact Finset.single_le_sum (fun _ _ => map_nonneg _ ht) (by simpa)

open Filter

lemma eventually_clear (w : Wrd d) (D : TT d) :
    ∀ᶠ t in atTop, S.Clear w (D + S.rays.bump c t) := by
  obtain ⟨e, he⟩ := D.twist.seam.exists_fits
  have : ∀ᶠ t in atTop, ∀ i, e i + S.tax w D i - (S.b + D.twist.width i) < t :=
    eventually_all.mpr fun _ => eventually_gt_atTop _
  filter_upwards [this, eventually_ge_atTop 0] with t ht ht0
  have top := S.top_bump c t
  refine ⟨e, ?_, fun i hi => ?_⟩
  · simpa [top.seam] using he.subset (Set.subset_univ S.A)
  have h := (ht i).trans_le (S.bump_width c hi ht0)
  rw [twist_add, Twist.width_add, Pi.add_apply,
    show S.tax w (D + S.rays.bump c t) i = S.tax w D i by simp [tax, top.leg]]
  linarith

/-! ### Footprints -/

def Voice (w : Wrd d) : Prop :=
  (∃ a, w = WW.base a) ∨ ∃ V i, i ∈ S.A ∧ ∃ c, w = Wrd.ins (.plus V) i c

structure Tooth (p : Cut (TT d)) : Prop where
  focus : S.Focus p
  plain : p.val.leg = 0
  sparse : Sparse (-p.val.twist.seam)

def Notch (p : Cut (TT d)) : Prop :=
  S.Tooth p ∨ ∃ i, i ∈ S.A ∧ ∃ l : Leg, 0 ≤ l ∧ p.val = oneLeg i l

variable {S}
omit [Fintype d]

@[simp] lemma voice_base [Fintype d] (a) : S.Voice (WW.base a) := .inl ⟨_, rfl⟩
@[simp] lemma voice_one [Fintype d] : S.Voice 1 := voice_base _
lemma voice_ins [Fintype d] {i : d}
    (hi : i ∈ S.A) (V c) : S.Voice (Wrd.ins (.plus V) i c) :=
  .inr ⟨_, _, hi, _, rfl⟩

lemma Voice.active [Fintype d] {w} (h : S.Voice w) : w.axes ⊆ S.A := by
  rcases h with ⟨_, rfl⟩|⟨_, _, _, _, rfl⟩ <;> simp [*]

lemma Voice.plus [Fintype d] {w} (h : S.Voice w) : w.All (fun a _ => a.neg = false) := by
  rcases h with ⟨_, rfl⟩|⟨_, _, _, _, rfl⟩ <;> simp

lemma Tooth.top [Fintype d] {p : Cut (TT d)} (h : S.Top p) : S.Tooth p :=
  ⟨h.focus, h.leg, by simp [h.seam]⟩

lemma Tooth.edge [Fintype d] {i j : d}
    (hi : i ∈ S.A) (hj : j ∈ S.A) (p : Cut Seam) :
    S.Tooth (edgeCut i j p) := by
  refine ⟨fun k hk => ⟨rfl, fun l => ?_, rfl⟩, rfl, Sparse.pair i j p.2⟩
  have h : k ≠ i := fun e => hk (e ▸ hi)
  have g : k ≠ j := fun e => hk (e ▸ hj)
  simp [SeamTuple.pair, h, g]

lemma Tooth.pin [Fintype d] {i : d}
    (hi : i ∈ S.A) (p : Cut Pole) : S.Tooth (pinCut i p) :=
  Tooth.top (top_unary hi _)

lemma Tooth.notch [Fintype d] {p} (h : S.Tooth p) : S.Notch p := .inl h

lemma Notch.focus [Fintype d] {p} (h : S.Notch p) : S.Focus p := by
  rcases h with g|⟨i, hi, _, _, e⟩
  · exact g.focus
  · rw [e]
    intro j hj
    have : j ≠ i := fun e => hj (e ▸ hi)
    simp [this]

end Desk
end BSD.P4.Motion

end
end OAI.NumberTheory.BirchSwinnertonDyer
