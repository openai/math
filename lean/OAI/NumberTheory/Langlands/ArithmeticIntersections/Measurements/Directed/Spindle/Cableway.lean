module
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ScalePlace
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Twist
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PairTwist
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.GoodAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle.Spring
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TwistAway
import OAI.NumberTheory.Langlands.Ribbon.Tie.Wet
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ScaleShift
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.CutOps
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Win
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TwistDegree

/-! Budget transfer in the scaling-down passage.
`Towed`: pair an old twist D at growth rate n, to a twist upstairs;
preserves degree, split at place bridges. For the latter, reduce
Away to testing a single incidence arrow for epicity in all windows.
The pairing exists whenever D has some effective upper bound.
Used for pricing hypotheses and also to supply the
generic motor, see `Spring.stream`. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle
open scoped Ac
open Arith

variable {R : Arith} (r : {x : ℝ // 0 < x})

def scaledForm (D : R.UnitForm) : (R.scale r).UnitForm := D.scale r

set_option backward.isDefEq.respectTransparency.types false in
theorem knot_vadd (D : R.UnitForm) {P : R.G} (L : Form P) :
    (D +ᵥ L).scale r = scaledForm r D +ᵥ L.scale r := by
  rw [Form.vadd_def, Form.scale_reframe, Form.scale_tensor]
  rfl

theorem knot_add (D E : R.UnitForm) :
    (D + E).scale r = scaledForm r D + scaledForm r E :=
  knot_vadd r D E

def knot : R.Twist →+ (R.scale r).Twist where
  toFun D := {
    form := scaledForm r D.form
    anti := scaledForm r D.anti
    cancel := by rw [← knot_add, D.cancel]; rfl }
  map_zero' := rfl
  map_add' D E := Twist.ext (knot_add ..)

variable {D : R.Twist} {A B : R.Bundle} {v : R.Place}

theorem knot_nonneg (d : 0 ≤ D) : 0 ≤ knot r D :=
  (Form.scale_le_scale r 0 D.form).mpr d

theorem knot_deg (D : R.Twist) : (knot r D).deg = r * D.deg :=
  Form.scale_deg ..

theorem knot_path (v : R.Place) (a) :
    knot r (v.twist a) = (v.scale r).twist (r * a) :=
  Twist.ext ((v.scales_scale r).path a).symm

private theorem knot_form (B : R.Bundle) (D : R.Twist) :
    ((B.twist D).scale r).form = ((B.scale r).twist (knot r D)).form := by
  rw [Bundle.form_scale, Bundle.form_twist, Bundle.form_twist, knot_vadd]
  rfl

theorem knot_budget {f} (hf : A.Budget B f D) :
    (A.scale r).Budget (B.scale r) f (knot r D) := by
  erw [Bundle.Budget, ← Bundle.integral_form, ← knot_form, Bundle.integral_form]
  exact hf

private theorem knot_grow (A : R.Bundle) (d : 0 ≤ D) :
    let X := (A.twist D).scale r
    let Y := (A.scale r).twist (knot r D)
    ∃ i : IsoA X.obj Y.obj, (A.scale r).grow (knot_nonneg r d) = A.grow d ≫ₐ i.hom := by
  intro X Y
  let e : IsoA X.gen Y.gen := .refl _
  have E : X.form = Y.form := knot_form ..
  have h : X.Integral Y e.hom := by
    rw [← Bundle.integral_form, ← E]; exact Form.integral_aid _
  have k : Y.Integral X e.inv := by
    rw [← Bundle.integral_form, ← E]; exact Form.integral_aid _
  refine ⟨h.liftIso k, (A.scale r).map_injective Y ?_⟩
  erw [show (A.scale r).map Y _ = _ from (A.scale r).map_grow _,
    (A.scale r).map_seq X, Bundle.Integral.map_liftIso_hom]
  change _ = A.map (A.twist D) _ ≫ₐ aid _
  rw [Bundle.map_grow]
  change aid A.gen = aid A.gen ≫ₐ aid A.gen
  simp

private theorem reduce_knot_iso {X Y : R.C} {f : Mor X Y}
    (hf : ∀ a b, ((v.reduce a b).map f).IsIso) (a b : ℝ) :
    (((v.scale r).reduce a b).map f).IsIso := by
  let s := v.scales_scale r
  have h (t : ℝ) : r * (t / r) = t := mul_div_cancel₀ _ r.2.ne'
  apply Mor.IsIso.of_seq_right _ (s.reduceIso (h a) (h b) X).hom_isIso
  rw [s.reduce_nat (h a) (h b) f]
  exact (hf ..).seq (IsoA.hom_isIso _)

theorem knot_away (d : D.Away v) : (knot r D).Away (v.scale r) := by
  have t := d.nonneg
  apply Twist.away_of_unit_grow (knot_nonneg r t)
  obtain ⟨i, E⟩ := knot_grow r R.unit t
  intro a b
  erw [E, AF.map_seq]
  exact (reduce_knot_iso r (d.iso _) ..).seq (AF.map_isIso _ i.hom_isIso)

theorem knot_split {a} (d : D.Split v a) :
    (knot r D).Split (v.scale r) (r * a) := by
  obtain ⟨E, F, e, f, h⟩ := d
  exact ⟨_, _, knot_away r e, knot_away r f, by rw [← knot_path, ← map_add, ← map_add, h]⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle

end
end

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle
open scoped Ac
open Arith Filter

variable {I : Type} {U : UFrame I} {R : I → Arith} {S : Arith} {p : Passage U R S}
  {v : ∀ i, (R i).Place} {w : S.Place}
  {D : ∀ i, (R i).Twist} {E : S.Twist} {A B : ∀ i, (R i).Bundle} {X Y : S.Bundle}
  {a : Bridge p A X} {b : Bridge p B Y}

theorem reaches_of_gen {f g} (m : a.GenMor b f g)
    (f' : ∀ i, Mor (A i).obj (B i).obj) (g' : Mor X.obj Y.obj)
    (hf : ∀ᶠ i in U.f, (A i).map (B i) (f' i) = f i)
    (hg : X.map Y g' = g) :
    a.mor b f' = g' := by
  apply X.map_injective Y
  rw [hg]
  exact ((a.GenMor_mor b f').congr hf).unique m

open Passage.PairTwistRules

theorem pier_nonneg [p.PairTwistRules] (e : p.PairTwist D E) (d : ∀ i, 0 ≤ D i) :
    0 ≤ E :=
  mono zero e (Eventually.of_forall d)

theorem pier_away [GoodModelAPI] [p.PairTwistRules] (br : PlaceBridge p v w)
    (e : p.PairTwist D E) (d : ∀ i, (D i).Away (v i)) : E.Away w := by
  let h i := (d i).nonneg
  let k := pier_nonneg e h
  obtain ⟨b, m⟩ := e
  rw [Twist.away_iff_inc_epic k]
  intro x y
  rw [Mor.epic_iff_range,
    ← reaches_of_gen m (fun i => Twist.inc (h i)) (Twist.inc k)
      (Eventually.of_forall fun _ => Twist.map_inc _) (Twist.map_inc _),
    ← br.mor_reduce, ← br.win_range, ← br.win_top b]
  apply br.win_congr
  exact Eventually.of_forall fun i => Mor.epic_iff_range.mp ((d i).inc_iso x y).epic

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle

end
end

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle
open scoped Ac
open Arith Filter

variable {I : Type} {c : Clock I} {A S : Arith}

variable {J : Ribbon A.B} {p : Passage c.U (ebb A c) S} {F : Frame c S.B}

abbrev lock (c : Clock I) (v : A.Place) (i : I) : (ebb A c i).Place :=
  v.scale (speed c i)

theorem speed_n (c : Clock I) (i : I) (x : ℝ) :
    speed c i * ((c.n i : ℝ) * x) = x :=
  inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (c.pos i).ne') x

def cable (c : Clock I) (D : A.Twist) (i : I) : (ebb A c i).Twist :=
  knot _ (c.n i • D)

variable {D : A.Twist} {E : S.Twist} {v : A.Place} {w : S.Place}

private theorem n_deg (n : ℕ) : (n • D).deg = n * D.deg := by
  induction n with
  | zero => rw [zero_smul, Twist.deg_zero, Nat.cast_zero, zero_mul]
  | succ n ih => rw [succ_nsmul, Twist.deg_add, ih, Nat.cast_succ, add_mul, one_mul]

private theorem n_path (v : A.Place) (x : ℝ) (n : ℕ) :
    n • v.twist x = v.twist (n * x) := by
  induction n with
  | zero => rw [zero_smul, Nat.cast_zero, zero_mul, v.twist_zero]
  | succ n ih => rw [succ_nsmul, ih, Nat.cast_succ, add_mul, one_mul, v.twist_add]

private theorem n_away (d : D.Away v) (n : ℕ) : (n • D).Away v := by
  induction n with
  | zero => rw [zero_smul]; exact Twist.away_zero
  | succ n ih => rw [succ_nsmul]; exact ih.add d

theorem n_split {x} (d : D.Split v x) (n : ℕ) : (n • D).Split v (n * x) := by
  induction n with
  | zero => rw [zero_smul, Nat.cast_zero, zero_mul]; exact Twist.split_zero
  | succ n ih => rw [succ_nsmul, Nat.cast_succ, add_mul, one_mul]; exact ih.add d

theorem cable_nonneg (d : 0 ≤ D) (i) : 0 ≤ cable c D i :=
  knot_nonneg _ (nsmul_nonneg d _)

theorem cable_deg (D : A.Twist) (i) : (cable c D i).deg = D.deg := by
  rw [cable, knot_deg, n_deg, speed_n]

theorem cable_split {x} (d : D.Split v x) (i) :
    (cable c D i).Split (lock c v i) x :=
  speed_n c i x ▸ knot_split _ (n_split d _)

def Towed (p : Passage c.U (ebb A c) S) (D : A.Twist) (E : S.Twist) :=
  p.PairTwist (cable c D) E

namespace Towed

open Passage.PairTwistRules
variable [p.PairTwistRules]

theorem plus {D' E'} (e : Towed p D E) (e' : Towed p D' E') :
    Towed p (D + D') (E + E') :=
  congr (add e e') (Eventually.of_forall fun _ => by
    unfold cable; rw [smul_add, map_add])

theorem minus (e : Towed p D E) : Towed p (-D) (-E) :=
  congr (neg e) (Eventually.of_forall fun _ => by
    unfold cable; rw [smul_neg, map_neg])

theorem deg (e : Towed p D E) : E.deg = D.deg :=
  tendsto_nhds_unique (degree e)
    (tendsto_const_nhds.congr (fun i => (cable_deg D i).symm))

theorem nonneg (e : Towed p D E) (d : 0 ≤ D) : 0 ≤ E :=
  pier_nonneg e (cable_nonneg d)

variable (p)

theorem effective (d : 0 ≤ D) : ∃ E, Towed p D E :=
  exists_effective (Eventually.of_forall (cable_nonneg d))
    ⟨D.deg, Eventually.of_forall fun i => (cable_deg D i).le⟩

theorem exists_of_bound (d : ∃ D', 0 ≤ D' ∧ D ≤ D') : ∃ E, Towed p D E := by
  obtain ⟨D', d', le⟩ := d
  obtain ⟨_, h⟩ := effective p d'
  obtain ⟨_, k⟩ := effective p (sub_nonneg.mpr le)
  rw [show D = D' + -(D' - D) by abel]
  exact ⟨_, h.plus k.minus⟩

variable {p} (br : PlaceBridge p (lock c v) w)
include br

theorem twist_path (x) : Towed p (v.twist x) (w.twist x) :=
  congr (path br x) (Eventually.of_forall fun i => by
    rw [cable, n_path, knot_path, speed_n])

variable [GoodModelAPI]

theorem away (e : Towed p D E) (d : D.Away v) : E.Away w :=
  pier_away br e (fun _ => knot_away _ (n_away d _))

theorem split (e : Towed p D E) {x} (d : D.Split v x) : E.Split w x := by
  obtain ⟨D₁, D₂, a, b, h⟩ := d
  obtain ⟨_, f⟩ := effective p a.nonneg
  obtain ⟨_, g⟩ := effective p b.nonneg
  exact ⟨_, _, f.away br a, g.away br b, uniq (e.plus g) (h.symm ▸ (twist_path br x).plus f)⟩

end Towed

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle

end
end

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle
open scoped Ac
open Arith Filter

variable {I : Type} {c : Clock I} {A S : Arith}

variable {J : Ribbon A.B} {p : Passage c.U (ebb A c) S} {F : Frame c S.B}

namespace Spring

variable [BandAPI A] {W : Set A.Place}
  {X Y : Arbor c (genKit W)} {f : Arr X.obj Y.obj}

def Fees (X Y : Arbor c (genKit W)) (f : Arr X.obj Y.obj) (D : A.Twist) : Prop :=
  ∀ᶠ i in c.U.f, Bundle.Budget (X.obj i) (Y.obj i) (f i).val (c.n i • D)

private theorem fees_cap {d : GenCap.Cap W}
    (h : ∀ᶠ i in c.U.f, (genKit W).Pays (c.n i • d) (f i)) (v : Option W) :
    Fees X Y f (GenCap.twist v d) := by
  apply h.mono
  intro i hi
  rw [← map_nsmul]
  exact hi v

theorem fees_effective (h : SafeMap X Y f) : ∃ D, 0 ≤ D ∧ Fees X Y f D := by
  obtain ⟨_, h⟩ := h.2
  exact ⟨_, GenCap.nonneg _ _, fees_cap h none⟩

theorem fees_split (h : SafeMap X Y f) (v : W) :
    ∃ D t, 0 ≤ D ∧ D.Split v.val t ∧ Fees X Y f D := by
  obtain ⟨_, h⟩ := h.2
  exact ⟨_, _, GenCap.nonneg _ _, GenCap.split _ _, fees_cap h (some v)⟩

theorem Fees.budget {D} (h : Fees X Y f D) :
    ∀ᶠ i in c.U.f, Bundle.Budget (pool J X i) (pool J Y i)
      (sea J X Y (fun j => (f j).val) i) (cable c D i) :=
  h.mono fun _ hi => knot_budget _ (Ribbon.Tie.wave_budget _ _ hi)

variable [p.PairTwistRules]

theorem Sound.budget {b : Spring J p F} {g : Gush W b.brook}
    (hg : b.Sound g) (hf : SafeMap X Y f) {D E}
    (t : Towed p D E) (h : Fees X Y f D) :
    Bundle.Budget (b.bed X) (b.bed Y) (g.send X Y f) E := by
  obtain ⟨_, m, k⟩ := Passage.PairTwistRules.budget t (b.over X) (b.over Y) _ h.budget
  exact m.unique (hg X Y f hf) ▸ k

theorem stream (b : Spring J p F) : b.Stream W := by
  intro X Y f hf
  obtain ⟨_, d, h⟩ := fees_effective hf
  obtain ⟨_, t⟩ := Towed.effective p d
  obtain ⟨_, m, -⟩ := Passage.PairTwistRules.budget t (b.over X) (b.over Y) _ h.budget
  exact ⟨_, m⟩

end Spring

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle

end
end
