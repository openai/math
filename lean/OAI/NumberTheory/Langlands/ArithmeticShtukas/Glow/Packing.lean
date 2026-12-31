module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Freight
import OAI.NumberTheory.Langlands.CpxCost
import OAI.NumberTheory.Langlands.DG.MapTrans
import OAI.NumberTheory.Langlands.Price.RankNull
import OAI.ArithmeticGeometry.Langlands.Slot.SlotAngle
/-!
# Generating by a box

The Shuttle face supplies script terms supported in a box, in
nonpositive degrees. If cell phases have a common lower bound, then
floorwise convergence at the error implies vanishing lower-piece mass.
-/

open OAI.ArithmeticGeometry.Langlands

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow

open _root_.CategoryTheory DG _root_.Filter LatticeModifications Shuttle

variable {C : TriCat.{0}} {S : C → Prop}

private lemma cone_iso (c : StableCone S) {X Y} (x : S X) (e : X ≅ Y) : S Y := by
  obtain ⟨_,_,t⟩ := C.cone e.hom
  exact c.ext t.ext x (c.zero (t.iso₁_iff.mp (by infer_instance)))

lemma StableCone.up (c : StableCone S) {X} (x : S X) {n : ℤ} (h : 0 ≤ n) :
    S (C.shift X n) := by
  lift n to ℕ using h
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [Nat.cast_succ]
    exact c.susp (C.susp_shift _ _) ih

private lemma pack {P : Price C} {r} (Y) (h : P.High r Y) (X : ℕ → C)
    (x : ∀ n, S (X n) ∧ P.High r (X n)) (f : ∀ n, X n ⟶ Y)
    (err : P.VanishingErrors atTop f) {ε : ℝ} (he : 0 < ε) :
    ∃ a b, C.ext a Y b ∧ S a ∧ P.mass (P.lower 1 b) ≤ ε := by
  let B n := C.coneObj (f n)
  have t n : C.ext (X n) Y (B n) := (C.coneObj_tri (f n)).choose_spec.ext
  have k : P.RankNull atTop B := err
  have l n : P.High r (B n) := by
    have z := C.susp_shift (X n) 0
    rw [C.shift_zero] at z
    exact P.high_ext ((t n).rot z) h
      (P.high_mono ((P.high_susp z).mpr (x n).2) (by linarith))
  have u := (k.cut (fun n => P.cut 1 (B n))).2.mass
    ⟨r,1,fun n => ⟨(P.cut 1 _).high_B (l n), P.lower_low ..⟩⟩
  obtain ⟨n,e⟩ := (u.eventually (ge_mem_nhds he)).exists
  exact ⟨_,_,t n,(x n).1,e⟩

variable {D : DGCat.{0}} [Stable D] {S : D.Obj → Prop} {Y : D.Obj} {P : Price D.triCat}
    {M : Type} [SmallCategory M] [Preadditive M] [Linear ℚ M]

private lemma filled {r} (c : StableCone (D := D.triCat) S)
    (F : Enh (cpx M) D)
    (good : ∀ a, S (F.ob (cpx.single M a)) ∧ P.High r (F.ob (cpx.single M a)))
    {z : (cpx M).Obj} (hz : Degrees 0 z) :
    S (F.ob z) ∧ P.High r (F.ob z) := by
  constructor
  · exact (TriCat.Exact.filtered_tw F.exact z).extends_cellwise S
      (fun _ => c.zero) c.ext (fun i => c.up (good (z.cell i)).1 (neg_nonpos.mp (hz i)))
  · exact P.high_tw F.exact z fun i => P.high_mono (good (z.cell i)).2
      (sub_le_self _ (by exact_mod_cast neg_nonpos.mp (hz i)))

open PIT Supply

variable {I : Type} {B : Machine I} {H : Hedge B} {v : Viewer B} {F : Face}

private lemma from_boxes {j : Enh (cpx (Raw H v)) D} {θ} {sub : F ⊆ H.st.F}
    (g : FaceGoal sub P j θ)
    (crate : Crate F) (t) (gap : crate.Core (-t)) (angle : θ t < 0.5)
    {r : ℝ} (neg : r ≤ -1/3)
    (short : ∀ a, P.High r (j.ob (cpx.single _ a)))
    {Good : D.Obj → Prop}
    (e : ∀ a : Raw H v, crate.Core a.grain.width → Good (j.ob (cpx.single _ a))) :
    Generates P Good := by
  intro S c good Y y ε h
  let f := crate.restrict sub j
  have hit a : S (f.ob (cpx.single _ a)) ∧ P.High r (f.ob (cpx.single _ a)) :=
    let y := (crate.pour H v sub).obj a
    let i : j.ob (cpx.single _ y) ≅ f.ob (cpx.single _ a) :=
      j.h.mapIso (cpx.mappedSingleIso (crate.pour H v sub) a).symm
    ⟨cone_iso c (good _ (e y (crate.core_width a))) i,P.high_iso (short y) i⟩
  obtain ⟨z,_,_,s,k,u⟩ := g.supplies crate (-1/3) Y 0 t y gap (by push_cast; linarith)
  exact pack Y (P.high_mono y neg) _ (fun n => filled c f hit (s n).1) (atV k) u.error h

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow

end

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow

open _root_.CategoryTheory DG LatticeModifications Shuttle Supply UpperHalfPlane Lab

variable {F : Face}

private abbrev degree (F : Face) (s : ℕ → ℕ) := ∑ i : F, s i.val.1

private lemma cost_angle (s : ℕ → ℕ) {H : F → ℚ} (h : ∀ i, 0 < H i)
    (z : ℍ) (w : ℚ) :
    cost s ((z : ℂ) • rc (qr H)) (F.extend (w • H)) =
      degree F s * Slot.angle z w := by
  unfold cost Probe.right degree
  rw [F.pack_extend, Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun i _ => congrArg (_ * ·) ?_)
  unfold Probe.angle Slot.angle
  have hi : (0 : ℝ) < (H i : ℝ) := by exact_mod_cast h i
  rw [← Complex.arg_mul_real hi ((w : ℝ) + (z : ℂ)), add_mul]
  simp [Probe.real]

private def crate {H : F → ℚ} (h : ∀ i, 0 < H i) (w : ℚ) : Crate F where
  lower := F.extend ((-w - 1) • H)
  upper := F.extend ((-w + 1) • H)
  lt i hi := by
    rw [F.extend_apply, F.extend_apply,dite_eq_left hi,dite_eq_left hi]
    exact mul_lt_mul_of_pos_right (by linarith) (h _)

private lemma crate_core {H : F → ℚ} (h : ∀ i, 0 < H i) (w : ℚ) :
    (crate h w).Core (- F.extend (w • H)) := by
  rw [← map_neg, ← neg_smul]
  refine ⟨F.supports_extend _,fun i hi => ?_⟩
  unfold crate
  simp only [F.extend_apply, dite_eq_left hi, Pi.smul_apply, smul_eq_mul]
  constructor <;> apply mul_lt_mul_of_pos_right _ (h _) <;> linarith

private lemma far (s : ℕ → ℕ) {H : F → ℚ} (h : ∀ i, 0 < H i) (R : ℚ) :
    ∃ l : ℝ, ∀ u : ℚ, 1 ≤ u → ∀ x (t : ℚ), x + l < t →
      cost s ((swell u (center x) : ℂ) • rc (qr H))
        (F.extend ((u*t - R - 1) • H)) < 0.5 := by
  refine ⟨Slot.reach (degree F s) 0.5 + (|R| : ℝ) + 1, ?_⟩
  intro u hu x t g
  have v : 1 ≤ (u : ℝ) := by exact_mod_cast hu
  rw [cost_angle s h]
  refine Slot.angle_small (by norm_num) ?_
  rw [swell_height v]
  have re : (swell u (center x)).re = (u : ℝ) * (-x) := by
    change Complex.re _ = _
    rw [swell_coe v]
    simp [center,Complex.real_smul]
  rw [re]
  push_cast
  linarith only [mul_le_mul_of_nonneg_left g.le (zero_le_one.trans v),
    mul_le_mul_of_nonneg_right v (abs_nonneg (R : ℝ)),le_abs_self (R : ℝ),v]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow

end

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Day

open _root_.CategoryTheory DG LatticeModifications Cube Cache PIT Wall Emission Supply Rees Peak Lab

variable {I : Type} {A : Ac.{0}} [Tensor A] {T : Theme I} {x : Years A T}
  {r : Roster} {S : Wall.Shape r} [Serre.Available.{0}]
  {d : Day S x} {p q : Pass x} {K : Type}

open Shuttle

/-- Width criterion at reading v. -/
def Thick (R v : ℚ) (y : d.Seed p) :=
  ∀ i : d.F, (R-v)*d.H i ≤ y.grain.width i

def ThickSet (d : Day S x) (p) (R v : ℚ) (X : (d.C p).Obj) :=
  ∃ y, Thick R v y ∧ (d.stock p).obj y = X

private lemma thick {R v} (h : d.Ready p) (y : d.Seed p)
    (g : (crate h.1 (v - R - 1)).Core y.grain.width) :
    Thick R v y := by
  intro i
  have k := (g.2 _ i.property).1
  unfold crate at k
  simp only [d.F.extend_val, Pi.smul_apply, smul_eq_mul,
    show -(v-R-1)-1 = R-v by ring] at k
  exact k.le

variable [Price.InitialAPI]

private lemma high {b} (hd : d.F.cone.Pos d.hd) (n : d.Slim p)
    (e : (d.site p).P.Bench b) {z} (hz : z ∈ d.F.cone.tube) (y) :
    ((d.site p).P.price z).High (-0.5 - 4*b) ((d.stock p).obj y) := by
  obtain ⟨_,m,v⟩ := ((pole_inside hd).and (n y).short).exists
  exact (e.disp m hz).high v.1

variable [DayLaw] [SealLaw] [TicketLaw]

theorem Ready.generate (h : d.Ready p) (n : d.Slim p) (R : ℚ) :
    ∃ l : ℝ, ∀ u : ℚ, 1 ≤ u → ∀ x (t : ℚ), x + l < t →
      Generates (d.sky p (swell u (center x))) (d.ThickSet p R (u*t)) := by
  obtain ⟨s,g⟩ := h.gift
  obtain ⟨b,e⟩ := h.site.desk.bound
  obtain ⟨l,k⟩ := far s h.1 R
  refine ⟨l, fun u hu x t w => ?_⟩
  have z := wet_ray h.hd (swell u (center x))
  let z₀ := (swell u (center x) : ℂ) • rc d.hd
  have r : (d.site p).P.Redeems (d.F.route d.F z₀) z₀ := by
    rw [d.F.route_self]
    exact Chart.Redeems.self z
  exact from_boxes (g.face (A := d.F) (fun _ => id) rfl z r)
    _ _ (crate_core h.1 _) (k u hu x t w) (r := -0.5 - 4*b)
    (by linarith [Nat.cast_nonneg (α := ℝ) b])
    (fun a => high h.hd n e z a)
    (fun y c => ⟨y,thick h y c,rfl⟩)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Day

end

/-!
# A slimness test via one unary probe
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow

open _root_.CategoryTheory DG _root_.Filter Topology LatticeModifications Sweep Probe UpperHalfPlane

variable {N : DGCat.{0}} [Stable N] [PricingAPI]
    (D : Drum N) {k : ℕ} {X : (axle k N).Obj}

/-- If the coefficients are concentrated at high width, the object
concentrates as the center tends to the left. -/
private lemma narrow
    (h : ∀ᶠ t in atTop, D.P.Ge 0 ((tap k N t).obj X) ∧ D.P.Low 0 ((tap k N t).obj X))
    {ε : ℝ} (he : 0 < ε) :
    ∃ a : ℝ, ∀ z : ℍ, Slot.reach k ε * z.im ≤ -(a + z.re) →
      (D.sound k z).Ge (-ε) X ∧ (D.sound k z).Low ε X := by
  obtain ⟨t,w⟩ := eventually_atTop.mp h
  obtain ⟨b,bt⟩ := exists_gt t
  refine ⟨b, fun z v => ?_⟩
  have tail {c : ℚ} (g : t < c) :
      ∀ᶠ x in 𝓝 (pt c),
        D.P.Ge 0 ((tests ℚ (one k) N x).obj X) ∧ D.P.Low 0 ((tests ℚ (one k) N x).obj X) :=
    ((continuous_apply ()).continuousAt.eventually (le_mem_nhds g)).mono fun x vx => by
      rw [show x = pt (x ()) from funext (fun _ => rfl)]
      exact w _ vx
  have m := Probe.model (one k) ⟨D.P,D.full⟩
  constructor
  · intro p l
    apply m.recover_ge (here_mem z) _ ((tail bt).mono fun _ => And.left)
    rw [show real (pt b) = pt (b : ℝ) from rfl, left_pt]
    linarith [Slot.complement_small he v]
  · obtain ⟨c,g,d⟩ := exists_rat_gt (max (t : ℝ) (Slot.reach k ε * z.im - z.re)) |>.imp
      (fun _ => max_lt_iff.mp)
    have ct : t < c := by exact_mod_cast g
    refine (D.sound k z).low_mono
      (m.recover_low (here_mem z) _ ((tail ct).mono fun _ => And.right)) ?_
    rw [show real (pt c) = pt (c : ℝ) from rfl, right_pt,zero_add]
    exact (Slot.angle_small he (by linarith)).le

lemma slim_probe {ι : Type} {L : Lab ι} (V : Lab.Venue L) (H : ι → ℝ)
    {G : V.C.Obj ⥤ (axle k N).Obj}
    (showing : ∀ z, (ascend V H z).Display (D.sound k z) G)
    {Y : V.C.Obj}
    (h : ∀ᶠ t in atTop,
      D.P.Ge 0 ((tap k N t).obj (G.obj Y)) ∧ D.P.Low 0 ((tap k N t).obj (G.obj Y))) :
    (scope V H).Tiny Y := by
  intro ε he
  obtain ⟨a,r⟩ := narrow D h he
  refine horizon_iff.mpr ((eventually_gt_atTop 0).mono fun u hu =>
    (eventually_ge_atTop (Slot.reach k ε * u + a)).mono fun x hx => ?_)
  let z : ℍ := ⟨⟨-x,u⟩,hu⟩
  obtain ⟨high,low⟩ := r z (by change _ * u ≤ -(a + -x); linarith)
  exact ⟨fun _ l => (showing z).high_iff.mp (high l),(showing z).low_iff.mp low⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow

end
