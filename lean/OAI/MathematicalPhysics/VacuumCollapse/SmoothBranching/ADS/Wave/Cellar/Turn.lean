module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Cellar.Column
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Bar
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price

/-!
# KT covariance and nearly axial cells

Reflecting proof, ADS hcell.

We allow a rotation, phase change of the modes, and independent meridian
change of the canopy's frame. This last change is important for understanding
the axial symmetry of a KT problem: it also means that a pair of the
gradient columns, and of the multipliers, rotate as transverse vectors.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Cellar

set_option autoImplicit false

@[expose] public section
noncomputable section

section
open ZoomCalc SingleTheory Mem
open Mem.Stem (car)
open scoped Matrix

variable [Request] [Design] [Block] [Loom] [FitTheory] [SingleTheory]
variable [Through] [ThroughTheory] [KmanTheory]
variable [Degree.PairTheory] [ArcTheory] [ElemTheory] [IntegrationTheory]

-- Internal development at a fixed base of theory assumptions.

set_option linter.unusedSectionVars false

variable {A R : Type} [Reps A R] {U : Set A}
variable {C : Canopy} {e : Bool} {p q : ℝ}
variable {i j : Clr} {X Y : Sheaf}

variable {pr : Bool} {s t : Stem} {x y : Bud}
open Classical

/-! ## Plane turns -/

variable {E F : Type} [AddCommGroup E] [AddCommGroup F] [Module K E] [Module K F]

/-- Last two slots transform as a transverse vector. -/
def swing (θ : K) (u : Fin 4 → E) : Fin 4 → E :=
  arr4 (u 0) (u 1) (θ.cos • u 2 - θ.sin • u 3) (θ.sin • u 2 + θ.cos • u 3)

theorem swing_map (f : E → F) (hf : ∀ x y, f (x+y) = f x + f y)
    (hs : ∀ (c : K) x, f (c • x) = c • f x) (θ u k) :
    f (swing θ u k) = swing θ (fun j => f (u j)) k := by
  rw [swing, map_four f, sub_eq_add_neg, ← neg_smul]
  simp only [hf, hs, ← neg_smul, swing, sub_eq_add_neg]

theorem swing_smul (c : K) (θ) (u : Fin 4 → E) (k) :
    c • swing θ u k = swing θ (fun j => c • u j) k :=
  swing_map _ (smul_add c) (fun _ _ => smul_comm ..) ..

theorem swing_zero (u : Fin 4 → E) : swing 0 u = u := by
  simp only [swing, K.cos_zero, K.sin_zero, one_smul, zero_smul, sub_zero, zero_add]
  funext k
  fin_cases k <;> rfl

theorem swing_invariant (θ) (x : Fin 4 → K) (u : Fin 4 → E) :
    ∑ k, swing θ x k • swing θ u k = ∑ k, x k • u k := by
  rw [Fin.sum_univ_four, Fin.sum_univ_four]
  simp only [swing, arr4_0, arr4_1, arr4_2, arr4_3, smul_eq_mul]
  rw [add_assoc, add_assoc (_ + _) (x 2 • _), add_right_inj, smul_sub, smul_add, sub_eq_add_neg,
    add_add_add_comm]
  simp only [smul_smul, ← neg_smul, ← add_smul]
  congr 1
  · apply congrArg (· • u 2)
    linear_combination x 2 * K.sin_sq_add_cos_sq θ
  · apply congrArg (· • u 3)
    linear_combination x 3 * K.sin_sq_add_cos_sq θ

theorem yaw_eq (θ : K) (g : GeoVec) (i) : GeoVec.turn θ g i = swing θ (g i) := rfl

theorem yaw_zero (g : GeoVec) : GeoVec.turn 0 g = g :=
  funext fun _ => swing_zero _

/-! ## Rotation matrices -/

theorem az_comm (a b : K) : KS3.az a * KS3.az b = KS3.az b * KS3.az a := by
  rw [← azimuth_add, add_comm, azimuth_add]

theorem swing_axis (θ k) :
    swing θ pin_axis k = (KS3.az θ).rotateᵀ *ᵥ pin_axis k := by
  rw [swing]
  simp only [pin_axis, arr4_0, arr4_1, arr4_2, arr4_3]
  rw [map_four ((KS3.az θ).rotateᵀ.mulVec), Matrix.mulVec_zero, Matrix.mulVec_neg, KS3.az_matrix]
  congr 1 <;> funext i <;> fin_cases i <;> simp [axis, Matrix.mulVec]

/-! ## Transforming the columns -/

abbrev Motion := Stem.Spin

variable {r : KS3} {θ : K} {α : Word}

namespace Motion
variable (m : Motion s t r θ α)
include m

theorem put (x) : Motion (s.put x) (t.put (x.act r α)) r θ α :=
  ⟨rfl,m.frm,m.flag,m.τ,m.b⟩

theorem pin : t.Pin = s.Pin := pinned m.flag

theorem axis_map (i k) :
    r.rotate *ᵥ swing θ (fun j => bodyMap s i (pin_axis j)) k =
      bodyMap t i (pin_axis k) := by
  have h : t.can.impact i = s.can.impact i := by rw [Canopy.impact, m.b, m.flag]; rfl
  have a := swing_map (bodyMap s i)
    (fun _ _ => by rw [bodyMap, Matrix.mulVec_add, smul_add]; rfl)
    (fun _ _ => by rw [bodyMap, Matrix.mulVec_smul, smul_comm]; rfl)
    θ pin_axis k
  rw [← a, swing_axis, bodyMap, bodyMap, h, Matrix.mulVec_smul,
    Matrix.mulVec_mulVec, ← KS3.rotate_mul, ← m.frm, KS3.rotate_mul, ← Matrix.mulVec_mulVec, GradCalc.rot_unrot]

theorem peg_move (i k) : peg t i k = rotPad r (swing θ (peg s i) k) := by
  by_cases h : s.Pin i
  case neg =>
    simp only [peg, m.pin, ite_eq_right h, swing, smul_zero, sub_zero, add_zero]
    have z : rotPad r 0 = 0 := Prod.ext rfl (Prod.ext rfl (Matrix.mulVec_zero r.rotate))
    fin_cases k <;> exact z.symm
  have ht : t.Pin i := m.pin ▸ h
  have v := swing_map (fun p : Pad => p.2.2) (fun _ _ => rfl) (fun _ _ => rfl) θ (peg s i) k
  simp only [peg_spin h] at v
  have g : (peg t i k).2.2 = (rotPad r (swing θ (peg s i) k)).2.2 := by
    simp only [peg_spin ht, rotPad, v, m.axis_map]
  refine Prod.ext ?_ (Prod.ext ?_ g) <;>
    simp only [rotPad, swing, peg, m.pin, ite_eq_left h, table, m.τ, arr4_0, arr4_1, arr4_2, arr4_3,
      map_four Prod.snd, map_four Prod.fst, Prod.snd_sub, Prod.snd_add, Prod.smul_snd,
      Prod.fst_sub, Prod.fst_add, Prod.smul_fst, smul_zero, sub_zero, add_zero]

variable (hs : Clear s.toBud)
include hs

theorem clear : Clear t.toBud := by rw [m.bud]; exact hs.act r α

theorem packet : t.X = s.X.act r α := congrArg Bud.X m.bud

theorem energy_move (i) : energy i t.toBud = energy i s.toBud := by
  rw [m.bud, hs.energy_act]

theorem geo_move (i k) :
    t.geoCol i k = (swing θ (s.geoCol i) k).act r α := by
  have p := slot_plain i hs.plain
  rw [geo_eq (m.clear hs), m.energy_move hs, m.peg_move, m.packet hs, slot_act, force_act p,
    ← Sheaf.act_smul,
    swing_map (force · (slot i s.X)) (add_force p) (smul_force p),
    swing_smul, ← funext (geo_eq hs i)]

theorem pins_move : t.pins = GeoVec.turn θ s.pins := by
  funext i k
  have l j : (s.geoCol i j).Plain := by
    rw [geo_eq hs]
    obtain ⟨_,_,_,h,f⟩ := hs
    exact ((force_fit h (slot_fit i f.X) _).cased h).plain.smul _
  have u : (swing θ (s.geoCol i) k).Plain := by
    fin_cases k
    · exact l _
    · exact l _
    · exact ((l _).smul _).sub ((l _).smul _)
    · exact ((l _).smul _).add ((l _).smul _)
  rw [pin_formula, m.geo_move hs, m.packet hs, budPair_act u hs.plain,
    swing_map (budPair 1 · s.X) (fun _ _ => budPair_bilinear.add_left ..)
      (fun _ _ => budPair_bilinear.smul_left ..),
    yaw_eq, funext (pin_formula s i)]
  exact swing_smul (E := K) _ _ _ _

theorem rod_move (g : GeoVec) (i) :
    ∑ k, GeoVec.turn θ g i k • t.geoCol i k =
      (∑ k, g i k • s.geoCol i k).act r α := by
  rw [← swing_invariant θ (g i)]
  refine (Finset.sum_congr rfl ?_).trans ((Sheaf.actEye r α).sum _ _).symm
  intro k _
  rw [m.geo_move hs]
  exact (Sheaf.act_smul ..).symm

end Motion

/-! ## The full KT map -/

def twist (r : KS3) (θ : K) (α : Word) (a : Aux) : Aux :=
  ⟨a.y.act r α,GeoVec.turn θ a.geo,a.phase⟩

theorem twist_act (r α) (a) : twist r 0 α a = a.act r α := by
  rw [twist, yaw_zero]
  rfl

theorem yaw_dif {f : Bud → GeoVec} {g} (h : HasDifZ f x y g) (θ) :
    HasDifZ (fun z => GeoVec.turn θ (f z)) x y (GeoVec.turn θ g) := by
  refine hasDifZ_pi_iff.mpr fun i => hasDifZ_pi_iff.mpr fun k => ?_
  have l := (h.apply i).apply
  fin_cases k
  · exact l 0
  · exact l 1
  · exact ((l 2).const_smul θ.cos).sub ((l 3).const_smul θ.sin)
  · exact ((l 2).const_smul θ.sin).add ((l 3).const_smul θ.cos)

theorem ph_transfer (he : s.toBud = t.toBud) (hf : s.can.flag = t.can.flag) (i) :
    s.phCol i = t.phCol i := by
  rw [Stem.phCol, Stem.phCol, actives hf]
  simp only [Stem.wave, he]

theorem lodge_twist (s : Stem) (r θ α lock a) (X : Sheaf) (n g f) :
    lodge s lock (twist r θ α a) (X.act r α) n (GeoVec.turn θ g) f =
      twist r θ α (lodge s lock a X n g f) := by
  refine Aux.ext rfl (funext fun i => ?_) rfl
  change (if s.Pin i then swing θ (g i) else swing θ (a.geo i)) =
    swing θ (if s.Pin i then g i else a.geo i)
  split <;> rfl

namespace Bench

variable (b : Bench s pr e p) (m : Motion s t r θ α)
include b m

theorem ph_move (i) : t.phCol i = (s.phCol i).act r α :=
  (ph_transfer (t := s.act r α) m.bud m.flag i).trans (b.ph_act ..)

theorem cols_move (a) : t.cols (twist r θ α a) = (s.cols a).act r α := by
  rw [Stem.cols, Stem.cols]
  refine (Finset.sum_congr rfl ?_).trans ((Sheaf.actEye r α).sum _ _).symm
  intro i _
  dsimp only [twist,Sheaf.actEye]
  rw [Sheaf.act_add, m.rod_move b.clear, b.ph_move m, Sheaf.act_smul]

theorem dPins_move (hy : y.Fits s.can e p) :
    t.dPins (y.act r α) = GeoVec.turn θ (s.dPins y) := by
  rw [b.dPins hy]
  refine ((yaw_dif (b.has_pins hy) θ).congr_line (.of_forall fun z => ?_)).difZ
  rw [m.bud, ← Bud.act_smul, ← Bud.act_add]
  exact ((m.put _).pins_move (b.house.clear (b.fit.add (hy.smul z)))).symm

theorem out_move (lock) {a : Aux} (ha : a.Fits s.can e p) :
    t.out lock (twist r θ α a) = twist r θ α (s.out lock a) := by
  have g : t.dG (twist r θ α a).y = (s.dG a.y).act r α := by
    rw [Stem.dG, m.bud]
    exact b.nodal.dG_act ha r α
  have n : t.dEars (twist r θ α a).y = s.dEars a.y := by
    rw [dEars_eq, m.bud]
    exact b.house.mShare.invariant b.fit ha (fun f => f.share_act ..)
  have d : t.dPins (twist r θ α a).y = GeoVec.turn θ (s.dPins a.y) := b.dPins_move m ha
  have f : t.phaseTest (twist r θ α a).y.X = s.phaseTest a.y.X := by
    funext i
    rw [ph_test, b.ph_move m, ph_test]
    exact budPair_act (b.ph_plain i) (b.house.clear ha).plain ..
  rw [out_eq, out_eq, lodge_flag m.flag, b.cols_move m, g, n, d, f,
    ← Sheaf.act_add, lodge_twist]

end Bench

theorem act_motion (s : Stem) (r α) : Motion s (s.act r α) r 0 α :=
  ⟨rfl,by rw [azimuth_zero, mul_one]; rfl,rfl,rfl,rfl⟩

theorem Bench.exam (b : Bench s pr e p) : s.Exam e p where
  geoCol := b.house.geo_fit b.fit
  phCol := ph_fit b.fit
  price :=
    ⟨fun i k => (b.glass.geo_price i k).mono (by price []),
      fun i => (b.ph_price i).mono (by price []), b.glass.ear_price.mono (by price [])⟩
  out := b.out_fit
  out_price lock _ _ h := b.out_price lock h
  out_add := b.out_add
  out_smul := b.out_smul
  out_act lock _ ha r α := by
    rw [← twist_act, b.out_move (act_motion ..) lock ha, twist_act]
  geoCol_act r α i k := by rw [(act_motion s r α).geo_move b.clear, swing_zero]
  phCol_act := b.ph_act
  mass := b.d_total
  near_price := b.near_price
  near_arc := b.near_arc

/-! ## Vertical twists and the tilt condition -/

def roll (v : Word) (θ : K) := twist (KS3.az θ) θ (θ • v)

variable {v : Word} {h : K} {a : Aux}

theorem swing_add (θ) (a b : Fin 4 → K) : swing θ (a+b) = swing θ a + swing θ b := by
  funext k
  simp only [swing, Pi.add_apply, smul_add]
  fin_cases k
  · rfl
  · rfl
  · exact add_sub_add_comm ..
  · exact add_add_add_comm ..

theorem roll_add (v θ) (a b) : roll v θ (a+b) = roll v θ a + roll v θ b :=
  Aux.ext (Bud.act_add ..) (funext fun i => swing_add θ (a.geo i) (b.geo i)) rfl

theorem swing_price {g : Fin 4 → K} (h₂ : Price q (g 2)) (h₃ : Price q (g 3)) (θ) :
    Price q (swing θ g 2) ∧ Price q (swing θ g 3) := by
  constructor
  · exact (((Price.cos θ).mul h₂).sub ((Price.sin θ).mul h₃)).mono (by price [])
  · exact (((Price.sin θ).mul h₂).add ((Price.cos θ).mul h₃)).mono (by price [])

theorem roll_price (ha : Price q a) (v θ) : Price q (roll v θ a) := by
  refine ⟨Bud.price_act ha.1 .., fun i k => ?_, ha.2.2⟩
  have p := ha.2.1 i
  have s := swing_price (p 2) (p 3) θ
  fin_cases k
  · exact p 0
  · exact p 1
  · exact s.1
  · exact s.2

theorem roll_diff (ha : a.Tilt q h v) (ph : Price p h) (θ) :
    Price (q+p) (roll v θ a - a) := by
  have u (x : K) : Price (q+p) (x-x) := by rw [sub_self]; exact .zero
  refine ⟨use_tilt (ha.y θ) ph, fun i k => ?_, fun i => u _⟩
  have g := use_tilt (ha.geo2 i) ph
  have l := use_tilt (ha.geo3 i) ph
  have b := swing_price g l θ
  fin_cases k
  · exact u _
  · exact u _
  · exact b.1.sub g
  · exact b.2.sub l

theorem swing_far {g : Fin 4 → K} (p : Price q (swing K.pi g - g)) :
    Price q (g 2) ∧ Price q (g 3) := by
  have u (x : K) (h : Price q (-x-x)) : Price q x := by
    rw [neg_sub_left, ← two_mul] at h
    simpa only [inv_mul_cancel_left₀ (by norm_num : (2:K) ≠ 0), neg_neg, zero_add]
      using half_price.mul h.neg
  rw [swing, K.cos_pi, K.sin_pi, neg_smul, one_smul, zero_smul, sub_zero,
    zero_smul, neg_smul, one_smul, zero_add] at p
  exact ⟨u _ (p 2), u _ (p 3)⟩

theorem tilt_roll (d : ∀ θ, PriceTilt q h (roll v θ a - a)) : a.Tilt q h v :=
  ⟨fun θ => tilt_of (fun ph => (use_tilt (d θ) ph).1),
    fun i => tilt_of (fun ph => (swing_far ((use_tilt (d K.pi) ph).2.1 i)).1),
    fun i => tilt_of (fun ph => (swing_far ((use_tilt (d K.pi) ph).2.1 i)).2)⟩

/-! ## Exact symmetry -/

namespace Axial

variable (hv : t.Pole v)
include hv

theorem motion (θ) : Motion t t (KS3.az θ) θ (θ • v) where
  bud := (hv.axial θ).symm
  frm := by
    obtain ⟨φ,h⟩ := hv.frm
    rw [h, az_comm]
  flag := rfl
  τ := rfl
  b := rfl

theorem axle (θ) : t.can.Axle (KS3.az θ) :=
  ⟨⟨θ,(motion hv θ).frm.symm⟩,fun _ g => hv.const g⟩

theorem turn (l : House t.can e p) (hx : x.Fits t.can e p) (θ) :
    (x.turn v θ).Fits t.can e p :=
  ⟨hx.lam, (l.act hx _ _).W, hx.X.act_axle l.buffered (axle hv θ) _⟩

variable (b : Bench t pr e p)
include b

theorem geo0 (i θ) : Sheaf.turn v θ (t.geoCol i 0) = t.geoCol i 0 :=
  ((motion hv θ).geo_move b.clear i 0).symm

theorem geo1 (i θ) : Sheaf.turn v θ (t.geoCol i 1) = t.geoCol i 1 :=
  ((motion hv θ).geo_move b.clear i 1).symm

theorem ph (i θ) : Sheaf.turn v θ (t.phCol i) = t.phCol i :=
  (b.ph_move (motion hv θ) i).symm

theorem fits (ha : a.Fits t.can e p) (θ) : (roll v θ a).Fits t.can e p :=
  turn hv b.house ha θ

variable {lock : Bool} (k : t.Kit pr e lock p)
include k

theorem back (ha : a.Fits t.can e p) (θ) :
    roll v θ (t.back pr lock a) = t.back pr lock (roll v θ a) := by
  rw [← k.back_out (fits hv b (k.back ha) θ)]
  rw [roll, b.out_move (motion hv θ) _ (k.back ha), k.out_back ha]

theorem back_roll {z} (ha : a.Fits t.can e p) (ht : a.Tilt q h v) (ph : Price z h) (θ) :
    Price (q+z-c 29) (roll v θ (t.back pr lock a) - t.back pr lock a) := by
  rw [back hv b k ha, ← b.back_sub k (fits hv b ha θ) ha]
  exact k.price ((fits hv b ha θ).sub ha) (roll_diff ht ph θ)

end Axial

/-! ## Transferring from exact symmetry -/

structure Offset (s t : Stem) (pr e : Bool) (p : ℝ) (v : Word) (h : K) : Prop where
  left : Bench s pr e p
  right : Bench t pr e p
  pole : t.Pole v
  d : PriceTilt (-c 32) h (s.chart - t.chart)

namespace Offset

variable (d : Offset s t pr e p v h)
include d

theorem twins {z : ℝ} (hz : c 33 ≤ z) (ph : Price z h) :
    Twins s t pr e p (-c 32+z) :=
  ⟨d.left,d.right,by price [hz],use_tilt d.d ph⟩

theorem turn (hh : High (c 33) h)
    (hp : p ≤ q) (hq : Tier q) (hx : x.Fits s.can e q) (θ) :
    (x.turn v θ).Fits s.can e q :=
  have m := (d.twins le_rfl hh.price).matched
  have a := (d.left.deck.up hp hq.2).housed d.left.permit
  have b := (d.right.deck.up hp hq.2).housed d.right.permit
  (Axial.turn d.pole b (hx.transport a.buffered b.buffered m) θ).transport
    b.buffered a.buffered m.symm

theorem compare [Arcs E] [Prices E] [Gauze E] {x y : E}
    {f : E → E} (add : ∀ x y, f (x+y) = f x + f y)
    (keep : ∀ {q x}, Price q x → Price q (f x))
    (px : Price (q+c 33) x)
    (near : ∀ {z}, Price z h → Twins s t pr e p (-c 32+z) →
      Price (q+z) (x-y) ∧ Price (q+z) (f y-y)) :
    PriceTilt q h (f x-x) := by
  refine tilt_of fun {z} ph => ?_
  rcases le_total z (c 33) with l|l
  · exact ((keep px).sub px).mono (by price [l])
  obtain ⟨r,b⟩ := near ph (d.twins l ph)
  rw [← sub_add_cancel x y, add, add_sub_add_comm]
  exact ((keep r).sub r).add b

theorem tip : s.toBud.Tilt (-c 34) h v :=
  fun θ => d.compare (Bud.act_add _ _) (fun h => Bud.price_act h ..)
    (d.left.tag.mono (by price [])) fun _ w =>
      ⟨w.bud_diff.mono (by price []), by
        rw [d.pole.axial θ, sub_self]
        exact .zero⟩

theorem column {X Y : Sheaf} (px : Price (-c 25) X)
    (dy : ∀ {z}, Twins s t pr e p z → Price (z-c 26) (X-Y))
    (f : ∀ θ, Sheaf.turn v θ Y = Y) :
    Sheaf.Tilt (-c 34) h v X := by
  exact fun θ => d.compare (Sheaf.act_add _ _) (fun p => Sheaf.price_act p _ _)
    (px.mono (by price [])) fun _ w =>
      ⟨(dy w).mono (by price []), by rw [f, sub_self]; exact .zero⟩

theorem back {lock} (k : s.Kit pr e lock p) (l : t.Kit pr e lock p)
    (ha : a.Fits s.can e p) (pa : Price q a) (ht : a.Tilt q h v) :
    (s.back pr lock a).Tilt (q-c 34) h v :=
  tilt_roll fun θ =>
    d.compare (roll_add v θ) (fun g => roll_price g _ _) ((k.price ha pa).mono (by price []))
      fun ph w =>
        ⟨(w.back k l ha pa).mono (by price []),
         (Axial.back_roll d.pole d.right l (w.pass_aux ha) ht ph θ).mono (by price [])⟩

theorem sharp {lock} (k : s.Kit pr e lock p) (l : t.Kit pr e lock p) :
    s.Sharp pr e lock p h v where
  tip := d.tip
  geo0 i := d.column (d.left.glass.geo_price i 0) (fun w => w.geo i 0) (Axial.geo0 d.pole d.right i)
  geo1 i := d.column (d.left.glass.geo_price i 1) (fun w => w.geo i 1) (Axial.geo1 d.pole d.right i)
  ph i := d.column (d.left.ph_price i) (fun w => w.ph i) (Axial.ph d.pole d.right i)
  back := d.back k l
  turn_fit hh := d.turn hh

end Offset

theorem makeCellar [GenericTheory] [KPolarAPI] : CellarTheory where
  sky h e := House.sky (h.housed e)
  solo h := (clear_of_air h).solo
  joint h l _ :=
    have j := joint (fun _ hx => clear_of_air (h _ hx)) l
    ⟨j.G,j.pot,j.stress,j.dil⟩
  exam h e := Bench.exam ⟨h,e⟩
  cols_joint h l :=
    have d : Parade _ _ :=
      ⟨l, fun _ hx => have ⟨_,_,b⟩ := h _ hx; ⟨_,_,_,b,le_rfl⟩⟩
    ⟨d.display.geo,d.ph,d.display.ears⟩
  out_joint := out_joint
  travels e h a i := travels ⟨fun t ht => ⟨h t ht,e⟩,a,i⟩
  sharp s t p d e l :=
    Offset.sharp ⟨⟨s.toReady,e⟩,⟨t.toReady,e⟩,p,d⟩ (s.atKit e l) (t.atKit e l)

/-! ## Further KT identities -/

theorem Bench.phase (b : Bench s pr e p) (α) :
    let y := stemlet (s.X.rPhase α)
    s.dEars y = 0 ∧ s.dPins y = 0 := by
  intro y
  constructor
  · have h := b.house.mShare.phase b.fit α
    simp only [b.clear.share_act] at h
    exact h.uniq (.const _)
  · funext i k
    rw [← b.tests.dPins (stemlet_fit ((b.fit.X.retain b.house.buffered).freq α))]
    dsimp only [stemlet]
    simp only [budPair_rPhase, b.geo_phase, mul_zero, Finset.sum_const_zero, Pi.zero_apply]

def shift (W : KS2 → K) (b : K) : Bud :=
  { (0 : Bud) with W, b }

/-- Exact dependence on external potential. -/
theorem Bench.shift_line (a : Bench s pr e p) {W} (hw : EvenZ p W) (b z : K) :
    let x := s.toBud + z • shift W b
    x.ρ = s.ρ ∧ share x = s.ears ∧
      x.G = s.G + z • (Trio.scalar (fun n => W n - b)).bend s.X := by
  intro x
  have l : x.lam = s.lam := by simp [x,Cellar.shift]
  have m : x.X = s.X := by simp [x,Cellar.shift]
  have f : x.ρ = s.ρ := by rw [Bud.ρ,l,m]; rfl
  let Y := Trio.scalar (fun n => W n - b)
  refine ⟨f,?_,?_⟩
  · funext i
    simp only [ears_eq,share,Bud.σ,weight,energy,l,m]
  · have g : Trio.scalar x.pot = Trio.scalar s.pot + z • Y := by
      rw [pot_eq,pot_eq,f]
      refine Trio.ext (funext fun n => ?_) ?_ ?_
      · change s.W n + z * W n - Through.val 0 s.ρ n - (s.b + z*b) =
          s.W n - Through.val 0 s.ρ n - s.b + z * (W n - b)
        ring
      · change (0 : KS2 → K) = 0 + z • 0
        rw [smul_zero, add_zero]
      · change (0 : KS2 → Fin 3 → K) = 0 + z • 0
        rw [smul_zero, add_zero]
    have v : x.w = s.w := by simp [x,Cellar.shift]
    have n : x.nu = s.nu := by simp [x,Cellar.shift]
    have h : Y.Good p := Trio.good_scalar (hw.sub (.const b))
    have hz := (trios.solid a.house.pos).smul h z
    have hp := Trio.good_scalar (a.house.pot a.fit)
    rw [G_eq, G_eq, l,m,v,n,g, bends.add_left hp hz a.clear.plain,
      bends.smul_left _ h a.clear.plain, ← add_assoc, add_sub_right_comm]

theorem Bench.external (a : Bench s pr e p) {W} (hw : EvenZ p W) (b) :
    let y := shift W b
    s.dEars y = 0 ∧ s.dPins y = 0 ∧ s.dρ y = 0 ∧
      s.dG y = fun w => Pack.mADens (fun n => ((W n - b : K) : KC)) (s.X w) := by
  intro y
  have hy : y.Fits s.can e p := ⟨.zero,hw,.zero⟩
  have e := a.shift_line hw b
  refine ⟨?_,?_,?_,?_⟩
  · rw [dEars_eq]
    apply HasDifZ.difZ
    exact hasDifZ_line_iff.mp ((HasDifZ.const s.ears).congr (.of_forall fun z => (e z).2.1.symm))
  · rw [a.dPins hy]
    exact funext fun _ => funext fun _ => budPair_bilinear.zero_right _
  · exact (hasDifZ_line_iff.mp
      ((HasDifZ.const s.ρ).congr (.of_forall fun z => (e z).1.symm))).difZ
  · rw [← bends.scalar]
    apply HasDifZ.difZ
    exact (HasDifZ.id (x := s.G)).congr_line (.of_forall fun z => (e z).2.2.symm)

theorem dil_force (hx : X.Plain) :
    X.rDil = KC.I • force unitT X :=
  funext fun w => by rw [Pi.smul_apply,force_T_at hx]; rfl

theorem Clear.act_virial (hx : Clear x) (r α) :
    (x.act r α).virial = x.virial := by
  rw [← (hx.act r α).ward.dil, ← hx.ward.dil, hx.act_G]
  have u : rotPad r unitT = unitT := Prod.ext rfl (Prod.ext rfl (Matrix.mulVec_zero r.rotate))
  have f : (x.act r α).X.rDil = x.X.rDil.act r α := by
    rw [dil_force (hx.act r α).plain, dil_force hx.plain, Sheaf.act_smulC, ← force_act hx.plain,u]
    rfl
  rw [f]
  exact budPair_act hx.plain_G (moves.rDil.plain hx.plain) ..

theorem Clear.virial_level (hx : Clear x) :
    x.virial = x.σ * x.b - (2 * afAction x.lam x.X + x.σ ^ 2 / 2 +
      ∫ᶻ n, (x.W n - Through.val 0 x.ρ n) * x.ρ n ∂kProb2) := by
  rw [Bud.virial, pot_eq]
  simp only [Pi.sub_apply]
  simp_rw [sub_mul _ x.b, integralZ_sub, integralZ_const_mul, ← hx.mass]
  rw [← add_sub_assoc, neg_sub, mul_comm x.b]

theorem Glass.ear (g : Glass s) (h : s.Pin 1) (hi : ¬ s.Active i) : s.ears i = 0 := by
  have n : i ≠ 1 := by rintro rfl; exact hi h.1
  rw [ears_eq, share, ite_eq_right n]
  exact energy_gone g hi

theorem Bench.chain (b : Bench s pr e p) {z} (t : Trail s.can e p z)
    (h : z 0 = s.toBud) (d : HasDifZ z 0 1 y) :
    HasDifZ (fun r => (s.put (z r)).pins) 0 1 (s.dPins y) := by
  have hy := b.house.solid.coeff t.arc t.fits 1
  rw [coeffZ_one,d.difZ] at hy
  rw [b.dPins hy]
  exact b.pin_path t h d

theorem glass_of_buffer (b : s.Buffer pr p) : Glass s :=
  ⟨⟨_,_,b.deck.housed (Bool.false_le _),b.fits⟩,b.price,b.mass⟩

theorem rod_eq (s : Stem) (g) :
    s.rod g = ∑ i, ∑ k, g i k • s.geoCol i k := by
  simp [Stem.rod, Stem.cols]

theorem Motion.spin (m : Motion s t r θ α) (h : Clear s.toBud) :
    s.Spins t r θ α where
  mass := m.energy_move h
  ears := by rw [ears_eq, m.bud, h.share_act]; rfl
  pins := m.pins_move h
  rod g := by
    rw [rod_eq, rod_eq]
    exact (Finset.sum_congr rfl (fun i _ => m.rod_move h g i)).trans
      ((Sheaf.actEye r α).sum _ _).symm
  σ := by rw [m.bud, h.act_σ]
  virial := by rw [m.bud, h.act_virial]

theorem makeBar : BarTheory where
  mass h := tail_mass (clear_of_air h)
  rack b :=
    have g := glass_of_buffer b
    ⟨g.ear b.pin, fun _ => cols_fit (b.deck.housed (Bool.false_le _)) b.fits _,
      g.clear.virial_level,g.ear_price,g.pin_price,fun i k => (g.geo_price i k).mono (by price []),
      (cost g.clear (by price []) b.price.1).virial.mono (by price [])⟩
  spin b m := Motion.spin m (glass_of_buffer b).clear
  quiet h :=
    have b : Bench _ _ _ _ := ⟨h,le_rfl⟩
    ⟨b.phase,b.external⟩
  chain h _ _ e b a :=
    Bench.chain ⟨h,Bool.false_le _⟩ ⟨fun _ hz => (b _ hz).fits,a,_,fun _ hz => (b _ hz).price.1⟩ e
  joint h l :=
    have d : Display _ _ := ⟨l, fun _ ha => have ⟨_,_,b⟩ := h _ ha; glass_of_buffer b⟩
    have j := joint d.clear l.bud
    ⟨.pair d.ears (.pair d.pins (.pair j.virial (.pair j.mass (.pi d.energy_joint)))), d.geo⟩
  arc h a :=
    have r : Rail _ := ⟨a,fun _ ht => glass_of_buffer (h _ ht).1⟩
    have j := arced r.clear r.bud fun _ ht => (r.glass _ ht).tag.1
    ⟨r.ears,r.pins,r.geo,j.virial,j.mass,energy_arc r.clear r.bud⟩

theorem Bench.press (b : Bench s pr e p) : s.Press e p where
  dStress_add := b.house.mStress.add b.fit
  dStress_smul := b.house.mStress.smul b.fit
  dStress_turn h _ θ := b.house.dStress_az b.fit h θ _

theorem makePress : PressTheory where
  variations h e := Bench.press ⟨h,e⟩
  joint h l m b := (lifting_of h l m b).dStress
  travel e hs ax i hy ay py :=
    have g : Tram _ _ _ _ := ⟨fun t ht => ⟨hs t ht,e⟩,ax,i⟩
    g.root.house.mStress.arc_diff g.self (g.trail hy ay py)

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.Cellar.makeCellar
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.Cellar.makeBar
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.Cellar.makePress

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Cellar
