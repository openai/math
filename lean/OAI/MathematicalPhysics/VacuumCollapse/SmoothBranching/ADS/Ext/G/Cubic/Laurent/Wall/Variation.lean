module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Cubic.Laurent.Wall.Bootstrap
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ExteriorGMetreOrient
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.FactorsAt
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Cubic.Laurent.Pitch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Fast

/-!
# Boosted variations and the wall bootstrap

We consider variations (up to third order) of the wave operator
and the induced compact metric. Here we give tools for passing to
the boosted zoom and taking limits of such expressions.

At a fixed wall point (`Site`) consider a sampled connection field
(`s.boosted` for its boosted version; `s.Shot` for Laurent leading
terms). It contributes to variations of both connection equation
and metric; we treat them together as a `Readout` (`s.Read` for
boosted leading terms). `s.read1`, `s.read2`, `s.read3` apply to
physical variations and give their boosted leading terms from
those of inputs. These procedures incorporate multiplicative
rebasing factors (constant in space and likely oscillatory across
samples). The conversion uses `Gear`; one must justify zoom regularity
on a tube for the variation arguments, and locality of the physical
variations.

We use this to prove the Laurent order bootstrap. We get the inputs
for Cauchy uniqueness in the limit:

* `s.equation` (leading wave equation);
* `s.spectrum` (belonging to a generalized eigenspace for the normal
  derivative: high derivatives vanish after stripping oscillations);
* `s.traces` (limit Cauchy data).

Applying uniqueness allows achieving the target order and determining
its leading coefficient across trials (`Site.Trial.attains`). This
then serves in inducting on the word length in the packet argument.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Cubic.Laurent.Wall

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix RealArith

open ZoomCalc Letter
open scoped Matrix FastInstances FastInstances.Elementwise
sb_fix_matrix
open scoped FastAdd ZoomCalc.Fast.Table ZoomCalc.Fast
open Tint (re im)

variable [Zoom]

/-! ## Linear maps on complex variations -/

section

variable [ArcTheory]
  {X A B XC AC BC : Type}
  [AddCommGroup X] [Module K X] [Prices X] [Arcs X] [Cart X]
  [Tint XC X] [Hue X XC]
  [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [Tint AC A] [Hue A AC]
  [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  [Tint BC B] [Hue B BC]
  {f : X → A} {x : X} (h : HolAt f x) (L : A →ₗ[K] B)

include h

theorem var1_linear (u : XC) :
    var1 (fun x => L (f x)) x u = tint L (var1 f x u) := by
  simp only [var1, tint, Tint.re_pack, Tint.im_pack, h.difZ_linear]

theorem var2_linear (u v : XC) :
    var2 (fun x => L (f x)) x u v = tint L (var2 f x u v) := by
  have e (a b) : difZ2 (fun x => L (f x)) x a b = L (difZ2 f x a b) := h.iterZ_linear L 2 ![a,b]
  unfold difZ2 at e
  simp only [var2, tint, tint2, Tint.re_pack, Tint.im_pack, map_add, map_sub, e]

theorem var3_linear (u v w : XC) :
    var3 (fun x => L (f x)) x u v w = tint L (var3 f x u v w) := by
  have e (a b c) : difZ3 (fun x => L (f x)) x a b c = L (difZ3 f x a b c) := h.iterZ_linear L 3 ![a,b,c]
  unfold difZ3 difZ2 at e
  simp only [var3, tint, tint3, Tint.re_pack, Tint.im_pack, map_add, map_sub, e]

end

section

variable {X Y A B : Type}
  [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
  [AddCommGroup A] [Module KC A] [AddCommGroup B] [Module KC B]
  [Tint A X] [Hue X A] [Tint.Plus A X] [Tint.Turns A X]
  [Tint B Y] [Hue Y B] [Tint.Plus B Y] [Tint.Turns B Y]

def complexify (L : X →ₗ[K] Y) : A →ₗ[KC] B where
  toFun := tint L
  map_add' _ _ := by apply Tint.ext <;> simp [tint]
  map_smul' _ _ := by apply Tint.ext <;> simp [tint, Tint.re_cmul, Tint.im_cmul]

end

abbrev FieldC := KV 4 → Paint KC
abbrev FieldK := KV 4 → Paint K

/-- Wave result and metric. -/
abbrev Readout (α : Type) := Paint α × Sq 4 α

open Letter.Gear (Params Move)

def gear (p : Params) (j : Gear.J) : Readout K :=
  (Gear.wave p j, Gear.fabric p j)

def weigh (r : Move) : Readout K →ₗ[K] Readout K :=
  (r.paint 3).prodMap .id

def weight (r : Move) : Readout KC →ₗ[KC] Readout KC :=
  complexify (weigh r)

theorem weight_wave (r) (v : Readout KC) :
    (weight r v).1 = complexify (r.paint 3) v.1 := rfl

theorem weight_metric (r) (v : Readout KC) :
    (weight r v).2 = v.2 :=
  Tint.pack_both v.2

theorem gear_cov {r : Move} (h : r.Good) (p j) :
    weigh r (gear p j) = gear (r.par p) (r.jet j) :=
  Prod.ext (h.wave_par ..).symm (h.fabric_par ..).symm

theorem hol_gear [ArcTheory] {p j} (h : Gear.Regular p j) : HolAt (gear p) j :=
  h.hol_wave.pair h.hol_fabric

section Boost
variable {r : Move} {p j} (h : r.Good)
include h

theorem factors_move :
    FactorsAt (fun x => weigh r (gear p x)) j Set.univ (gear (r.par p)) r.jet :=
  .global trivial (fun _ _ _ _ _ => ⟨trivial, by simp⟩) (fun _ _ => gear_cov h _ _)

variable [ArcTheory] (g : Gear.Regular p j)
include g

theorem move_var1 (u : Bundle (Paint KC)) :
    weight r (var1 (gear p) j u) =
      var1 (gear (r.par p)) (r.jet j) (tint r.jet u) :=
  (var1_linear (hol_gear g) _ _).symm.trans
    ((factors_move h).var1 ⟨trivial,trivial⟩)

theorem move_var2 (u v : Bundle (Paint KC)) :
    weight r (var2 (gear p) j u v) =
      var2 (gear (r.par p)) (r.jet j) (tint r.jet u) (tint r.jet v) :=
  (var2_linear (hol_gear g) _ _ _).symm.trans
    ((factors_move h).var2 ⟨trivial,trivial⟩ ⟨trivial,trivial⟩)

theorem move_var3 (u v w : Bundle (Paint KC)) :
    weight r (var3 (gear p) j u v w) =
      var3 (gear (r.par p)) (r.jet j) (tint r.jet u) (tint r.jet v) (tint r.jet w) :=
  (var3_linear (hol_gear g) _ _ _ _).symm.trans
    ((factors_move h).var3 ⟨trivial,trivial⟩ ⟨trivial,trivial⟩ ⟨trivial,trivial⟩)
end Boost

/-! ## Variations on actual fields -/

def wt (d : Day) (x : KV 4) (y : FieldK) :=
  d.seed.drum.wave d.seed.ink y x

def mt (d : Day) (x : KV 4) (y : FieldK) :=
  d.seed.drum.fabric y x

def raw1 (d : Day) (x : KV 4) (u : FieldC) : Readout KC :=
  (var1 (wt d x) d.y u, var1 (mt d x) d.y u)

def raw2 (d : Day) (x : KV 4) (u v : FieldC) : Readout KC :=
  (var2 (wt d x) d.y u v, var2 (mt d x) d.y u v)

def raw3 (d : Day) (x : KV 4) (u v w : FieldC) : Readout KC :=
  (var3 (wt d x) d.y u v w, var3 (mt d x) d.y u v w)

namespace Site

variable [ArcTheory]

def valid (x : KV 4) : Set FieldK := {y | HolAt y x}

omit [ArcTheory] in
theorem split_valid {u : FieldC} {x} (h : HolAt u x) :
    re u ∈ valid x ∧ im u ∈ valid x :=
  let p := h.linear (Tint.axes K (Paint KC)).toLinearMap
  ⟨p.fst,p.snd⟩

theorem valid_bundle {x} (u) (hu : u ∈ valid x) (v) (hv : v ∈ valid x) (t : K) :
    u + t • v ∈ valid x ∧ bundle x (u+t • v) = bundle x u + t • bundle x v := by
  have g : HolAt (t • v) x := (HolAt.const _).smul hv
  exact ⟨HolAt.add hu g, by rw [bundle_add hu g, bundle_smul hv]⟩

variable {d : Day} (s : Site d)

include s
omit [ArcTheory] in
theorem y_valid (x) : d.y ∈ valid x :=
  ⟨_,s.sound.stored.hol x⟩

variable {b : K} {ξ : KV 4}

local notation "here" => s.atPt b ξ
section

def last := LinearMap.snd K (Paint K) (Sq 4 K)
def first := LinearMap.fst K (Paint K) (Sq 4 K)

local notation "before" => gear (s.rawPar b ξ)
local notation "j₀" => s.rawJet b ξ

theorem factor_metric :
    FactorsAt (mt d here) d.y (valid here) (fun j => last (before j)) (bundle here) :=
  .global (s.y_valid _) valid_bundle (fun _ _ => Gear.fabric_eq ..)

variable [Drums.FrameTheory] [Drums.Theory] (h : (b,ξ) ∈ pad.s)
include h

theorem factor_wave :
    FactorsAt (wt d here) d.y (valid here) (fun j => first (before j)) (bundle here) := by
  refine .localize (s.y_valid here) (valid_bundle (x := here)) (p := 0) (fun y hy hj => ?_)
  have t := s.at_mem h
  have t₁ : here ∈ s.mesh.s := t
  have a : here ∈ Around := s.sub.1 t₁
  apply Gear.wave_eq s.framed a
  have k : HolAt d.seed.ink here := (Gear.fringe_ink s.sound.good).holAt Gear.ribbon_cozy a
  refine ⟨s.framed.velvet.regularAt a, k, hy, ?_⟩
  change (d.seed.drum.fabric y here).det ≠ 0
  rw [Gear.fabric_eq _ d.seed.ink]
  exact ((s.raw_good h).of_mem hj).det.ne_zero

omit [ArcTheory] [Drums.FrameTheory] [Drums.Theory] s h in
theorem pair_back (v : Readout KC) : (tint first v, tint last v) = v :=
  Prod.ext (Tint.pack_both v.1) (Tint.pack_both v.2)

variable {u v w : FieldC}
  (hu : HolAt u (s.atPt b ξ)) (hv : HolAt v (s.atPt b ξ)) (hw : HolAt w (s.atPt b ξ))

include hu in
theorem before1 :
    raw1 d here u = var1 before j₀ (bundle here u) := by
  rewrite [raw1, (s.factor_wave h).var1 (split_valid hu),
    s.factor_metric.var1 (split_valid hu)]
  rewrite [tint_bundle hu]
  have g : HolAt before (bundle here d.y) := hol_gear (s.raw_good h)
  rewrite [var1_linear g first, var1_linear g last]
  exact pair_back _

include hu hv in
theorem before2 :
    raw2 d here u v = var2 before j₀ (bundle here u) (bundle here v) := by
  rewrite [raw2, (s.factor_wave h).var2 (split_valid hu) (split_valid hv),
    s.factor_metric.var2 (split_valid hu) (split_valid hv)]
  rewrite [tint_bundle hu, tint_bundle hv]
  have g : HolAt before (bundle here d.y) := hol_gear (s.raw_good h)
  rewrite [var2_linear g first, var2_linear g last]
  exact pair_back _

include hu hv hw in
theorem before3 :
    raw3 d here u v w = var3 before j₀ (bundle here u) (bundle here v) (bundle here w) := by
  rewrite [raw3, (s.factor_wave h).var3 (split_valid hu) (split_valid hv) (split_valid hw),
    s.factor_metric.var3 (split_valid hu) (split_valid hv) (split_valid hw)]
  rewrite [tint_bundle hu, tint_bundle hv, tint_bundle hw]
  have g : HolAt before (bundle here d.y) := hol_gear (s.raw_good h)
  rewrite [var3_linear g first, var3_linear g last]
  exact pair_back _

end

/-! ## Zoom and rebase -/

variable [Drums.FrameTheory]

def pen (b : K) (n : ℕ) : Paint KC →ₗ[KC] Paint KC :=
  complexify ((s.boost b).paint n)

def draw (b : K) (r : KC) (n : ℕ) (u : FieldC) (ξ : KV 4) : Paint KC :=
  r • s.pen b n (u (s.atPt b ξ))

omit [ArcTheory] in
theorem pen_step (b n v) :
    s.pen b n (b • v) = s.pen b (n+1) v := by
  have h (w : Paint K) :
      (s.boost b).paint n (b • w) = (s.boost b).paint (n+1) w := by
    rw [map_smul]
    funext i
    change b • (b ^ n • (s.boost b).ad (w i)) = b ^ (n+1) • (s.boost b).ad (w i)
    rw [pow_succ', mul_smul]
  change tint _ _ = tint _ _
  unfold tint
  rw [Tint.re_smul, Tint.im_smul, h, h]

omit [ArcTheory] [Drums.FrameTheory] in
theorem slope_atPt (v : KV 4) : HasDifZ (s.atPt b) ξ v (b • v) :=
  ((HasDifZ.const s.x).add ((HasDifZ.const b).smul HasDifZ.id)).congr_value (by simp)

omit [ArcTheory] [Drums.FrameTheory] in
theorem hol_atPt : HolAt (s.atPt b) ξ :=
  (HolAt.const _).add ((HolAt.const _).smul .id)

variable {u : FieldC}

theorem dif_draw (hu : HolAt u here) (r n) (v : KV 4) :
    difZ (s.draw b r n u) ξ v = r • s.pen b (n+1) (difZ u here v) :=
  (((s.slope_atPt v).comp hu).linear ((r • s.pen b n).restrictScalars K)).difZ.trans
    (by
      change r • s.pen b n (difZ u here (b • v)) = _
      rw [hu.difZ_dir_smul, s.pen_step])

theorem dif2_draw (hu : HolAt u here) (r n) (v w : KV 4) :
    difZ (fun η => difZ (s.draw b r n u) η w) ξ v =
      r • s.pen b (n+2) (difZ (fun x => difZ u x w) here v) := by
  have h : HolAt (fun x => difZ u x w) here :=
    (hu.holAt_difZ w).comp (f := fun x => (x,w)) (.pair .id (.const w))
  rw [show n+2 = n+1+1 by rfl, ← s.dif_draw h]
  apply difZ_congr
  filter_upwards [s.hol_atPt.contAtZ.tendsto.eventually hu.eventually] with η hη
  exact s.dif_draw hη ..

theorem bundle_draw (hu : HolAt u here) (r) :
    bundle ξ (s.draw b r 1 u) =
      r • (tint (s.boost b).jet (bundle here u)) :=
  Prod.ext rfl (Prod.ext (funext fun _ => s.dif_draw hu r 1 _)
    (funext fun _ => funext fun _ => s.dif2_draw hu r 1 _ _))

/-! ## Boosted identity for each variation -/

variable [Drums.Theory]
variable (h : (b,ξ) ∈ pad.s) (hb : b ≠ 0)
  (hu : HolAt u (s.atPt b ξ)) {v w : FieldC}
  (hv : HolAt v (s.atPt b ξ)) (hw : HolAt w (s.atPt b ξ))

include h hb hu

theorem identity₁ (r : KC) :
    r • weight (s.boost b) (raw1 d here u) =
      var1 (gear (s.par b ξ)) (s.jet b ξ) (bundle ξ (s.draw b r 1 u)) := by
  rw [s.bundle_draw hu, (hol_gear (s.good h)).var1_linear.map_smul,
    s.par_eq hb, s.jet_eq hb, s.before1 h hu, boost, move_var1 (s.pair.good hb) (s.raw_good h)]

include hv

theorem identity₂ (p q : KC) :
    (p*q) • weight (s.boost b) (raw2 d here u v) =
      var2 (gear (s.par b ξ)) (s.jet b ξ)
        (bundle ξ (s.draw b p 1 u)) (bundle ξ (s.draw b q 1 v)) := by
  have g := hol_gear (s.good h)
  rw [s.bundle_draw hu, s.bundle_draw hv,
    (g.var2_left _).map_smul, (g.var2_right _).map_smul, mul_smul,
    s.par_eq hb, s.jet_eq hb, s.before2 h hu hv, boost,
    move_var2 (s.pair.good hb) (s.raw_good h)]

include hw

theorem identity₃ (p q r : KC) :
    (p*q*r) • weight (s.boost b) (raw3 d here u v w) =
      var3 (gear (s.par b ξ)) (s.jet b ξ)
        (bundle ξ (s.draw b p 1 u)) (bundle ξ (s.draw b q 1 v)) (bundle ξ (s.draw b r 1 w)) := by
  have g := hol_gear (s.good h)
  rw [s.bundle_draw hu, s.bundle_draw hv, s.bundle_draw hw,
    (g.var3_left _ _).map_smul, (g.var3_middle _ _).map_smul, (g.var3_right _ _).map_smul,
    mul_smul, mul_smul, s.par_eq hb, s.jet_eq hb, s.before3 h hu hv hw, boost,
    move_var3 (s.pair.good hb) (s.raw_good h)]

end Site

/-! ## Uniform tube regularity and linearized limit -/

namespace Site

variable [ArcTheory] [Drums.FrameTheory] [Drums.Theory] {d : Day} (s : Site d)

theorem tube :
    Fringe (pad.prod (.whole (disc 0 0))) (-2)
      (fun w => gear (s.par w.1.1 w.1.2) (s.jet w.1.1 w.1.2 + w.2)) := by
  let U := pad.prod (.whole (disc 0 (0 : Gear.J)))
  have g : Fringe (.whole (disc 0 (0 : Gear.J))) 0 id :=
    .whole .id (fun _ hx => by simpa using (mem_disc.mp hx).price) .id
  have r : ∀ w ∈ U.s, Gear.Regular (s.par w.1.1 w.1.2) (s.jet w.1.1 w.1.2 + w.2) :=
    fun _ hw => (s.good hw.1).of_mem (mem_disc.mpr (by simpa using mem_disc.mp hw.2))
  have h : Gear.Bounds U (fun w => s.par w.1.1 w.1.2) (fun w => s.jet w.1.1 w.1.2 + w.2) :=
    ⟨s.fringe_par.left, s.fringe_jet.left.add (g.right.mono (by norm_num)),
      fun _ hw => (r _ hw).value, fun _ hw => (r _ hw).det⟩
  exact h.fringe.pair ((Gear.fringe_fabric h.par h.fst).mono (by norm_num))

def problem (s : Site d) : Cauchy (Paint KC) :=
  Wall.problem s.regular.frame (s.primer 0)

theorem at_limit {ξ} (hξ : ξ ∈ disc 0 0) (j : Bundle (Paint KC)) :
    (var1 (gear (s.par 0 ξ)) (s.jet 0 ξ) j).1 = s.problem.L j := by
  rw [s.jet_zero]
  have h := s.degenerate hξ
  rw [← show tint first (var1 (gear (s.par 0 ξ)) 0 j) = _ from
      (Tint.pack_both (var1 (gear (s.par 0 ξ)) 0 j).1)]
  rw [← var1_linear (hol_gear h.regular)]
  change var1 (Gear.wave (s.par 0 ξ)) 0 j = _
  rw [var1, show difZ (Gear.wave (s.par 0 ξ)) 0 = _ from funext h.difZ_wave]
  rfl

end Site

/-! ## Neumann data

Like the slope operator but evaluated on the boosted background.
It's regular; thus, reverting to physical variables, we can see
a factor of b in the normalized data in addition to the b² from
the weight.
-/

namespace Site

variable {d : Day} [Drums.FrameTheory] (s : Site d)

def neumann (b : K) (ξ : KV 4) : Sq 4 K →ₗ[K] Paint K where
  toFun τ i :=
    let h := (d.seed.drum.blank (s.atPt b ξ))⁻¹ * τ
    (3/2 : K) • Drum.wedge (s.X b ξ) (∑ j, h j i • s.co j b ξ)
  map_add' _ _ := by
    funext i
    simp only [mul_add, Matrix.add_apply, add_smul, Finset.sum_add_distrib,
      Drum.wedge, Matrix.vecMulVec_add, Matrix.add_vecMulVec, add_sub_add_comm, add_mul,
      smul_add, Pi.add_apply]
  map_smul' t _ := by
    funext i
    simp only [Matrix.mul_smul, Matrix.smul_apply, smul_assoc, ← Finset.smul_sum,
      Drum.wedge, Matrix.vecMulVec_smul, Matrix.smul_vecMulVec, ← smul_sub, Matrix.smul_mul,
      Pi.smul_apply, RingHom.id_apply]
    rw [smul_comm]

variable [ArcTheory] {b : K}

theorem neumann_eq_real (hb : b ≠ 0) (ξ τ) :
    (s.boost b).paint 2 (d.seed.drum.slope (s.atPt b ξ) τ) =
      b ^ 3 • s.neumann b ξ τ := by
  funext i
  simp only [Gear.Move.paint, LinearMap.coe_mk, AddHom.coe_mk, Gear.Move.mat_apply,
    Drum.slope, neumann, Pi.smul_apply, map_smul]
  have hx : (s.boost b).s (Drum.X (s.atPt b ξ)) = b • s.X b ξ := by
    rw [s.X_eq hb, smul_inv_smul₀ hb]
  rw [show (s.boost b).b = b from rfl, boost, s.pair.wedge hb]
  rw [← show s.boost b = s.pair.move b from rfl]
  rw [hx, map_sum]
  simp_rw [map_smul, ← s.co_eq hb, Drum.wedge, Matrix.vecMulVec_smul, Matrix.smul_vecMulVec,
    ← smul_sub, Matrix.smul_mul]
  rw [smul_comm (3/2 : K) b, ← mul_smul, ← pow_succ]

theorem neumann_eq (hb : b ≠ 0) (ξ τ) :
    s.pen b 2 (tint (d.seed.drum.slope (s.atPt b ξ)) τ) =
      b ^ 3 • tint (s.neumann b ξ) τ := by
  apply Tint.ext
  · simp only [pen, complexify, LinearMap.coe_mk, AddHom.coe_mk, tint, Tint.re_smul, Tint.re_pack,
      s.neumann_eq_real hb]
  · simp only [pen, complexify, LinearMap.coe_mk, AddHom.coe_mk, tint, Tint.im_smul, Tint.im_pack,
      s.neumann_eq_real hb]

variable [Drums.Theory]

theorem fringe_neumann {p : ℝ} {τ : Sq 4 K} (h : Price p τ) :
    Fringe pad p (fun w => s.neumann w.1 w.2 τ) := by
  have aux := s.fringe_par.snd.fst.fst
  have x : Fringe pad 0 (fun w => s.X w.1 w.2) := aux.fst
  have c (i) : Fringe pad 0 (fun w => s.co i w.1 w.2) := aux.snd.apply i
  have m := Gear.of_velvet s.framed.velvet.blank_inv
  have m := (m.restrict (Mesh.pad_mono s.sub)).comp s.map_at
  have a (i) : Fringe pad p (fun w =>
      ∑ j, ((d.seed.drum.blank (s.atPt w.1 w.2))⁻¹ * τ) j i • s.co j w.1 w.2) :=
    .sum fun j _ => (((m.matMul (.const h)).entry j i).smul (c j)).mono (by rarith)
  have w2 : Price 0 (2 : K)⁻¹ := by simpa [← one_add_one_eq_two] using Price.real 2⁻¹
  have wt : Price 0 (3/2 : K) := by
    simpa [div_eq_mul_inv] using (Price.ofNat 3).mul w2
  refine .pi fun i => ?_
  have t := x.vecMulVec (a i)
  rw [add_comm] at t
  have w := (t.sub ((a i).vecMulVec x)).matMul (.const Gear.price_form)
  exact ((Fringe.const wt).smul w).mono (by rarith)

end Site

/-! ## Dilation samples -/

abbrev scale (S : Samples) (j : K) := S.a j ^ 2

def path (t : K) := dilate t ^ 2

abbrev rect := disk.prod lensMesh.pad

theorem fringe_path : Fringe disk (6/10) path :=
  (fringe_dilate.pow 2).mono (by norm_num)

theorem path_zero : path 0 = 0 := by simp [path, dilate_zero]

theorem path_t (S : Samples) (j) : path (S.t j) = scale S j :=
  congrArg (· ^ 2) (S.dilate_t j)

theorem lens_mem {ξ} (h : ξ ∈ lensMesh.s) : ξ ∈ disc 0 0 :=
  disc_anti (by norm_num) h

theorem map_rect : rect.Map Site.pad (fun w => (path w.1, w.2)) :=
  .pair
    ((fringe_path.map (fun _ hw => mem_disc.mpr (by
      simpa using (fringe_path.price hw).high (by norm_num : (1 : ℝ) / 100 < 6/10)))).comp .left)
    ((lens_fringe.map (fun _ => lens_mem)).comp .right)

variable {S : Samples} {j : K} {ξ : KV 4}

theorem scale_mem (hj : j ∈ S.set) (hξ : ξ ∈ lensMesh.s) :
    (scale S j, ξ) ∈ Site.pad.s := by
  rw [← path_t]
  exact map_rect.maps (x := (S.t j, ξ)) ⟨S.mem hj, hξ⟩

theorem scale_ne (hj : j ∈ S.set) : scale S j ≠ 0 :=
  pow_ne_zero _ (S.ne hj)

/-! ## Reading the variations on samples -/

private theorem real_smul {A B : Type}
    [AddCommGroup A] [Module K A] [Module KC A] [IsScalarTower K KC A]
    [AddCommGroup B] [Module K B] [Module KC B] [IsScalarTower K KC B]
    {f : A → B} (h : IsLinearMap KC f) (a : K) (v) :
    f (a • v) = a • f v := (h.mk' f |>.restrictScalars K).map_smul a v

abbrev Cue := K → KC
abbrev Score := KV 4 → Readout KC

namespace Site

variable {d : Day} [Drums.FrameTheory] (s : Site d)

def boosted (S : Samples) (r : Cue) (u : K → FieldC) (j : K) : FieldC :=
  s.draw (scale S j) (r j) 1 (u j)

/-- Leading coefficient of a connection field in boosted variables. -/
abbrev Shot (S : Samples) (m : ℤ) (r : Cue) (u : K → FieldC) :=
  Shows S lensMesh.pad m (s.boosted S r u)

/-- Leading coefficient of a wave and metric readout. -/
abbrev Read (S : Samples) (m : ℤ) (r : Cue) (w : K → Score) :=
  Shows S lensMesh.pad m (fun j ξ =>
    r j • weight (s.boost (scale S j)) (w j (zoom S s.x j ξ)))

def Clean (S : Samples) (u : K → FieldC) :=
  ∀ j ∈ S.set, ∀ ξ ∈ lensMesh.s, HolAt (u j) (zoom S s.x j ξ)

variable [ArcTheory]

omit [Drums.FrameTheory] in
theorem jet_show {m} {u : K → FieldC} {a : FieldC} (h : Shows S lensMesh.pad m u a) :
    Shows S lensMesh.pad m (fun j ξ => bundle ξ (u j)) (fun ξ => bundle ξ a) :=
  h.pair (.pair
    (.pi fun _ => h.diff lensCozy _)
    (.pi fun _ => .pi fun _ => (h.diff lensCozy _).diff lensCozy _))

variable [Drums.Theory]

theorem tube_rect :
    Fringe (rect.prod (.whole (disc 0 0))) (-2)
      (fun w => gear (s.par (path w.1.1) w.1.2) (s.jet (path w.1.1) w.1.2 + w.2)) := by
  have k : (rect.prod (.whole (disc 0 (0:Gear.J)))).Map (pad.prod (.whole (disc 0 0)))
      (fun w => ((path w.1.1, w.1.2), w.2)) :=
    .pair (map_rect.comp .left) .right
  have h := s.tube.comp k
  exact h

def signal1 (a : FieldC) (ξ : KV 4) :=
  var1 (gear (s.par 0 ξ)) (s.jet 0 ξ) (bundle ξ a)

theorem read1 {l : ℤ} {p : Cue} {u : K → FieldC} {a : FieldC}
    (cu : s.Clean S u) (hu : s.Shot S l p u a) :
    s.Read S l p (fun j x => raw1 d x (u j)) (s.signal1 a) := by
  obtain ⟨_, U, gu, eu⟩ := jet_show hu
  let F (t ξ) := var1 (gear (s.par (path t) ξ)) (s.jet (path t) ξ)
    (U t ξ)
  have t := s.tube_rect.var1
    (f := fun w : K × KV 4 => gear (s.par (path w.1) w.2))
    (y := fun w => s.jet (path w.1) w.2) gu.fringe
  refine ⟨_, F, ⟨t, ?_⟩, ?_⟩
  · intro j hj ξ hξ
    have id := s.identity₁ (scale_mem hj hξ) (scale_ne hj)
      (cu _ hj _ hξ) (p j)
    have g := hol_gear (s.good (scale_mem hj hξ))
    refine id.trans ?_
    show var1 _ _
      (bundle ξ (s.boosted S p u j)) = _
    unfold F
    rw [path_t, gu.sample hj hξ]
    exact real_smul g.var1_linear _ _
  · intro ξ hξ
    unfold F signal1
    rw [path_zero, ← eu hξ]

def signal2 (a b : FieldC) (ξ : KV 4) :=
  var2 (gear (s.par 0 ξ)) (s.jet 0 ξ) (bundle ξ a) (bundle ξ b)

theorem read2 {l m : ℤ} {p q : Cue} {u v : K → FieldC} {a b : FieldC}
    (cu : s.Clean S u) (hu : s.Shot S l p u a)
    (cv : s.Clean S v) (hv : s.Shot S m q v b) :
    s.Read S (l+m) (p*q) (fun j x => raw2 d x (u j) (v j)) (s.signal2 a b) := by
  obtain ⟨_, U, gu, eu⟩ := jet_show hu
  obtain ⟨_, V, gv, ev⟩ := jet_show hv
  let F (t ξ) := var2 (gear (s.par (path t) ξ)) (s.jet (path t) ξ)
    (U t ξ) (V t ξ)
  have t := s.tube_rect.var2
    (f := fun w : K × KV 4 => gear (s.par (path w.1) w.2))
    (y := fun w => s.jet (path w.1) w.2) gu.fringe gv.fringe
  refine ⟨_, F, ⟨t, ?_⟩, ?_⟩
  · intro j hj ξ hξ
    have id := s.identity₂ (scale_mem hj hξ) (scale_ne hj)
      (cu _ hj _ hξ) (cv _ hj _ hξ) (p j) (q j)
    have g := hol_gear (s.good (scale_mem hj hξ))
    refine id.trans ?_
    show var2 _ _
      (bundle ξ (s.boosted S p u j))
      (bundle ξ (s.boosted S q v j)) = _
    unfold F
    rw [path_t, gu.sample hj hξ, gv.sample hj hξ]
    rw [real_smul (g.var2_left _),
      real_smul (g.var2_right _),
      zpow_add₀ (S.ne hj), mul_smul]
  · intro ξ hξ
    unfold F signal2
    rw [path_zero, ← eu hξ, ← ev hξ]

def signal3 (a b c : FieldC) (ξ : KV 4) :=
  var3 (gear (s.par 0 ξ)) (s.jet 0 ξ) (bundle ξ a) (bundle ξ b) (bundle ξ c)

theorem read3 {l m n : ℤ} {p q r : Cue} {u v w : K → FieldC} {a b c : FieldC}
    (cu : s.Clean S u) (hu : s.Shot S l p u a)
    (cv : s.Clean S v) (hv : s.Shot S m q v b)
    (cw : s.Clean S w) (hw : s.Shot S n r w c) :
    s.Read S (l+m+n) (p*q*r) (fun j x => raw3 d x (u j) (v j) (w j)) (s.signal3 a b c) := by
  obtain ⟨_, U, gu, eu⟩ := jet_show hu
  obtain ⟨_, V, gv, ev⟩ := jet_show hv
  obtain ⟨_, W, gw, ew⟩ := jet_show hw
  let F (t ξ) := var3 (gear (s.par (path t) ξ)) (s.jet (path t) ξ)
    (U t ξ) (V t ξ) (W t ξ)
  have t := s.tube_rect.var3
    (f := fun w : K × KV 4 => gear (s.par (path w.1) w.2))
    (y := fun w => s.jet (path w.1) w.2) gu.fringe gv.fringe gw.fringe
  refine ⟨_, F, ⟨t, ?_⟩, ?_⟩
  · intro j hj ξ hξ
    have id := s.identity₃ (scale_mem hj hξ) (scale_ne hj)
      (cu _ hj _ hξ) (cv _ hj _ hξ) (cw _ hj _ hξ) (p j) (q j) (r j)
    have g := hol_gear (s.good (scale_mem hj hξ))
    refine id.trans ?_
    show var3 _ _
      (bundle ξ (s.boosted S p u j))
      (bundle ξ (s.boosted S q v j))
      (bundle ξ (s.boosted S r w j)) = _
    unfold F
    rw [path_t, gu.sample hj hξ, gv.sample hj hξ, gw.sample hj hξ]
    rw [real_smul (g.var3_left _ _),
      real_smul (g.var3_middle _ _),
      real_smul (g.var3_right _ _),
      zpow_add₀ (S.ne hj), zpow_add₀ (S.ne hj), mul_smul, mul_smul]
  · intro ξ hξ
    unfold F signal3
    rw [path_zero, ← eu hξ, ← ev hξ, ← ew hξ]

variable {r : Cue} {m : ℤ}

section
omit [ArcTheory] [Drums.Theory]
variable {s}

theorem Read.zero :
    s.Read S m r (fun _ _ => 0) (fun _ => 0) :=
  Shows.zero.congr_left (fun _ _ _ _ => by rw [map_zero, smul_zero])

theorem Read.add {w w' : K → Score} {b b' : Score}
    (h : s.Read S m r w b) (k : s.Read S m r w' b') :
    s.Read S m r (fun j x => w j x + w' j x) (fun ξ => b ξ + b' ξ) :=
  (Shows.add h k).congr_left (fun _ _ _ _ => by rw [map_add, smul_add])

theorem Read.sum {ι : Type} [Fintype ι] {w : K → KV 4 → ι → Readout KC} {b : ι → Score}
    (h : ∀ i, s.Read S m r (fun j x => w j x i) (b i)) :
    s.Read S m r (fun j x => ∑ i, w j x i) (fun ξ => ∑ i, b i ξ) :=
  (Shows.sum (s := Finset.univ) (fun i _ => h i)).congr_left
    (fun _ _ _ _ => by rw [map_sum, Finset.smul_sum])

end

/-- Leading equation and metric coefficient. `w` is the source made
up of second and third variations on shorter words. -/
theorem equation [Catalyst.Theory]
    {u : K → FieldC} {a : FieldC} {w : K → Score} {b : Score} {g : K → KV 4 → Sq 4 KC}
    (cu : s.Clean S u) (hu : s.Shot S m r u a) (hw : s.Read S m r w b)
    (eqn : ∀ j ∈ S.set, ∀ ξ ∈ lensMesh.s,
      let x := zoom S s.x j ξ
      raw1 d x (u j) + w j x = (0, g j x)) :
    (∀ ξ ∈ lensMesh.s, s.problem.L (bundle ξ a) = -(b ξ).1) ∧
    Shows S lensMesh.pad m (fun j ξ => r j • g j (zoom S s.x j ξ))
      (fun ξ => (s.signal1 a ξ + b ξ).2) := by
  have e := Read.add (s.read1 cu hu) hw
  constructor
  · intro ξ hξ
    have t := Shows.vanish (Shows.fst e) hξ (fun j hj => by
      dsimp only
      rw [eqn j hj _ hξ, Prod.smul_fst, weight_wave, map_zero, smul_zero])
    rw [Prod.fst_add, signal1, s.at_limit (lens_mem hξ)] at t
    exact eq_neg_of_add_eq_zero_left t
  · exact (Shows.snd e).congr_left (fun j hj ξ hξ => by
      dsimp only
      rw [eqn j hj _ hξ, Prod.smul_snd, weight_metric])

end Site

/-! ## Order and spectrum from a phase -/

section
variable {A A₀ : Type} [Reps A A₀] [Prices A] [Arcs A] [SMul K A]
    {u : K → KV 4 → A} {a : KV 4 → A} {m : ℤ}

theorem hol_lens (h : Shows S lensMesh.pad m u a) : Hol a lensMesh.s :=
  let ⟨_, t⟩ := h.fringe
  t.hol lensCozy lens_zero

end

namespace Site

variable {d : Day} [Drums.FrameTheory] (s : Site d)
  {u : K → FieldC} {m : ℤ} {M : Mesh (KV 4)}

def after (S : Samples) (u : K → FieldC) (j : K) (x : KV 4) :=
  s.pen (scale S j) 1 (u j x)

-- The pen multiplied by a² extends regularly.

theorem order_pen2_real (v : Paint K) :
    Order S M.pad 0 (fun j _ => (s.boost (scale S j)).paint 2 v) := by
  obtain ⟨p,h⟩ := PriceFinite.exists_price v
  let F (t : K) (_ : KV 4) : Paint K := fun i => s.pair.two (path t) (v i)
  have hp : Fringe (disk.prod M.pad) p (Function.uncurry F) :=
    .pi fun i => s.pair.fringe_two ((fringe_path.mono (by norm_num)).left)
      (.const (h i))
  exact (Shows.of_fringe hp).order.congr (fun j hj x _ => by
    ext1 i
    simp only [F, path_t, s.pair.two_eq (scale_ne hj)]; rfl)

theorem order_pen2 (v : Paint KC) :
    Order S M.pad 0 (fun j _ => s.pen (scale S j) 2 v) :=
  (s.order_pen2_real _).via_pack (s.order_pen2_real _)

theorem order_pen (v : Paint KC) :
    Order S M.pad (-2) (fun j _ => s.pen (scale S j) 1 v) :=
  ((s.order_pen2 v).scale (-2)).congr (fun j hj _ _ => by
    have e : scale S j • s.pen (scale S j) 1 v = s.pen (scale S j) 2 v :=
      (((s.pen _ 1).restrictScalars K).map_smul _ _).symm.trans (s.pen_step ..)
    rw [← e, show S.a j ^ (-2 : ℤ) = (scale S j)⁻¹ by
        rw [zpow_neg, show (2:ℤ) = (2:ℕ) by rfl, zpow_natCast],
      inv_smul_smul₀ (scale_ne hj)])

variable {φ : K → KV 4 → K} {θ : KV 4 → K}

theorem sings_after (h : Sings S M.pad m φ u) :
    Sings S M.pad (m-2) φ (s.after S u) := by
  have t := h.order.linear_fam (fun j _ => (s.pen (scale S j) 1).restrictScalars K)
    (fun v => s.order_pen v)
  exact t.congr (fun j _ x _ => map_smul (s.pen ..) _ _)

variable [ArcTheory] [ElemTheory]

def pitch (s : Site d) (θ : KV 4 → K) (v : KV 4) : KC :=
  KC.I * (2 * K.pi : KC) * difZ θ s.x v

variable {a : FieldC} {k : ℤ}

omit [Drums.FrameTheory] in
theorem tone_of_rebase [Catalyst.Theory]
    (c : Wide M) (hx : s.x ∈ M.s) (g : Tempo S M.pad φ θ)
    (h : Sings S M.pad m φ u) (b : Shows S lensMesh.pad k (rebase S s.x φ u) a)
    (v : KV 4) :
    Tone lensMesh.s v (s.pitch θ v) a := by
  have ba := b.unbase c hx g
  have sw := g.wave_lens c hx
  let n := (k-m+1).toNat
  have nil := fun {ξ} (hξ : ξ ∈ lensMesh.s) =>
    ba.zoom_nil h.order c hx n (by unfold n; omega) hξ (fun _ => v)
  have hw : WideZ lensMesh.s := .disc ..
  refine Tone.congr hw
    (Tone.exponential hw (hol_lens sw) ?_ (hol_lens ba) n (fun _ hξ => nil hξ)) ?_
  · have hθ := g.shows.holAt c.cozy hx
    let L : KV 4 →ₗ[K] K := ⟨⟨_, hθ.difZ_dir_add⟩, hθ.difZ_dir_smul⟩
    intro ξ _
    have l : HasDifZ (difZ θ s.x) ξ v (difZ θ s.x v) := HasDifZ.id.linear L
    rw [l.wave.difZ, pitch]; ring
  · intro ξ _
    dsimp only
    rw [smul_smul, ← KC.wave_add, add_neg_cancel, KC.wave_zero, one_smul]

theorem spectrum [Catalyst.Theory] (r : Cue)
    (c : Wide M) (hx : s.x ∈ M.s) (g : Tempo S M.pad φ θ) (h : Sings S M.pad m φ u)
    (hr : ∃ t, ∀ j ∈ S.set, r j = KC.wave (-φ j s.x) * t) :
    Order S lensMesh.pad (m-2) (s.boosted S r u) ∧
    ∀ n a, s.Shot S n r u a → ∀ v, Tone lensMesh.s v (s.pitch θ v) a := by
  obtain ⟨t, e⟩ := hr
  let f := fun j x => t • s.after S u j x
  have gf : Sings S M.pad (m-2) φ f := by
    simpa only [zero_add] using (s.sings_after h).smul_order (Order.const t)
  have eq (j) (hj : j ∈ S.set) ξ : s.boosted S r u j ξ = rebase S s.x φ f j ξ := by
    rw [boosted, draw, e j hj, mul_smul]
    rfl
  exact ⟨(gf.grade c hx g).congr (fun _ hj _ _ => (eq _ hj _).symm),
    fun _ _ ha => s.tone_of_rebase c hx g gf (ha.congr_left (fun _ hj _ _ => eq _ hj _))⟩

end Site

/-! ## From wall to plane -/

namespace Site

variable [ArcTheory] [Drums.FrameTheory] {d : Day} (s : Site d)

open Set AxK

theorem along_plane (hξ : ξ ∈ lensMesh.s) (h : normal s.x ξ = 0) :
    ∃ e : K → KV 4, lensMesh.pad.Path e ∧ e 0 = ξ ∧
      ∀ t ∈ delta, z (s.atPt (path t) (e t)) = 0 := by
  obtain ⟨p, hp, hξp⟩ := lens_high hξ
  have hp0 : 0 ≤ p := by rarith [hp]
  have b : MapsTo (fun t : K => s.x + t • ξ) delta (disc p s.x) :=
    fun t ht => add_mem_disc (by simpa using (show High 0 t from ht).smul_price hξp)
  let f := fun y => Silk.retract (srad s.x) y - s.x
  have f0 : f s.x = 0 := by simp [f, Silk.retract_self]
  let g := fun t : K => f (s.x + t • ξ)
  have ag : Arc g :=
    ((Silk.hol_retract s.around hp0 _).sub (.const _)).arc
      ((Arc.const _).add (Arc.id.smul (Arc.const _))) b
  have dx : dr s.x ⬝ᵥ ξ = 0 := by
    change (-dr s.x) ⬝ᵥ ξ = 0 at h
    simpa [neg_dotProduct] using h
  have dg : shiftZ g 0 = ξ := by
    rw [← slopeZ_eq_shiftZ, slopeZ_zero]
    simpa using ((Silk.hasDifZ_retract s.around dx).sub (HasDifZ.const s.x)).difZ
  have pg : ∀ t ∈ delta, Price p (g t) := fun _ ht =>
    (mem_disc.mp (Silk.retract_mem s.around hp0 (b ht)).1).price
  have pm : MapsTo path delta delta :=
    fun t ht => (fringe_path.price ht).high (by norm_num)
  have path_arc : Arc path := fringe_path.arc (g := fun t => t) ⟨.id,fun _ t => t⟩
  let e := fun t => shiftZ g (path t)
  have e0 : e 0 = ξ := by simp [e, path_zero, dg]
  have em : MapsTo e delta (disc (1/100) 0) := by
    intro t ht
    rw [mem_disc, sub_zero]
    exact (ag.price_shift pg _ (pm ht)).high hp
  refine ⟨e, ⟨⟨ag.shift.comp path_arc pm, ?_⟩, em⟩, e0, ?_⟩
  · rw [e0]
    exact fun _ ht => mem_disc.mpr ((lens_high (em ht)).sub (lens_high hξ))
  · intro t ht
    have w := Silk.retract_mem s.around hp0 (b (pm ht))
    have g0 : g 0 = 0 := by simp [g, f0]
    rw [atPt, smul_shiftZ, g0]
    simpa [g,f] using w.2.trans s.wall

theorem plane_zero [Catalyst.Theory] {m} {f : K → FieldC} {g : FieldC}
    (b : Shows S lensMesh.pad m f g)
    (e : ∀ j ∈ S.set, ∀ η ∈ lensMesh.s, z (zoom S s.x j η) = 0 → f j η = 0)
    (hξ : ξ ∈ lensMesh.s) (h : normal s.x ξ = 0) :
    g ξ = 0 := by
  obtain ⟨c,pc,c0,wc⟩ := s.along_plane hξ h
  obtain ⟨_, F, k, g₀⟩ := b
  have a : Arc (fun t => F t (c t)) :=
    k.fringe.arc ((show disk.Path (fun t => t) from ⟨.id, fun _ ht => ht⟩).pair pc)
  have t : ∀ j ∈ S.set, F (S.t j) (c (S.t j)) = 0 := by
    intro j hj
    have w := wc _ (S.mem hj)
    rw [path_t] at w
    have ht := pc.maps (S.mem hj)
    have e := e j hj _ ht w
    rw [k.sample hj ht] at e
    exact (smul_eq_zero.mp e).resolve_left (zpow_ne_zero _ (S.ne hj))
  have z : F 0 (c 0) = 0 :=
    Samples.eqOn_of_arc a (.const _) t High.zero
  rw [g₀ hξ, ← c0, z]

/-! ## Boundary data -/

omit [ArcTheory] in
theorem normal_shows :
    Shows S lensMesh.pad 0 (fun j ξ => -dr (zoom S s.x j ξ)) (fun _ => -dr s.x) := by
  have w : Wide s.mesh := ⟨s.cozy, le_rfl⟩
  have f := (Gear.of_velvet s.framed.velvet.dr).restrict (Mesh.pad_mono s.sub)
  exact ((Shows.fixed f).on_lens w mem_disc_self).neg

def momentum (S : Samples) (r : Cue) (v : K → FieldC) (j : K) (ξ : KV 4) :=
  r j • s.pen (scale S j) 2 (v j (zoom S s.x j ξ))

omit [ArcTheory] in
theorem momentum_zero (S : Samples) (m : ℤ) (r : Cue) :
    Shows S lensMesh.pad m (s.momentum S r (fun _ _ => 0)) (fun _ => 0) :=
  Shows.zero.congr_left fun _ _ _ _ => by rw [momentum, map_zero, smul_zero]

variable {r : Cue} {m : ℤ}

section
variable [Drums.Theory]

theorem neumann_shows_real (τ : Sq 4 K) :
    Shows S lensMesh.pad 0 (fun j ξ => s.neumann (scale S j) ξ τ) (fun ξ => s.neumann 0 ξ τ) := by
  obtain ⟨_,h⟩ := PriceFinite.exists_price τ
  have f := (s.fringe_neumann h).comp map_rect
  have w := Shows.of_fringe (S := S) (F := fun t ξ => s.neumann (path t) ξ τ)
    f
  simpa only [path_t,path_zero] using w

def send (b ξ) := complexify (A := Sq 4 KC) (B := Paint KC) (s.neumann b ξ)

theorem send_shows (τ : Sq 4 KC) :
    Shows S lensMesh.pad 0 (fun j ξ => s.send (scale S j) ξ τ) (fun ξ => s.send 0 ξ τ) :=
  (s.neumann_shows_real (re τ)).via_pack (s.neumann_shows_real (im τ))

theorem momentum_stress {τ : K → KV 4 → Sq 4 KC} {a}
    (h : Shows S lensMesh.pad (-4) (fun j ξ => r j • τ j (zoom S s.x j ξ)) a) :
    Shows S lensMesh.pad 2
      (s.momentum S r (fun j x => tint (d.seed.drum.slope x) (τ j x)))
      (fun ξ => s.send 0 ξ (a ξ)) := by
  have t := h.linear_fam
    (fun j ξ => (s.send (scale S j) ξ).restrictScalars K)
    (fun ξ => (s.send 0 ξ).restrictScalars K) (fun _ => s.send_shows _)
  refine (t.scale 6).congr_left (fun j hj ξ hξ => ?_)
  have e : S.a j ^ (6 : ℤ) = (scale S j)^3 := by
    rw [scale, ← pow_mul, ← zpow_natCast]; rfl
  change S.a j ^ (6 : ℤ) • s.send _ _ _ = _
  rw [e, map_smul, smul_comm, momentum, show zoom S s.x j ξ = s.atPt (scale S j) ξ by rfl,
    s.neumann_eq (scale_ne hj)]; rfl

end

variable [Catalyst.Theory] {ι : Type} [Fintype ι]

theorem traces {u : ι → K → FieldC} {a : ι → FieldC} {v : K → FieldC} {b : FieldC}
    (cu : ∀ i, s.Clean S (u i)) (hu : ∀ i, s.Shot S m r (u i) (a i))
    (hv : Shows S lensMesh.pad m (s.momentum S r v) b)
    (collapse : ∀ j ∈ S.set, ∀ x, z x = 0 → ∑ i, Cache.traceZ (u i j) x = (0, v j x))
    (hξ : ξ ∈ lensMesh.s) (h : normal s.x ξ = 0) :
    (∑ i, a i ξ) = 0 ∧ ∑ i, difZ (a i) ξ (-dr s.x) = b ξ := by
  constructor
  · refine s.plane_zero (Shows.sum (s := Finset.univ) (fun i _ => hu i)) ?_ hξ h
    intro j hj η hη hz
    have g := congrArg Prod.fst (collapse j hj _ hz)
    simp only [Prod.fst_sum, Cache.traceZ] at g
    rw [show zoom S s.x j η = s.atPt (scale S j) η by rfl] at g
    simp only [boosted, draw, ← Finset.smul_sum, ← map_sum, g, map_zero, smul_zero]
  · have e := Shows.sum (s := Finset.univ) (fun i _ => (hu i).diff_var s.normal_shows lensCozy)
    rw [add_zero] at e
    refine sub_eq_zero.mp (s.plane_zero (e.sub hv) ?_ hξ h)
    intro j hj η hη hz
    rw [sub_eq_zero]
    have g := congrArg Prod.snd (collapse j hj _ hz)
    simp only [Prod.snd_sum, Cache.traceZ] at g
    rw [momentum, ← g, map_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => s.dif_draw (cu i j hj _ hη) _ _ _

end Site

/-! ## The order bootstrap

Here `ι` indexes the splits, `freq` their normal frequencies.
The leading coefficients of the boosted connection fields are
uniquely determined by a source and Cauchy data. -/

namespace Site

open Set

variable {ι : Type} [Fintype ι] [Drums.FrameTheory] {d : Day} (s : Site d)

/-- Limiting conditions: wave equation per split, collapsed Cauchy data. -/
structure Limit (alive : Set ι) (freq : ι → KC)
    (f : ι → Score) (b : FieldC) (a : ι → FieldC) : Prop where
  hol (i) : Hol (a i) lensMesh.s
  tone (i) : Tone lensMesh.s s.problem.n (freq i) (a i)
  dead : ∀ i ∉ alive, EqOn (a i) 0 lensMesh.s
  wave (i) : ∀ ξ ∈ lensMesh.s, s.problem.L (bundle ξ (a i)) = -(f i ξ).1
  trace : ∀ ξ ∈ lensMesh.s, s.problem.ν ξ = 0 →
    (∑ i, a i ξ) = 0 ∧ (∑ i, difZ (a i) ξ s.problem.n) = b ξ

section
variable [ArcTheory] {s}
  {alive : Set ι} {freq : ι → KC} {a a' : ι → FieldC} {f : ι → Score} {b : FieldC}

theorem Limit.zero (h : s.Limit alive freq 0 0 a) (gap : InjOn freq alive) :
    ∀ i, EqOn (a i) 0 lensMesh.s :=
  s.problem.split _ h.hol (fun i _ hx => (h.wave i _ hx).trans (neg_zero))
    gap h.dead h.tone (fun _ hx e => (h.trace _ hx e).1) (fun _ hx e => (h.trace _ hx e).2)

theorem Limit.unique (h : s.Limit alive freq f b a) (k : s.Limit alive freq f b a')
    (gap : InjOn freq alive) : ∀ i, EqOn (a i) (a' i) lensMesh.s := by
  suffices w : s.Limit alive freq 0 0 (fun i => a i - a' i) from
    fun i _ hx => sub_eq_zero.mp (w.zero gap i hx)
  have t (i) {x} (hx : x ∈ lensMesh.s) := (h.hol i).at_disc hx
  have t' (i) {x} (hx : x ∈ lensMesh.s) := (k.hol i).at_disc hx
  refine
    { hol := fun i => (h.hol i).sub (k.hol i)
      tone := fun i => Tone.sub (.disc ..) (h.hol i) (k.hol i) (h.tone i) (k.tone i)
      dead := fun i hi x hx => ?_
      wave := fun i x hx => ?_
      trace := fun x hx he => ?_ }
  · rw [Pi.sub_apply, h.dead i hi hx, k.dead i hi hx, sub_self]; rfl
  · rw [bundle_sub (t i hx) (t' i hx), map_sub, h.wave i x hx, k.wave i x hx]
    simp
  · have e (i) : difZ (a i - a' i) x s.problem.n = _ := (t i hx).difZ_sub (t' i hx) _
    obtain ⟨u,v⟩ := h.trace x hx he
    obtain ⟨u',v'⟩ := k.trace x hx he
    simp [e, Finset.sum_sub_distrib, u, v, u', v']

end

/-- Inputs to the bootstrap. Order target `n`, oscillation factor `r`
(shared across splits), connection fields `u`, metric fields `g`.

* At the samples, split wave equation and metric readout identity.
* At the samples, collapse for wall traces.
* Source `w` and data `v` of order `n` when boosted and rebased,
  with leading coefficients `f`, `b`.
* Some finite order, and spectrum `freq` at leading order. -/
structure Trial (S : Samples) (n : ℤ) (alive : Set ι) (freq : ι → KC)
    (f : ι → Score) (b : FieldC) (r : Cue)
    (u : ι → K → FieldC) (g : ι → K → KV 4 → Sq 4 KC) : Prop where
  gap : InjOn freq alive
  clean (i) : s.Clean S (u i)
  start : ∃ l, ∀ i, Order S lensMesh.pad l (s.boosted S r (u i))
  tone (i m a) : s.Shot S m r (u i) a → Tone lensMesh.s s.problem.n (freq i) a
  dead : ∀ i ∉ alive, ∀ j ∈ S.set, ∀ ξ ∈ lensMesh.s, u i j (zoom S s.x j ξ) = 0
  source (i) : ∃ w, s.Read S n r w (f i) ∧
    ∀ j ∈ S.set, ∀ ξ ∈ lensMesh.s, let x := zoom S s.x j ξ
      raw1 d x (u i j) + w j x = (0, g i j x)
  data : ∃ v, Shows S lensMesh.pad n (s.momentum S r v) b ∧
    ∀ j ∈ S.set, ∀ x, z x = 0 → ∑ i, Cache.traceZ (u i j) x = (0, v j x)

namespace Trial

variable {s} {m n : ℤ} {alive : Set ι} {freq : ι → KC}
  {f : ι → Score} {b : FieldC} {r : Cue}
  {u : ι → K → FieldC} {g : ι → K → KV 4 → Sq 4 KC}
  (t : s.Trial S n alive freq f b r u g)
  {a : ι → FieldC}

include t

theorem lower (h : m < n) :
    s.Trial S m alive freq 0 0 r u g :=
  ⟨t.gap, t.clean, t.start, t.tone, t.dead,
    fun i => let ⟨_, hw, e⟩ := t.source i; ⟨_, hw.order.lower h, e⟩,
    let ⟨_, hv, e⟩ := t.data; ⟨_, hv.order.lower h, e⟩⟩

variable [ArcTheory] [Drums.Theory] [Catalyst.Theory]

theorem limit (hu : ∀ i, s.Shot S n r (u i) (a i)) :
    s.Limit alive freq f b a where
  hol i := hol_lens (hu i)
  tone i := t.tone i _ _ (hu i)
  dead i hi ξ hξ := (hu i).vanish hξ fun j hj => by
    have e : u i j (s.atPt (scale S j) ξ) = 0 := t.dead i hi j hj _ hξ
    rw [boosted, draw, e, map_zero, smul_zero]
  wave i :=
    let ⟨_, hw, e⟩ := t.source i; (s.equation (t.clean i) (hu i) hw e).1
  trace _ hξ h :=
    let ⟨_, hv, e⟩ := t.data; s.traces t.clean hu hv e hξ h

/-- Raise the order toward target. If below, then the leading
coefficients are forced to vanish by homogeneous Cauchy uniqueness
and independence. -/
theorem order (h : m ≤ n) : ∀ i, Order S lensMesh.pad m (s.boosted S r (u i)) := by
  obtain ⟨l,h₀⟩ := t.start
  rcases le_total m l with e | e
  · exact fun i => (h₀ i).mono e
  induction m, e using Int.leInduction with
  | base => exact h₀
  | succ m _ ih =>
    choose a ha using ih (by omega)
    have z := (t.lower (by omega : m < n)).limit ha
    exact fun i => (ha i).raise (fun _ hx => z.zero t.gap i hx)

theorem exists_limit : ∃ a, s.Limit alive freq f b a := by
  choose a ha using t.order le_rfl
  exact ⟨_,t.limit ha⟩

/-- The trial attains its target with prescribed coefficients.
These can thus be shared between packets. -/
theorem attains (h : s.Limit alive freq f b a) (i) :
    s.Shot S n r (u i) (a i) ∧
    Shows S lensMesh.pad n (fun j ξ => r j • g i j (zoom S s.x j ξ))
      (fun ξ => (s.signal1 (a i) ξ + f i ξ).2) := by
  choose a' ha' using t.order le_rfl
  have hu := (ha' i).congr_right (fun _ hx => (t.limit ha').unique h t.gap i hx)
  obtain ⟨_, hw, eqn⟩ := t.source i
  exact ⟨hu, (s.equation (t.clean i) hu hw eqn).2⟩

end Trial
end Site

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Cubic.Laurent.Wall
