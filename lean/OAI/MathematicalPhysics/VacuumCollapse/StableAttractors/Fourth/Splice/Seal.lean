module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Splice.Leg
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewFog
import Mathlib.MeasureTheory.Integral.Bochner.Set
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcChord
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDHSum
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstCLM
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcNorm2
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSatBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FIO.API
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierHaar

/-!
# One leg as an FIO

Either end of a window. For a lit port the passage seam → section,
in frozen colors and normalization, is backed by a sharp FIO:

* `Tint` for the weighted data, with blocks orthogonal;
  `mat` for the principal matrix, `back` for its right inverse;
  `ink` applies the colors and weights to fields.
* `Seal`: corresponding principal FIO packet family. Needs actual
  support condition, achieved by screening and smooth cutoff after lifting
  to whole space.
* Applies also to mixtures; in particular `entry_sharp` gives the norm
  bound on the entry side.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Splice

set_option autoImplicit false

open Filter Topology

open scoped Dominance EvRW VDom

open Ep (K)
open Run
open Window (Data)
open Torus
open scoped ComplexConjugate Accelerate FastAdditive

set_option synthInstance.maxSize 512

/-! ## Colors and coefficient space -/

/-- Target space, the main colors combined. Domain is `Vec` (seam
coefficients, including start fibers). -/
abbrev Tint (k : Shape) := EuclideanSpace ℂ (Main k)

variable {k : Shape}

/-- Project onto a block. -/
def stain (b : k.Pair) : Tint k →L[ℂ] Color k b :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => WithLp.toLp 2 fun j => x ⟨b, j⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

theorem tint_ext {x y : Tint k} (h : ∀ b, stain b x = stain b y) : x = y := by
  ext ⟨b, j⟩ : 1
  exact congrArg (EuclideanSpace.proj j) (h b)

theorem tint_sq (x : Tint k) : ‖x‖ ^ 2 = ∑ b, ‖stain b x‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq]
  exact Fintype.sum_sigma _

/-- Act block by block. -/
def stainMap (f : (b : k.Pair) → Color k b →L[ℂ] Color k b) : Tint k →L[ℂ] Tint k :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => WithLp.toLp 2 fun i => f i.1 (stain i.1 x) i.2
      map_add' := by intros; simp only [map_add]; rfl
      map_smul' := by intros; simp only [map_smul]; rfl }

theorem stainMap_proj (f : (b : k.Pair) → Color k b →L[ℂ] Color k b)
    (b : k.Pair) (x : Tint k) : stain b (stainMap f x) = f b (stain b x) := rfl

theorem stainMap_le {f : (b : k.Pair) → Color k b →L[ℂ] Color k b} {a : ℝ}
    (ha : 0 ≤ a) (hf : ∀ b, ‖f b‖ ≤ a) :
    ‖stainMap f‖ ≤ a := by
  refine ContinuousLinearMap.opNorm_le_bound _ ha fun x => le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, tint_sq, tint_sq, Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ => ?_
  rw [stainMap_proj, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) ((f b).le_of_opNorm_le (hf b) _) _

theorem stainMap_bd {a : ℝ}
    {f : ℋ ((b : k.Pair) → Color k b →L[ℂ] Color k b)}
    (hf : ∀ b, K.Bd a (f b)) :
    K.Bd a (stainMap f) := by
  intro c hc
  have g : Ev (∀ b, ‖f b‖ ≤ K.val ^ c) := Ev.forall_finite.mpr fun b => hf b c hc
  evt [g]
  exact stainMap_le (Real.rpow_nonneg K.pos.le _) g

def splitVec : Vec k ≃ₗᵢ[ℂ] WithLp 2 (EuclideanSpace ℂ (Twin.Idx k.Idx) × Tint k) :=
  PiLp.sumPiLpEquivProdLpPiLp 2 _

def stripVec : Vec k →L[ℂ] Tint k :=
  (WithLp.sndL ..).comp splitVec.toContinuousLinearEquiv.toContinuousLinearMap

def padVec : Tint k →L[ℂ] Vec k :=
  splitVec.symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
    (WithLp.prodContinuousLinearEquiv ..).symm.toContinuousLinearMap ∘L
      ContinuousLinearMap.inr ..

theorem strip_le (x : Vec k) : ‖stripVec x‖ ≤ ‖x‖ :=
  (splitVec x).norm_snd_le.trans (splitVec.norm_map _).le

theorem pad_norm (x : Tint k) : ‖padVec x‖ = ‖x‖ :=
  (splitVec.symm.norm_map (.toLp 2 (0, x))).trans (WithLp.norm_toLp_snd ..)

/-- Basis vector. -/
def peg (f : Fiber k) : Vec k := PiLp.single 2 f 1

lemma peg_eval (f g : Fiber k) : peg f g = if f = g then 1 else 0 :=
  (PiLp.single_apply ..).trans (if_congr eq_comm rfl rfl)

lemma peg_norm (f : Fiber k) : ‖peg f‖ = 1 := by
  rw [peg, PiLp.norm_single, norm_one]

lemma peg_unit (f : Fiber k) (b : k.Pair) : stain b (stripVec (peg f)) = unit f b := by
  ext j : 1
  exact peg_eval f (.inr ⟨b, j⟩)

lemma peg_expand (x : Vec k) : ∑ f, x f • peg f = x := by
  simpa only [PiLp.basisFun_repr, PiLp.basisFun_apply, peg] using (PiLp.basisFun ..).sum_repr x

section Expand

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- Synthesize a map from its values on pegs. -/
def rack : (Fiber k → F) →L[ℂ] Vec k →L[ℂ] F :=
  ∑ f, (ContinuousLinearMap.smulRightL ℂ (Vec k) F (EuclideanSpace.proj f)).comp
    (ContinuousLinearMap.proj f)

lemma rack_apply (u : Fiber k → F) (x : Vec k) : rack u x = ∑ f, x f • u f := by
  simp only [rack, sum_apply]
  rfl

lemma rack_peg (u : Fiber k → F) (f : Fiber k) : rack u (peg f) = u f := by
  simp [rack_apply, peg_eval]

lemma rack_id (A : Vec k →L[ℂ] F) : rack (fun f => A (peg f)) = A := by
  refine ContinuousLinearMap.ext fun x => ?_
  simpa only [map_sum, map_smul, rack_apply] using congrArg A (peg_expand x)

lemma peg_bd {A : ℋ (Vec k →L[ℂ] F)} {a : ℝ}
    (h : ∀ f, K.Bd a (A (peg f))) : K.Bd a A :=
  (((K.const_bd (rack (k := k) (F := F))).clm_apply (.pi h)).mono (zero_add _).le).congr
    (Ev.all (rack_id A))

lemma peg_sym {A : ℋ (X 3 → Vec k →L[ℂ] F)} {y : ℋ (X 3)}
    {c : ℋ (Fin 3 → ℝ)} {r : ℋ ℝ}
    (h : ∀ f, K.g.Sym ⊤ (fun z => A z (peg f)) y c r) :
    K.g.Sym ⊤ A y c r :=
  ((Gauge.Sym.pi h).clm (rack.restrictScalars ℝ)).congr
    (Ev.all (Eventually.of_forall fun z => (rack_id (A z)).symm))

end Expand

variable [Epoch] {R : Region}

/-! ## Principal matrices -/

namespace Port
variable [Cur] (p : Port R k) (i : R.Tile)

/-- Principal matrix of this port, ignoring start fibers. -/
def mat : Vec k →L[ℂ] Tint k :=
  (stainMap fun b => (p.lamp i b).toContinuousLinearMap).comp stripVec

/-- Right inverse, zero on output start coordinates. -/
def back : Tint k →L[ℂ] Vec k :=
  padVec.comp (stainMap fun b => (p.lamp i b).symm.toContinuousLinearMap)

lemma back_right (x : Tint k) : p.mat i (p.back i x) = x :=
  tint_ext fun b => (p.lamp i b).apply_symm_apply (stain b x)

lemma mat_peg (f : Fiber k) (b : k.Pair) :
    stain b (p.mat i (peg f)) = p.lamp i b (unit f b) := by
  rw [← peg_unit]
  rfl

lemma mat_le {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ b, ‖(p.lamp i b).toContinuousLinearMap‖ ≤ a) :
    ‖p.mat i‖ ≤ a :=
  ContinuousLinearMap.opNorm_le_bound _ ha fun x =>
    (ContinuousLinearMap.le_of_opNorm_le _ (stainMap_le ha h) (stripVec x)).trans
      (mul_le_mul_of_nonneg_left (strip_le x) ha)

lemma back_le {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ b, ‖(p.lamp i b).symm.toContinuousLinearMap‖ ≤ a) :
    ‖p.back i‖ ≤ a := by
  refine ContinuousLinearMap.opNorm_le_bound _ ha fun x => ?_
  rw [back, ContinuousLinearMap.comp_apply, pad_norm]
  exact ContinuousLinearMap.le_of_opNorm_le _ (stainMap_le ha h) x

end Port

namespace Stage
variable (s : Stage R k)

def inMax [Cur] := s.inRate + K.val ^ (-δ / 500)
def outMax [Cur] := s.outRate + K.val ^ (-δ / 500)

lemma inMax_nn : Ev (0 ≤ s.inMax) :=
  s.rates_pos.mono fun h => add_nonneg h.1.le (Real.rpow_nonneg K.pos.le _)

lemma outMax_nn : Ev (0 ≤ s.outMax) :=
  s.rates_pos.mono fun h => add_nonneg h.2.le (Real.rpow_nonneg K.pos.le _)

lemma outMax_bd : K.Bd 0 s.outMax := by
  unfold outMax
  vdom [s.rates_bd, s.rates]

end Stage

variable {s : Stage R k} {w : ℋ (ColorMap k)}

namespace Port.Lit
variable {p : ℋ (Port R k)} {i : ℋ R.Tile}

lemma mat_low {L : ℋ (Leg R)} (h : Lit s w L p) (hi : Ev (i ∈ L.tiles)) :
    K.Bd 0 (p.mat i) :=
  ((stainMap_bd (h.bound hi)).clm_comp (K.const_bd stripVec)).mono (add_zero _).le

lemma in_mat (h : Lit s w s.entry p) :
    Ev (∀ i ∈ s.entry.tiles, ‖p.mat i‖ ≤ s.inMax) := by
  refine Ev.forall_dep.mpr fun i => Ev.imp_iff.mpr fun hi => ?_
  evt [s.inMax_nn, Ev.forall_finite.mpr (h.inLamp hi)] with a b
  exact p.mat_le i a b

lemma out_back (h : Lit s w s.exit p) :
    Ev (∀ i ∈ s.exit.tiles,
      ‖p.back i‖ ≤ s.outMax ∧ ∀ x, p.mat i (p.back i x) = x) := by
  refine Ev.forall_dep.mpr fun i => Ev.imp_iff.mpr fun hi => ?_
  evt [s.outMax_nn, Ev.forall_finite.mpr (h.outLamp hi)] with a b
  exact ⟨p.back_le i a b, p.back_right i⟩

end Port.Lit

/-! ## Vectorization -/

section Euclidean
omit [Epoch]
variable {ι : Type} [Fintype ι] {a : ℝ}
variable {𝕜 : Type} [RCLike 𝕜]

def asHilbert : (ι → 𝕜) →L[ℝ] EuclideanSpace 𝕜 ι :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => 𝕜)).symm.toContinuousLinearMap

lemma e_bd {x : ℋ (EuclideanSpace 𝕜 ι)} (h : ∀ i, K.Bd a (x i)) : K.Bd a x :=
  .of_dom ((Gauge.Dom.pi fun i => (h i).dom).clm asHilbert)

lemma tint_bd {x : ℋ (Tint k)} (h : ∀ b, K.Bd a (stain b x)) : K.Bd a x :=
  e_bd fun i => (h i.1).mono_left (Ev.all (PiLp.norm_apply_le (stain i.1 x) i.2))

/-- Raw vectorization. -/
def raw (d : Data k) (y : X 3) : Tint k := WithLp.toLp 2 fun i => d i.1 i.2 y

lemma raw_reg {d : ℋ (Data k)} (h : ∀ b j, K.RegT (d b j)) : K.RegT (raw d) :=
  (Scale.RegT.pi_iff.mpr (fun i : Main k => h i.1 i.2)).clm asHilbert

end Euclidean

namespace Stage
open scoped Price
variable (s)

/-- Cost exponent for a block relative to its tint. -/
@[price_unfold] def levelRate (b : k.Pair) : ℝ := s.duty b - s.m / 2

lemma levelRate_pos (b : k.Pair) : 0 < s.levelRate b := by
  fees s [s.duty_ge b]

def weight [Cur] (b : k.Pair) : ℝ := s.freeze * (charge s.x b)⁻¹

lemma weight_mag (b : k.Pair) : K.Mag (-s.levelRate b) (s.weight b) := by
  unfold weight
  dominance only [s.freeze_mag, s.charge_mag b]

lemma weight_bd (b : k.Pair) : K.Bd 0 (s.weight b) :=
  (s.weight_mag b).bd.mono (neg_nonpos.mpr (s.levelRate_pos b).le)

section
variable [Cur] (v : ColorMap k)

/-- Change coordinates and use weighted normalization. -/
def applyTint : Tint k →L[ℂ] Tint k :=
  stainMap fun b => s.weight b • (v b).toContinuousLinearMap.comp
    (EuclideanSpace.equiv _ _).toContinuousLinearMap

/-- Apply weights to a data field. -/
def ink : Data k →ₗ[ℂ] X 3 → Tint k where
  toFun d y := s.applyTint v (raw d y)
  map_add' d e := funext fun y => map_add (s.applyTint v) (raw d y) (raw e y)
  map_smul' c d := funext fun y => map_smul (s.applyTint v) c (raw d y)

lemma ink_proj (d : Data k) (b : k.Pair) (y : X 3) :
    stain b (s.ink v d y) = s.weight b • v b (fun j : Slot k b => d b j y) := rfl

lemma ink_rec (d : Data k) (b : k.Pair) (y : X 3) (h : s.weight b ≠ 0) :
    (s.weight b)⁻¹ • (v b).symm (stain b (s.ink v d y)) = (fun j : Slot k b => d b j y) := by
  rw [ink_proj, ← Complex.coe_smul (s.weight b), map_smul, Complex.coe_smul,
    ContinuousLinearEquiv.symm_apply_apply, inv_smul_smul₀ h]

end

lemma applyTint_bd (hw : Balanced w) : K.Bd 0 (s.applyTint w) := by
  refine stainMap_bd fun b => ?_
  let e := (EuclideanSpace.equiv (Slot k b) ℂ).toContinuousLinearMap
  have h := (hw b).1.clm_comp (K.const_bd e)
  exact ((s.weight_bd b).smul h).mono (by norm_num)

lemma applyTintReal_bd (hw : Balanced w) : K.Bd 0 ((s.applyTint w).restrictScalars ℝ) :=
  (s.applyTint_bd hw).mono_left (Ev.all (by simp))

lemma ink_reg (hw : Balanced w) {d : ℋ (Data k)} (hd : ∀ b j, K.RegT (d b j)) :
    K.RegT (s.ink w d) :=
  (raw_reg hd).clm_modt (s.applyTintReal_bd hw).modt

lemma ink_negl (hw : Balanced w) {d : ℋ (Data k)} {y : ℋ (X 3)}
    (h : ∀ b j, K.Negl (d b j y)) : K.Negl (s.ink w d y) :=
  fun a => ((s.applyTint_bd hw).clm_apply (x := raw d y)
    (e_bd fun i => h i.1 i.2 a)).mono (zero_add _).le

lemma ink_sym (hw : Balanced w) {d : ℋ (Data k)} {m : ℋ (X 3 → ℂ)} {y : ℋ (X 3)}
    {c : ℋ (Fin 3 → ℝ)} {r : ℋ ℝ}
    (h : ∀ b j, K.g.Sym ⊤ (fun z => m z * d b j z) y c r) :
    K.g.Sym ⊤ (fun z => m z • s.ink w d z) y c r := by
  have t : K.g.Sym ⊤ (fun z => m z • raw d z) y c r :=
    (Gauge.Sym.pi fun i : Main k => h i.1 i.2).clm asHilbert
  have u := t.map (Scale.Bd.zero_iff.mp (s.applyTintReal_bd hw))
  simp only [one_mul] at u
  exact u.congr
    (Ev.all (Eventually.of_forall fun z => (map_smul (s.applyTint w) _ _).symm))

lemma ink_inlet {d : ℋ (Data k)} (hw : Balanced w) (hd : s.scene.Ready d) : K.RegT (s.ink w d) :=
  s.ink_reg hw (fun b j => (hd b j).reg)

end Stage

/-! ## Port as FIO columns -/

abbrev Drops (R : Region) (k : Shape) [Cur] := R.Tile → X 3 → Vec k →L[ℂ] Tint k

/-- Witness backing the lit port by sharp FIO data:
* A family of whole-space packet columns with principal matrix `mat`;
* applying A to a peg agrees with the corresponding column of the port
  in ink coordinates on the cube, up to negligible errors;
* zero outside the cube. -/
structure Seal (s : Stage R k) (w : ℋ (ColorMap k)) (L : ℋ (Leg R))
    (p : ℋ (Port R k)) (A : ℋ (Drops R k)) : Prop where
  principal : (s.fio L).Principal A p.mat (δ / 2000)
  agrees {i : ℋ R.Tile} {y : ℋ (X 3)} :
    Ev (i ∈ L.tiles) → Ev (y ∈ cube 3) → ∀ f : Fiber k,
      K.Negl (A i y (peg f) - s.ink w (p.data i f) y)
  support : Ev (∀ i ∈ L.tiles, ∀ y ∉ cube 3, A i y = 0)

namespace Seal
open scoped Sat.Tactic

variable {L : ℋ (Leg R)} {p : ℋ (Port R k)} {i : ℋ R.Tile} {y : ℋ (X 3)}

/-- Cutoff target, chosen by saturation to include all significant values
inside the cube yet only points close at mesh scale. -/
abbrev Screen [Cur] (R : Region) := R.Tile → Set (X 3)

structure Covers (s : Stage R k) (w : ℋ (ColorMap k)) (L : ℋ (Leg R))
    (p : ℋ (Port R k)) (S : ℋ (Screen R)) : Prop where
  near {i : ℋ R.Tile} {y : ℋ (X 3)} :
    Ev (i ∈ L.tiles) → Ev (y ∈ S i) → Leg.Near L i y
  far {i : ℋ R.Tile} {y : ℋ (X 3)} :
    Ev (i ∈ L.tiles) → Ev (y ∈ cube 3) → ¬ Ev (y ∈ S i) →
      ∀ f : Fiber k, K.Negl (s.ink w (p.data i f) y)

lemma screen (hw : Balanced w) (h : Port.Lit s w L p) : ∃ S, Covers s w L p S := by
  let rel (x : ℋ (R.Tile × X 3)) (b : ℋ Bool) :=
    (Ev (b = true) → Leg.Near L x.1 x.2) ∧
    (¬ Ev (b = true) → ∀ f : Fiber k, K.Negl (s.ink w (p.data x.1 f) x.2))
  obtain ⟨u, hu⟩ := Sat.selector (R := rel) (by unfold rel Leg.Near; sati)
  have q (i : ℋ R.Tile) (hi : Ev (i ∈ L.tiles)) (y : ℋ (X 3)) (hy : Ev (y ∈ cube 3)) :
      rel (i, y) (u (i, y)) := by
    apply hu
    by_cases n : Leg.Near L i y
    · exact ⟨true, fun _ => n, fun hn => (hn (Ev.all rfl)).elim⟩
    · exact ⟨false, fun m => (by cases show false = true from Ev.const_iff.mp m), fun _ f =>
        s.ink_negl hw (fun b j => not_not.mp (mt (h.loc hi hy f b j) n))⟩
  refine ⟨fun i => {y | y ∈ cube 3 ∧ u (i, y) = true}, ?_, ?_⟩
  · intro i y hi hy
    exact (q i hi y (hy.mono fun e => e.1)).1 (hy.mono fun e => e.2)
  · intro i y hi hy hn
    exact (q i hi y hy).2 fun m => hn (hy.and m)

local notation "C" => FIO.Setup.C (Stage.fio s L)

def stencil [Cur] (S : Screen R) (i : R.Tile) := fog (S i) R.h

/-- Pack into columns and cut off. -/
def draw [Cur] (s : Stage R k) (w : ColorMap k) (p : Port R k) (S : Screen R) :
    Drops R k :=
  fun i y => stencil S i y • rack (fun f => s.ink w (p.data i f) y)

lemma draw_peg [Cur] (s : Stage R k) (w : ColorMap k) (p : Port R k) (S : Screen R)
    (i : R.Tile) (y : X 3) (f : Fiber k) :
    draw s w p S i y (peg f) = stencil S i y • s.ink w (p.data i f) y := by
  rw [draw, smul_apply, rack_peg]

lemma mesh_pos (R : Region) [Cur] : 0 < R.h :=
  Real.rpow_pos_of_pos K.pos _

variable {S : ℋ (Screen R)}

lemma stencil_near (c : Covers s w L p S) (hi : Ev (i ∈ L.tiles))
    (hy : Ev (y ∈ tsupport (stencil S i))) : Leg.Near L i y := by
  obtain ⟨z, hz⟩ := Ev.exists_iff.mp (hy.mono fun h => near_of_mem_tsupport_fog (mesh_pos R) h)
  obtain ⟨hz, d⟩ := Ev.and_iff.mp hz
  have n := c.near hi hz
  unfold Leg.Near at n ⊢
  unfold Region.h at d
  vdom [n, d]

lemma stencil_sym (S : ℋ (Screen R)) (i : ℋ R.Tile) (y : ℋ (X 3)) :
    K.g.Sym ⊤ (stencil S i) y (fun _ => K.val ^ R.mesh) 1 := by
  have h := fog_sym K.g (Ev.all (mesh_pos R)) (S i) y
  have e [Cur] : R.h⁻¹ = K.val ^ R.mesh := by rw [Region.h, Real.rpow_neg K.pos.le, inv_inv]
  simp only [e] at h
  exact h

lemma draw_near (c : Covers s w L p S) (hi : Ev (i ∈ L.tiles))
    (hy : Ev (draw s w p S i y ≠ 0)) : Leg.Near L i y := by
  apply stencil_near c hi
  evt [hy]
  apply subset_tsupport
  intro hz
  exact hy (by rw [draw, hz, zero_smul])

lemma cube_near (g : Leg.Good s L) (hi : Ev (i ∈ L.tiles)) (hy : Leg.Near L i y) :
    Ev (y ∈ cube 3) := by
  unfold Leg.Near at hy
  exact (g.inner_pos hi (by vdom [hy, s.rates])).mono fun x => x.2

lemma agrees_draw (c : Covers s w L p S) (hi : Ev (i ∈ L.tiles)) (hy : Ev (y ∈ cube 3))
    (f : Fiber k) : K.Negl (draw s w p S i y (peg f) - s.ink w (p.data i f) y) := by
  simp only [draw_peg]
  by_cases h : Ev (y ∈ S i)
  · evrw [show Ev (stencil S i y = 1) from h.mono fun m => fog_of_mem (mesh_pos _) m]
    simp only [one_smul, sub_self]
    exact fun _ => .zero
  dominance only [c.far hi hy h f, (stencil_sym S i y).val]

lemma wave (hw : Balanced w) (g : Leg.Good s L) (h : Port.Lit s w L p)
    (c : Covers s w L p S) :
    (s.fio L).Wave (draw s w p S) := by
  refine ⟨fun hi hq n => (g.close_iff_near hi hq).mpr (draw_near c hi n), ?_⟩
  -- Demodulated symbol bounds: on each peg, move to the actual lit
  -- data and use symbol bounds near the marker.
  obtain ⟨a, ha⟩ := h.sym
  refine ⟨a, ?_⟩
  intro i hi y
  change K.g.Sym ⊤ ((C).amp (draw s w p S) i) y (fun _ => K.val ^ R.mesh) (K.val ^ a)
  by_cases hy : Ev (y ∈ tsupport (stencil S i))
  case neg =>
    refine Gauge.Sym.zero.congr ?_
    evt [Ev.not_iff.mpr hy] with hn
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hn] with z hz
    simp [FIO.Chart.amp, draw, show stencil S i z = 0 from hz]
  refine peg_sym fun f => ?_
  have r := (stencil_sym S i y).smul (s.ink_sym hw (ha i y hi (stencil_near c hi hy) f))
  simp only [one_mul] at r
  refine r.congr ?_
  evt [g.carrier hi f] with e
  refine Eventually.of_forall fun z => ?_
  change conj ((C).osc (z, (C).p i)) • draw s w p S i z (peg f) = _
  rw [draw_peg, ← e, smul_comm]

omit [Epoch] in
/-- Rescale an approximation to u, replacing ratio f/m by a nearby d. -/
lemma rescale {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u v : ℋ E} {m f d : ℋ ℝ} {a : ℝ}
    (hm : Ev (0 < m)) (hb : K.Bd 0 (f / m)) (he : K.Bd a (f / m - d))
    (hu : K.Bd a (m • u - v)) (hv : K.Bd 0 v) :
    K.Bd a (f • u - d • v) := by
  refine (((hb.smul hu).mono (zero_add _).le).add ((he.smul hv).mono (add_zero _).le)).congr ?_
  evt [hm]
  rw [smul_sub, smul_smul, div_mul_cancel₀ _ hm.ne', sub_smul, sub_add_sub_cancel]

/-- Principal approximation of ink near the marker. This is where we
apply the flux-Δ reconciliation: multiply the lit approximation by
freeze divided by √mass and replace that ratio by √Δ on the principal term. -/
lemma principal_ink (g : Leg.Good s L) (h : Port.Lit s w L p)
    (hi : Ev (i ∈ L.tiles)) (hy : Leg.Near L i y) (f : Fiber k) :
    K.Bd (-δ / 2000) (s.ink w (p.data i f) y -
      (C).osc (y, (C).p i) • ((C).weight i.1 (y, (C).p i) : ℂ) • p.mat i (peg f)) := by
  apply tint_bd
  intro b
  simp only [map_sub, map_smul, Port.mat_peg]
  simp only [Complex.coe_smul]
  let q : ℋ FIO.Phase := (y, (C).p i)
  let osc : ℋ ℂ := (C).osc q
  let bump : ℋ ℝ := R.grid.bump i.1 ((C).left q).1
  let lamp : ℋ (Color k b) := p.lamp i b (unit f b)
  have e := h.error hi hy f b
  evrw [(g.carrier hi f).mono fun e => e y, g.bump_foot hi hy f] at e
  obtain ⟨u, v, r⟩ := g.reconcile hi hy f
  have ho : K.Bd 0 osc :=
    (K.const_bd (1 : ℝ)).mono_left (Ev.all (by
      intro; rw [norm_one]
      exact (Complex.norm_exp_I_mul_ofReal _).le))
  have hb : K.Bd 0 bump :=
    (K.const_bd (1 : ℝ)).mono_left (Ev.all (by
      intro; rw [norm_one, show ‖bump‖ = bump from Real.norm_of_nonneg (R.grid.bump_nonneg ..)]
      exact R.grid.bump_le_one ..))
  have hl : K.Bd 0 lamp :=
    ((h.bound hi b).clm_apply (K.const_bd (unit f b))).mono (add_zero _).le
  have hl : K.Bd 0 (osc • bump • lamp) := (ho.smul (hb.smul hl)).mono (by norm_num)

  refine (rescale u v (r.mono (by fees s)) e hl).congr ?_
  evt []
  rw [smul_comm _ ((C).osc _), smul_smul _ (R.grid.bump _ _),
    s.ink_proj, Stage.weight, ← smul_smul s.freeze]
  refine congrArg (fun z => s.freeze • z - _) ?_
  rw [← Complex.coe_smul (charge s.x b)⁻¹]
  exact (map_smul (w b) _ _).trans (Complex.coe_smul ..)

omit [Epoch] in
lemma demodulate {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {u v : ℋ E} {z : ℋ ℂ} {a : ℝ}
    (h : K.Bd a (u - z • v)) (hz : Ev (‖z‖ = 1)) :
    K.Bd a (conj z • u - v) := by
  refine h.mono_left ?_
  evt [hz]
  nth_rw 1 [← one_mul ‖_‖, ← hz, ← norm_smul, smul_sub, smul_smul,
    Complex.mul_conj', hz]
  simp

lemma principal_error (g : Leg.Good s L) (h : Port.Lit s w L p)
    (c : Covers s w L p S) (hi : Ev (i ∈ L.tiles)) (hy : Leg.Near L i y) :
    K.Bd (-(δ / 2000))
      ((C).amp (draw s w p S) i y - ((C).weight i.1 (y, (C).p i) : ℂ) • p.mat i) := by
  apply peg_bd
  intro f
  rw [← neg_div]
  exact demodulate (((agrees_draw c hi (cube_near g hi hy) f) _).sub_tri
    (principal_ink g h hi hy f)) (Ev.all (Complex.norm_exp_I_mul_ofReal _))

theorem exists_seal (hw : Balanced w) (g : Leg.Good s L) (h : Port.Lit s w L p) :
    ∃ A, Seal s w L p A := by
  obtain ⟨S, c⟩ := screen hw h
  refine ⟨draw s w p S, ?_, fun hi hy => agrees_draw c hi hy, ?_⟩
  · refine ⟨wave hw g h c, by fees s, ?_, fun hi => h.mat_low hi, ?_⟩
    · change _ ≤ R.mesh
      fees s
    · exact fun hi hq hy => principal_error g h c hi ((g.close_iff_near hi hq).mp hy)
  · refine Ev.forall_dep.mpr fun i => Ev.imp_iff.mpr fun hi =>
      Ev.forall_imp.mpr fun y hy => ?_
    by_contra n
    exact (Ev.not_iff.mp hy) (cube_near g hi (draw_near c hi (Ev.not_iff.mpr n)))

end Seal

/-! ## L² tools -/

open MeasureTheory

section
omit [Epoch]
variable {E : Type} [NormedAddCommGroup E] {f : X 3 → E}

lemma n2t_nn (f : X 3 → E) : 0 ≤ n2t f := norm2_nonneg _ _

lemma n2t_smul [NormedSpace ℝ E] (r : ℝ) (f : X 3 → E) :
    n2t (r • f) = ‖r‖ * n2t f :=
  norm2_smul _

lemma n2t_le {r : ℝ} (hr : 0 ≤ r) (h : ∀ y ∈ cube 3, ‖f y‖ ≤ r) :
    n2t f ≤ r := by
  refine le_trans (norm2_mono_ae (memLp_μ (f := fun _ => r) continuous_const _) ?_) ?_
  · exact (ae_cube 3).mono fun y hy => (h y hy).trans (Real.norm_of_nonneg hr).ge
  · simp [norm2_const, Real.norm_of_nonneg hr]

lemma ltwo_eq (h : ∀ y, y ∉ cube 3 → f y = 0) : FIO.Ltwo f = n2t f := by
  unfold FIO.Ltwo n2t norm2
  rw [integral_μ, setIntegral_eq_integral_of_forall_compl_eq_zero]
  · rfl
  intro y hy
  simp [h y hy]

variable {u v : ℋ (X 3 → E)}

lemma n2t_negl (h : ∀ y : ℋ (X 3), Ev (y ∈ cube 3) → K.Negl (u y)) :
    K.Negl (n2t u) := by
  intro a c hc
  have e : Ev (∀ y ∈ cube 3, ‖u y‖ ≤ K.val ^ c) :=
    Ev.forall_imp.mpr fun y hy => h y hy a c hc
  evt [e]
  rw [Real.norm_of_nonneg (n2t_nn _)]
  exact n2t_le (Real.rpow_nonneg K.pos.le _) e

lemma n2t_close (hu : Ev (Continuous u)) (hv : Ev (Continuous v))
    (h : ∀ y : ℋ (X 3), Ev (y ∈ cube 3) → K.Negl (u y - v y)) :
    K.Negl (n2t u - n2t v) := by
  intro a
  refine (n2t_negl (u := u - v) h a).mono_left ?_
  evt [hu, hv]
  rw [Real.norm_of_nonneg (n2t_nn (u - v))]
  exact abs_norm2_sub_le (memLp_μ hu _) (memLp_μ hv _)

lemma reg_cont [NormedSpace ℝ E] (hu : K.RegT u) : Ev (Continuous u) :=
  (hu.contDiff 0).mono fun h => h.continuous

end

/-! ## Linear combinations -/

namespace Blend

section
variable [Cur] (L : Leg R) (v : Line R k)
variable {E F : Type} [AddCommMonoid E] [Module ℂ E] [AddCommMonoid F] [Module ℂ F]
variable (u : R.Tile → Fiber k → E)

/-- Flattened collection (tile × fiber), convenient when taking
moderate sums. -/
def heap (L : Leg R) (k : Shape) : Finset (R.Tile × Fiber k) := L.tiles ×ˢ Finset.univ

lemma heap_mem (p : R.Tile × Fiber k) : p ∈ heap L k ↔ p.1 ∈ L.tiles := by simp [heap]

/-- Mix a family according to a coefficient line. -/
def mix : E :=
  ∑ i ∈ L.tiles, ∑ f, v i f • u i f

lemma mix_heap : mix L v u = ∑ p ∈ heap L k, v p.1 p.2 • u p.1 p.2 :=
  (Finset.sum_product' ..).symm

lemma mix_map (A : E →ₗ[ℂ] F) :
    A (mix L v u) = mix L v (fun i f => A (u i f)) := by simp [mix]

lemma mix_apply {X : Type} (u : R.Tile → Fiber k → X → E) (x : X) :
    mix L v u x = mix L v (fun i f => u i f x) :=
  mix_map L v u (LinearMap.proj x)

lemma mix_data (u : R.Tile → Fiber k → Data k) (b : k.Pair) (j : Slot k b) :
    mix L v u b j = mix L v (fun i f => u i f b j) :=
  mix_map L v u (LinearMap.proj j ∘ₗ LinearMap.proj b)

lemma mix_smul (c : ℂ) : mix L (c • v) u = c • mix L v u := by
  simp [mix, Finset.smul_sum, smul_smul]

open Classical in
def needle (i : R.Tile) (f : Fiber k) : Line R k := fun j => if j = i then peg f else 0

open Classical in
lemma mix_needle {i : R.Tile} (hi : i ∈ L.tiles) (f : Fiber k) :
    mix L (needle i f) u = u i f := by
  refine (Finset.sum_eq_single_of_mem i hi (f := fun j =>
    ∑ g, needle i f j g • u j g) ?_).trans ?_
  · intro j _ hj; simp [needle, hj]
  · simp [needle, peg_eval]

variable (S : Finset R.Tile)

lemma vec_le {i : R.Tile} (hi : i ∈ S) : ‖v i‖ ≤ size S v :=
  Real.le_sqrt_of_sq_le (Finset.single_le_sum (fun j _ => sq_nonneg ‖v j‖) hi)

lemma size_norm : size S v = ‖(WithLp.toLp 2 fun i : S => v i)‖ := by
  rw [PiLp.norm_eq_of_L2]
  unfold size
  rw [← Finset.sum_attach]
  rfl

lemma size_nonneg : 0 ≤ size S v := Real.sqrt_nonneg _

lemma size_sub (w : Line R k) : |size S v - size S w| ≤ size S (v - w) := by
  simp only [size_norm]
  exact abs_norm_sub_norm_le _ _

lemma size_smul (c : ℂ) : size S (c • v) = ‖c‖ * size S v := by
  simp only [size_norm]
  exact norm_smul c (WithLp.toLp 2 fun i : S => v i)

open Classical in
lemma size_needle {i : R.Tile} (hi : i ∈ S) (f : Fiber k) : size S (needle i f) = 1 := by
  unfold size
  rw [Finset.sum_eq_single_of_mem i hi]
  · simp [needle, peg_norm]
  · intro j _ hj; simp [needle, hj]

end

section
variable [Cur] (L : Leg R) (T : Finset R.Tile) (u : R.Tile → Fiber k → Line R k)

/-- Upgrade the norm bound from the unit sphere. -/
lemma size_scale (c : ℝ)
    (h : ∀ v, size L.tiles v = 1 → size T (mix L v u) ≤ c) (v : Line R k) :
    size T (mix L v u) ≤ c * size L.tiles v := by
  rcases (size_nonneg v L.tiles).eq_or_lt with hz | hp
  · have p : mix L v u = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have e := norm_le_zero_iff.mp ((vec_le v L.tiles hi).trans hz.ge)
      simp [e]
    simp [p, hz.symm, show size T (0 : Line R k) = 0 by simp [size]]
  · let b : ℂ := (size L.tiles v : ℂ)⁻¹
    have hb : ‖b‖ = (size L.tiles v)⁻¹ := by simp [b, abs_of_pos hp]
    have g := h (b • v) (by rw [size_smul, hb, inv_mul_cancel₀ hp.ne'])
    rw [mix_smul, size_smul, hb, inv_mul_le_iff₀ hp, mul_comm _ c] at g
    exact g

end

variable {L : ℋ (Leg R)} {i : ℋ R.Tile} {p : ℋ (Port R k)} {v : ℋ (Line R k)}

/-- Moderate Euclidean norm on the tile set. -/
def Moderate (L : ℋ (Leg R)) (v : ℋ (Line R k)) : Prop := K.Modt (size L.tiles v)

lemma moderate_unit (h : Ev (size L.tiles v = 1)) : Moderate L v := by
  unfold Moderate
  vdom [h]

lemma Moderate.vec (hv : Moderate L v) (hi : Ev (i ∈ L.tiles)) : K.Modt (v i) := by
  unfold Moderate at hv
  vdom [hv, hi.mono fun h => vec_le v L.tiles h]

lemma Moderate.coeff (hv : Moderate L v) (hi : Ev (i ∈ L.tiles)) (f : ℋ (Fiber k)) :
    K.Modt (v i f) := by
  vdom [hv.vec hi, Ev.all (PiLp.norm_apply_le (v i) f)]

lemma heap_card (g : Leg.Good s L) :
    K.Modt (Nat.cast (R := ℝ) (heap L k).card) := by
  simp only [heap, Finset.card_product, Nat.cast_mul]
  vdom [g.card]

lemma heap_mem_ev {j : ℋ (R.Tile × Fiber k)} (h : Ev (j ∈ heap L k)) :
    Ev (j.1 ∈ L.tiles) := h.mono fun e => (heap_mem _ _).mp e

lemma size_negl (g : Leg.Good s L)
    (h : ∀ i : ℋ R.Tile, Ev (i ∈ L.tiles) → K.Negl (v i)) :
    K.Negl (size L.tiles v) := by
  have h : K.Negl (∑ i ∈ L.tiles, ‖v i‖ ^ 2) :=
    Scale.Negl.dhsum g.card.modt fun i hi => by dominance only [h i hi]
  unfold size
  intro a c hac
  evt [h (a + a) (c + c) (add_lt_add hac hac)] with h
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_le_iff, sq, ← Real.rpow_add K.pos]
  exact ⟨Real.rpow_nonneg K.pos.le _, (le_abs_self _).trans h⟩

lemma mix_negl {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (g : Leg.Good s L) (hv : Moderate L v)
    {u : ℋ (R.Tile → Fiber k → E)}
    (h : ∀ i : ℋ R.Tile, Ev (i ∈ L.tiles) → ∀ f : Fiber k, K.Negl (u i f)) :
    K.Negl (mix L v u) := by
  simp only [mix_heap]
  refine Scale.Negl.dhsum (heap_card g) fun j hj => ?_
  have hi := heap_mem_ev hj
  obtain ⟨f, hf⟩ := Ev.exists_const j.2
  evrw [hf]
  dominance only [h j.1 hi f, hv.coeff hi f]

lemma inlet_sum {ι : ℋ Type} [∀ [Cur], Nonempty ι]
    {S : ℋ (Finset ι)} {f : ℋ (ι → X 3 → ℂ)}
    (hc : K.Modt (Nat.cast (R := ℝ) S.card))
    (h : ∀ i : ℋ ι, Ev (i ∈ S) → s.scene.Inlet (f i)) :
    s.scene.Inlet (∑ i ∈ S, f i) := by
  have r (i : ℋ ι) (hi : Ev (i ∈ S)) := (h i hi).reg
  constructor
  · exact (Scale.RegT.finsetSum' hc r).congr (Ev.all (by intro; funext; simp))
  · intro k hk
    obtain ⟨i, hi, hs⟩ := hk.of_sum' hc r
    exact (h i hi).spec k hs

lemma inlet_smul {z : ℋ ℂ} {u : ℋ (X 3 → ℂ)}
    (hz : K.Modt z) (hu : s.scene.Inlet u) : s.scene.Inlet (z • u) := by
  refine ⟨hu.reg.csmul hz, fun k hk => hu.spec k ?_⟩
  obtain ⟨j, hj, hs⟩ := Scale.Spec.of_mul hk (.const hz) hu.reg
  evrw [hj.of_const] at hs
  simpa only [sub_zero] using hs

set_option backward.isDefEq.respectTransparency.types false in
lemma mix_ready (g : Leg.Good s L) (h : Port.Lit s w L p) (hv : Moderate L v) :
    s.scene.Ready (mix L v p.data) := by
  intro b j
  simp only [mix_data]
  simp only [mix_heap]
  refine inlet_sum (heap_card g) fun q hq => ?_
  have hi := heap_mem_ev hq
  refine inlet_smul (hv.coeff hi q.2) ?_
  obtain ⟨f, hf⟩ := Ev.exists_const q.2
  evrw [hf]
  exact h.ready hi f b j

end Blend

open Blend

namespace Seal
variable {L : ℋ (Leg R)} {p : ℋ (Port R k)} {y : ℋ (X 3)}

local notation "C" => FIO.Setup.C (Stage.fio s L)

/-! ## Synthesis and its sharp bound -/

variable {A : ℋ (Drops R k)} {v : ℋ (Line R k)}

lemma synth_ltwo (a : Seal s w L p A) :
    Ev (FIO.Ltwo ((C).synth A v) = n2t ((C).synth A v)) := by
  evt [a.support] with e
  apply ltwo_eq
  intro y hy
  rw [FIO.Chart.synth_apply]
  exact Finset.sum_eq_zero fun i hi => by rw [e i hi y hy]; rfl

lemma synth_agrees (a : Seal s w L p A) (g : Leg.Good s L) (hv : Moderate L v)
    (hy : Ev (y ∈ cube 3)) :
    K.Negl ((C).synth A v y - s.ink w (mix L v p.data) y) := by
  have h := mix_negl g hv (u := fun i f => A i y (peg f) - s.ink w (p.data i f) y)
    (fun i hi f => a.agrees hi hy f)
  intro z
  refine (h z).congr ?_
  evt []
  rw [FIO.Chart.synth_apply, mix_map, mix_apply]
  simp only [mix, smul_sub, Finset.sum_sub_distrib, ← map_smul, ← map_sum, peg_expand]

lemma synth_cont (a : Seal s w L p A) (g : Leg.Good s L) (hv : Moderate L v) :
    Ev (Continuous ((C).synth A v)) := by
  have h := a.principal.toWave.synth_field g.good hv
  simp only [continuous_iff_continuousAt]
  exact Ev.forall_iff.mpr fun y => (h.regular y 0 le_top).mono fun h => h.continuousAt

lemma synth_close (a : Seal s w L p A) (hw : Balanced w) (g : Leg.Good s L)
    (h : Port.Lit s w L p) (hv : Moderate L v) :
    K.Negl (FIO.Ltwo ((C).synth A v) - n2t (s.ink w (mix L v p.data))) := by
  evrw [a.synth_ltwo (v := v)]
  exact n2t_close (a.synth_cont g hv) (reg_cont (s.ink_inlet hw (mix_ready g h hv)))
    fun _ hy => a.synth_agrees g hv hy

end Seal

/-- Sharp estimate at the entry: coefficient ℓ² → weighted L². -/
lemma entry_sharp {p : ℋ (Port R k)} (hw : Balanced w) (h : Port.Lit s w s.entry p)
    {v : ℋ (Line R k)} (hv : Ev (size s.entry.tiles v = 1)) :
    Ev (n2t (s.ink w (mix s.entry v p.data)) ≤ s.inRate + K.val ^ (-δ / 5000)) := by
  obtain ⟨A, a⟩ := Seal.exists_seal hw s.entry_good' h
  let d : ℋ ℝ := n2t (s.ink w (mix s.entry v p.data))
  let f : ℋ ℝ := FIO.Ltwo ((s.fio s.entry).C.synth A v)
  have n : K.Negl (f - d) := a.synth_close hw s.entry_good' h (moderate_unit hv)
  have e := a.principal.synth_bound s.entry_good'.good s.inMax_nn h.in_mat
  have b : Ev (f ≤ s.inRate + K.val ^ (-δ / 500) + K.val ^ (-(δ / 2000) / 2)) := by
    evt [hv, e]
    change (s.fio s.entry).C.size v = 1 at hv
    exact (e v).trans (by rw [hv, mul_one]; exact le_rfl)
  change Ev (d ≤ _)
  vdom [b, n, s.rates, Ev.all K.pos]

lemma entry_low {p : ℋ (Port R k)} (hw : Balanced w) (h : Port.Lit s w s.entry p)
    {v : ℋ (Line R k)} (hv : Ev (size s.entry.tiles v = 1)) :
    K.Bd 0 (n2t (s.ink w (mix s.entry v p.data))) := by
  vdom [entry_sharp hw h hv, s.rates_bd, s.rates,
    Ev.all (n2t_nn (s.ink w (mix s.entry v p.data)))]

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Splice
