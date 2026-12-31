module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sensors.Query
public import OAI.NumberTheory.Langlands.EN.PredictionAPI
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Listen
import OAI.NumberTheory.Langlands.EN.HeatOps
import OAI.NumberTheory.Langlands.EN.HeatSolar
import OAI.NumberTheory.Langlands.EN.CapAlg
import OAI.NumberTheory.Langlands.EntropyTensorBasic
import OAI.NumberTheory.Langlands.EN.PhysicalBasic
import OAI.NumberTheory.Langlands.FinLaw.Entropy
import OAI.NumberTheory.Langlands.CAT0FourPointComparison

/-!
# Paying for a prediction miss
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sensors
open EN Lab SensorSample _root_.NumberField Real

open ArithmeticShtukas.Pulse

variable {A C : Letter}

lemma ent_comp {D : Type} (p : Piece A C) (y : C → D) :
    ent (y ∘ p) = ent y := by rw [ent, Function.comp_def, ← FinLaw.entropy_map, p.map_unif]

lemma ent_const {D : Type} (d : D) : ent (fun _ : A => d) = 0 :=
  FinLaw.entropy_const ..

variable {F : GField} {W : WorldF F} [Standard W]

lemma tag_cost [PredictionResults] {D : ALab finiteKit} (p q : Piece A D.lab) :
    dist (tag W.gen p) (tag W.gen q) ^ 2 ≤ 4 * ent (fun a => (q a : D) - p a) := by
  have e := predict_tag (Standard.hasRate (W := W)) p q (id : D → D)
  change 1 * (_ - 2 * ent (fun a => (q a : D) - p a)) ≤ _ at e
  rw [pairing, dist_tag_zero_sq, dist_tag_zero_sq, Standard.rate] at e
  linarith

variable {w : FinPlace F} {t : ℝ}

lemma heat_dist (p : Piece A C) {D : Letter} (q : Piece A D)
    (x : State (W.loc w) A) (ht : 0 ≤ t) :
    dist (heat p x t) (heat q x t) ≤ t * dist (tag W.gen p) (tag W.gen q) := by
  have e := (W.sun w).dist_dir_le (tag W.gen p) (tag W.gen q)
  rw [Solar.dir_tag, Solar.dir_tag] at e
  exact (Tits.dist_ray_le _ _ x ht).trans (mul_le_mul_of_nonneg_left e ht)

variable [PredictionResults] {D : ALab finiteKit}

abbrev sender (D : ALab finiteKit) (y : A → D) : Map A D.lab := ⟨y,trivial⟩

/-- Start with a cold command (it may in fact be tailored; we just
need lower cap zero). Inverse shear by a variable commanded by it.
The target may be cooled from upper cap t, so the mismatch rises
from zero when we heat it back and we may estimate via directions. -/
lemma miss (ht : 0 ≤ t) (y : A → D)
    {x : State (W.loc w) A} {u : State (W.loc w) D.lab}
    (hx : LowAll x 0) (hu : High (.reg D) u t) :
    dist (x ⊗ₑ u) (push (shear D (sender D y)).symm (x ⊗ₑ u)) ^ 2 ≤
      t^2 * (4 * ent y) := by
  let e := shear D (sender D y)
  let p := Piece.snd A D.lab
  let q := p.pull e
  have a : dist (tag W.gen p) (tag W.gen q)^2 ≤ 4 * ent y := by
    have h : (fun i => (q i : D) - p i) = y ∘ Piece.fst A D.lab :=
      funext fun i => add_sub_cancel_left _ _
    simpa only [h, ent_comp] using tag_cost (W:=W) p q
  let X := x ⊗ₑ warm u (-t)
  have fix : push e X = X := (hx D _).emit_of (hu.warm _) (by linarith)
  have fix' : push e.symm X = X := by conv_lhs => rw [← fix, push_symm_push]
  have read (i) : q (e.symm i) = p i := congrArg p (e.apply_symm_apply i)
  have sq := pow_le_pow_left₀ dist_nonneg (heat_dist p q X ht) 2
  have xh : heat p X t = x ⊗ₑ u := by rw [heat_snd _ _ ht, warm_warm]; simp
  have eh : push e.symm (heat p X t) = heat q X t := by
    rw [push_heat _ _ q (fun i j => by rw [read, read]), fix']
  rw [← eh, xh, mul_pow] at sq
  exact sq.trans (mul_le_mul_of_nonneg_left a (sq_nonneg _))


lemma miss_diag (ht : 0 ≤ t) (y : A → D)
    {x : State (W.loc w) A} {u : State (W.loc w) D.lab}
    (hx : LowAll x 0) (hu : High (.reg D) u t) (he : IsEven D u) :
    dist (x ⊗ₑ u) (listen D y u)^2 ≤ dist x 0 ^ 2 + t^2 * (4 * ent y) := by
  let e := shear D (sender D y)
  let a := x ⊗ₑ u
  let b := (0 : State (W.loc w) A) ⊗ₑ u
  let j := (Gate.refl A).prod (negGate D)
  have je : e.symm.trans j = j.trans e := by
    ext i
    refine Prod.ext rfl ?_
    change -(i.2 + -y i.1) = -i.2 + y i.1
    abel
  have ja : push j a = a := by rw [push_prod, push_refl, he]
  have jb : push j b = b := by rw [push_prod, push_refl, he]
  have equal : dist b (push e.symm a) = dist a (push e.symm b) := by
    rw [← dist_push j, jb, ← push_trans, je, push_trans, ja,
      ← dist_push e.symm, push_symm_push, dist_comm]
  change dist a (push e.symm b)^2 ≤ _
  have ma : dist a (push e.symm a)^2 ≤ _ := miss ht y hx hu
  have mb : dist b (push e.symm b)^2 ≤ _ := miss ht y (lowAll_zero _ _) hu
  have h := CAT0.squared_diagonals a b (push e.symm b) (push e.symm a)
  rw [equal, dist_push, dist_comm b a, dist_comm _ a] at h
  have ab : dist a b = dist x 0 := dist_tens_tens_right ..
  rw [ab] at h
  linarith

lemma predict_heard (ht : 0 ≤ t) {y z : A → D}
    {x v : State (W.loc w) A} {u : State (W.loc w) D.lab}
    (hx : LowAll x 0) (hu : High (.reg D) u t) (he : IsEven D u)
    (hy : Heard D y t u v) (hz : Emit D (sender D z) x u) :
    dist x v ^ 2 ≤ dist x 0 ^ 2 - dist u 0 ^ 2 + t^2 * (4 * ent (y - z)) := by
  have hd : (shear D (sender D y)).symm.trans (shear D (sender D z)) =
      (shear D (sender D (y-z))).symm := by
    ext i
    refine Prod.ext rfl ?_
    change i.2 + -y i.1 + z i.1 = i.2 + -(y i.1 - z i.1)
    abel
  have h := pow_le_pow_left₀ dist_nonneg
    (dist_heat_le (.snd ..) (x ⊗ₑ u) (listen D y u) t) 2
  rw [heat_snd _ _ ht, hy, dist_tens_sq,
    show anchor (W.loc w) D.lab t = warm 0 t from rfl, dist_warm,
    ← dist_push (shear D (sender D z)) (x ⊗ₑ u), hz, listen, ← push_trans, hd] at h
  have total := h.trans (miss_diag ht (y-z) hx hu he)
  linarith

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sensors
