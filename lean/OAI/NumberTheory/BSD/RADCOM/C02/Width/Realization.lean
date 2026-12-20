module
public import OAI.NumberTheory.BSD.RADCOM.C02.Continuation
public import OAI.NumberTheory.BSD.RADCOM.C02.Tape.ModelMaps
public import OAI.NumberTheory.BSD.RADCOM.C02.Tape.Model
public import OAI.NumberTheory.BSD.RADCOM.C02.Witt.DigitAPI
public import OAI.NumberTheory.BSD.RADCOM.C02.Width.Metric
public import OAI.NumberTheory.HeckeWeil.EN.ImageAPI
public import OAI.NumberTheory.HeckeWeil.AR.CallLaw
import OAI.NumberTheory.HeckeWeil.AR.Area
import OAI.NumberTheory.HeckeWeil.AR.Gap
import OAI.NumberTheory.HeckeWeil.EN.Tensor

/-!
# Realization of the model in entropy geometry
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Tape

open OAI.NumberTheory.HeckeWeil AR Ent G C02
open Witt hiding shift

variable {M : WeightPlan} {p : Nat.Primes} {D E : Digit p M}

/-- Transported model-point maps; intermediate between ModelMaps and Model. -/
structure Blueprint (p : Nat.Primes) (G : Geo M.scale) where
  send {D : Digit p M} : D.Pos → G D.reg
  dist_send {D : Digit p M} (x y : D.Pos) :
    dist (send x) (send y) ^ 2 = PosLat.d2 x y
  prod {D E : Digit p M} (x : D.Pos) (y : E.Pos) :
    send (x.prod y) = send x ⊗ₑ send y
  pull (D : Digit p M) {E : Digit p M} (g : RIso D.reg E.reg) (y : E.Pos) :
    g.gate.act (send (Digit.Pos.pull D g.hom y)) = send y
  scalar (D : Digit p M) {t : ℝ} (ht : 0 ≤ t) :
    send (PosLat.shift (⊥ : D.Pos) t) = anchor t

variable [DigitAPI]

namespace ModelMaps

variable {P : Type} {ν : P → ℝ} {T : Stage ν} {a : Anchored M.scale T}
variable {S : Sys M.scale ν} {v : P} (r : ModelMaps p a.r (a.loc v))

lemma zero_move (x : D.Pos) : r.send (PosLat.shift x 0) = r.send x := by
  rw [← dist_eq_zero, ← sq_eq_zero_iff, r.dist_send]
  exact PosLat.d2_same (PosLat.shift_zero x)

lemma parallel (x y : D.Pos) (t : ℝ) (ht : 0 ≤ t) :
    dist (r.send (PosLat.shift x t)) (r.send (PosLat.shift y t)) =
    dist (r.send (PosLat.shift x 0)) (r.send (PosLat.shift y 0)) := by
  rw [r.zero_move, r.zero_move, ← sq_eq_sq₀ dist_nonneg dist_nonneg,
    r.dist_send, r.dist_send, PosLat.d2_shift_shift _ _ ht]

lemma coflow (x : D.Pos) : Coflow a v (fun t => r.send (PosLat.shift x t)) where
  speed ht hu := by
    rw [r.dist_send, PosLat.d2_movement _ ht hu, mul_comm]; rfl
  offset ht := by
    rw [← r.scalar D ht, r.parallel _ _ _ ht, r.scalar D le_rfl, (a.loc_laws v).zero]
    rfl

def continueWith (c : Continuation a S) : Blueprint p (S.L v) where
  send x := c.loc v (r.send x)
  dist_send x y := by
    have h := c.coflow (r.coflow x) (r.coflow y) (r.center _) (r.center _) (r.parallel x y)
    rw [r.zero_move, r.zero_move] at h
    rw [h, r.dist_send]
  prod x y := by rw [r.prod, c.loc_tensor (r.center _) (r.center _)]
  pull D _ g y := by rw [← c.loc_act _ (r.center _), r.pull]
  scalar D _ ht := by rw [r.scalar D ht, c.loc_anchor _ _ ht]

end ModelMaps

namespace Blueprint

variable {G : Geo M.scale} (b : Blueprint p G)

lemma congr_send {x y : D.Pos} (h : PosLat.Same x y) : b.send x = b.send y := by
  rw [← dist_eq_zero, ← sq_eq_zero_iff, b.dist_send]
  exact PosLat.d2_same h

lemma bot_send : b.send (⊥ : D.Pos) = 0 := by
  rw [← b.congr_send (PosLat.shift_zero _), b.scalar D le_rfl, anchor, shift_zero]

omit [DigitAPI] in
lemma posRate : PosLat.rate D.Pos = D.reg.rate := rfl

lemma len_send (x : D.Pos) : AR.len (b.send x) = PosLat.len x := by
  have h := b.dist_send (PosLat.shift ⊥ 1) x
  rw [b.scalar D zero_le_one, anchor, dist_sq_shift, len_zero, ← b.bot_send,
    b.dist_send, G.rate_eq, PosLat.d2_shift _ _ zero_le_one, PosLat.len_bot, posRate] at h
  linarith

lemma shift_send (x : D.Pos) {t : ℝ} (ht : 0 ≤ t) :
    b.send (PosLat.shift x t) = shift (b.send x) t := by
  symm
  rw [← dist_eq_zero, ← sq_eq_zero_iff, dist_sq_shift, dist_comm,
    b.dist_send, G.rate_eq, PosLat.d2_shift _ _ ht, PosLat.d2_same ⟨le_rfl, le_rfl⟩,
    b.len_send, b.len_send, PosLat.len_shift _ ht, posRate]
  ring

lemma emit {x y : D.Pos} (h : x ≤ y) : Emit (b.send y) (Value.id _) (b.send x) := by
  let g : RIso (D.reg ×ₑ D.reg) (D.reg ×ₑ D.reg) := fun i =>
    { toEquiv := Gate.shear (Value.id _) i
      map_add' := by
        rintro ⟨a,b⟩ ⟨c,d⟩
        exact Prod.ext rfl (add_add_add_comm b d a c) }
  unfold Emit
  rw [← b.prod]
  have e := b.pull (D.prod D) g (y.prod x)
  rw [b.congr_send (DigitAPI.pull_shear h g.hom (fun _ _ _ => rfl))] at e
  exact e

lemma isEmitter (x : D.Pos) : IsEmitter (b.send x) := by
  obtain ⟨s, hs, h⟩ := PosLat.bd x
  refine ⟨b.emit le_rfl, 0, s, ?_, ?_⟩
  · rw [Lower, anchor, shift_zero, ← b.bot_send (D := D)]
    exact b.emit bot_le
  · rw [Upper, ← b.scalar D hs]
    exact b.emit h

def em (x : D.Pos) : Em G D.reg := (b.isEmitter x).em

lemma val_em (x : D.Pos) : (b.em x).val = b.send x := rfl

section
variable [EmAPI] [ProjLaw G]

lemma len_em (x : D.Pos) : AR.len (b.em x) = PosLat.len x := by
  rw [← Em.len_val, b.val_em, b.len_send]

lemma shift_em (x : D.Pos) {t : ℝ} (ht : 0 ≤ t) :
    b.em (PosLat.shift x t) = shift (b.em x) t :=
  Em.ext ((b.shift_send x ht).trans (Em.val_shift (b.em x) t).symm)

lemma dist_em (x y : D.Pos) :
    dist (b.em x) (b.em y) ^ 2 = PosLat.d2 x y := by
  rw [← Em.dist_val]
  exact b.dist_send x y

lemma mono_em : Monotone (b.em (D := D)) :=
  fun _ _ h => (Em.emit_iff ..).mp (b.emit h)

lemma inf_le (x y : D.Pos) : b.em (x ⊓ y) ≤ b.em x ⊓ b.em y :=
  le_inf (b.mono_em (PosLat.inf_left ..)) (b.mono_em (PosLat.inf_right ..))

lemma gap_le (x y : D.Pos) :
    gap (b.em x) (b.em y) ≤ PosLat.gap x y := by
  rw [gap_eq, PosLat.gap, ← b.len_em, ← b.len_em]
  exact sub_le_sub le_rfl (len_mono (b.inf_le ..))

open MeasureTheory Set

lemma call_le (x y : D.Pos) (t : ℝ) (ht : 0 ≤ t) :
    call (b.em y) (b.em x) t ≤ PosLat.curve x y t := by
  rw [call, ← b.shift_em _ ht]
  exact b.gap_le ..

variable [DisplAPI.{1}]

lemma area_le (x y : D.Pos) :
    (∫ t in Ioi 0, call (b.em y) (b.em x) t) ≤ PosLat.area x y :=
  setIntegral_mono_on (integrableOn_call ..) (PosLat.curve_int x y) measurableSet_Ioi
    (fun t ht => b.call_le x y t (mem_Ioi.mp ht).le)

lemma call_em (x y : D.Pos) :
    EqOn (call (b.em y) (b.em x)) (PosLat.curve x y) (Ici 0) := by
  refine Measure.eqOn_of_ae_eq (μ := volume) ?_ (call_cont ..).continuousOn
    (PosLat.curve_cont x y) (by simp)
  rw [← Measure.restrict_congr_set Ioi_ae_eq_Ici]
  apply (integral_eq_iff_of_ae_le (integrableOn_call ..) (PosLat.curve_int ..)
    ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => b.call_le x y t (mem_Ioi.mp ht).le)).mp
  change _ = PosLat.area x y
  have e := b.dist_em x y
  rw [← area_bt, area, integral_add (integrableOn_call ..) (integrableOn_call ..), PosLat.d2] at e
  linarith [b.area_le x y, b.area_le y x]

lemma gap_em (x y : D.Pos) : gap (b.em x) (b.em y) = PosLat.gap x y := by
  have h := b.call_em x y (self_mem_Ici (a := 0))
  rwa [call, shift_zero, PosLat.curve, PosLat.gap_congr _ (PosLat.shift_zero _)] at h

lemma inf_em (x y : D.Pos) : b.em (x ⊓ y) = b.em x ⊓ b.em y := by
  apply eq_of_len_eq (b.inf_le x y)
  have h := b.gap_em x y
  rw [gap_eq, PosLat.gap, b.len_em] at h
  rw [b.len_em, sub_right_inj.mp h]

lemma sup_em (x y : D.Pos) : b.em (x ⊔ y) = b.em x ⊔ b.em y := by
  symm
  apply eq_of_len_eq (sup_le (b.mono_em (PosLat.sup_left ..)) (b.mono_em (PosLat.sup_right ..)))
  have h := b.gap_em x y
  rw [gap_eq_sup, PosLat.gap_alt, b.len_em] at h
  rw [b.len_em, sub_left_inj.mp h]

omit [DisplAPI.{1}] in
lemma bot_em : b.em (⊥ : D.Pos) = 0 :=
  Em.ext (b.bot_send.trans Em.val_zero.symm)

end

variable [ImageAPI] [ProjLaw G] [EA G]

omit [EA G] in
lemma prod_em (x : D.Pos) (y : E.Pos) : b.em (x.prod y) = b.em x ⊞ₑ b.em y := by
  apply Em.ext
  rw [Em.val_box]
  exact b.prod x y

variable [DisplAPI.{1}]

lemma pull_em (D : Digit p M) (f : RHom D.reg E.reg) (y : E.Pos) :
    b.em (Digit.Pos.pull D f y) = Ent.pull 0 f.val (b.em y) := by
  let g : RIso (E.reg ×ₑ D.reg) (D.reg ×ₑ E.reg) := fun i =>
    { toEquiv := (Gate.difference f.val).symm i
      map_add' := by
        rintro ⟨w,x⟩ ⟨y,z⟩
        refine Prod.ext rfl ?_
        change w + y + f i (x + z) = (w + f i x) + (y + f i z)
        rw [map_add, add_add_add_comm] }
  have tw (x : D.Pos) : b.em (Digit.Pos.pull (E.prod D) g.hom (x.prod y)) =
      twist f.val (b.em x) (b.em y) := by
    apply Em.ext
    rw [f.quasi.val_twist, b.val_em, b.val_em, b.val_em, ← b.prod, ← b.pull (E.prod D) g (x.prod y)]
    exact (Gate.act_symm_act ..).symm
  have h := DigitAPI.twist_sup (⊥ : D.Pos) y f g.hom (fun _ _ _ => rfl)
  have e := ((b.mono_em h.2).antisymm (b.mono_em h.1))
  have z : anchor 0 ≤ (0 : Em G D.reg) := by simp [anchor]
  rw [b.prod_em, b.sup_em, b.sup_em, tw, b.prod_em, b.bot_em, f.quasi.sup_twist z] at e
  have pos : 0 ≤ b.em (Digit.Pos.pull D f y) := by
    rw [← b.bot_em]; exact b.mono_em bot_le
  have pos' := f.quasi.pull_lower 0 (b.em y)
  rw [anchor, shift_zero] at pos'
  rw [sup_eq_right.mpr pos, sup_eq_right.mpr pos'] at e
  exact ((Em.box_le_box ..).mp e.le).2.antisymm ((Em.box_le_box ..).mp e.ge).2

/-- Realization in entropy geometry. -/
def model : Model p G where
  send := b.em
  dist_send := b.dist_em
  len_send := b.len_em
  mono := fun h => b.mono_em h
  bot _ := b.bot_em
  inf := b.inf_em
  sup := b.sup_em
  shift := b.shift_em
  prod := b.prod_em
  pull D _ := b.pull_em D

lemma val_model (x : D.Pos) : (b.model.send x).val = b.send x := rfl

end Blueprint

end OAI.NumberTheory.BSD.RADCOM.Tape
