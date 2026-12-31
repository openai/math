module

public import OAI.NumberTheory.Langlands.MixedMaxAPI
public import OAI.NumberTheory.Langlands.LMS.SyncAPI
public import OAI.NumberTheory.Langlands.LMS.TitsAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Linearize.API
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NeutralCat
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Factory
public import OAI.NumberTheory.Langlands.Achievement
public import OAI.NumberTheory.Langlands.OC.Input
public import OAI.NumberTheory.Langlands.Separation.Meso

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.AssemblyBounds
public import OAI.NumberTheory.Langlands.AssemblyReprise
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.DuoSync
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NeutralCut
import OAI.NumberTheory.Langlands.FlagsEmbedding
import OAI.NumberTheory.Langlands.ConeContraction
import OAI.NumberTheory.Langlands.Lovasz
import OAI.NumberTheory.Langlands.Score.ScoreAffine

/-!
# Assembly theorem in the prescribed coordinates argument

For one fixed field and scale. Turns synchronized quotes into an arithmetic via
the linearization theorem, using a mixed system on the decorated rows. Assay graph
caps give OC input in this same arithmetic. Tracing successful germs through
synchronization into neutral scores yields the simultaneous separation flags.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

open LMS
attribute [local instance] Measured.rows

set_option autoImplicit false

section
variable (D : Ac.{0}) [Abel D] [Tensor D] [Measured D]
  [TensorMeasured D] [LengthComplete D]

public def record : Recording (flags D) where
  cut x := x.val.toScore.ge
  inj := fun h => Flags.ext (Score.ext h)
  anti x := x.val.toScore.ge_antitone
  scalar A s t := by
    change ((Score.constant 0).addConst s).ge t = _
    simp only [Score.ge_addConst, Score.ge_constant, sub_nonpos]
  sup _ _ _ := rfl
  inf _ _ _ := rfl
  act _ _ _ := rfl
  sum _ _ _ _ := rfl
  pos A := A.dim_pos
  log x := x.val.toScore
  ge _ _ := rfl
  metric {A} x y := by
    rw [Score.nd2, Sb.rk_top]
    change Flags.Pt A at x y
    change dist x.val y.val / √A.dim = dist x y
    rw [Weight.dist_eq]
    change _ = √A.dim⁻¹ * _
    rw [Real.sqrt_inv, div_eq_inv_mul]

end

section
variable {X : Type} [Lattice X] [Ranked X] [BT X] [Zero X]
  {L : Type} [Lattice L] [BoundedOrder L]

/-- In rank geometry the indicator relation can be read from levels. -/
lemma lamp
    (f : X → ℝ → L)
    (inj : Function.Injective f)
    (scalar : ∀ s t, f (shift 0 s) t = if t ≤ s then ⊤ else ⊥)
    (translate : ∀ x s t, f (shift x s) t = f x (t - s))
    (sup : ∀ x y t, f (x ⊔ y) t = f x t ⊔ f y t)
    (inf : ∀ x y t, f (x ⊓ y) t = f x t ⊓ f y t)
    {x : X} {D : L} (label : ∀ t, f x t = if t ≤ 0 then ⊤ else if t ≤ 1 then D else ⊥) :
    IsLamp x := by
  constructor
  · rw [← shift_zero (0 : X), ← sup_eq_right]
    exact inj (funext fun t => by rw [sup, scalar, label]; split <;> simp)
  · rw [← sup_eq_right]
    refine inj (funext fun t => ?_)
    rw [sup, scalar, label]
    by_cases h : t ≤ 1
    · rw [ite_eq_left h, ite_eq_left h, sup_top_eq]
    have h' : ¬ t ≤ 0 := fun h' => h (h'.trans zero_le_one)
    rw [ite_eq_right h', ite_eq_right h, ite_eq_right h, sup_bot_eq]
  let y : X := shift 0 (1/2)
  have he : shift (x ⊓ y) (1/2) = x ⊔ y := by
    refine inj (funext fun t => ?_)
    rw [translate, inf, sup, scalar, scalar]
    by_cases h : t ≤ 1/2
    · rw [ite_eq_left h, sup_top_eq, label, ite_eq_left (by linarith), ite_eq_left (by linarith), inf_top_eq]
    rw [ite_eq_right h, sup_bot_eq]
    by_cases h' : t ≤ 1
    · rw [ite_eq_left (by linarith), inf_top_eq, label, label, ite_eq_right (by linarith),
        ite_eq_left (by linarith), ite_eq_right (by linarith), ite_eq_left h']
    rw [ite_eq_right (by linarith), inf_bot_eq, label, ite_eq_right (by linarith), ite_eq_right h']
  have g := gap_eq x y
  rw [← he, rk_shift, rk_shift] at g
  change gap x y = _
  unfold gap at g ⊢
  linarith

end

variable [CompletionTheory.{0}]
  {C : Ac.{0}} [Tensor C] [Rows C]

section
variable {G : LMS C} {L : Unit → LMS C} {n : Unit → ℝ} {R : ∀ i, G.Solar (L i)}
  {H : G.Height n L R} {E : Arith} [E.Full]

lemma calibrated (f : Linearize.Forecast H E)
    {A : Row C} {x : G A} {D : (f.F.row A).bdl.Cut}
    {c : ℝ} (bound : ↑(-c) ≤ H.d x)
    (label : ∀ t, ((f.F.row A).toScore (f.generic x)).toScore.ge t =
      if t ≤ 0 then ⊤ else if t ≤ 1 then D else ⊥) :
    ↑(-(c * A.dim)) ≤ (f.F.row A).bdl.d D ∧
    ∀ t, 0 ≤ t →
      f.loc () (R () (dilate t x)) =
      ((f.v ()).grow 0 t (f.F.row A).bdl ((f.v ()).spRat 0 t _ D)).pt := by
  constructor
  · have e : ((f.F.row A).toScore (f.generic x)).toScore = Score.ind D :=
      Score.ext (funext label)
    have h := f.lower x
    rw [e, Degree.lovasz_ind] at h
    rw [mul_comm, ← mul_neg, EReal.coe_mul]
    exact (mul_le_mul_of_nonneg_left bound (EReal.coe_nonneg.mpr A.dim_pos.le)).trans h
  have hx : IsLamp x := by
    refine lamp (fun y => ((f.F.row A).toScore (f.generic y)).toScore.ge) ?_ ?_ ?_ ?_ ?_ label
    · intro _ _ e
      exact f.generic.injective A ((f.F.row A).toScore.injective
        (Score2.toScore_injective (Score.ext e)))
    · intro s t
      rw [f.generic.map_shift, f.generic.map_zero]
      exact (record E.G).scalar ((generize f.F).row A) s t
    · intro y s t
      rw [f.generic.map_shift]
      exact Score.ge_addConst _ _ _
    · intro y z t
      rw [f.generic.map_sup]
      rfl
    · intro y z t
      rw [f.generic.map_inf]
      rfl
  obtain ⟨p, hp, _, h⟩ := f.calibration hx ((EReal.bot_lt_coe _).trans_le bound).ne'
  have he := label 1
  rw [hp, Score2.toScore_ind, Score.ge_ind] at he
  have : p = D := by simpa [zero_lt_one.not_ge] using he
  exact this ▸ h ()

end

namespace Flow.Result

open Langlands

variable {S : Step → LMS C} {w : ℝ} {F : Flow S w} (r : F.Result)

lemma image [Rows.MixedData C] (k : HullKit C)
    (m : k.Result r.q 0 (fun _ : Unit => w) (fun _ => r.R))
    {E : Arith} [E.Full]
    (f : Linearize.Forecast m.H E) (hn : ∀ X, Arith.Bundle.Neutral (R := E) (f.F X)) :
    ∃ I : F.Image (record E.G).toReadout,
      Nonempty (Embedding r.L (I.v.system.pull I.T)) := by
  let h := k.hull r.G
  let T := f.F.unmix
  let e : Embedding r.G ((flags E.G).pull (generize T)) :=
    (h.emb.trans f.generic.unmixPull).trans ((flags E.G).pullSeq T (genericFiber E))
  let tr := r.tr.map e
  let v := f.v ()
  let l := (k.hull r.L).emb
  have hd {A : Row C} (p : r.G A) (t) :
      m.map () (dilate t (h.emb p)) = l (r.R (dilate t p)) := by
    have := r.cone
    have := h.cone r.cone
    have : h.sys.unmix.Cone := ⟨fun B => Cone.btc B.mix⟩
    have hi := (h.emb.isometry A).dilate (h.emb.map_zero A) t p
    exact (congrArg (fun z => m.map () z) hi.symm).trans (m.solar () _)

  have aux {A x c} (hx : F.cap (A := A) x c) {D} (label : Label tr (record E.G).toReadout x D) :
      ↑(-(c * A.dim)) ≤ (T.row A).bdl.d D ∧
      ∃ p, r.tr.gives x p ∧ ∀ t, 0 ≤ t →
        f.loc () (l (r.R (dilate t p))) =
        (v.grow 0 t (T.row A).bdl (v.spRat 0 t _ D)).pt := by
    obtain ⟨p, hp, hc⟩ := r.realized hx
    have bound := m.lower hc
    obtain ⟨_, h', label⟩ := label
    rw [tr.unique h' (show tr.gives x (e p) from ⟨p, hp, rfl⟩)] at label
    change (↑(pairing p 0 - c) : EReal) ≤ _ at bound
    rw [pairing_zero, zero_sub] at bound
    obtain ⟨d, cal⟩ := calibrated f (A := A.mix) bound (D := D) label
    rw [A.dim_mix] at d
    refine ⟨d, p, hp, fun t ht => ?_⟩
    rw [← hd]
    exact cal t ht
  refine ⟨{
    T := T
    neutral A := hn A
    tr := tr
    traced hx :=
      let ⟨p, hp, _⟩ := r.realized hx
      ⟨_, p, hp, rfl⟩
    degree hx _ label := (aux hx label).1
    v := v
    weight := f.weight ()
    calibrate := ?_
  }, ⟨l.trans (f.loc ()).unmixPull⟩⟩
  intro A x c hx D lab y b hy D' lab' t ht he
  obtain ⟨_, p, hp, cp⟩ := aux hx lab
  obtain ⟨_, q, hq, cq⟩ := aux hy lab'

  apply (v.growEquiv 0 t (T.row A).bdl).injective
  apply Subtype.ext
  specialize cp t ht.le
  rw [r.local_eq hx hy hp hq ht.le he] at cp
  exact Arith.Place.Lat.pt_injective (cp.symm.trans (cq t ht.le))

include r
public lemma realize [Rows.Mixable C] [IsLeftCancelMul (Rows.Grade C)] [QLinear C]
    [HaveMixedMax.{0, 0}] [HullTheory.{0}] [Linearize.LinearizeAPI] :
    ∃ E : Arith, ∃ _ : E.Full, E.Trimmed ∧ ∃ I : F.Image (record E.G).toReadout,
      Nonempty (Embedding r.L (I.v.system.pull I.T)) := by
  have := r.cone
  have := r.pure
  have gen : r.q.Generates := by
    intro s hs
    apply r.gen
    rintro A x ⟨c, h⟩
    exact hs ⟨x, c, 1, h, zero_lt_one, one_dilate x⟩
  obtain ⟨_⟩ := HullTheory.mixedData C
  obtain ⟨k⟩ := HullTheory.kit C
  have hn : ∀ _ : Unit, 0 < w := fun _ => F.pos
  obtain ⟨m⟩ := HaveMixedMax.neutral k hn r.budget
  have neu : m.H.Neutral := by
    constructor
    · intro A x
      have h := m.upper x
      simpa [m.zero rfl] using h
    · intro A
      rw [m.top_eq, m.zero rfl]
      exact LMS.rk_zero _ A
  have := (k.hull r.G).cone r.cone
  have := (k.hull r.G).pure r.pure
  obtain ⟨E, full, trim, f, h⟩ :=
    Linearize.LinearizeAPI.neutral hn m.H m.exact m.regular (m.dense gen) neu
  exact ⟨_, full, trim, r.image k m f h⟩

end Flow.Result

open OC Separation

public theorem assembly
    [TitsTheory.{0}] [HaveSync.{0}]
    [HaveMixedMax.{0, 0}] [HullTheory.{0}] [Linearize.LinearizeAPI] :
    ∀ [DecorKit] {F : LField} (s : Scale), Function.Injective s.K →
    ∀ {B : Type} {a : Assay F B} [IsLeftCancelMul (Rows.Grade a.C)]
      {S : LMS a.fabric.C} {X : Floor a S} {v},
      Factory (s.U.map fun i => ⟨s.K i, s.K_pos i⟩) v X →
    ∃ (R : Arith) (_ : LengthComplete R.N),
      R.Full ∧ R.Trimmed ∧ Nonempty (Input s F R) ∧
      ∀ {L m : ℕ} {γ H c ε : ℝ} {g : Finset (Gate L m)},
        0 < γ → 0 < H → 0 < c → 0 < ε →
        Achievement S γ H c ε g →
        ∃ E : R.N, ∃ G : WordScore L m E, 0 < len R.N E ∧ MesoFlag γ H c ε g G := by
  intro _ F s hs B a _ S X v p
  have := a.fabric.gradeCancel
  have := (decor S).gradeCancel
  obtain ⟨r⟩ := syncAPI.result p.flow
  obtain ⟨R, full, trim, I, _⟩ := r.realize
  refine ⟨R, inferInstance, full, trim, p.input I hs, ?_⟩
  intro _ _ _ _ _ _ _ _ _ _ _ ach
  exact (record R.N).meso <| I.success (flagsEmbedding _ R.scales_nGen) ach

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep
