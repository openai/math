module

public import OAI.NumberTheory.BSD.C03.Realize.API
public import OAI.NumberTheory.BSD.C03.ExtD.Spec
public import OAI.NumberTheory.BSD.C03.ExtD.Envelope
public import OAI.NumberTheory.BSD.C03.Transport.LimitGap
public import OAI.NumberTheory.BSD.C03.LimitComplete.Gap
import OAI.NumberTheory.BSD.C03.Realize.Extension
import OAI.NumberTheory.BSD.Cat.Env.IntervalMore
import OAI.NumberTheory.BSD.Cat.TensorBasic
import OAI.NumberTheory.BSD.C03.Strong.Pressure
import OAI.NumberTheory.BSD.C03.Strong.Form
import OAI.NumberTheory.BSD.C03.Realize.Receipt
import OAI.NumberTheory.BSD.C03.Realize.Scale
import OAI.NumberTheory.BSD.C03.Strong.HN
import OAI.NumberTheory.BSD.C03.Strong.Diag
import OAI.NumberTheory.BSD.C03.Trim.Strong
import OAI.NumberTheory.BSD.C03.Place.Dense

noncomputable section
set_option autoImplicit false
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage

/-! ## Realize the extended degrees, obtaining a receipt -/

namespace OAI.NumberTheory.BSD.Realize.Raw

open C03.ExtD AC Envelope

variable {V : Type} {ν : V → ℝ} {R : Raw ν} [R.Laws]

section

variable {B : Extension R.input} {A : Over B.H} (E : Realization A.toAC B.cost.chart)

include E in
theorem env_trimmed : A.toAC.Trimmed where
  subquot x := by
    obtain ⟨u, h⟩ := B.gen x
    exact ⟨E.bundle u, h⟩

theorem env_neutral (x) : (E.bundle (R.plain x)).form.bundle.Neutral := by
  constructor
  · rw [← Form.mass, Bundle.form_mass, E.mass, zero_mul]
    exact (B.d_top (R.plain x)).trans (R.d_top_zero x)
  · intro X
    rw [zero_mul, ← Form.deg, Bundle.form_deg, E.deg]
    by_cases h : (B.cost.chart.d (R.plain x)).reg X
    · rw [Degree.extd_eq _ h, WithBot.coe_le_coe]
      exact B.good_d (x := R.plain x) rfl X h
    · rw [Degree.extd_not _ h]
      exact bot_le

theorem env_receipt (T : A.Tensor) (hr : R.Rigid) :
    letI := @TensorOver.toTensor A.toAC B.tensor T
    E.Tensor (R.input.m.post B.J).paletteTensor → Nonempty (R.Receipt A.toAC) := by
  let := @TensorOver.toTensor A.toAC B.tensor T
  intro H
  exact ⟨{
    j := B.J
    exactJ := B.exactJ
    volJ := B.volJ
    monoidalJ := B.monoidalJ
    form x Z := (E.bundle ⟨x, Z⟩).form
    neutral := env_neutral E
    deg x Z X := by
      rw [Bundle.form_deg, E.deg]
      exact unchanged hr B x Z X
    prod {x y} Z W := (E.pairIso ⟨x, Z⟩ ⟨y, W⟩).form_transport.trans (Bundle.prod_form ..)
    tens {x y} Z W := (H.tensIso ⟨x, Z⟩ ⟨y, W⟩).form_transport.trans (Bundle.tens_form ..)
    unit := H.unitIso.form_transport
  }⟩

end

theorem exists_receipt [ExtensionTheorem] [EnvelopeTheorem] (hr : R.Rigid) :
    ∃ (A : AC) (_ : A.Tensor),
      A.Tilted ∧ A.Dense ∧ A.Trimmed ∧ Nonempty (R.Receipt A) := by
  obtain ⟨B⟩ := ExtensionTheorem.extend R.input R.input_grid
  obtain ⟨A, E, g, T, h, t⟩ := EnvelopeTheorem.realize B.cost R.input.essSmall
    (R.unit_injective (R.F.post B.J)) B.grid B.tilted
  exact ⟨A.toAC, @TensorOver.toTensor A.toAC B.tensor T, t, g.dense B.dense,
    env_trimmed E, env_receipt E T hr h⟩

end OAI.NumberTheory.BSD.Realize.Raw

/-! ## Move through a strong extension -/

namespace OAI.NumberTheory.BSD.Realize.Raw.Receipt

theorem prodIso {P : AddSeed} {C D : Stage}
    (M : P.Model C) (F : AddFun C D) (x y) :
    (M.post F).prodIso x y =
      (F.mapIso (M.prodIso x y)).trans (F.prodIso _ _) :=
  Obj.Iso.ext fun _ =>
    Prod.ext
      (DFunLike.congr_fun (F.map_comp (Obj.fst _ _) (M.prodIso x y).hom) _)
      (DFunLike.congr_fun (F.map_comp (Obj.snd _ _) (M.prodIso x y).hom) _)

section

variable {P : AddSeed} [P.Tensor] {C D E : Stage} [C.Tensor] [D.Tensor] [E.Tensor]
  (M : P.Model C) [M.Monoidal] (F : AddFun C D) [F.Monoidal] (G : AddFun D E) [G.Monoidal]

theorem tensIso (x y) :
    (M.post (G.comp F)).tensIso x y =
      (G.mapIso ((M.post F).tensIso x y)).trans (G.tensIso _ _) := by
  rw [M.post_tensIso, M.post_tensIso, AddFun.mapIso_trans, Obj.Iso.trans_assoc]
  rfl

theorem unitIso :
    (M.post (G.comp F)).unitIso =
      (G.mapIso (M.post F).unitIso).trans G.unitIso := by
  rw [M.post_unitIso, M.post_unitIso, AddFun.mapIso_trans, Obj.Iso.trans_assoc]
  rfl

end

open AC
variable {A B : AC}

theorem transport {F : Map A B} {X Y : A.G.Obj} {y : B.G.Obj}
    {L : A.Form X} {M : A.Form Y} {m : B.Form y}
    {e : X ≅ₒ Y} {k : F.G.Link Y y} {e' : F.G.obj X ≅ₒ y}
    (h : L.transport e = M)
    (hk : F.relForm k M m) (he : e' = (F.G.mapIso e).trans k.iso) :
    (F.mapForm (F.G.root X) L).transport e' = m := by
  rw [← hk.eq, ← h, F.mapForm_transport (F.G.root X), he]
  simp [AddFun.Link.mapIso]

variable {V : Type} {ν : V → ℝ} {R : Raw ν} [R.Laws] [A.Tensor] [B.Tensor]

theorem move (S : R.Receipt A) (F : Strong A B) :
    Nonempty (R.Receipt B) := by
  have r (x Z) := F.rel_mapForm (F.G.root _) (S.form x Z)
  exact ⟨{
    j := F.G.comp S.j
    form x Z := F.mapForm (F.G.root _) (S.form x Z)
    neutral x := (r x 0).link.neutral_iff.mpr (S.neutral x)
    deg x Z X := by
      rw [F.G.comp_cut, ← F.G.root_cut, ← S.deg]
      exact (r x Z).link.deg_eq _
    prod {x y} Z W := transport (S.prod Z W) ((r _ _).prod (r _ _))
      (prodIso (R.F.post S.j) F.G x y)
    tens {x y} Z W := transport (S.tens Z W) ((r _ _).tens (r _ _)) (by
      simpa only [AddFun.Link.tens, AddFun.root_iso, Obj.Iso.refl_tens_refl, Obj.Iso.trans_refl]
        using tensIso R.F S.j F.G x y)
    unit := transport S.unit (.unit (F := F.toMap)) (unitIso R.F S.j F.G)
  }⟩

end OAI.NumberTheory.BSD.Realize.Raw.Receipt

namespace OAI.NumberTheory.BSD.AC

open Filter

theorem exists_completion [Transport.LimitAPI] [LimitCompleteAPI]
    (A : AC) [A.Tensor] [A.Tilted] [A.Dense] [A.Trimmed] :
    ∃ (C : AC) (_ : C.Tensor), C.Ambient ∧ C.Dense ∧ C.Trimmed ∧ Nonempty (Strong A C) := by
  obtain ⟨B, _, P, _⟩ := Transport.exists_limit (hyperfilter ℕ) (fun _ => A)
  have : B.Ambient := {
    toTorsionComplete := (LimitCompleteAPI.get P).1
    toTilted := Transport.tilted P }
  exact ⟨B.trim, inferInstance, inferInstance, inferInstance, inferInstance, ⟨P.diagId.narrow⟩⟩

end OAI.NumberTheory.BSD.AC

/-! ## Conclusion -/

namespace OAI.NumberTheory.BSD.Realize
open C03.ExtD AC

public theorem realization [ExtensionTheorem] [EnvelopeTheorem]
    [Transport.LimitAPI] [LimitCompleteAPI] : Theorem where
  embed R _ hr := by
    obtain ⟨A, _, _, _, _, ⟨s⟩⟩ := Raw.exists_receipt hr
    obtain ⟨B, T, hb, hd, _, ⟨f⟩⟩ := A.exists_completion
    obtain ⟨s'⟩ := s.move f
    obtain ⟨e⟩ := s'.realizes (fun z _ => ⟨z.toPlace, rfl⟩)
    exact ⟨B, T, hb, hd, e.scalable, ⟨e⟩⟩

end OAI.NumberTheory.BSD.Realize
