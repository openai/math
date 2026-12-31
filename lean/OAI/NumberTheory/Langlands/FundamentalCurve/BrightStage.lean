module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Bright
public import OAI.NumberTheory.Langlands.FundamentalCurve.HaveShadow
import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage.Coalesce
import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Frame.CleanBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.MatrixRoom
import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Size

/-!
# Stage input for brightness

Use a stage with all rational operators at a fixed level
to supply batteries (matrix copies) and word packing.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Frame

open Shadow Cardinal Filter
open scoped Ac

variable {G : Ground} {A : Arena G} {k : Type} [Field k]
  {W : Wires A k} [W.Laws] {P : Pool W.Live} {d : Model k P}
  {F : W.Frame d} {s : Scores A d.R} [s.Play d]

def allStage (s : Scores A d.R) [s.Play d] (p : Palette (fun _ : Unit => d)) :
    Stage (fun _ : Unit => d) where
  toPalette := p
  bg I := (d.onWord I ⊓ s.ratAlg).comap (Pi.evalAlgHom k _ ())
  mono _ _ h _ hx := ⟨d.mono h hx.1,hx.2⟩
  valid hx _ := hx.1
  move u hx := ⟨d.move_mem u hx.1,(s.pres_move u).rat_iff.mpr hx.2⟩

lemma allStage_amp (h : F.Good s) (p) :
    F.Amplifies (allStage s p) := by
  intro w v Y e hY he f hf
  exact ⟨h.mem ..,(h.pres v).rat_iff.mpr ((W.transport he he).rat_iff.mpr
    ((W.whisker Y hY).rat_iff.mpr ((h.pres w).rat_iff.mp hf.2)))⟩

lemma ready (h : F.Good s) (p)
    (pack : (allStage s p).Merges F.CleanFold)
    (small : ∀ I, #(d.onWord I) ≤ P.κ) :
    s.Charged ∧ s.Gathers := by
  let B := allStage s p
  refine ⟨⟨?_,fun n => ?_⟩,fun {X} hX I => ?_⟩
  · have hk := (aleph0_lt_continuum.trans P.large).le
    have sur : Function.Surjective (fun a : Σ I, d.onWord I => a.2.val) := by
      intro x
      obtain ⟨I,hI⟩ := d.cover x
      exact ⟨⟨I,x,hI⟩,rfl⟩
    exact (mk_le_of_surjective sur).trans
      (Size.sigma_bound hk (Size.finset_bound hk P.size) small)
  · have cl : F.HasClear B := fun w x hx => ⟨h.mem ..,(h.pres w).rat_iff.mpr hx.rat⟩
    obtain ⟨c,hc⟩ := (cl.matrixRoom h.toSound pack).place n
    obtain ⟨⟨i,hi⟩⟩ := mk_ne_zero_iff.mp (zero_le.trans_lt
      (P.large.trans_eq (B.full c).symm)).ne'
    obtain ⟨f⟩ := hc i hi
    exact ⟨((Pi.evalAlgHom k _ ()).comp ((B.envWord {i}).val.comp f)).toRingHom,
      fun a => (f a).property.bg.2⟩
  · have := pack.neBot I
    have : Countable X := hX
    obtain ⟨c,hc⟩ := (eventually_countable_forall.mpr
      (fun x : X => Stage.model_coalesce (B := B) F.CleanFold I () x)).exists
    exact ⟨_,_,fun _ => ((c.good.clean ()).pres h).rat_iff.mpr,
      fun _ => c.fixes.fixed le_rfl,fun _ hx => hc ⟨_,hx⟩⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Frame

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open Cardinal ED Forms

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
  [SecondCountableTopology T.K] (L : T.Level)
  [L.CoreScores] [L.Supply]

lemma ready : L.score.Charged ∧ L.score.Gathers := by
  exact @Wires.Frame.ready _ _ _ _ L.wires _ _ _ _ _ (CoreScores.play (L := L))
    L.frame_good (B.palette Unit)
    (L.merges _ (@Wires.Frame.allStage_amp _ _ _ _ L.wires _ _ _ _ _
      (CoreScores.play (L := L)) L.frame_good _))
    (fun I => (B.onWord_capacity I).trans ((cantor B.capacity).le.trans
      (Shadow.Padding.power_le_pool B.Live B.R.NG #(B.R.C → ℝ))))

variable [Division] [Algebra K0 B.k] [Points B.k] [Points.FramesAPI B.k]
  [Points.HeightAPI B.k] [Points.AccessAPI B.k]
  [L.Stable] [L.Routes]

public lemma denseBrief_level (p : L.opMeter.Priced) (h : CanFrame B.k) : L.DenseBrief := by
  have := p.regular
  have := p.carries
  exact denseBrief L.ready.1 L.ready.2 h
