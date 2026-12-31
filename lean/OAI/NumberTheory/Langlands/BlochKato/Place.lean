module

public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.PotScene
public import OAI.NumberTheory.Langlands.UltraRealization.HSTransfer
public import OAI.NumberTheory.Langlands.BlochKato.Mechanical
public import OAI.NumberTheory.Langlands.BlochKato.Kit.Job.Valid.Poster
public import OAI.NumberTheory.Langlands.BlochKato.Field
public import OAI.NumberTheory.Langlands.BlochKato.Energy
public import OAI.Analysis.Langlands.Age.Valid
import OAI.NumberTheory.Langlands.BlochKato.Section.FamSym.AxisSymmetry
import OAI.NumberTheory.Langlands.Mark.Exists
import OAI.NumberTheory.Langlands.BlochKato.Engine.Covers
import OAI.NumberTheory.Langlands.ScoreComplete
import OAI.Analysis.Langlands.Age.Extend
import OAI.NumberTheory.Langlands.BlochKato.PlanRead

public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open EN Lab Section Mark _root_.MeasureTheory _root_.Topology TimeGroup ArithmeticIntersections.Packet
open _root_.Filter hiding map_bot
open scoped RealInnerProductSpace

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-!
## Circuit invariance on responses
-/

section

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

namespace Section.Fam

variable {D : DivSys} {F : Fam D} [F.Sound] [RRAPI]
  {d : F.Generic → H} {W : Score2 F.Generic → H}

lemma Response.at_zero (h : F.Response d W) : W 0 = 0 := by
  have z : (FlagChain.one.point (fun _ => 0) : Score2 F.Generic) = 0 := by
    ext t
    exact congrArg (fun s : Score F.Generic => s.ge t) (FlagChain.point_const _ _)
  rw [← z, h.point _ _ antitone_const]
  · simp
  · intro i
    fin_cases i
    · exact F.rr.regular_bot
    · exact F.rr.regular_top

variable [Scene F] [Gates F] [AxisAPI] [Degree.GridAPI.{0}] [Degree.EnergyAPI.{0}]

lemma Enters.circuit {ι u} {l : Filter ι} {x} (h : F.Enters u l x) (c : Circuit) :
    F.Enters (fun i => c • u i) l (c • x) := by
  have m {y} (hy : y ∈ F.free.pair.dom) : c • y ∈ F.free.pair.dom :=
    ⟨(F.free_circuit_mem _ c y).mpr hy.1,(F.free_circuit_mem _ c y).mpr hy.2⟩
  refine ⟨m h.mem,h.event.mono fun _ => m,
    ((Score2.isometry_smul c).continuous.tendsto x).comp h.lim,fun i => ?_⟩
  change Tendsto (fun j => F.free.pot i (c • u j)) _ (𝓝 (F.free.pot i (c • x)))
  simp_rw [F.free_circuit]
  exact h.values i

lemma Response.circuit (h : F.Response d W) (c : Circuit) :
    F.Response (fun y => d (c • y)) (fun x => W (c • x)) where
  point C hc _ hs :=
    let σ := F.gate c
    let L := C.map σ.generic σ.generic.monotone (map_bot _) (map_top _)
    h.point L (fun i => (σ.regular_generic _).mpr (hc i)) hs
  tendsto e := h.tendsto (e.circuit c)

end Section.Fam

namespace Cart.Valid

variable {B : Surface G} {F : Fam B.D} [Scene F] [Gates F]
  {A : Lab finiteKit} {C : Cart F}

lemma draw_domain [Cart.FreeAPI] (k : C.Valid) {x} (hx : x ∈ (C.free A).dom)
    (p : Place A) : C.draw p x ∈ F.free.pair.dom :=
  ⟨((k.free.draw A false).mem p x).mp hx.1,((k.free.draw A true).mem p x).mp hx.2⟩

variable
  [Fam.AxisAPI] [Fam.RRAPI] [Degree.GridAPI.{0}] [Degree.EnergyAPI.{0}]
  [Slate.API] [Fam.SweepAPI] [StabilizeAPI] [Cart.FreeAPI]

lemma draw_eq (k : C.Valid) {d : F.Generic → H} {W : Score2 F.Generic → H}
    (h : F.Response d W) (hd : ∀ (c : Circuit) {y}, F.Regular y → d (c • y) = d y)
    {x} (hx : x ∈ (C.free A).dom) (p q : Place A) :
    W (C.draw p x) = W (C.draw q x) := by
  have := k.sound
  obtain ⟨c,e⟩ := q.exists_sends p
  rw [← k.draw_sends e]
  exact ((h.circuit c).congr (hd c)).unique h F.trialFacts (k.draw_domain hx q)

end Cart.Valid
end

/-!
## Playing slate energy traces through job recovery
-/

section

variable {B : Surface G} {F : Fam B.D} [Scene F] [Gates F]
  {A : Lab finiteKit} {K : Kit F}

namespace Kit.Job.Valid

open HS

variable
  [Fam.BasicAPI] [Fam.OrdinaryAPI] [Fam.PaintAPI]
  [Scope.SunAPI] [SiteAPI] [Fam.SweepAPI] [StabilizeAPI]
  [Cart.WindowAPI] [Cart.FreeAPI] [Slate.API] [Fam.RRAPI]
  [TraceAPI]
  {J : K.Job A} {w : Place A}
  {P : Plan K.remote A} {L : P.Log}
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

lemma play (h : J.Valid w) (k : K.Valid) (m : K.Mechanical) (hl : L.Good)
    {d : ℕ → F.Generic → H} {a : ℕ → ℝ} {b : ℝ}
    (hd : ∀ n, ((J n).slate L).Pullback (d n) (a n))
    (hab : Tendsto a atTop (𝓝 b)) :
    ∃ W : State K.X A → H, W 0 = 0 ∧ Trace (K.engine.obj P) W b ∧
      ∀ x ∈ (K.free A).dom,
        Flashes UFrame.omega.f (fun n => F.lift (d n) (K.draw w x)) (W x) := by
  have := k.cart.sound
  have := k.cart.cone
  have s (n) : (K.run w (m.isometry w)).scale n = 1 := rfl
  obtain ⟨W,z,t,l⟩ := (m.recovers h hl).trace_zero
    (.of_forall fun n => (hd n).trace)
    (by simpa only [s,one_pow,one_mul] using (hab.mono_left UFrame.omega_le_atTop))
    (h.lifts k m.core hl (m.core.free_zero A) _)
    (.of_forall fun n => by rw [k.cart.draw_zero,(hd n).response.at_zero])
  refine ⟨_,z,t,fun x hx => ?_⟩
  simpa only [s,one_pow,one_smul] using l (h.lifts k m.core hl hx _)

end Kit.Job.Valid
end

/-!
## Spectral prescriptions
-/

section

variable {B : Surface G} {F : Fam B.D} [Scene F] [Gates F]
  {A : Lab finiteKit} {K : Kit F}

namespace Section.Fam.Model

omit [Scene F] [Gates F] in
lemma SpectralOn.aut {M : F.Model} {x y v} (h : M.SpectralOn x y v) (σ : F.Aut) :
    (σ.model M).SpectralOn (σ.generic x) (σ.generic y) v := by
  intro d
  rw [← σ.twist_model, σ.chiOn, σ.chiOn, σ.chargesOn, σ.rk_generic, σ.rk_generic, h]

end Section.Fam.Model

namespace Kit.Valid

lemma free_spec_circuit [Fam.RRAPI] (k : K.Valid) (c : Circuit)
    {y} (hy : F.Regular y) : F.free.spectral (c • y) = F.free.spectral y := by
  have := k.cart.sound
  have h := k.affine.formula k.affine.free (x := ⊥) ⟨bot_le, F.rr.regular_bot, hy⟩
  rw [k.affine.spectral_bot k.affine.free, sub_zero] at h
  have e := h.aut (F.gate c)
  rw [FamSym.model_free, map_bot] at e
  exact Fam.Model.spectral_eq k.score.dense e

variable [Slate.API] [Fam.AxisAPI] [Fam.RRAPI]

lemma free_spec (k : K.Valid) : F.Response F.free.spectral F.free.field :=
  letI := k.cart.sound
  k.affine.free.response k.affine k.score.dense

end Kit.Valid

namespace Kit

open Analysis.Langlands

variable {s : Script B.D A} {x : State K.X A} {v : B.score.Space}

lemma colors_iff (e : K.Eyes) :
    K.Colors s x v ↔ ∀ (p : Place A) (f), B.score.Test f →
      ⟪v - F.free.field (K.draw p x), B.score.vec f⟫ = K.engine.spectral s f x := by
  simp only [Colors,e.sees_rel.J]
  rfl

lemma Colors.eq_w [SecondCountableTopology G] (h : K.Colors s x v)
    (hs : B.score.Sound) (rich : Age.Rich G) : K.w s x = v := by
  have g : K.Colors s x (K.w s x) := Classical.epsilon_spec ⟨_,h⟩
  obtain ⟨p⟩ : Nonempty (Place A) := inferInstance
  refine hs.ext_compact_tests rich _ _ fun f _ hf => ?_
  have k := (g p f hf).trans (h p f hf).symm
  rw [inner_sub_left,inner_sub_left] at k
  exact sub_left_inj.mp k

lemma relOnly_colors : K.Colors s.relOnly x = K.Colors s x := by
  funext _
  simp only [Colors,s.rel_relOnly_read]

lemma relOnly_w : K.w s.relOnly = K.w s := by
  funext _
  simp only [w,relOnly_colors]

variable
  [Fam.AxisAPI] [Fam.RRAPI] [Degree.GridAPI.{0}] [Degree.EnergyAPI.{0}]
  [Slate.API] [Fam.SweepAPI] [StabilizeAPI] [Cart.FreeAPI]

lemma Valid.colors_at (k : K.Valid) (e : K.Eyes) (hx : x ∈ (K.free A).dom)
    (p : Place A) (h : ∀ f, B.score.Test f →
      ⟪v - F.free.field (K.draw p x), B.score.vec f⟫ = K.engine.spectral s f x) :
    K.Colors s x v := by
  refine (colors_iff e).mpr fun q => ?_
  rw [k.cart.draw_eq k.free_spec k.free_spec_circuit hx q p]
  exact h

variable [SecondCountableTopology G]

lemma Valid.w_free (k : K.Valid) (rich : Age.Rich G)
    (e : K.Eyes) (core : K.engine.CoreLaw)
    (hx : x ∈ (K.free A).dom) (p : Place A) :
    K.w 0 x = F.free.field (K.draw p x) := by
  refine Colors.eq_w (k.colors_at e hx p fun _ _ => ?_) k.score rich
  have z : (0 : Script B.D A).rel = 0 := by funext u a b; simp [Script.rel]
  simp [z,Engine.spectral,Engine.Jrel,core.rel.zero_right]

end Kit
end

end OAI.NumberTheory.Langlands.BlochKato
