module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.PosModel.MotionSignal
import OAI.NumberTheory.Langlands.Digit.RowAPI
import OAI.NumberTheory.Langlands.Digit.MovesGraph
import OAI.NumberTheory.Langlands.Study.StudyWittModule

/-! # Stack sensor rows into one graph presentation -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.PosModel

open Digit

variable {p : Nat.Primes} {D : ALab finiteKit}
variable {S : Study (Tilt p (Cp p))} {V : Set (BLine (Tilt p (Cp p)))}
local notation "Gr" => Tilt p (Cp p)
open AddMonoidHom (inl inr)

def Socket (S : Study Gr) (V : Set (BLine Gr)) (U : Gr → DShell p D) : Prop :=
  ∃ (E : Type) (_ : AddCommGroup E) (_ : Finite E) (_ : PPower p E)
    (f : Gr → DA p D →ₗ[AinfC p] DA p E) (Y : DShell p E),
    (∀ x, S.MRegOn V (fun z => f z x)) ∧ IsShell Y ∧
    ∀ z u, U z u = std p _ ⊓ (Y u).comap (locMap (f z))

variable [API] [PPower p D]

theorem Socket.presented {U : Gr → DShell p D} (h : Socket S V U) :
    PresentedOn S V U := by
  obtain ⟨E,_,_,_,f,Y,hf,hY,e⟩ := h
  exact .rows _ _ (fun _ => f) isShellOn_std hY (.const _) (fun _ _ => hf) fun z _ u _ => e z u

omit [PPower p D] in
theorem Socket.inf {U W : Gr → DShell p D} (h : Socket S V U) (k : Socket S V W) :
    Socket S V (fun z => U z ⊓ W z) := by
  obtain ⟨E,_,_,_,f,Y,hf,hY,e⟩ := h
  obtain ⟨F,_,_,_,g,Z,hg,hZ,d⟩ := k
  refine ⟨E × F,inferInstance,inferInstance,inferInstance,
    fun z => DA.map p (inl E F) ∘ₗ f z + DA.map p (inr E F) ∘ₗ g z,
    direct Y Z,fun x => ((hf x).map (DA.map p (inl E F))).add
      ((hg x).map (DA.map p (inr E F))),hY.direct hZ,?_⟩
  intro z u
  apply Submodule.ext
  intro x
  change x ∈ U z u ⊓ W z u ↔ _
  dsimp only
  rw [e,d,direct_apply,map_add,locMap_comp,locMap_comp,← DA.loc,← DA.loc]
  simp only [Submodule.mem_inf, Submodule.mem_comap,mem_dprod,LinearMap.add_apply,
    LinearMap.comp_apply,map_add,DA.loc_fst_inl,DA.loc_snd_inl,
    DA.loc_fst_inr,DA.loc_snd_inr,add_zero,zero_add]
  exact ⟨fun h => ⟨h.1.1,h.1.2,h.2.2⟩,fun h => ⟨⟨h.1,h.2.1⟩,h.1,h.2.2⟩⟩

omit [PPower p D] in
theorem SensorRow.socket (r : SensorRow D S V) :
    Socket S V (fun z => (r.atPoint z).lat) := by
  obtain ⟨b,hb⟩ := r.bounded
  have hY : IsShell (fun u => Digit.shift (r.depth u) (std p (DA p (ZMod (p.val^r.k))))) :=
    ShellFacts.shift_var isShellOn_std r.lip.choose_spec.continuous.measurable.aemeasurable
      (fun u _ => (abs_of_nonneg (r.nonneg u)).le.trans (hb u))
  exact ⟨_,inferInstance,inferInstance,inferInstance,r.f,_,r.reg,hY,fun _ _ => rfl⟩

theorem signal_socket (rs : List (SensorRow D S V)) : Socket S V (signal rs) := by
  induction rs with
  | nil =>
    refine ⟨D,inferInstance,inferInstance,inferInstance,fun _ => 0,_,
      fun _ => Study.mRegOn_const _,isShellOn_std,?_⟩
    intro z u
    simp [signal,rows_nil]
  | cons r rs ih =>
    unfold signal
    simp only [List.map_cons,rows_cons]
    exact r.socket.inf ih

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.PosModel
