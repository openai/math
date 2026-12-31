module

public import OAI.NumberTheory.Langlands.LatticeModifications.Mission.Stationary
public import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.Repeat
public import OAI.NumberTheory.Langlands.WireSys.Fan
import OAI.NumberTheory.Langlands.WireSys.JunctionOp

/-!
# Replay probe→stationary along a flight
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional

open LatticeModifications Stereo Supply WireSys Filter _root_.Topology

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable [GenericKit.{0}]
variable {B : Backdrop} {y : ℕ → S.QuakeShape}
variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable {o : Outpost B} {l : S.Scope o.p}
variable {X : I → WireSys B.N} {Y : J → WireSys B.N}

abbrev driveRun (b : U.Branch V) (h : Fuze X (fun _ : J => o.sys))
    (T : J → Terrain l y) : Mission.Run X o l y :=
  fun i => ⟨J,b.over i,T,h.drop b i⟩

lemma drive_pact (f : Face) (b : U.Branch V)
    (p : Fuze X Y) (e : ∀ j, (Y j).Emb o.sys)
    (h : Fuze X (fun _ : J => o.sys))
    (triangle : Fuze.Triangle b (.id V) p (fun j _ => (e j).spec) h)
    (T : J → Terrain l y) :
    Pact f b (p.drop b) (driveRun b h T) (fun j => .stationary (e j) (T j)) := by
  unfold Fuze.Triangle at triangle
  rw [UFrame.Branch.trans_id] at triangle
  filter_upwards [triangle] with i tri
  have eq : h.drop b i = facet (b.over i) (fun j => (e j).spec.comp (p i j)) :=
    facet_congr tri
  let s : Mission.Run Y o l y := fun j => .stationary (e j) (T j)
  let fst := UFrame.Branch.left (b.over i) fun j => (s j).U
  refine ⟨fst.reindex, Eventually.of_forall fun _ => Mirror.refl .., ?_⟩
  intro w x z hz
  change (h.drop b i).rel x z at hz
  rw [eq] at hz
  refine ⟨fun j => (p i j).sp x, fun a => (e a.1).app ((p i a.1).sp x),
    facet_own .., Eventually.of_forall fun _ => rfl, ?_⟩
  change Tendsto (fun j => dist ((e j).app ((p i j).sp x)) (z j)) (b.over i).f (𝓝 0) at hz
  exact hz.comp fst.reindex.tendsto

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional
