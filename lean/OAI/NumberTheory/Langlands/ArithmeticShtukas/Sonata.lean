module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pod.Sunrise
public import OAI.NumberTheory.Langlands.Low.Brew
import OAI.NumberTheory.Langlands.Produce
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Setting

/-!
# Build a Timbral gallery
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open scoped Ac

open Display Showroom LatticeModifications Filter _root_.Topology TopologicalSpace

variable {p : Nat.Primes}

lemma Pod.Warm.separable (a : Band (chart p)) {A : Cloud} {P : Pod A (chart p)}
    (h : P.Warm) : Display.Separable a P := by
  have : SeparableSpace (Cyc.K p) := FieldSetup.Scope.tilt_separable p
  have : Nonempty a.End := Band.instNonemptyEnd a
  refine ⟨denseSeq a.End, fun z hz => ?_⟩
  let F := comap (denseSeq a.End) (𝓝 (⟨z,hz⟩ : a.End))
  have : F.NeBot := comap_neBot fun s hs => by
    obtain ⟨_, hx, n, rfl⟩ := mem_closure_iff_nhds.mp (denseRange_denseSeq a.End _) s hs
    exact ⟨n, hx⟩
  refine ⟨⟨Ultrafilter.of F⟩, ?_⟩
  intro X Y f hf d
  have k : Tendsto _ _ _ := tendsto_iff_comap.mpr (Ultrafilter.of_le F)
  exact (((h.cont hf d).comp continuous_subtype_val).tendsto ⟨z,hz⟩).comp k

namespace Timbral

variable [Wires.ExtensionKit.{0,0}] [GenericKit.{0}] [Serre.Available.{0}] [Brew] [Blend]
variable {B : Backdrop}

def Thin {d : Place.Actual B p} (t : Timbral d) : Prop :=
  ∀ {X Y : d.A.N} {m : _ → d.A.W.Mat X Y}, t.pod.At 0 m → t.slots.GoodThin m

variable [Display.Kit] [Low.ChurchAPI]

theorem build (d : Place.Actual B p) (P : Pod d.A (chart p)) (hw : P.Warm)
    {M : Type} {V : UFrame M} (hs : P.HasSlots V) (bright : d.R.Bright) :
    ∃ t : Timbral d, t.Valid ∧ t.pod = P ∧ t.Thin := by
  obtain ⟨S, sv, st⟩ := hs
  choose L v using (fun a => Kit.exists_slide P S sv a (hw.separable a))
  choose T bk using (fun a => bright.produce (v a))
  let t : Timbral d := {
    M, V, slots := S, pod := P, slide := L, theater := T, back := bk
    complete a _ U _ := ((v a).holds U).complete
  }
  exact ⟨t, ⟨v, hw⟩, rfl, st⟩

end Timbral

end OAI.NumberTheory.Langlands.ArithmeticShtukas
