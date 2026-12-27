module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Shelf
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.PlantExact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Stability
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Kinetic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Slate
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Alignment
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Overflow
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Bandwise
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Seasoned
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.StarsAccess
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec.Result
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec.ScopeSite
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec.History.History
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.Solution
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.Chosen
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec.Theorem
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Joint.Full.Construct
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.LocalAccess

/-!
# The determinant recipe: a certified machine
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec

open Common P3 P3.Spec
open BSDSpec Laurent SAC Ports

public theorem compatible (B : Basin) : ∃ A, Hosts B A := by
  unfold Hosts
  obtain ⟨u,J,hf,-,⟨L⟩⟩ := B.R.linked_full
  obtain ⟨r,hr⟩ := solution J hf
  have hs : Subordinate J.W J.j (jets J r) := subordinate_of_jets J r
  refine ⟨_, hr, ⟨scope_view (C := B.toContext) L hs, ?_, ?_⟩, joint_result J hf r⟩
  · intro I h d M
    exact ⟨embed_mono (sheet B.toContext h d) M, embed_image _ _⟩
  · intro I h d e g
    exact embed_inc (sheet_mono B.toContext h g)

theorem menu_unramified : menu.Unramified := by
  intro S X p hp g hg
  change Entries S at X
  let A := X.obj.obj
  change g ∈ (A.act p).ker
  refine GalRam.subgroup_le (isClosed_singleton.preimage (A.continuous_act p)) ?_
    (trivial_iff.mp hg)
  rintro q hq _ ⟨σ, hσ, rfl⟩
  have hpq : p ≠ q.p := ne_of_mem_of_not_mem hp hq
  have good : A.GoodAt q.p := X.property q.p hq
  exact good.unram hpq hσ

variable (B : Basin)

lemma across : (archive B).Across := by
  rintro S hs T ht h ⟨v,hv⟩ ⟨w,hw⟩ e
  obtain rfl : v = w := places.injective e
  rfl

lemma valid (S : Finset Nat.Primes) (hs : Guarded S) :
    ((archive B).recd S hs).Valid hs (archive B).Ω := by
  have sys : ((machine B).plant S hs).system = system B S hs :=
    starsView_eq_system B S hs
  let : Fintype (scene S).W.V := (scene S).fintype
  exact {
    rules := inventory_rules B S hs (scene S).W.V (scene_opens S)
    headroom := headroom B S _ (scene_opens S)
    reflects := by rw [sys]; exact inventory_reflects B S hs _ (scene_opens S)
    merlin := fun _ live => History.rules live hs.two_mem
    calibrated := calibration_fits B S
    agree := agree B S
    bandwise := bandwise B S
    seasoned := seasoned B S
    kinetic := by rw [sys]; exact kinetic B S hs
    sectors := by rw [sys]; exact sectors B S hs
    model := plant_exact B S hs
    extraction := extraction B S hs
    sepia := sepia B S hs
    berths := berths B S hs
  }

lemma woven (A : Stock weights) : Woven (archive B) A := by
  refine ⟨{
    many := Set.infinite_coe_iff.mp (inferInstanceAs (Infinite B.model.axes))
    wire := fun _ live => (loom B.toContext live).wire
    warp := fun _ live => (loom B.toContext live).warp
    merlin := fun S hs _ live =>
      merlin S ((guard_iff S).mp hs).two_mem B.toContext live
    represents := fun S _ _ live d => ⟨History.represents S live d⟩
  }, fun G g e => ?_⟩
  have m : Mechanism B.toContext G := ⟨e,g⟩
  exact ⟨m.delivers, fun S hs => m.proper S ((guard_iff S).mp hs).two_mem⟩

public theorem certified : Applies Ports.Core := by
  rintro B A ⟨s,c,l⟩
  exact {
    solution := s
    laurent := l
    compatible := c
    reference := by
      change (sandstone B.toContext).Interprets (sky B).reference
      rw [sky_reference]
      exact sandstone_interprets B.toContext
    archive := valid B
    across := across B
    woven := woven B A
    menu := menu_unramified
    kinetic := kinetic_uniqueness B.toContext
    intertwining := kinetic_intertwining B.toContext
    stable := stable B.toContext
  }

public theorem Applies.existence {w : Ports.Word} (h : Applies w) : Existence w := by
  obtain ⟨B⟩ := Basin.nonempty
  obtain ⟨A,hA⟩ := compatible B
  exact ⟨_,_,_,h B A hA⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec
