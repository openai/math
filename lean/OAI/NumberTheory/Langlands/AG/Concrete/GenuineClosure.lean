module

public import OAI.NumberTheory.Langlands.AG.Calibration
public import OAI.NumberTheory.Langlands.AG.EG
public import OAI.NumberTheory.Langlands.AG.WK.Genuine
import OAI.NumberTheory.Langlands.AG.WK.GenuineProof
import OAI.NumberTheory.Langlands.AG.Concrete.RegClosure
import OAI.NumberTheory.Langlands.AG.Orbit.Sleek
import OAI.NumberTheory.Langlands.AG.Net.MeshClosure
import OAI.NumberTheory.Langlands.AG.Complete
import OAI.NumberTheory.Langlands.AG.EG.PlainCase
import OAI.NumberTheory.Langlands.PerfModuleKernel

/-! # Resolution witnesses for WK in a flat regular atlas -/

public section
namespace OAI.NumberTheory.Langlands.AG.Concrete
open Space _root_.CategoryTheory
open Mesh EG

variable {k : Type} [Field k] {X : Space k} {G : GD X}

theorem genuine_regular (r : RegAtlas X) (f : Flat G.src) (s : Set X.Pt) :
    WK.genuine G s = ⊤ := by
  -- As for Ambient.complete.
  obtain ⟨A,p,fp,hp,r⟩ := r
  let x : G.net.pt A := ⟨p.app (𝟙 A), by simpa⟩
  have hx : FpqcSurj (ofPoint x.val) := by simpa [x]
  have c : Coherent A := fun _ _ _ _ => r.submodule_fp
  have g := coh_of_detect ⟨⟨_,_,x.property,hx⟩,f⟩ (detect x hx) c
  exact WK.genuine_of_regular g (regular x hx r)

theorem genuine_top (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
    (m : SmoothAtlas p X) (f : Flat G.src) (s : Set X.Pt) :
    RegAtlas X ∧ WK.genuine G s = ⊤ := by
  have r := (Orbit.liveAtlas m).reg
  exact ⟨r,genuine_regular r f s⟩

end OAI.NumberTheory.Langlands.AG.Concrete
