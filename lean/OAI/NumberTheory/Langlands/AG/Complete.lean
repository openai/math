module

public import OAI.NumberTheory.Langlands.AG.WK.Ambient.Change
import OAI.NumberTheory.Langlands.AG.WK.Ambient.Filter
import OAI.NumberTheory.Langlands.AG.EG.PlainCase
import OAI.NumberTheory.Langlands.AG.Locally
import OAI.NumberTheory.Langlands.AG.EtaleAtlas
import OAI.NumberTheory.Langlands.AG.FlatCover.PMDesc
import OAI.NumberTheory.Langlands.PerfModuleKernel
import OAI.NumberTheory.Langlands.PerfModule.Perf
import OAI.NumberTheory.Langlands.AG.Mesh.Devissage

/-! Supply the coherence, regularity and dévissage inputs. -/

public section
namespace OAI.NumberTheory.Langlands.AG
open _root_.CategoryTheory Space Mesh
variable {k : Type} [Field k] {X : Space k} {G : GD X} {s : Set X.Pt}

namespace EG

lemma regular {A} (x : G.net.pt A) (hx : FpqcSurj (ofPoint x.val)) (r : RegCoh A) :
    Regular G s := by
  intro M m B y
  have := m.fp x
  obtain ⟨n,p⟩ := r (M.obj x)
  obtain ⟨d,h⟩ := exists_flat_cover_common x.property hx y.property
  let z (i) : G.net.pt (d.B i) := ⟨X.map (d.f i) y.val, by
    rw [ofPoint_map]; exact (show Flat _ from locally_spec.mpr (d.flat i)).comp y.property⟩
  refine PerfModule.res ⟨n,?_⟩ _
  apply d.perfLength_desc (fun i => m.wet (x := y) (y := z i) (G.step rfl) (d.flat i))
  intro i
  obtain ⟨f,hf,e⟩ := h i
  exact p.baseChange hf (m.wet (x := x) (y := z i) (G.step e) hf)

end EG

namespace WK.Ambient
open EG

lemma complete {W : Space k} {H : GD W} {u : W ⟶ X} {i : H.Map G u}
    (h : Ambient i s) : h.Complete := by
  obtain ⟨A,p,fp,hp,r⟩ := h.reg
  let x : G.net.pt A := ⟨p.app (𝟙 A), by simpa⟩
  have hx : FpqcSurj (ofPoint x.val) := by simpa [x]
  have d := detect x hx
  have c : Coherent A := fun _ _ _ _ => r.submodule_fp
  have g := coh_of_detect ⟨⟨_,_,x.property,hx⟩,h.flat⟩ d c
  have t := h.atlas_cut x hx
  have can : H.CanNet :=
    ⟨⟨_,_,(h.cutter x).property,t⟩,h.flat.base h.cart.sq⟩
  refine ⟨g,can,regular x hx r,⟨_,x,hx,detect _ t⟩,?_⟩
  have pair : Groth.Pair h.Small (Ok G s) := by
    refine ⟨h.replete_small,g.wide s,fun _ m => m.ok,?_⟩
    rintro L M N l n ⟨_,_,e⟩ m
    exact ⟨⟨l,h.sub m.killed (fun _ x => (e x).1)⟩,
      ⟨n,h.quot m.killed (fun _ x => (e x).2.2)⟩⟩
  exact Groth.devissage pair (fun _ => h.dev_induction x hx d c _
    (fun _ => Mesh.Filtered.of) (fun _ _ _ e _ _ t v => .ses e v (.of t)))

end WK.Ambient

end OAI.NumberTheory.Langlands.AG
