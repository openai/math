module

public import OAI.NumberTheory.Langlands.DG.First
import OAI.NumberTheory.Langlands.DG.Shape.Stages
import OAI.NumberTheory.Langlands.DG.DuoInject

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG


/-!
Detecting embeddings on primitives.
-/

open Function

theorem PreShape.Hom.Mono.comp {K L M : PreShape}
    {g : L.Hom M} {f : K.Hom L} (hg : g.Mono) (hf : f.Mono) :
    (g.comp f).Mono :=
  ⟨hg.1.comp hf.1, fun i j => (hg.2 _ _).comp (hf.2 i j)⟩

theorem Shape.mono_of_prim (K : Shape) {L : PreShape} (f : K.toPreShape.Hom L)
    (o : Injective f.obj)
    (p : ∀ {i j} (x : K.edge i j), K.Prim x → f.map x = 0 → x = 0) : f.Mono := by
  have s (n) : ∀ i j, ∀ x ∈ K.stage n i j, f.map x = 0 → x = 0 := by
    induction n with
    | zero => rw [stage]; exact fun _ _ _ h _ => h
    | succ n ih =>
      intro i j x hx e
      obtain ⟨ex,rx⟩ := (K.mem_stage n).mp hx
      refine p x ⟨ex,?_⟩ e
      have r := f.duo_eq_zero_of_inj o ih rx (by rw [← f.map_reduced,e,map_zero])
      rwa [PreShape.reduced_eq,sub_sub,sub_eq_zero] at r
  refine ⟨o,fun i j => (injective_iff_map_eq_zero _).mpr ?_⟩
  intro x e
  obtain ⟨n,h⟩ := K.exists_stage (x := x) (by rw [← f.map_eps,e,map_zero])
  exact s n i j x h e

variable {K : Shape} {C D : DGCat.{0}}

theorem DGCat.Obj.mono_of_prim (f : Diag K C)
    (o : Injective f.ob)
    (p : ∀ {i j} (x : K.edge i j), K.Prim x → f.on x = 0 → x = 0) :
    f.barMap.Mono := by
  refine K.mono_of_prim _ o ?_
  intro i j x hx e
  exact p x hx (by rw [← f.eta_barMap,e,map_zero])

theorem DGCat.Obj.mono_of_first (F : Enh C D)
    (o : Injective F.ob)
    (h : ∀ X Y, Injective (F.first (X := X) (Y := Y))) : F.barMap.Mono := by
  refine F.mono_of_prim o ?_
  intro X Y x hx e
  have t : C.eta.on x = 0 :=
    h X Y (by rw [map_zero,F.first_eq,C.single_eta x hx,e])
  rw [← C.single_eta x hx,t,map_zero]

theorem Strict.bar_mono (F : Strict C D)
    (o : Injective F.obj) (h : ∀ X Y, Injective (F.map (X := X) (Y := Y))) : F.bar.Mono := by
  refine F.enh.mono_of_first o ?_
  intro X Y x y e
  rw [F.enh_first,F.enh_first] at e
  exact h X Y e

end OAI.NumberTheory.Langlands.DG
