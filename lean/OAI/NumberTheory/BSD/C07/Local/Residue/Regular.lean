module

public import OAI.NumberTheory.BSD.C07.Local.Residue.API
public import OAI.NumberTheory.BSD.Central.Point.RegularOps
import OAI.NumberTheory.BSD.Cat.LinkCut

/-!
# Regular arrows to residue
-/

public section

namespace OAI.NumberTheory.BSD.AC.Place.Residue

open ShaFiniteness Stage Obj

variable {A : AC} [A.Tensor] {v : A.Place} {ω : v.Eval}
    (r : v.Residue ω) {t : ℝ} (ht : 0 < t) {B C : A.Bundle}

theorem rel_base (f : B ⟶ᵦ C) :
    (r.link ht B).relHom (r.link ht C) ((v.red t).map f.obj) (r.P.map f) :=
  r.map_base ht f

theorem rel_prodIso (B C : A.Bundle) :
    (r.link ht (B ×ᵦ C)).relIso ((r.link ht B).prod (r.link ht C))
      ((v.red t).prodIso B.obj C.obj) (r.P.prodIso B C) := by
  have h := (r.rel_base ht (B.fst C)).prod (r.rel_base ht (B.snd C))
  rw [← r.P.fst_prodIso, ← r.P.snd_prodIso] at h
  exact h

theorem rel_piIso {ι : Type} [Finite ι] (D : ι → A.Bundle) :
    (r.link ht (Bundle.pi D)).relIso (.pi fun i => r.link ht (D i))
      ((v.red t).piIso (fun i => (D i).obj)) (r.P.piIso D) := by
  have h := AddFun.Link.rel_pi (fun i => r.rel_base ht (Bundle.eval D i))
  simp only [← r.P.eval_piIso] at h
  exact h

theorem sync {f : B.fiber ⟶ₒ C.fiber} {g : v.R t B ⟶ₒ v.R t C} (h : v.Sync t B C f g) :
    r.P.Sync B C f (r.map ht B C g) :=
  ((r.rel_prodIso ht B C).hom.map (r.rel_spec ht (B ×ᵦ C) f.graph)).congr_eq
    (r.rel_map ht B C g).graph h.graph

theorem rel_sync {f : B.fiber ⟶ₒ C.fiber} {g : v.R t B ⟶ₒ v.R t C}
    {g' : r.P.obj B ⟶ₒ r.P.obj C}
    (h : v.Sync t B C f g) (h' : r.P.Sync B C f g') :
    (r.link ht B).relHom (r.link ht C) g g' :=
  (r.sync ht h).unique h'

theorem regular {f : B.fiber ⟶ₒ C.fiber} (h : v.Regular B C f) :
    r.P.Regular B C f := by
  obtain ⟨g, hg⟩ := h 1
  exact ⟨_, r.sync zero_lt_one hg⟩

end OAI.NumberTheory.BSD.AC.Place.Residue
