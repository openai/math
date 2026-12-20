module
public import OAI.NumberTheory.BSD.C10.Twins.Device.MaskOps
public import OAI.NumberTheory.BSD.C10.Mold.Map
import OAI.NumberTheory.BSD.Cat.LinkCut

/-!
# Mapping masks and lifts

Passage to stronger base. Includes carrying over a lifting solution
without loss in rank or degree.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C10.Mask

open ShaFiniteness Stage

variable {G : PhaseGroup} {I : Type}
variable {D E : Deck G} {X : I → D.A.N.Obj} {Y : I → E.A.N.Obj}
variable (K : Mask D X)
variable (e : D.Ext E) (l : ∀ i, e.F.N.Link (X i) (Y i))
variable {f : Facet}

def map : Mask E Y :=
  fun i j => (K i j).map e (l i)

theorem map_apply (i j) : K.map e l i j = (K i j).map e (l i) := rfl

theorem map_copies (κ : Type) [Finite κ] :
    (K.copies κ).map e (fun i => .pi (fun _ => l i)) = (K.map e l).copies κ :=
  ext fun i j => (K i j).map_copies ..

theorem map_blank : (blank D X).map e l = blank E Y :=
  ext fun _ _ => Mold.map_blank ..

theorem map_via {X' : I → D.A.N.Obj} {Y' : I → E.A.N.Obj}
    (l' : ∀ i, e.F.N.Link (X' i) (Y' i))
    {v : ∀ i, X i ≅ₒ X' i} {w : ∀ i, Y i ≅ₒ Y' i}
    (h : ∀ i, (l i).relIso (l' i) (v i) (w i)) :
    (K.via v).map e l' = (K.map e l).via w :=
  ext fun i j => (K i j).map_via e _ _ (h i).hom

variable {K}

theorem Good.map (h : K.Good) : (K.map e l).Good :=
  fun i j => (h i j).map ..

theorem Good.map_tr (h : K.Good) (z) :
    (K.tr z).map e l = (K.map e l).tr z :=
  ext fun i j => (h i j).map_tr ..

theorem Pure.map (h : K.Pure f) : (K.map e l).Pure f where
  ver hf i j := by rw [map_apply, map_apply, h.ver hf i j]
  hor hf i := (h.hor hf i).congr fun j => by
    rw [map_apply, Mold.len_map, (l i).vol]

namespace Up
variable {u : Ultrafilter I} {c : ∀ i, (X i).Cut} {d : ℝ}
variable (L : K.Up u f c d)

open HeckeWeil.AR in
theorem dist_map (i j) :
    dist ((e.F.nbLink (l i)).fiber.cut (L.cut i j)) (E.A.nG.cut ((l i).cut (c i))) =
      dist (L.cut i j) (D.A.nG.cut (c i)) := by
  have eq : E.A.nG.cut ((l i).cut (c i)) =
      (e.F.nbLink (l i)).fiber.cut (D.A.nG.cut (c i)) := by
    rw [AC.nG_cut, AC.nG_cut]
    exact e.F.clearCut_link_cut (l i) (c i)
  rw [eq]
  simp only [dist_eq_d1, d1_eq, gap_eq, ← AddFun.Link.cut_inf, AddFun.Link.len_cut]

def map : (K.map e l).Up u f (fun i => (l i).cut (c i)) d where
  cut i j := (e.F.nbLink (l i)).fiber.cut (L.cut i j)
  code i j := e.code _ (L.code i j)
  le i j := (e.F.nbLink (l i)).fiber.cut_mono (L.le i j)
  ver hf i j := by rw [L.ver hf i j]
  hor hf i := tendsto_iff_dist_tendsto_zero.mpr
    ((tendsto_iff_dist_tendsto_zero.mp (L.hor hf i)).congr fun j =>
      (L.dist_map e l i j).symm)
  close := L.close.congr fun p => (L.dist_map e l p.1 p.2).symm
  lower ε hε := (L.lower ε hε).mono fun _ h => by
    rw [map_apply, Mold.d_map _ _ _ (L.code ..).good]
    exact h

end Up
end OAI.NumberTheory.BSD.C10.Mask
