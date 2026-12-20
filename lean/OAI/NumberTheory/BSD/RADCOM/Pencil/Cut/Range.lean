module
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Core
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Defs

import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Functor

/-!
# Lifting flat cut families

If a flat cut on a pushed pencil has just one value in the range,
the same is true everywhere. If also the map is reflecting then the
lifted family is flat.
-/

public section

namespace OAI.NumberTheory.BSD.RADCOM.Pen
open Sheet

variable {T : Tower} {C D : Sheet}
variable {F : Pen T C} {u d : HMat ℕ} {s t : T.A}

section
variable {X : HMat ℕ → C.Cut}

lemma FlatCut.sup_map_eq (h : F.FlatCut X)
    (hu : u ∈ F.dom) (hv : u+d ∈ F.dom) (hw : u+d+d ∈ F.dom)
    (hs : d.Step) (hp : T.Pencil d s t) :
    (F.map (u+d) (u+d+d) s).map (X (u+d)) ⊔
        (F.map (u+d) (u+d+d) t).map (X (u+d)) = X (u+d+d) := by
  refine le_antisymm (sup_le (h.action hv hw ?_) (h.action hv hw ?_))
    (h.generate hu hv hw hs hp)
  · rw [add_sub_cancel_left]; exact hp.left
  · rw [add_sub_cancel_left]; exact hp.right

lemma LexCut.inf_comap_eq (h : F.LexCut X)
    (hu : u ∈ F.dom) (hv : u+d ∈ F.dom)
    (hs : d.Step) (hp : T.Pencil d s t) :
    (F.map u (u+d) s).comap (X (u+d)) ⊓
        (F.map u (u+d) t).comap (X (u+d)) = X u := by
  have aux {a} (ha : a ∈ T.H d) : X u ≤ (F.map u (u+d) a).comap (X (u+d)) :=
    (Arr.map_le_iff_le_comap (by rw [src_map]; exact h.le hu)).mp
      (h.action hu hv (by rwa [add_sub_cancel_left]))
  exact le_antisymm (h.detect hu hv hs hp) (le_inf (aux hp.left) (aux hp.right))

end

variable [T.Laws] [Steps] {X : HMat ℕ → D.Cut} (L : C.Map D) [L.PP]

lemma lift_values (hd : Domain F.supp F.dom) (hl : F.All L.Dom)
    (h : (F.push L).FlatCut X)
    (hu : u ∈ F.dom) (base : ∃ Y ≤ (F.obj u).full, L.cut Y = X u) :
    ∀ v ∈ F.dom, ∃ Y ≤ (F.obj v).full, L.cut Y = X v := by
  unfold All at hl
  refine hd.propagate hu base ?_ ?_
  · rintro w hw d hon hs ⟨Y, hy, e⟩
    have hv := hd.add_step hw hon hs
    have hz := hd.add_step hv hon hs
    obtain ⟨s,t,p⟩ := T.exists_pencil hs
    rw [← h.sup_map_eq hw hv hz hs p, ← e]
    rwₒ [push_map, push_map, ← L.cut_map, ← L.cut_map, ← L.cut_sup]
    exact ⟨_, by wt, rfl⟩
  · rintro w hw d hon hs ⟨Y, hy, e⟩
    have hv := hd.add_step hw hon hs
    obtain ⟨s,t,p⟩ := T.exists_pencil hs
    rw [← h.inf_comap_eq hw hv hs p, ← e]
    rwₒ [push_map, push_map, ← L.cut_comap, ← L.cut_comap, ← L.cut_inf (hl hw)]
    exact ⟨_, by wt, rfl⟩

/-- One-width lift sets up lifting of the entire flat cut family. -/
lemma lift_flatCut [L.Reflects]
    (hd : Domain F.supp F.dom) (hl : F.All L.Dom)
    (h : (F.push L).FlatCut X)
    (hu : u ∈ F.dom) (base : ∃ Y ≤ (F.obj u).full, L.cut Y = X u) :
    ∃ Y, F.FlatCut Y ∧ ∀ v ∈ F.dom, L.cut (Y v) = X v := by
  choose! Y hy e using lift_values L hd hl h hu base
  refine ⟨Y,(push_flatCut L hl hy).mp (h.congr ?_),e⟩
  exact fun _ hv => (e _ hv).symm

end OAI.NumberTheory.BSD.RADCOM.Pen
