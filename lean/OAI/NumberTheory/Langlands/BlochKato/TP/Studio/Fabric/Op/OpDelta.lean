module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Op
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Delta

/-!
# Operators and residue maps
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric

open Function DC

variable {R : Type} [Ring R]

variable {D : Type} [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
variable {F G : Fabric R D} {s t : Set D} {a b d e r : D} {i j : ℤ}

namespace Op

theorem map_up (g : F.Op G s r)
    (ab : a ≤ b) (de : d ≤ e) (ad : a+r ≤ d) (be : b+r ≤ e) (x : F.slot s a) :
    (g.map be).f ((F.up s ab).f x) =
      (G.up s de).f ((g.map ad).f x) := by
  rw [g.pre_apply, g.post_apply]

theorem map_delta (g : F.Op G s r)
    (h : F.Row s t a b) (k : G.Row s t d e)
    (ad : a+r ≤ d) (be : b+r ≤ e) (ij : i+1 = j)
    (x : (F.slot t b).H i) :
    (g.map ad).H j (F.delta s t a b i j x) =
      G.delta s t d e i j (((g.cut h.sub).map be).H i x) :=
  (h.nat ij k _ (g.map be) _
    (fun y => (g.map_up _ _ _ _ y).symm)
    (fun y => (g.cut_res_apply h.sub be y).symm) x).symm

theorem cut_delta (g : F.Op G s r) {u : Set D} (sub : s ⊆ u)
    (h : F.Row u t a b) (k : G.Row u t d e)
    (ad : a+r ≤ d) (be : b+r ≤ e) (ij : i+1 = j)
    (x : (F.slot t b).H i) :
    ((g.cut sub).map ad).H j (F.delta u t a b i j x) =
      G.delta u t d e i j (((g.cut (sub.trans h.sub)).map be).H i x) := by
  rw [(g.cut sub).map_delta h k ad be ij, cut_cut]

section

variable (f : F.Op G ∅ 0)

abbrev every (s d) : F.slot s d ⟶d G.slot s d :=
  (f.cut (Set.empty_subset s)).diag d

theorem every_up (s) (h : d ≤ e) (x : F.slot s d) :
    (f.every s e).f ((F.up s h).f x) = (G.up s h).f ((f.every s d).f x) :=
  (f.cut _).map_up h h _ _ x

theorem every_res (h : s ⊆ t) (d) (x : F.slot s d) :
    (f.every t d).f ((F.res h d).f x) = (G.res h d).f ((f.every s d).f x) := by
  unfold every diag
  rw [← (f.cut _).cut_res_apply h, cut_cut]

theorem every_delta (h : F.Row s t d e) (k : G.Row s t d e) (ij : i+1 = j)
    (x : (F.slot t e).H i) :
    (f.every s d).H j (F.delta s t d e i j x) =
      G.delta s t d e i j ((f.every t e).H i x) :=
  f.cut_delta (Set.empty_subset s) h k _ _ ij x

theorem every_to (de : d ≤ e)
    (h : F.To s d t e) (k : G.To s d t e) (x : F.slot s d) :
    (f.every t e).f (h.map.f x) = k.map.f ((f.every s d).f x) := by
  have sq (M : Fabric R D) (p : M.To s d t e) (x : M.slot ∅ d) :
      p.map.f ((M.res (Set.empty_subset s) d).f x) =
        (M.res (Set.empty_subset t) e).f ((M.up ∅ de).f x) := by
    obtain ⟨x,rfl⟩ := M.rf_surj ∅ d x
    rfl
  obtain ⟨x,rfl⟩ := F.res_surj (Set.empty_subset s) d x
  rw [sq, f.every_res, f.every_up, f.every_res, sq]

end
end Op
end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric
