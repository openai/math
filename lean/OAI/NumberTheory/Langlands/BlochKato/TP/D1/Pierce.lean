module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Op
public import OAI.NumberTheory.Langlands.BlochKato.TP.DC.Diagram

/-!
# Residues
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.D1

open Studio DC Function
variable {D : Type} [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
 {R : Type} [Ring R] {F G : Fabric R D} {J K : Set D}
 {a b c d e d' e' : D}

/-- An available residue. -/
structure Pierce (F : Fabric R D) (J : Set D) (a d e : D) : Prop where
  monic : F.Monic J a
  eqn : e+a = d

namespace Pierce

lemma le (p : Pierce F J a d e) : e ≤ d :=
  p.eqn ▸ le_add_of_nonneg_right p.monic.nonneg

lemma short (p : Pierce F J a d e) :
    Short (F.up J p.le) (F.cut J a d) := by
  obtain rfl := eq_sub_iff_add_eq.mpr p.eqn
  exact p.monic.short d

def δ (p : Pierce F J a d e) :=
  p.short.δ 0 1 rfl

lemma inj (p : Pierce F J a d e) (v : (F.slot J d).Van 0) :
    Injective p.δ := inj_of_van (p.short.exact_H_δ 0 1 rfl) v

lemma epi (p : Pierce F J a d e) (v : (F.slot J d).Van 1) :
    Surjective p.δ := surj_of_van (p.short.exact_δ_H 0 1 rfl) v

lemma op (p : Pierce F J a d e) (q : Pierce G J a d' e')
    {r} (f : F.Op G J r) (h : d+r ≤ d') (k : e+r ≤ e') (v) :
    q.δ ((((f.cut (Set.subset_insert a J)).map h).H 0) v) = ((f.map k).H 1) (p.δ v) := by
  refine p.short.δ_naturality q.short _ (f.map h) _ ?_ ?_ 0 1 rfl v
  · exact fun x => congrArg (fun m => m.f x)
      ((f.post k q.le).trans (f.pre p.le h).symm)
  · exact fun y => congrArg (fun m => m.f y)
      (f.restrict_map (G.covers_subset (Set.subset_insert a J))
        (F.covers_subset (Set.subset_insert a J)) h).symm

lemma move (p : Pierce F J a d e) (q : Pierce F K b d' e')
    (u : F.To J e K e') (v : F.To J d K d') (w : F.To (insert a J) d (insert b K) d') (x) :
    q.δ ((w.map.H 0) x) = (u.map.H 1) (p.δ x) := by
  refine p.short.δ_naturality q.short _ v.map _ ?_ ?_ 0 1 rfl x
  · exact fun z => (u.map_trans (F.to_up _ q.le) z).trans
      ((F.to_up _ p.le).map_trans v z).symm

  · exact fun z => (v.map_trans (F.to_res (Set.subset_insert b K) d') z).trans
      ((F.to_res (Set.subset_insert a J) d).map_trans w z).symm

end Pierce

end OAI.NumberTheory.Langlands.BlochKato.TP.D1
