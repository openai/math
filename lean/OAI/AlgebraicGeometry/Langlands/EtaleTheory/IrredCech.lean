module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.CohomCocycle
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Zero
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Site.Location

import OAI.NumberTheory.Langlands.AG.SpaceOpen

/-! # Constant-sheaf Čech cocycles on irreducible spaces -/

open CategoryTheory Filter

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.IrredCech

open NumberTheory.Langlands.AG Space

variable {X U : Spc} (M : Ab) {S : Site} [S.Spatial]

lemma const_same [PreirreducibleSpace U.Pt] (f : U ⟶ X)
    (r : S.Pt U → M) (h : (Sh.const S X M).Mem f r) (p q : S.Pt U) : r p = r q := by
  have k (p) := (Site.Pt.near_iff_loc p {x | r x = r p}).mp ((Sh.const_mem_iff f r).mp h p)
  obtain ⟨_, hp, hp'⟩ := k p
  obtain ⟨_, hq, hq'⟩ := k q
  obtain ⟨_, sp, op, ip⟩ := mem_nhds_iff.mp hp
  obtain ⟨_, sq, oq, iq⟩ := mem_nhds_iff.mp hq
  obtain ⟨x, hx, hy⟩ := nonempty_preirreducible_inter op oq ⟨_,ip⟩ ⟨_,iq⟩
  obtain ⟨z, rfl⟩ := S.loc_surjective U x
  exact (show r z = r p from hp' (sp hx)).symm.trans (hq' (sq hy))

variable {P : Family X} (z : (Sh.const S X M).psh.Cocycle P) (i j : P.I)

def cross₁ : P.Slice (pb.fst (P.u i) (P.u j) ≫ P.u i) :=
  ⟨i,_,rfl⟩

def cross₂ : P.Slice (pb.fst (P.u i) (P.u j) ≫ P.u i) :=
  ⟨j,_,(pb.condition ..).symm⟩

omit [S.Spatial] in
lemma val_slice {f : U ⟶ X} (s t : P.Slice f) (q : S.Pt U) :
    (z.val s t).1 q = (z.val (cross₁ s.i t.i) (cross₂ s.i t.i)).1
      (q.map (pb.lift s.map t.map (s.over.trans t.over.symm))) := by
  rcases s with ⟨i,a,rfl⟩
  have h := z.natural (cross₁ i t.i) (cross₂ i t.i) (pb.lift a t.map t.over.symm)
  exact congrArg (fun x => x.1 q) h.symm

variable [PreirreducibleSpace X.Pt]

lemma coboundary (op : ∀ i, OpenImm (P.u i)) (i₀ : P.I) {g : U ⟶ X}
    (l : ∀ i, ∃ a, a ≫ P.u i = g) (p : S.Pt U) : z.Coboundary := by
  let σ (i) : P.Slice g := ⟨i, (l i).choose, (l i).choose_spec⟩
  let a (i) : M := (z.val (σ i₀) (σ i)).1 p
  refine ⟨⟨fun s => ⟨fun _ => a s.i, Sh.const_mem S _ _⟩, fun _ _ => rfl⟩, ?_⟩
  apply Psh.Cocycle.ext
  funext V f s t
  apply Subtype.ext
  funext q
  change a t.i - a s.i = _
  rw [sub_eq_iff_eq_add, add_comm, val_slice]
  have h : a s.i + (z.val (σ s.i) (σ t.i)).1 p = a t.i :=
    congrArg (fun x => x.1 p) (z.cocycle (σ i₀) (σ s.i) (σ t.i))
  rw [← h, val_slice]
  have : PreirreducibleSpace (pb (P.u s.i) (P.u t.i)).Pt :=
    (((op t.i).pb_fst _).comp (op s.i)).pt.preirreducibleSpace
  exact congrArg (a s.i + ·)
    (const_same M _ _ (z.val (cross₁ s.i t.i) (cross₂ s.i t.i)).2 _ _)

public lemma zero (op : ∀ i, OpenImm (P.u i)) (h : P.Cover S) (i₀ : P.I)
    (g : U ⟶ X) (l : ∀ i, ∃ a, a ≫ P.u i = g) (p : S.Pt U)
    (x : (Sh.const S X M).H 1)
    (hx : ∀ i, (Sh.const S X M).pullH (P.u i) 1 x = 0) : x = 0 := by
  have c : (Sh.const S X M).psh.H0Correct S :=
    fun V _ _ => (Sh.const S V M).enter_bijective
  obtain ⟨w, e⟩ := c.exists_cocycle h x hx
  exact e.trans ((coboundary M w op i₀ l p).cls h)

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.IrredCech
