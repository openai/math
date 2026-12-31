module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sh.Sh
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sh.Lisse
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Site.Location
import OAI.NumberTheory.Langlands.AG.Smooth
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Zero
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Spatial

/-!
# Vanishing of H⁰ of an extension by zero
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory NumberTheory.Langlands.AG Space Site

namespace Sh

variable {S : Site} {U X : Spc} {u : U ⟶ X} {F : Sh S X}

/-- Apartness may be tested on a chart covering all nonzero stalks. -/
lemma Apart.support (l : (F.pull u).Apart) (hu : S.Chart u)
    (supp : ∀ p, (¬∃ q, Pt.map q u = p) → Subsingleton (F.pt p)) :
    F.Apart := by
  intro V v s hs p hp
  obtain ⟨q,e⟩ := not_not.mp (fun h => hp ((supp _ h).allEq _ _))
  obtain ⟨r,rfl,_⟩ := Pt.through e.symm
  refine Pt.eventually_of_chart (S.fst v hu) ?_
  have a : (F.pull (pb.fst v u ≫ v)).Apart := by
    rw [pb.condition]; exact l.pull (pb.snd v u)
  exact a (u := 𝟙 _) (F.mem_pull hs (pb.fst v u)) r hp

lemma Apart.injective_global (l : F.Apart) [PreconnectedSpace (S.Pt X)] (p) :
    Function.Injective (fun s : F.Γ => s.val p) := by
  intro s t e
  have h : IsClopen {q | s.val q = t.val q} :=
    ⟨isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr (fun _ => l.ne s.2 t.2)),
     isOpen_iff_mem_nhds.mpr (fun _ => eventually_eq s.2 t.2)⟩
  exact Subtype.ext (funext fun q => Set.eq_univ_iff_forall.mp (h.eq_univ ⟨_,e⟩) q)

lemma Apart.H_zero (l : F.Apart) {Y : Spc} (v : Y ⟶ X)
    [PreconnectedSpace (S.Pt Y)]
    (p : S.Pt Y) (h : Subsingleton (F.pt (p.map v))) :
    Subsingleton ((F.pull v).H 0) :=
  ((l.pull v).injective_global p).comp
    (AddEquiv.ofBijective _ (F.pull v).enter_bijective).symm.injective
    |>.subsingleton

variable [Concrete]

/-- Vanishing of sections on a connected space for extension by zero from
a strict open where finite lisse. Even after pullback onto the space
(connected source), e.g. field extension for Lyn. -/
lemma FinLisse.open_zero_pull {A : Sh etale X} (l : (A.pull u).FinLisse)
    (hu : OpenImm u) (ne : ¬ Function.Surjective (ptMap u))
    (supp : ∀ p, (¬∃ q, Pt.map q u = p) → Subsingleton (A.pt p))
    {Y : Spc} [PreconnectedSpace Y.Pt] {v : Y ⟶ X}
    (hv : Function.Surjective (ptMap v)) :
    Subsingleton ((A.pull v).H 0) := by
  obtain ⟨x,hx⟩ := not_forall.mp ne
  obtain ⟨y,rfl⟩ := hv x
  obtain ⟨p,rfl⟩ := etale.loc_surjective _ y
  apply (l.apart.support (etChart hu.etale) supp).H_zero v p
  apply supp
  rintro ⟨q,h⟩
  exact hx ⟨q.loc, by rw [← Pt.loc_map, ← Pt.loc_map, h]⟩

lemma FinLisse.open_zero {A : Sh etale X} [PreconnectedSpace X.Pt]
    (l : (A.pull u).FinLisse)
    (hu : OpenImm u) (ne : ¬ Function.Surjective (ptMap u))
    (supp : ∀ p, (¬∃ q, Pt.map q u = p) → Subsingleton (A.pt p)) :
    Subsingleton (A.H 0) :=
  l.open_zero_pull hu ne supp (v := 𝟙 X) (fun p => ⟨p,by rw [ptMap_id]⟩)

end Sh

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
