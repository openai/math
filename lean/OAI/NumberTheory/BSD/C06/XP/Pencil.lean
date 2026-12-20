module

public import OAI.NumberTheory.BSD.C06.Lex.Site
public import OAI.NumberTheory.BSD.C06.XP.Density
import OAI.NumberTheory.BSD.Cat.NExact
import OAI.NumberTheory.BSD.Cat.NaryBasic
import OAI.NumberTheory.BSD.Cat.Mat.Link
import OAI.NumberTheory.BSD.AG.Nary.IsPerm
import OAI.NumberTheory.BSD.AG.VB.Tensor

/-!
# Pencils on the combined site

Given additive section data on probes in a product and an XP formula
there, the pencils of the combined setup transfer from individual
factors by tensoring. In particular:

* Left exactness on pencils transfers given flatness.
* For a LexMod on the product, acyclicity transfers from factors on
  sites, without flatness.

Part of the proof of the external products theorem.
-/

noncomputable section

namespace OAI.NumberTheory.BSD.LexMod.ProductConstruction

open ShaFiniteness Stage AG

section
variable {ι : Type} [Finite ι]

/-! ## Twist steps by pure maps -/

section
variable {Y : Space}

open VB

theorem twistTensor_act {L : Line Y} {s} (h : L.Section s) (A B : VB Y) :
    (A.twistTensor B L).inv.comp (h.act (A.tensor B)) = (h.act A).tensor B.id := by
  apply VB.Hom.ext_tmul
  intro p x y
  rw [VB.Hom.tensor_tmul, Line.Section.act_apply, map_smul, LinearMap.smul_apply]
  rfl

theorem step_pair {U V A B A' B' : VB Y} (e : U ≃ᵥ A.tensor B) (d : V ≃ᵥ A'.tensor B')
    {L : Line Y} (a : A.twist L ≃ᵥ A') (b : B ≃ᵥ B') :
    ∃ c : U.twist L ≃ᵥ V, ∀ {s} (h : L.Section s),
      d.hom.comp (c.hom.comp (h.act U)) =
        ((a.hom.comp (h.act A)).tensor b.hom).comp e.hom := by
  refine ⟨(((e.twist L).trans (A.twistTensor B L).symm).trans (a.tensor b)).trans d.symm,
    fun h => ?_⟩
  change d.hom.comp (d.inv.comp ((a.hom.tensor b.hom).comp ((A.twistTensor B L).inv.comp
    ((e.hom.twist L).comp (h.act U))))) = _
  rw [← VB.Hom.assoc, d.hom_inv, VB.Hom.id_comp, Line.Section.act_naturality,
    ← VB.Hom.assoc (twistTensor ..).inv, twistTensor_act, ← VB.Hom.assoc,
    VB.Hom.tensor_comp_tensor, VB.Hom.comp_id]

variable {X : ι → Space}

/-- Twisting in one slot induces a twist step on split bundles, with
action (section times step identification) a pure product of maps. -/
theorem step_split (p : ∀ j, AG.Hom Y (X j)) (i : ι) (U V : ∀ j, VB (X j))
    {L : Line (X i)} (a : (U i).twist L ≃ᵥ V i)
    (b : ∀ j : {j // j ≠ i}, U j ≃ᵥ V j) :
    ∃ c : (splitVB p U).twist (L.pull (p i)) ≃ᵥ splitVB p V, ∀ {s} (h : L.Section s),
      ∃ f : ∀ j, U j ⟶ᵥ V j,
        f i = a.hom.comp (h.act _) ∧
        (∀ j : {j // j ≠ i}, f j = (b j).hom) ∧
        c.hom.comp ((h.pull (p i)).act _) = splitHom p f := by
  classical
  let d := prodTensorSplit i (fun j => (V j).pull (p j))
  obtain ⟨c, hc⟩ := step_pair (prodTensorSplit i (fun j => (U j).pull (p j))) d
    (L := L.pull (p i)) (a.pull (p i)) (VB.Iso.prodTensor fun j => (b j).pull _)
  refine ⟨c, ?_⟩
  intro s h
  let f : ∀ j, U j ⟶ᵥ V j :=
    (Equiv.piSplitAt i _).symm ⟨a.hom.comp (h.act _), fun j => (b j).hom⟩
  have hf := (Equiv.piSplitAt i (fun j => U j ⟶ᵥ V j)).apply_symm_apply
    ⟨a.hom.comp (h.act _), fun j => (b j).hom⟩
  have hi : f i = a.hom.comp (h.act _) := congrArg Prod.fst hf
  have hr (j : {j // j ≠ i}) : f j = (b j).hom := congrFun (congrArg Prod.snd hf) j
  refine ⟨f, hi, hr, ?_⟩
  suffices d.hom.comp (c.hom.comp ((h.pull (p i)).act _)) = d.hom.comp (splitHom p f) by
    simpa only [← VB.Hom.assoc, d.inv_hom, VB.Hom.id_comp] using congrArg (d.inv.comp ·) this
  rw [hc, splitHom, prodTensorSplit_natural, hi]
  rw [show (fun j : {j // j ≠ i} => (f j).pull (p j)) = _ from
    funext fun j => congrArg (VB.Hom.pull · _) (hr j)]
  rfl
end

/-! ## Transfer between pencils -/

variable {S : ι → LexChart} {T : LexChart} {C : Stage} [C.Tensor]
variable (p : ∀ i, AG.Hom T.X (S i).X) (F : ∀ i, LexMod (S i) C)
variable {J : ι → Type} (U : ∀ i, J i → (S i).Obj)

public abbrev probes (a : ∀ i, J i) : T.Obj :=
  .ofVB (splitVB p fun i => (U i (a i)).vb)

variable (D : SecData (fun a => (probes p U a).vb) C)

/-- XP formula on probe tuples. -/
public structure SplitData where
  iso (a) : D.obj a ≅ₒ Obj.tensor fun i => (F i).obj (U i (a i))
  naturality (a b) (f : ∀ i, (U i (a i)).vb ⟶ᵥ (U i (b i)).vb) :
    (iso b).hom ∘ₒ D.map a b (splitHom p f) =
      (Obj.Hom.tensor fun i => (F i).map (U i (a i)) (U i (b i)) (f i)) ∘ₒ (iso a).hom

namespace SplitData

abbrev rest (i : ι) (a : ∀ j, J j) : C.Obj :=
  Obj.tensor fun j : {j // j ≠ i} => (F j).obj (U j (a j))

variable {p F U D} (x : SplitData p F U D)
variable (i : ι) (a : ∀ j, J j) {Z : C.Obj}

/-- Identify an object on the combined site with the one on factor i
tensored by a fixed object (tensor of remaining factors up to iso). -/
def link (l : Z ≅ₒ rest F U i a) :
    Z.tensRight.Link ((F i).obj (U i (a i))) (D.obj a) :=
  ⟨(((Obj.Iso.refl _).tens l).trans
    (Obj.tensorSplit i (fun j => (F j).obj (U j (a j)))).symm).trans (x.iso a).symm⟩

theorem link_rel (b : ∀ j, J j) (f : ∀ j, (U j (a j)).vb ⟶ᵥ (U j (b j)).vb)
    (l : Z ≅ₒ rest F U i a) (m : Z ≅ₒ rest F U i b)
    (h : m.hom = (Obj.Hom.tensor fun j : {j // j ≠ i} =>
      (F j).map (U j (a j)) (U j (b j)) (f j)) ∘ₒ l.hom) :
    (x.link i a l).relHom (x.link i b m)
      ((F i).map (U i (a i)) (U i (b i)) (f i)) (D.map a b (splitHom p f)) := by
  let g := fun j => (F j).map (U j (a j)) (U j (b j)) (f j)
  have restSq : Sq l.hom m.hom Z.id (Obj.Hom.tensor fun j : {j // j ≠ i} => g j) := ⟨h⟩
  have nat : Sq (x.iso a).hom (x.iso b).hom (D.map a b (splitHom p f)) (Obj.Hom.tensor g) :=
    ⟨x.naturality a b f⟩
  rw [AddFun.Link.relHom_iff]
  exact ((((Sq.vid (g i)).tens restSq).vert (Obj.tensorSplit_sq i g).vinv).vert nat.vinv).w

theorem link_step (l : Z ≅ₒ rest F U i a) (L : Line (S i).X)
    (step : ∀ j, ∃ k, Nonempty ((U i j).vb.twist L ≃ᵥ (U i k).vb)) :
    ∃ (b : ∀ j, J j) (u : (U i (a i)).vb.twist L ≃ᵥ (U i (b i)).vb)
      (v : (probes p U a).vb.twist (L.pull (p i)) ≃ᵥ (probes p U b).vb)
      (m : Z ≅ₒ rest F U i b),
      ∀ {s} (h : L.Section s),
        (x.link i a l).relHom (x.link i b m)
          ((F i).map (U i (a i)) (U i (b i)) (u.hom.comp (h.act _)))
          (D.map a b (v.hom.comp ((h.pull (p i)).act _))) := by
  classical
  obtain ⟨k, hk⟩ := step (a i)
  let b := Function.update a i k
  have bi : b i = k := Function.update_self ..
  rw [← bi] at hk
  obtain ⟨u⟩ := hk
  let r (j : {j // j ≠ i}) : (U j (a j)).vb ≃ᵥ (U j (b j)).vb := by
    rw [show b j = a j from Function.update_of_ne j.property ..]
    exact .refl _
  let m := l.trans (Obj.Iso.tensor fun j : {j // j ≠ i} =>
    (F j).mapIso (U j (a j)) (U j (b j)) (r j))
  obtain ⟨v, hv⟩ := step_split p i (fun j => (U j (a j)).vb) (fun j => (U j (b j)).vb) u r
  refine ⟨b, u, v, m, ?_⟩
  intro s h
  obtain ⟨f, hi, hr, hv⟩ := hv h
  rw [← hi, hv]
  refine x.link_rel i a b f l m ?_
  simp_rw [hr]
  rfl

include x

/-- On a generating pencil, left exactness if remaining factors flat;
right exactness if acyclic in the slot. -/
theorem pencil {L : Line (S i).X} (q : Line.Pencil L)
    (step : ∀ j, ∃ k, Nonempty ((U i j).vb.twist L ≃ᵥ (U i k).vb)) :
    ∃ b c v v',
      let f := D.pencilCol (q.pull (p i)) a b v
      let g := D.pencilRow (q.pull (p i)) b c v'
      ((∀ j, j ≠ i → ((F j).obj (U j (a j))).Flat) → f.LExact g) ∧
      ((F i).Acyclic (U i (a i)).vb → f.RExact g) := by
  let l := Obj.Iso.refl (rest F U i a)
  obtain ⟨b, u, v, m, h⟩ := x.link_step i a l L step
  obtain ⟨c, u', v', n, h'⟩ := x.link_step i b m L step
  have col := (h q.hs).prod (h q.ht)
  have row := (h' q.ht).neg.desc (h' q.hs)
  refine ⟨b, c, v, v', ?_, ?_⟩
  · intro flat
    have r : (rest F U i a).Flat := Obj.Flat.tensor fun j => flat j j.property
    have := r.rightExact
    exact col.lexact row ((F i).lexact_pencilCol (U i) q (a i) (b i) (c i) u u')
  · intro ha
    exact col.rexact row ((F i).short_pencilCol (U i) q (a i) (b i) (c i) u u' ha).2

end SplitData

end

/-! ## Application on sites -/

section

variable {ι : Type} {S : ι → LexChart} {T : LexChart}
variable (p : ∀ i, AG.Hom T.X (S i).X)
variable {C : Stage} [C.Tensor] {F : ∀ i, LexMod (S i) C} {G : LexMod T C}

variable {P J : ι → Type} {s : ∀ i, Line.Setup (S i).X (P i)}
variable (L : ∀ i, J i → Line (S i).X)

open Line.Setup

abbrev lines (i) (j : J i) : (S i).Obj := .ofVB (L i j).vb

def linesIso [Fintype ι] (a) :
    (combineFamily p L a).vb ≃ᵥ (probes p (lines L) a).vb :=
  (VB.prodTensorLine (fun i => (L i (a i)).pull (p i))).symm

variable {p L}

theorem step (stable : ∀ i, (s i).Stable (L i)) (i) (q : P i) (j) :
    ∃ k, Nonempty ((lines L i j).vb.twist ((s i).d q) ≃ᵥ (lines L i k).vb) :=
  step_of_stable (lines L i) (stable i) (fun _ => .refl _) j q

variable [Finite ι] [LexSiteAPI]

public theorem acyclic (x : XP p F G)
    (good : (combine p s).Good)
    (stable : ∀ i, (s i).Stable (L i))
    (ha : ∀ i j, (F i).Acyclic (L i j).vb) (a : ∀ i, J i) :
    G.Acyclic (splitVB p fun i => (L i (a i)).vb) := by
  let := Fintype.ofFinite ι
  let U := probes p (lines L)
  refine G.acyclic_of_pencilFull U (good _ (combine_stable p stable)) (linesIso p L) ?_ a
  let y : SplitData p F (lines L) (G.restrict U) := {
    iso a := x.iso (fun i => lines L i (a i))
    naturality a b := x.naturality (fun i => lines L i (a i)) (fun i => lines L i (b i)) }
  rintro a ⟨i, q⟩
  obtain ⟨b, c, v, v', _, hr⟩ := y.pencil i a ((s i).pen q) (step stable i q)
  exact ⟨b, c, v, v', (G.lexact_pencilCol U _ a b c v v').1, hr (ha i (a i))⟩

variable {K : Type} [CommRing K] [Over K T.X] [∀ i, Over K (S i).X]

public theorem exact (x : XP p F G) (h : ProductOK K p) (ha : ∀ i, (F i).Exact) :
    G.Exact := by
  let := Fintype.ofFinite ι
  obtain ⟨P, s, _, good⟩ := h.setups
  have stable := fun i => (s i).lattice_stable
  refine G.exact_of_site (good _ (combine_stable p stable))
    (combine_sub p fun i => (s i).lattice_sub) ?_
  intro a
  exact (acyclic x good stable (fun i _ => ha i _) a).iso (linesIso p _ a).symm

public theorem probes_exist (h : ProductOK K p) (flat : ∀ i U, ((F i).obj U).Flat) :
    ∃ (J : ι → Type) (U : ∀ i, J i → (S i).Obj),
      (∀ i, Cogen (U i)) ∧ Cogen (probes p U) ∧
      ∀ D, SplitData p F U D → ∃ G : LexMod T C, Nonempty ((G.restrict (probes p U)).Iso D) := by
  let := Fintype.ofFinite ι
  obtain ⟨P, s, g, good⟩ := h.setups
  let L := fun i => (s i).lattice
  have stable := fun i => (s i).lattice_stable
  have hs := good _ (combine_stable p stable)
  refine ⟨_, lines L, ?_, cogen_of_site _ hs (linesIso p L), ?_⟩
  · intro i
    exact cogen_of_site _ (g i _ (stable i)) (fun _ => .refl _)
  · intro D y
    refine exists_of_pencilLex _ hs (linesIso p L) ?_
    rintro a ⟨i, q⟩
    obtain ⟨b, c, v, v', hl, _⟩ := y.pencil i a ((s i).pen q) (step stable i q)
    exact ⟨b, c, v, v', hl (fun _ _ => flat _ _)⟩

end

end OAI.NumberTheory.BSD.LexMod.ProductConstruction
