module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Surf

/-!
# Activation via the freezing lemma

For a plump ribbon, recover all-leaf flush as a product of
single-leaf flushes by the union law. Key square: after activating
a set S we already factor through the mirror of S. Its restriction
to T factors through the mirror of S∪T: use as intermediate
the ghost of that union forgetting S. Its pane is the mirror of S
and its mirror is still that of the union.

Each single-leaf flush plays the requested split on the pane:
the change of width is at a pin, and the activation is restriction
to a single spoke. This puts us in exactly the situation for
the freezing lemma.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.P4.Ribbon
open P2 SharedCat P5 PF

variable {C : Context} {X : Ribbon}

lemma Plump.passive (p : X.Plump) (hx : X.Valid C) : X.Passive :=
  hx.passive (fun i hi => ((X.target_leaf hi).symm ▸ Spoke.mass_nonneg _).trans (p i))

namespace Pour

abbrev mask (X : Ribbon) (z : Zone) (s : Set ℝ) := (X.keep s).mirror z.v

lemma target_eq (X : Ribbon) (s : Set ℝ) (i) :
    (X.keep s).target i = X.patchWidth sᶜ i := by
  by_cases h : i ∈ s <;> by_cases j : X.star.Leaf i <;>
    simp [target, patchWidth,h,mem_leaves,j]


variable (hx : X.Valid C) (p : X.Plump)

private lemma plump (p : X.Plump) (s) : (X.keep s).Plump := by
  intro i
  rw [target_eq,patchWidth]
  split
  · exact le_rfl
  · exact p _

include hx p

lemma good (s) : (X.keep s).Valid C := hx.keep _ (p.passive hx)

lemma plain : X.pane.Valid C := hx.pane (p.passive hx)

variable (z : Zone)

/-- Single or partial flush. -/
def dye (s : Set ℝ) : End (X.pane.bandObj C z) :=
  flush (good hx p s) z

lemma inc (s) : StrictLink C (mask X z s) X.pane z.v :=
  ((plump p s).inc _).restrict.tight ((good hx p s).mirror _) (plain (X := X) hx p) _

lemma press (s) : StrictLink C X.pane (X.keep s) z.v :=
  (Restrict.pane (X.keep s)).tight (plain (X := X) hx p) (good hx p s) _

lemma press_more {s t} (le : s ⊆ t) : StrictLink C (X.keep s) (X.keep t) z.v :=
  Restrict.tight ⟨X.keep_star_mono le,rfl,rfl,le_rfl⟩ (good hx p _) (good hx p _) _

lemma inc_more {s t} (le : s ⊆ t) :
    StrictLink C (mask X z t) (mask X z s) z.v := by
  refine Restrict.tight ?_ ((good hx p t).mirror _) ((good hx p s).mirror _) _
  refine ⟨?_,rfl,rfl,?_⟩
  · exact le_rfl
  intro i
  rw [base_mirror,base_mirror,target_eq,target_eq,width_keep,width_keep,base_keep,base_keep]
  refine add_le_add le_rfl (smul_le_smul_of_nonneg_right (sub_le_sub ?_ le_rfl)
    (Pole.atBase_nonneg _))
  unfold patchWidth
  split
  · rw [ite_eq_left (Set.compl_subset_compl.mpr le ‹_›)]
  · split
    · exact p i
    · exact le_rfl

lemma pivot (s t) :
    ∃ Y, StrictLink C (mask X z s) Y z.v ∧ StrictLink C Y (X.keep t) z.v ∧
      Coincide C (mask X z (s ∪ t)) Y z.v := by
  let W := X.keep (s ∪ t)
  let Y := W.ghost z.v sᶜ
  have hy : Y.Valid C := (good hx p _).ghost _ _
  have bs : Y.base = (mask X z s).base := by
    funext i
    change X.base i + (W.patchWidth sᶜ i - X.width i) • _ = _
    rw [mask,base_mirror,target_eq,width_keep,base_keep]
    have e : W.patchWidth sᶜ i = X.patchWidth sᶜ i := by
      by_cases h : i ∈ s
      · simp [W,patchWidth,h,target_eq]
      · simp [W,patchWidth,h]
    rw [e]
  have eq : Y.pane = mask X z s := (pane_iff ..).mpr ⟨rfl,bs,rfl⟩
  have pp := Restrict.pane Y
  rw [eq] at pp
  refine ⟨Y, pp.tight ((good hx p s).mirror _) hy _, ?_, ?_⟩
  · refine Restrict.tight ?_ hy (good hx p t) _
    refine ⟨?_,rfl,rfl,?_⟩
    · change ((X.keep (s ∪ t)).keep sᶜ).star ≤ _
      rw [keep_keep]
      exact X.keep_star_mono (fun _ ⟨h,k⟩ => h.resolve_left k)
    · rw [bs]
      exact ((plump p s).inc z.v).base
  · have e : Y.mirror z.v = mask X z (s ∪ t) := W.mirror_ghost ..
    rw [← e]
    exact hy.mirror_coincide _

@[reassoc] lemma inc_fix (s) :
    bandRes C (mask X z s) X.pane z ≫ dye hx p z s =
      bandRes C (mask X z s) X.pane z :=
  (plump p s).inc_flush (good hx p _) ((plump p s).passive (good hx p _)) _

@[reassoc] lemma press_fix (s) :
    dye hx p z s ≫ bandRes C X.pane (X.keep s) z =
    bandRes C X.pane (X.keep s) z := by
  let Y := X.keep s
  change flush _ _ ≫ bandRes C Y.pane Y z = bandRes C Y.pane Y z
  rw [flush, Category.assoc, Category.assoc, (plump p s).inc_push (good hx p _)
    ((plump p s).passive (good hx p _))]
  simp

lemma via_inc (s) :
    ∃ q, dye hx p z s = q ≫ bandRes C (mask X z s) X.pane z := by
  rw [dye,flush, ← Category.assoc]
  exact ⟨_,rfl⟩

lemma via_press (s) :
    ∃ q, dye hx p z s = bandRes C X.pane (X.keep s) z ≫ q :=
  ⟨_,rfl⟩

lemma press_fix_more {s t} (le : s ⊆ t) :
    dye hx p z s ≫ dye hx p z t = dye hx p z t := by
  obtain ⟨_,e⟩ := via_press hx p z t
  rw [e,← (press hx p z s).comp z (press_more hx p z le),Category.assoc,press_fix_assoc]

lemma through (s t) :
    ∃ q, dye hx p z s ≫ dye hx p z t =
      q ≫ bandRes C (mask X z (s ∪ t)) X.pane z := by
  obtain ⟨Y,f,g,k⟩ := pivot hx p z s t
  obtain ⟨a,e⟩ := via_inc hx p z s
  let b := eqToHom (k.obj z).symm
  let u := mask X z (s ∪ t)
  have l :
      bandRes C Y (X.keep t) z =
      b ≫ bandRes C u X.pane z ≫ bandRes C X.pane (X.keep t) z := by
    rw [(inc hx p z (s ∪ t)).comm z (press hx p z t) k.tight g,k.eq z]
    simp [b]
  have m :
      bandRes C u X.pane z ≫ dye hx p z t = bandRes C u X.pane z := by
    rw [← (inc_more hx p z Set.subset_union_right).comp z (inc hx p z t),
      Category.assoc,inc_fix]
  obtain ⟨_,d⟩ := via_press hx p z t
  refine ⟨a ≫ bandRes C (mask X z s) Y z ≫ b,?_⟩
  rw [e,d,Category.assoc,
    (inc hx p z s).comm_assoc z (press hx p z t) f g,l]
  simp only [Category.assoc,← d,m]
  rfl

lemma union (s t) :
    dye hx p z s ≫ dye hx p z t = dye hx p z (s ∪ t) := by
  obtain ⟨_,e⟩ := through hx p z s t
  have k : (dye hx p z s ≫ dye hx p z t) ≫ dye hx p z (s ∪ t) =
      dye hx p z s ≫ dye hx p z t := by rw [e,Category.assoc,inc_fix]

  rw [← k,Category.assoc,press_fix_more hx p z Set.subset_union_right,
    press_fix_more hx p z Set.subset_union_left]
lemma starting :
    dye hx p z (X.leaves : Set ℝ)ᶜ = 𝟙 _ := by
  have b : mask X z (X.leaves : Set ℝ)ᶜ = X.pane := by
    refine (pane_iff ..).mpr ⟨rfl, funext fun i => ?_,rfl⟩
    change ((X.keep _).mirror z.v).base i = X.base i
    rw [base_mirror,target_eq,width_keep,base_keep,compl_compl]
    have h : X.patchWidth X.leaves i = X.width i := by
      by_cases n : i ∈ X.leaves
      · exact X.patchWidth_mem _ n
      · exact X.patchWidth_off _ n
    simp [h]
  have k := inc_fix hx p z (X.leaves : Set ℝ)ᶜ
  rwa [b,bandRes_self (plain hx p),Category.id_comp] at k

lemma finish : dye hx p z Set.univ = flush hx z := by
  have k (Y : Ribbon) (e : Y = X) (hy : Y.Valid C) :
      HEq (flush hy z) (flush hx z) := by subst Y; rfl
  exact eq_of_heq (k _ X.keep_univ (good hx p _))

def leaf (j : X.LeafIndex) : End (X.pane.bandObj C z) := dye hx p z {j.val}

lemma product :
    nprod Finset.univ (leaf hx p z) = flush hx z := by
  let s (l : List X.LeafIndex) := {x : ℝ | x ∉ X.leaves ∨ x ∈ l.map Subtype.val}
  have aux (l : List X.LeafIndex) :
      (l.map (leaf hx p z)).prod = dye hx p z (s l) := by
    induction l with
    | nil =>
      rw [show s [] = (X.leaves : Set ℝ)ᶜ by ext; simp [s], starting]
      rfl
    | cons j l ih =>
      have e : s (j :: l) = s l ∪ {j.val} := by
        ext; simp only [s,_root_.Set.mem_ofPred,List.map_cons,List.mem_cons,
          Set.mem_union, Set.mem_singleton_iff]; tauto
      rw [List.map_cons,List.prod_cons,ih,e]
      exact union ..
  have e : s Finset.univ.toList = Set.univ := by ext; simp [s]; tauto
  rw [nprod,aux,e,finish]


omit hx in
lemma plump_leaf (j : X.LeafIndex) : (X.star.spoke j).mass ≤ X.width j :=
  (X.target_leaf j.property) ▸ p j

lemma solo (a : X.coeff = 1) (j : X.LeafIndex) : (X.keep {j.val}).Solo C j :=
  ⟨good hx p _, a, by ext; simp; rintro rfl; exact X.mem_leaves.mp j.property,
    (Spoke.mass_nonneg _).trans (plump_leaf p j)⟩

end Pour

lemma leaf_card {I : Type} {u : I → ℝ} {X : I → Ribbon} (h : Skinny C u X) :
    Bound.Lin u (fun i => Fintype.card (X i).LeafIndex) := by
  simpa [LeafIndex] using h.leaves_card

variable {I : Type} {u : I → ℝ} {z : I → Zone}

lemma Skinny.price_flush {x : I → Ribbon} (hx : Skinny C u x)
    (hz : Zone.Small u z) (p : ∀ i, (x i).Plump) :
    SubQ u (fun i => flush (hx.valid i) (z i)) := by

  let w (i) (j : (x i).LeafIndex) : Current C (x i).pane (z i) :=
    (Pour.solo (hx.valid i) (p i) (hx.scalar i) j).flow
      (Pour.plump_leaf (p i) j) rfl _
  have e : Eddy u w :=
    ⟨hz,hx.board,hx.pane,leaf_card hx,fun _ => Subtype.val_injective,
      ((hx.comp _).keep _).toGeo,.const _ (Pole.width 0)⟩
  exact e.wave.congr fun i => Pour.product _ (p i) _

lemma actTests_pf (hz : Zone.Small u z) : ActTests C u z :=
  ⟨fun hx hy e => (hx.price_pane hy hz e).1,
   fun hx hy e => (hx.price_pane hy hz e).2,
   fun hx p => hx.price_flush hz p⟩

end BSD.P4.Ribbon

end OAI.NumberTheory.BirchSwinnertonDyer
