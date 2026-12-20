module

public import OAI.NumberTheory.BSD.C10.Sec.Actual
public import OAI.NumberTheory.BSD.C09.Vol.ArenaAPI
public import OAI.NumberTheory.BSD.C09.Vol.Sound
import OAI.NumberTheory.BSD.C09.Vol.Pair
import OAI.NumberTheory.BSD.Cat.Neutral.Nary
import OAI.NumberTheory.BSD.Cat.Grid.Cyl

@[expose] public noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.ShaFiniteness Stage Obj Function

namespace OAI.NumberTheory.BSD.C09.Player

open C10

variable {G : PhaseGroup} {D : Deck G} (p : Player D)
  {ι κ τ : Type} [Finite ι] [Finite κ] [Finite τ]
  {w : ι → ℝ} {u : κ → ℝ} {v : τ → ℝ}

section reorder
variable (e : κ ≃ ι) (h : ∀ j, w (e j) = u j)

theorem reorder_cyl (j : κ) (F : (x : ℝ) → (p.T.tape x).Cut) :
    (D.A.nG.mapIso (p.reorder e h)).cut ((p.arena w).cyl (e j) (F (w (e j)))) =
      (p.arena u).cyl j (F (u j)) := by
  obtain rfl : (fun j => w (e j)) = u := funext h
  rw [p.reorder_def, AddFun.mapIso_symm, D.A.nG_tensorEquiv]
  exact map_tensorEquiv_symm_cyl (X := fun j => (p.T.tape (w j)).fiber) e j _

/-- Arena isomorphism for reordering carriers. -/
def reorderArena : ((p.arena w).pull e).Iso (p.arena u) where
  width := funext h
  e := D.A.nbIso (p.reorder e h)
  map_cyl j F := p.reorder_cyl e h j F

theorem reorderArena_iso :
    (p.reorderArena e h).e = D.A.nbIso (p.reorder e h) := rfl

theorem reorderArena_fiber :
    (p.reorderArena e h).e.fiber = D.A.nG.mapIso (p.reorder e h) := rfl

theorem reorder_stamp (B : WGraph ι) :
    (D.A.nG.mapIso (p.reorder e h)).cut (p.stamp w B) =
      p.stamp u (B.sub e) := by
  rw [stamp, ← Arena.pull_sec _ e]
  exact (p.reorderArena e h).map_sec _

theorem reorder_curtains (q : ι → Portion) :
    (D.A.nG.mapIso (p.reorder e h)).cut (p.curtains w q) =
      p.curtains u (q ∘ e) := by
  rw [curtains, ← e.surjective.iSup_comp, map_iSup]
  exact iSup_congr fun j => p.reorder_cyl e h j (fun x => p.M.mask x (q (e j)))

end reorder

section splice
variable {f : κ ↪ ι} {g : τ ↪ ι} (b : Partition f g)
  (h : ∀ j, w (f j) = u j) (k : ∀ j, w (g j) = v j)

private theorem tensorSum_cyl (j : κ ⊕ τ) (F : (x : ℝ) → (p.T.tape x).Cut) :
    let w := Sum.elim u v
    (D.A.nG.mapIso (tensorSum (fun j => p.tapeObj (w j)))).cut
      ((p.arena w).cyl j (F (w j))) =
      ((p.arena u).pair (p.arena v)).cyl j (F (w j)) := by
  intro w
  rw [D.A.nG_tensorSum]
  cases j with
  | inl i => exact map_tensorSum_cyl_inl (X := fun j => (p.T.tape (w j)).fiber) i _
  | inr i => exact map_tensorSum_cyl_inr (X := fun j => (p.T.tape (w j)).fiber) i _

set_option backward.isDefEq.respectTransparency false in
theorem splice_cyl (j : κ ⊕ τ) (F : (x : ℝ) → (p.T.tape x).Cut) :
    (D.A.nG.mapIso (p.splice b h k)).cut
      ((p.arena w).cyl (b.equiv j) (F (w (b.equiv j)))) =
      ((p.arena u).pair (p.arena v)).cyl j (F (Sum.elim u v j)) := by
  rw [splice, AddFun.mapIso_trans, Iso.trans_cut, p.reorder_cyl _ _ _ F]
  exact p.tensorSum_cyl j F

/-- Arena isomorphism for splitting a carrier along a partition. -/
def spliceArena :
    ((p.arena w).pull b.equiv).Iso ((p.arena u).pair (p.arena v)) where
  width := funext (Sum.rec h k)
  e := D.A.nbIso (p.splice b h k)
  map_cyl j F := p.splice_cyl b h k j F

theorem spliceArena_iso :
    (p.spliceArena b h k).e = D.A.nbIso (p.splice b h k) := rfl

theorem spliceArena_fiber :
    (p.spliceArena b h k).e.fiber = D.A.nG.mapIso (p.splice b h k) := rfl

theorem splice_stamp (B : WGraph ι) :
    (D.A.nG.mapIso (p.splice b h k)).cut (p.stamp w B) =
      ((p.arena u).pair (p.arena v)).sec ((B.sub b.equiv).profile G) := by
  rw [stamp, ← Arena.pull_sec _ b.equiv]
  exact (p.spliceArena b h k).map_sec _

theorem splice_stamp_le (B : WGraph ι) :
    (D.A.nG.mapIso (p.splice b h k)).cut (p.stamp w B) ≤
      p.stamp u (B.sub f) ⊗ₛ p.stamp v (B.sub g) := by
  rw [splice_stamp]
  exact (p.arena u).pair_sec_le (p.arena v) _

theorem splice_stamp_join [ArenaAPI] [p.T.Sound] {B : WGraph ι} {C : WGraph κ} {E : WGraph τ}
    (hj : B.sub b.equiv = C.join E) :
    (D.A.nG.mapIso (p.splice b h k)).cut (p.stamp w B) =
      p.stamp u C ⊗ₛ p.stamp v E := by
  rw [splice_stamp, hj, Edges.profile_join, Arena.sec_join]
  rfl

theorem splice_cyl_inl (i : κ) (F : (x : ℝ) → (p.T.tape x).Cut) :
    (D.A.nG.mapIso (p.splice b h k)).cut
      ((p.arena w).cyl (f i) (F (w (f i)))) =
      (p.arena u).cyl i (F (u i)) ⊗ₛ (⊤ : (p.arena v).X.Cut) :=
  p.splice_cyl b h k (.inl i) F

theorem splice_cyl_inr (i : τ) (F : (x : ℝ) → (p.T.tape x).Cut) :
    (D.A.nG.mapIso (p.splice b h k)).cut
      ((p.arena w).cyl (g i) (F (w (g i)))) =
      (⊤ : (p.arena u).X.Cut) ⊗ₛ (p.arena v).cyl i (F (v i)) :=
  p.splice_cyl b h k (.inr i) F

theorem splice_curtains_inl (q : κ → Portion) :
    (D.A.nG.mapIso (p.splice b h k)).cut
      (⨆ i, (p.arena w).cyl (f i) (p.M.mask _ (q i))) =
      p.curtains u q ⊗ₛ (⊤ : (p.arena v).X.Cut) := by
  rw [map_iSup, curtains, Cut.iSup_tens]
  exact iSup_congr fun i => p.splice_cyl_inl b h k i (fun x => p.M.mask x (q i))

theorem splice_curtains_inr (q : τ → Portion) :
    (D.A.nG.mapIso (p.splice b h k)).cut
      (⨆ i, (p.arena w).cyl (g i) (p.M.mask _ (q i))) =
      (⊤ : (p.arena u).X.Cut) ⊗ₛ p.curtains v q := by
  rw [map_iSup, curtains, Cut.tens_iSup]
  exact iSup_congr fun i => p.splice_cyl_inr b h k i (fun x => p.M.mask x (q i))

theorem splice_curtains (q : ι → Portion) :
    (D.A.nG.mapIso (p.splice b h k)).cut (p.curtains w q) =
      (p.curtains u (q ∘ f)).cross (p.curtains v (q ∘ g)) := by
  rw [curtains, ← b.equiv.surjective.iSup_comp, iSup_sum, map_sup]
  exact congrArg₂ (· ⊔ ·) (p.splice_curtains_inl b h k (q ∘ f))
    (p.splice_curtains_inr b h k (q ∘ g))

end splice

/-! ### On configuration carriers -/

variable {c d z : Cfg} {P : Pack palette}

/-- Stamp at a configuration. -/
def secStamp (c : Cfg) (i : Ind) : (D.A.nG.obj (p.secCabin c i)).Cut :=
  p.stamp (c.widthAll p.N.a i) (c.graph p.N.a i)

theorem relabel_stamp (f : c.Iso d) (i : Ind) :
    (D.A.nG.mapIso (p.relabel f i)).cut (p.secStamp c i) =
      p.secStamp d i := by
  let e := Equiv.ofBijective f.nodeAll ⟨f.nodeAll.injective, f.nodeAll_surj (spanN i)⟩
  have hsub : (d.graph p.N.a i).sub e = c.graph p.N.a i :=
    Edges.ext (f.graph_nodeAll _ _)
  rw [relabel, AddFun.mapIso_symm, secStamp, ← hsub,
    ← p.reorder_stamp e (f.widthAll_nodeAll _ _), Iso.symm_cut_cut]
  rfl

theorem _root_.OAI.NumberTheory.BSD.C10.Block.graph_block (b : Block c d z) (a : ℕ) (i : Ind) :
    (d.graph a i).sub (b.nodePartition _).equiv =
      (c.graph a i).join (z.graph a i) := by
  have e (x y) : d.graph a i (b.nodeAll x) (b.rest.nodeAll y) = 0 :=
    b.separated.graph_cross a i x (by
      rintro ⟨v,h⟩
      exact (b.nodePartition _).disjoint v y h)
  have e' (x y) : d.graph a i (b.rest.nodeAll y) (b.nodeAll x) = 0 := by
    rw [← Edges.rev, e, star_zero]
  refine Edges.ext ?_
  rintro (_ | _) (_ | _) <;> simp [e, e']

theorem block_stamp [ArenaAPI] [p.T.Sound] (b : Block c d z) (i : Ind) :
    (D.A.nG.mapIso (p.block b i)).cut (p.secStamp d i) =
      p.secStamp c i ⊗ₛ p.secStamp z i :=
  p.splice_stamp_join _ _ _ (b.graph_block ..)

theorem face_stamp (f : Face c d P) (i : Ind) :
    (D.A.nG.mapIso (p.face f i)).cut (p.secStamp d i) ≤
      p.secStamp c i ⊗ₛ (⊤ : (D.A.nG.obj (p.outCabin P i)).Cut) := by
  have hsub : (d.graph p.N.a i).sub f.nodeAll = c.graph p.N.a i :=
    Edges.ext (f.graph_nodeAll _ _)
  rw [secStamp, secStamp, ← hsub, face]
  exact (p.splice_stamp_le ..).trans (Cut.tens_mono le_rfl le_top)

end OAI.NumberTheory.BSD.C09.Player

/-! ### Two factorization principles -/

namespace OAI.NumberTheory.BSD.C10.Factor

variable {C : Stage} {X Y Z : C.Obj}

theorem mono {f : X ⟶ₒ Z} {g : Y ⟶ₒ Z} (hg : Injective g)
    (h : f.range ≤ g.range) :
    ∃ u : X ⟶ₒ Y, g ∘ₒ u = f := by
  refine ⟨(g.subIso hg rfl).symm.hom ∘ₒ f.restrict _ h, Hom.ext fun x => ?_⟩
  change g ((g.subIso hg rfl).symm ((f.restrict _ h) x)) = f x
  rw [← g.incl_subIso hg rfl, Iso.apply_symm_apply, Hom.incl_restrict]

theorem monoIso {f : X ⟶ₒ Z} {g : Y ⟶ₒ Z} (hf : Injective f) (hg : Injective g)
    (h : f.range = g.range) :
    ∃ u : X ≅ₒ Y, g ∘ₒ u.hom = f := by
  refine ⟨(f.subIso hf h).trans (g.subIso hg rfl).symm, Hom.ext fun x => ?_⟩
  change g ((g.subIso hg rfl).symm ((f.subIso hf h) x)) = f x
  rw [← g.incl_subIso hg rfl, Iso.apply_symm_apply, Hom.incl_subIso]

theorem epi {f : X ⟶ₒ Y} {g : X ⟶ₒ Z} (hf : Surjective f)
    (h : f.ker ≤ g.ker) :
    ∃ u : Y ⟶ₒ Z, u ∘ₒ f = g := by
  refine ⟨g.descend _ h ∘ₒ (f.quotIso hf rfl).symm.hom, Hom.ext fun x => ?_⟩
  change g.descend _ h ((f.quotIso hf rfl).symm (f x)) = g x
  rw [← f.quotIso_proj hf rfl, Iso.symm_apply_apply, Hom.descend_proj]

theorem epiIso {f : X ⟶ₒ Y} {g : X ⟶ₒ Z} (hf : Surjective f) (hg : Surjective g)
    (h : f.ker = g.ker) :
    ∃ u : Y ≅ₒ Z, u.hom ∘ₒ f = g := by
  refine ⟨(f.quotIso hf h).symm.trans (g.quotIso hg rfl), Hom.ext fun x => ?_⟩
  change (g.quotIso hg rfl) ((f.quotIso hf h).symm (f x)) = g x
  rw [← f.quotIso_proj hf h, Iso.symm_apply_apply, Hom.quotIso_proj]

end OAI.NumberTheory.BSD.C10.Factor

/-! ### Partial exit: factoring into old section tensor detached cabin -/

namespace OAI.NumberTheory.BSD.C09.Player

open C10

variable {G : PhaseGroup} {D : Deck G} (p : Player D) {c d : Cfg} {P : Pack palette}

theorem exists_partialExit
    (f : Face c d P) (i : Ind) {X Y : D.A.N.Obj}
    {a : X ⟶ₒ p.secCabin c i} {b : Y ⟶ₒ p.secCabin d i}
    (ha : Injective a) (hra : (D.A.nG.map a).range = p.secStamp c i)
    (hrb : (D.A.nG.map b).range = p.secStamp d i) :
    ∃ j : Y ⟶ₒ X ⊗ₒ p.outCabin P i,
      a ⊗ₕ (p.outCabin P i).id ∘ₒ j = (p.face f i).hom ∘ₒ b := by
  apply Factor.mono (Hom.tens_injective ha injective_id)
  rw [← D.A.nG.cut_le_cut, AddFun.cut_range, AddFun.cut_range, AddFun.map_comp,
    Hom.range_comp, hrb, D.A.nG_map_tens, Hom.range_tens, AddFun.map_id, Hom.range_id, hra]
  exact p.face_stamp f i

end OAI.NumberTheory.BSD.C09.Player

namespace OAI.NumberTheory.BSD.C10.Factor

variable {C : Stage} [C.Tensor] {X Y Z U V : C.Obj}

theorem whisker {a : X ⟶ₒ Z} {j : Y ⟶ₒ X ⊗ₒ U} {b : Y ⟶ₒ Z ⊗ₒ U}
    (h : a ⊗ₕ U.id ∘ₒ j = b) (t : U ⟶ₒ V) :
    a ⊗ₕ V.id ∘ₒ X.id ⊗ₕ t ∘ₒ j = Z.id ⊗ₕ t ∘ₒ b := by
  rw [← h, Hom.tens_comp_tens_assoc, Hom.tens_comp_tens_assoc, Hom.id_comp,
    Hom.comp_id, Hom.id_comp, Hom.comp_id]

end OAI.NumberTheory.BSD.C10.Factor

namespace OAI.NumberTheory.BSD.C10.Actual

variable {G : PhaseGroup} {D : Deck G} (A : Actual D) [A.Genuine]
  {c d : Cfg} {P : Pack palette}

private theorem exists_partialExit (f : Face c d P) (i : Ind) :
    ∃ j : (A.engine.sec d).fin i ⟶ₒ (A.engine.sec c).fin i ⊗ₒ A.player.outCabin P i,
      A.embed c i ⊗ₕ (A.player.outCabin P i).id ∘ₒ j =
        (A.player.face f i).hom ∘ₒ A.embed d i :=
  A.player.exists_partialExit f i (A.embed_injective ..) (A.range_embed ..)
    (A.range_embed ..)

/-- Before taking the exit quotient. -/
@[no_expose]
def partialExit (f : Face c d P) (i : Ind) :
    (A.engine.sec d).fin i ⟶ₒ (A.engine.sec c).fin i ⊗ₒ A.player.outCabin P i :=
  (A.exists_partialExit f i).choose

theorem embed_partialExit (f : Face c d P) (i : Ind) :
    A.embed c i ⊗ₕ (A.player.outCabin P i).id ∘ₒ A.partialExit f i =
      (A.player.face f i).hom ∘ₒ A.embed d i :=
  (A.exists_partialExit f i).choose_spec

theorem partialExit_injective (f : Face c d P) (i : Ind) :
    Injective (A.partialExit f i) := by
  have h : Injective (A.embed c i ⊗ₕ (A.player.outCabin P i).id ∘ₒ A.partialExit f i) := by
    rw [A.embed_partialExit]
    exact (A.player.face f i).injective.comp (A.embed_injective d i)
  exact fun _ _ e => h (congrArg (A.embed c i ⊗ₕ (A.player.outCabin P i).id) e)

theorem take_partialExit (f : Face c d P) (x : Exit P) (i : Ind) :
    ((A.engine.sec c).fin i).id ⊗ₕ A.take x i ∘ₒ A.partialExit f i =
      (A.engine.exit f x).fin i := by
  rw [← Hom.cancel_left (g := A.embed c i ⊗ₕ ((A.engine.out x).fin i).id)
    (Hom.tens_injective (A.embed_injective ..) injective_id), A.embed_exit]
  exact Factor.whisker (A.embed_partialExit f i) (A.take x i)

theorem range_partialExit (f : Face c d P) (i : Ind) :
    (D.A.nG.map (A.partialExit f i)).range =
      (D.A.nG.map (A.embed c i) ⊗ₕ (D.A.nG.obj (A.player.outCabin P i)).id).comap
        (((A.player.secArena c i).pair (A.player.outArena P i)).sec
          (((d.graph A.player.N.a i).sub (f.nodePartition _).equiv).profile G)) := by
  have h := D.A.nG.map_injective
    (Hom.tens_injective (g := (A.player.outCabin P i).id) (A.embed_injective c i) injective_id)
  rw [← Hom.comap_map_of_injective h (D.A.nG.map (A.partialExit f i)).range,
    ← Hom.range_comp, ← AddFun.map_comp, A.embed_partialExit, AddFun.map_comp,
    Hom.range_comp, A.range_embed, D.A.nG_map_tens, D.A.nG.map_id]
  apply congrArg
  exact A.player.splice_stamp ..

end OAI.NumberTheory.BSD.C10.Actual
