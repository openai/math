module

public import OAI.NumberTheory.BSD.C06.Split.Action
public import OAI.NumberTheory.BSD.Cat.LinkCut
public import OAI.NumberTheory.BSD.Cat.Scale
public import OAI.NumberTheory.BSD.Cat.Grid.CutBasic
public import OAI.NumberTheory.BSD.Prob.Label.Proj

/-!
# Additive functor action on cells

For cells, we get strong transfer properties without exactness:
both yes and no are transported via the cut action, the projector via
mapping. Moreover properties such as preservation of a cut transfer
forward (and backward if faithful). We develop the resulting API via
Links (including `xfer` lemmas). This includes cylinder action with
no flatness or volume-scaling hypotheses.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.BSD OAI.NumberTheory.HeckeWeil.AR

/-! ## Transfer -/

section

variable {C D : Stage} [C.Full] [D.Full]
variable {X Y : C.Obj} {x y : D.Obj} {F : AddFun C D}
variable {p q : Cell X.Cut} {p' q' : Cell x.Cut}
variable {l : F.Link X x} {m : F.Link Y y}

namespace OAI.NumberTheory.ShaFiniteness.Stage.AddFun.Link
open Obj

private theorem yes_of_proj (h : l.relHom l p.proj p'.proj) : l.relCut p.yes p'.yes := by
  change l.cut p.yes = p'.yes
  apply le_antisymm
  · have k : l.relHom l pᶜ.proj p'ᶜ.proj := by
      rw [p.proj_compl, p'.proj_compl]
      exact l.rel_one.sub h
    exact (k.le_ker (l.rel_cut p.yes) pᶜ.ker_proj.ge).trans p'ᶜ.ker_proj.le
  · rw [← p'.range_proj]
    exact h.range_le (l.rel_cut p.yes) p.range_proj.le

private theorem no_of_proj (h : l.relHom l p.proj p'.proj) : l.relCut p.no p'.no := by
  apply yes_of_proj (p := pᶜ) (p' := p'ᶜ)
  rw [p.proj_compl, p'.proj_compl]
  exact l.rel_one.sub h

theorem relCell.of_yes_no (hy : l.relCut p.yes p'.yes) (hn : l.relCut p.no p'.no) :
    l.relCell p p' := by
  rw [relCell, cell, hy.eq, hn.eq, Cell.split_yes_no]

theorem relCell.of_proj (h : l.relHom l p.proj p'.proj) : l.relCell p p' :=
  of_yes_no (yes_of_proj h) (no_of_proj h)

@[xfer] theorem relCell.proj (h : l.relCell p p') : l.relHom l p.proj p'.proj := by
  let f := l.map l p.proj
  have hf := l.rel_map l p.proj
  have g : l.relHom l p.proj (Cell.ofProj f).proj :=
    (Cell.proj_ofProj ((hf.mul hf).congr_eq hf p.proj_sq)).symm
  exact ((of_proj g).unique h) ▸ g


theorem relCell_iff_proj (l : F.Link X x) (p : Cell X.Cut) (p' : Cell x.Cut) :
    l.relCell p p' ↔ l.relHom l p.proj p'.proj :=
  ⟨relCell.proj, relCell.of_proj⟩

@[xfer] theorem relCell.yes (h : l.relCell p p') : l.relCut p.yes p'.yes :=
  yes_of_proj h.proj

@[xfer] theorem relCell.no (h : l.relCell p p') : l.relCut p.no p'.no :=
  no_of_proj h.proj

theorem relCell_iff_yes_no (l : F.Link X x) (p : Cell X.Cut) (p' : Cell x.Cut) :
    l.relCell p p' ↔ l.relCut p.yes p'.yes ∧ l.relCut p.no p'.no :=
  ⟨fun h => ⟨h.yes,h.no⟩, fun h => .of_yes_no h.1 h.2⟩

@[xfer] theorem rel_top_cell (l : F.Link X x) : l.relCell ⊤ ⊤ :=
  .of_yes_no l.rel_top l.rel_bot

@[xfer] theorem rel_bot_cell (l : F.Link X x) : l.relCell ⊥ ⊥ :=
  .of_yes_no l.rel_bot l.rel_top

variable {r : Cell Y.Cut} {r' : Cell y.Cut} {f : X ⟶ₒ Y} {f' : x ⟶ₒ y}
variable {U : X.Cut} {U' : x.Cut}

namespace relCell

@[xfer] theorem compl (h : l.relCell p p') : l.relCell pᶜ p'ᶜ :=
  .of_yes_no h.no h.yes

theorem le (h : l.relCell p p') (k : l.relCell q q') (hp : p ≤ q) : p' ≤ q' :=
  ⟨h.yes.le k.yes hp.1, k.no.le h.no hp.2⟩

theorem intertwines (h : l.relCell p p') (hf : l.relHom m f f') (k : m.relCell r r')
    (hp : p.Intertwines f r) : p'.Intertwines f' r' :=
  ⟨hf.map_le h.yes k.yes hp.1, hf.map_le h.no k.no hp.2⟩

theorem preserves (h : l.relCell p p') (k : l.relCut U U') (hp : p.Preserves U) :
    p'.Preserves U' :=
  Cell.preserves_iff_stable.mpr (h.proj.map_le k k (Cell.preserves_iff_stable.mp hp))

theorem comm (h : l.relCell p p') (k : l.relCell q q') (hp : p.Comm q) : p'.Comm q' :=
  ⟨h.preserves k.yes hp.1, h.preserves k.no hp.2⟩

@[xfer] theorem meet (h : l.relCell p p') (k : l.relCell q q') (hp : p.Comm q) :
    l.relCell (p.meet q) (p'.meet q') := by
  rw [relCell_iff_proj, hp.proj_meet, (h.comm k hp).proj_meet]
  exact h.proj.mul k.proj

@[xfer] theorem join (h : l.relCell p p') (k : l.relCell q q') (hp : p.Comm q) :
    l.relCell (p.join q) (p'.join q') :=
  (h.compl.meet k.compl hp.compl_left.compl_right).compl

variable [F.Faithful]

theorem le_iff (h : l.relCell p p') (k : l.relCell q q') : p' ≤ q' ↔ p ≤ q :=
  and_congr (h.yes.le_iff k.yes) (k.no.le_iff h.no)

theorem eq_iff (h : l.relCell p p') (k : l.relCell q q') : p' = q' ↔ p = q := by
  rw [← Cell.proj_inj, h.proj.eq_iff k.proj, Cell.proj_inj]

theorem intertwines_iff (h : l.relCell p p') (hf : l.relHom m f f') (k : m.relCell r r') :
    p'.Intertwines f' r' ↔ p.Intertwines f r :=
  and_congr (hf.map_le_iff h.yes k.yes) (hf.map_le_iff h.no k.no)

theorem preserves_iff (h : l.relCell p p') (k : l.relCut U U') :
    p'.Preserves U' ↔ p.Preserves U := by
  rw [Cell.preserves_iff_stable, Cell.preserves_iff_stable]
  exact h.proj.map_le_iff k k

theorem comm_iff (h : l.relCell p p') (k : l.relCell q q') : p'.Comm q' ↔ p.Comm q :=
  and_congr (h.preserves_iff k.yes) (h.preserves_iff k.no)

end relCell

theorem exists_relCell [F.Faithful] {f : X ⟶ₒ X} (h : l.relHom l f p'.proj) :
    ∃ p, l.relCell p p' := by
  refine ⟨Cell.ofProj f, ?_⟩
  rw [relCell_iff_proj, Cell.proj_ofProj (((h.mul h).eq_iff h).mp p'.proj_sq)]
  exact h

variable (l)

theorem injective_cell [F.Faithful] : Function.Injective l.cell :=
  fun _ _ => ((l.rel_cell _).eq_iff (l.rel_cell _)).mp

theorem surjective_cell [F.Faithful] [F.Full] : Function.Surjective l.cell := by
  intro q
  obtain ⟨f,hf⟩ := F.surjective_map (l.iso.symm.hom ∘ₒ q.proj ∘ₒ l.iso.hom)
  exact exists_relCell (f := f) (by rw [relHom_iff, hf]; ext; simp)

@[simp] theorem yes_cell (p : Cell X.Cut) : (l.cell p).yes = l.cut p.yes :=
  (l.rel_cell p).yes.eq.symm

@[simp] theorem no_cell (p : Cell X.Cut) : (l.cell p).no = l.cut p.no :=
  (l.rel_cell p).no.eq.symm

@[simp] theorem proj_cell (p : Cell X.Cut) : (l.cell p).proj = l.map l p.proj :=
  (l.rel_cell p).proj.eq.symm

end OAI.NumberTheory.ShaFiniteness.Stage.AddFun.Link

namespace OAI.NumberTheory.ShaFiniteness.Stage.AddFun

variable (F)

@[simp] theorem yes_cell (p : Cell X.Cut) : (F.cell p).yes = F.cut p.yes :=
  (p.rel_functor F).yes.root_eq.symm

@[simp] theorem no_cell (p : Cell X.Cut) : (F.cell p).no = F.cut p.no :=
  (p.rel_functor F).no.root_eq.symm

@[simp] theorem proj_cell (p : Cell X.Cut) : (F.cell p).proj = F.map p.proj :=
  (p.rel_functor F).proj.root_eq.symm

end OAI.NumberTheory.ShaFiniteness.Stage.AddFun

namespace OAI.NumberTheory.BSD.Cell

@[simp] theorem yes_iso (p : Cell X.Cut) (e : X ≅ₒ Y) :
    (p.iso e).yes = e.hom.map p.yes :=
  (p.rel_iso e).yes.unique (e.rel_map_cut _)

@[simp] theorem no_iso (p : Cell X.Cut) (e : X ≅ₒ Y) :
    (p.iso e).no = e.hom.map p.no :=
  (p.rel_iso e).no.unique (e.rel_map_cut _)

@[simp] theorem proj_iso (p : Cell X.Cut) (e : X ≅ₒ Y) :
    (p.iso e).proj = e.hom ∘ₒ p.proj ∘ₒ e.symm.hom :=
  (p.rel_iso e).proj.eq.symm

theorem iso_eq_iff_intertwines (p : Cell X.Cut) (e : X ≅ₒ Y) (q : Cell Y.Cut) :
    p.iso e = q ↔ p.Intertwines e.hom q := by
  rw [← e.toLink_cell, ← AddFun.Link.relCell, AddFun.Link.relCell_iff_proj,
    AddFun.Link.relHom_iff, intertwines_iff]
  rfl

theorem intertwines_iso (p : Cell X.Cut) (e : X ≅ₒ Y) :
    p.Intertwines e.hom (p.iso e) :=
  (iso_eq_iff_intertwines ..).mp rfl

end OAI.NumberTheory.BSD.Cell

@[xfer] theorem OAI.NumberTheory.ShaFiniteness.Stage.AddFun.Link.relCell.iso
    {e : X ≅ₒ Y} {e' : x ≅ₒ y} (h : l.relCell p p') (k : l.relIso m e e') :
    m.relCell (p.iso e) (p'.iso e') := by
  rw [relCell_iff_proj, Cell.proj_iso, Cell.proj_iso]
  exact k.hom.comp (h.proj.comp k.symm.hom)

end

/-! ## Functoriality -/

section
variable {A B C D : Stage} [A.Full] [B.Full] [C.Full] [D.Full]
variable {V W X : A.Obj} {Y Y' : B.Obj} {Z : C.Obj}

namespace OAI.NumberTheory.ShaFiniteness.Stage.AddFun

namespace Link

@[simp] theorem id_cell (p : Cell X.Cut) : (id X).cell p = p :=
  (relCell_iff_proj ..).mpr (id_map p.proj)

variable {F : AddFun A B} {G : AddFun B C}

theorem relCell.trans {l : F.Link X Y} {m : G.Link Y Z}
    {p : Cell X.Cut} {q : Cell Y.Cut} {r : Cell Z.Cut}
    (h : l.relCell p q) (k : m.relCell q r) :
    (m.comp l).relCell p r :=
  (relCell_iff_proj ..).mpr (h.proj.trans k.proj)

@[simp] theorem comp_cell (m : G.Link Y Z) (l : F.Link X Y) (p : Cell X.Cut) :
    (m.comp l).cell p = m.cell (l.cell p) :=
  ((l.rel_cell p).trans (m.rel_cell _)).eq

theorem relCell.relink {l : F.Link X Y} {p : Cell X.Cut} {q : Cell Y.Cut}
    (h : l.relCell p q) (e : Y ≅ₒ Y') :
    (l.relink e).relCell p (q.iso e) := by
  have hs : p.iso (.refl X) = p :=
    (p.rel_iso _).eq.symm.trans (id_cell p)
  simpa only [hs, change_relink] using h.iso (l.rel_change (l.relink e))

@[simp] theorem relink_cell (l : F.Link X Y) (e : Y ≅ₒ Y') (p : Cell X.Cut) :
    (l.relink e).cell p = (l.cell p).iso e :=
  ((l.rel_cell p).relink e).eq

theorem relCell.change {l : F.Link X Y} {p : Cell X.Cut} {q : Cell Y.Cut}
    (h : l.relCell p q) (l' : F.Link X Y') :
    l'.relCell p (q.iso (l.change l')) := by
  simpa only [relink_change] using h.relink (l.change l')

@[simp] theorem change_cell (l : F.Link X Y) (l' : F.Link X Y') (p : Cell X.Cut) :
    (l.cell p).iso (l.change l') = l'.cell p :=
  ((l.rel_cell p).change l').eq.symm

theorem cell_eq_iso (l : F.Link X Y) (p : Cell X.Cut) :
    l.cell p = (F.cell p).iso l.iso := by
  simpa only [root_change] using ((F.root_rel_cell p).change l).eq

end Link

section
variable (F : AddFun A B) (G : AddFun B C)

@[simp] theorem id_cell (p : Cell X.Cut) : (id A).cell p = p :=
  ((id A).root_cell p).symm.trans (Link.id_cell p)

@[simp] theorem comp_cell (p : Cell X.Cut) :
    (G.comp F).cell p = G.cell (F.cell p) := by
  have h : (G.root (F.obj X)).comp (F.root X) = (G.comp F).root X := by
    apply Link.ext
    simp [Link.comp_iso]
    rfl
  simpa only [h, root_cell] using Link.comp_cell (G.root _) (F.root X) p
end

namespace Square

variable {L : AddFun A C} {R : AddFun B D} {T : AddFun A B} {S : AddFun C D}
variable {σ : Square L R T S} {D' : D.Obj}
variable {l : L.Link X Z} {r : R.Link Y D'} {t : T.Link X Y} {s : S.Link Z D'}

theorem Compat.cell (h : σ.Compat l r t s) (p : Cell X.Cut) :
    r.cell (t.cell p) = s.cell (l.cell p) := by
  rw [← Link.comp_cell, h.eq, Link.pull_cell, Link.comp_cell]

theorem Compat.relCell (h : σ.Compat l r t s)
    {p : Cell X.Cut} {q : Cell Y.Cut} {u : Cell Z.Cut} {v : Cell D'.Cut}
    (hl : l.relCell p u) (ht : t.relCell p q) :
    r.relCell q v ↔ s.relCell u v := by
  unfold Link.relCell
  rw [← hl.eq, ← ht.eq, h.cell]

end Square
end OAI.NumberTheory.ShaFiniteness.Stage.AddFun

namespace OAI.NumberTheory.BSD.Cell

@[simp] theorem iso_refl (p : Cell X.Cut) : p.iso (.refl X) = p :=
  (p.rel_iso _).eq.symm.trans (AddFun.Link.id_cell p)

theorem iso_trans (p : Cell X.Cut) (e : X ≅ₒ V) (d : V ≅ₒ W) :
    p.iso (e.trans d) = (p.iso e).iso d :=
  (iso_eq_iff_intertwines ..).mpr (((p.iso e).intertwines_iso d).comp (p.intertwines_iso e))

@[simp] theorem iso_iso_symm (p : Cell X.Cut) (e : X ≅ₒ V) :
    (p.iso e).iso e.symm = p := by
  simp [← iso_trans]

@[simp] theorem iso_symm_iso (p : Cell X.Cut) (e : V ≅ₒ X) :
    (p.iso e.symm).iso e = p := by
  simp [← iso_trans]

@[simp] theorem iso_inj (p q : Cell X.Cut) (e : X ≅ₒ V) :
    p.iso e = q.iso e ↔ p = q :=
  ⟨fun h => by simpa using congrArg (·.iso e.symm) h, by rintro rfl; rfl⟩

theorem iso_eq_iff (p : Cell X.Cut) (e : X ≅ₒ V) (q : Cell V.Cut) :
    p.iso e = q ↔ p = q.iso e.symm := by
  rw [← iso_inj p _ e, iso_symm_iso]

end OAI.NumberTheory.BSD.Cell

end

/-! ## Cylinders -/

section
variable {C : Stage} [C.Full] [C.Tensor] {X X' Y Y' Z : C.Obj}

namespace OAI.NumberTheory.BSD.Cell
open ShaFiniteness.Stage.Obj

@[simp] theorem yes_left (p : Cell X.Cut) (Y : C.Obj) : (p.left Y).yes = p.yes ⊗ₛ ⊤ := by
  rw [left, AddFun.yes_cell, tensRight_cut]

@[simp] theorem no_left (p : Cell X.Cut) (Y : C.Obj) : (p.left Y).no = p.no ⊗ₛ ⊤ := by
  rw [left, AddFun.no_cell, tensRight_cut]

@[simp] theorem proj_left (p : Cell X.Cut) (Y : C.Obj) :
    (p.left Y).proj = p.proj ⊗ₕ Y.id := by
  rw [left, AddFun.proj_cell, tensRight_map]

@[simp] theorem yes_right (q : Cell Y.Cut) (X : C.Obj) : (q.right X).yes = ⊤ ⊗ₛ q.yes := by
  rw [right, AddFun.yes_cell, tensLeft_cut]

@[simp] theorem no_right (q : Cell Y.Cut) (X : C.Obj) : (q.right X).no = ⊤ ⊗ₛ q.no := by
  rw [right, AddFun.no_cell, tensLeft_cut]

@[simp] theorem proj_right (q : Cell Y.Cut) (X : C.Obj) :
    (q.right X).proj = X.id ⊗ₕ q.proj := by
  rw [right, AddFun.proj_cell, tensLeft_map]

variable {p : Cell X.Cut} {p' : Cell X'.Cut} {q : Cell Y.Cut} {q' : Cell Y'.Cut}
variable {f : X ⟶ₒ X'} {g : Y ⟶ₒ Y'} {U : X.Cut} {V : Y.Cut}

theorem Intertwines.left (hp : p.Intertwines f p') (g : Y ⟶ₒ Y') :
    (p.left Y).Intertwines (f ⊗ₕ g) (p'.left Y') := by
  simp only [intertwines_iff, proj_left, Hom.tens_comp_tens, hp.square, Hom.id_comp, Hom.comp_id]

theorem Intertwines.right (hq : q.Intertwines g q') (f : X ⟶ₒ X') :
    (q.right X).Intertwines (f ⊗ₕ g) (q'.right X') := by
  simp only [intertwines_iff, proj_right, Hom.tens_comp_tens, hq.square, Hom.id_comp, Hom.comp_id]

@[simp] theorem image_left (p : Cell X.Cut) (U : X.Cut) (V : Y.Cut) :
    (p.left Y).image (U ⊗ₛ V) = p.image U ⊗ₛ V := by
  rw [← map_proj, proj_left, Hom.map_tens, map_proj, Hom.id_map]

@[simp] theorem image_right (q : Cell Y.Cut) (U : X.Cut) (V : Y.Cut) :
    (q.right X).image (U ⊗ₛ V) = U ⊗ₛ q.image V := by
  rw [← map_proj, proj_right, Hom.map_tens, map_proj, Hom.id_map]

theorem Preserves.left (hp : p.Preserves U) (V : Y.Cut) : (p.left Y).Preserves (U ⊗ₛ V) := by
  rw [preserves_iff_image, image_left]
  exact Cut.tens_mono hp.image_le le_rfl

theorem Preserves.right (hq : q.Preserves V) (U : X.Cut) : (q.right X).Preserves (U ⊗ₛ V) := by
  rw [preserves_iff_image, image_right]
  exact Cut.tens_mono le_rfl hq.image_le

theorem Preserves.left_inf_yes (hp : p.Preserves U) (V : Y.Cut) :
    (U ⊗ₛ V) ⊓ (p.left Y).yes = (U ⊓ p.yes) ⊗ₛ V := by
  rw [← (hp.left V).image_eq, image_left, hp.image_eq]

theorem Preserves.right_inf_yes (hq : q.Preserves V) (U : X.Cut) :
    (U ⊗ₛ V) ⊓ (q.right X).yes = U ⊗ₛ (V ⊓ q.yes) := by
  rw [← (hq.right U).image_eq, image_right, hq.image_eq]

theorem comm_left_right (p : Cell X.Cut) (q : Cell Y.Cut) :
    (p.left Y).Comm (q.right X) := by
  rw [Comm, yes_right, no_right]
  exact ⟨p.preserves_top.left _, p.preserves_top.left _⟩

theorem yes_left_inf_yes_right (p : Cell X.Cut) (q : Cell Y.Cut) :
    (p.left Y).yes ⊓ (q.right X).yes = p.yes ⊗ₛ q.yes := by
  rw [yes_left, q.preserves_top.right_inf_yes, top_inf_eq]

@[simp] theorem left_braid (p : Cell X.Cut) (Y : C.Obj) :
    (p.left Y).iso (X.braid Y) = p.right Y := by
  apply Cell.ext <;> simp

@[simp] theorem right_braid (q : Cell Y.Cut) (X : C.Obj) :
    (q.right X).iso (X.braid Y) = q.left X := by
  apply Cell.ext <;> simp

theorem left_left_assoc (p : Cell X.Cut) (Y Z : C.Obj) :
    ((p.left Y).left Z).iso (X.assoc Y Z) = p.left (Y ⊗ₒ Z) := by
  apply Cell.ext <;> simp

theorem right_left_assoc (q : Cell Y.Cut) (X Z : C.Obj) :
    ((q.right X).left Z).iso (X.assoc Y Z) = (q.left Z).right X := by
  apply Cell.ext <;> simp

theorem right_assoc (r : Cell Z.Cut) (X Y : C.Obj) :
    (r.right (X ⊗ₒ Y)).iso (X.assoc Y Z) = (r.right Y).right X := by
  apply Cell.ext <;> simp

@[simp] theorem left_unitRight (p : Cell X.Cut) :
    (p.left _).iso X.unitRight = p := by
  apply Cell.ext <;> simp

@[simp] theorem right_unitLeft (p : Cell X.Cut) :
    (p.right _).iso X.unitLeft = p := by
  apply Cell.ext <;> simp

theorem left_iso_tens (p : Cell X.Cut) (e : X ≅ₒ X') (d : Y ≅ₒ Y') :
    (p.left Y).iso (e.tens d) = (p.iso e).left Y' :=
  (iso_eq_iff_intertwines ..).mpr ((p.intertwines_iso e).left d.hom)

theorem right_iso_tens (q : Cell Y.Cut) (e : X ≅ₒ X') (d : Y ≅ₒ Y') :
    (q.right X).iso (e.tens d) = (q.iso d).right X' :=
  (iso_eq_iff_intertwines ..).mpr ((q.intertwines_iso d).right e.hom)

end OAI.NumberTheory.BSD.Cell

namespace OAI.NumberTheory.ShaFiniteness.Stage.AddFun.Link

variable {D : Stage} [D.Full] [D.Tensor] {x y : D.Obj}
variable {F : AddFun C D} [F.Monoidal] {l : F.Link X x} {m : F.Link Y y}

@[xfer] theorem relCell.left {p : Cell X.Cut} {p' : Cell x.Cut}
    (h : l.relCell p p') (m : F.Link Y y) :
    (l.tens m).relCell (p.left Y) (p'.left y) := by
  rw [relCell_iff_proj, Cell.proj_left, Cell.proj_left]
  exact h.proj.tens m.rel_id

@[xfer] theorem relCell.right {q : Cell Y.Cut} {q' : Cell y.Cut}
    (h : m.relCell q q') (l : F.Link X x) :
    (l.tens m).relCell (q.right X) (q'.right x) := by
  rw [relCell_iff_proj, Cell.proj_right, Cell.proj_right]
  exact l.rel_id.tens h.proj

end OAI.NumberTheory.ShaFiniteness.Stage.AddFun.Link

end

/-! ## Distances -/

section
variable {C D : Stage} [C.Full] [D.Full] {X : C.Obj} {x : D.Obj}
variable {F : AddFun C D} [F.RExact]
variable {l : F.Link X x} {p q : Cell X.Cut} {p' q' : Cell x.Cut}

namespace OAI.NumberTheory.ShaFiniteness.Stage.AddFun.Link

theorem relCell.dist_of_scales (h : l.relCell p p') (k : l.relCell q q') {c : ℝ}
    (s : F.Scales c) : dist p' q' = c * dist p q := by
  have e := l.embed_of_scales s
  have g (U V) : gap (l.cut U) (l.cut V) = c * gap U V := by
    rw [gap, gap, ← e.inf, e.len_eq, e.len_eq, mul_sub]
  have d (U V) : dist (l.cut U) (l.cut V) = c * dist U V := by
    rw [dist_eq_d1, dist_eq_d1, d1_eq, d1_eq, g, g, mul_add]
  rw [Cell.dist_eq_max, Cell.dist_eq_max, ← h.yes.eq, ← k.yes.eq, ← h.no.eq, ← k.no.eq,
    d, d, mul_max_of_nonneg _ _ s.nonneg]

theorem relCell.dist [F.Vol] (h : l.relCell p p') (k : l.relCell q q') :
    dist p' q' = dist p q := by rw [h.dist_of_scales k F.scales_one, one_mul]

@[fun_prop] theorem continuous_cell [F.Scaling] (l : F.Link X x) : Continuous l.cell := by
  obtain ⟨c,s⟩ := F.exists_scales
  refine LipschitzWith.continuous (K := ⟨c,s.nonneg⟩) (.of_dist_le_mul fun p q => ?_)
  exact ((l.rel_cell p).dist_of_scales (l.rel_cell q) s).le

theorem closed_relCell [F.Scaling] (l : F.Link X x) : Cell.ClosedRel l.relCell where
  top := l.rel_top_cell
  compl := relCell.compl
  meet hp _ h k := h.meet k hp
  isClosed := isClosed_eq (l.continuous_cell.comp continuous_fst) continuous_snd

end OAI.NumberTheory.ShaFiniteness.Stage.AddFun.Link
end
