module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP.Edge.Etch
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Press.Tincture.Probed
public import OAI.NumberTheory.Langlands.DG.PostWhisk

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP

/-!
Transport a shared action along a coefficient eye. The square on a
tag suffices: high components in the probe heart detect maps.
-/

open _root_.CategoryTheory DG

namespace Edge

-- For conversion of the corners of a post-composite
set_option backward.isDefEq.lazyProjDelta false

section Post

variable {C D H : DGCat.{0}} {a : Enh C D} {b : Enh D H} {F : Enh C H}
  (K : Shape)

abbrev beam (K : Shape) (a : Enh C D) := (a.post K).h

def roll : Enh C D ⥤ Enh (K ⤇ C) (K ⤇ D) where
  obj a := a.post K
  map u := post2 K u
  map_id := post2_id K
  map_comp f g := post2_comp K f g

@[instance_reducible] def glint (u : a ⟶ a) :
    beam K a ⟶ beam K a :=
  natH (post2 K u)

private theorem flash {g : Enh C D} (u : a ⟶ g)
    (W : Diag K C) (j : K.Obj) :
    atV (atV (post2 K u) W) j = atV u (W.ob j) := by
  rw [atV_post2]
  exact atV_preMap ..

theorem atV_glint (u : a ⟶ a) (W : Diag K C) (j : K.Obj) :
    atV ((glint K u).app W) j = atV u (W.ob j) :=
  flash ..

theorem beam_comp :
    beam K (b.comp a) = beam K a ⋙ beam K b := by
  unfold beam
  rw [DGCat.Obj.comp_post, DGCat.Obj.comp_h]

variable (i : b.comp a ≅ F)

def spiral : beam K a ⋙ beam K b ≅ beam K F :=
  eqToIso (beam_comp K).symm ≪≫ isoH ((roll K).mapIso i)

theorem atV_spiral (W : Diag K C) (j : K.Obj) :
    atV ((spiral K i).hom.app W) j = atV i.hom (W.ob j) := by
  have shift {m n p : (K ⤇ C).Obj ⥤ (K ⤇ H).Obj}
      (e : m = n) (v : n ≅ p) (s : m ≅ p) (hs : s = eqToIso e ≪≫ v) :
      atV (s.hom.app W) j ≍ atV (v.hom.app W) j := by
    rw [hs]
    subst e
    simp
  refine (eq_of_heq (shift (p := beam K F) (beam_comp K).symm
    (isoH ((roll K).mapIso i)) (spiral K i) rfl)).trans ?_
  exact flash K i.hom W j

end Post

section

variable {C D H : Type} [SmallCategory C] [SmallCategory D] [SmallCategory H]

theorem Runs.cancel {x y z : C} {a : x ⟶ x} {b : y ⟶ y} {c : z ⟶ z}
    {f : x ⟶ y} {g : y ⟶ z} (ef : Epi f)
    (h : Runs a b f) (k : Runs a c (f ≫ g)) : Runs b c g := by
  apply (cancel_epi f).mp
  rw [← Category.assoc, ← h, Category.assoc, k, Category.assoc]

private theorem ink {a : C ⥤ D} {b : D ⥤ H} {F : C ⥤ H}
    (i : a ⋙ b ≅ F) (u : a ⟶ a)
    {x y : C} (w : x ⟶ y) (hw : IsIso w)
    {z v : H} (c : z ≅ F.obj x) (t : F.obj y ⟶ v)
    {l : z ⟶ z} {r : v ⟶ v}
    (h : Runs (b.map (u.app x)) l (i.hom.app x ≫ c.inv))
    (k : Runs l r ((c.hom ≫ F.map w ≫ 𝟙 _) ≫ t)) :
    Runs (b.map (u.app y)) r (i.hom.app y ≫ t) := by
  have d : Runs (b.map (u.app x)) (b.map (u.app y)) ((a ⋙ b).map w) :=
    Runs.map (u.naturality w).symm b
  have e : Epi ((a ⋙ b).map w) := inferInstance
  refine Runs.cancel e d ?_
  erw [← Category.assoc, i.hom.naturality]
  simpa only [Category.comp_id, Category.assoc, Iso.inv_hom_id_assoc] using! h.trans k

end

def braid {C D H : DGCat.{0}} {a : Enh C D} {b : Enh D H} {F : Enh C H}
    (i : b.comp a ≅ F) : a.h ⋙ b.h ≅ F.h :=
  NatIso.ofComponents (isoH i).app (fun f => by
    show b.h.map (a.h.map f) ≫ _ = _
    rw [← DGCat.Obj.comp_h_map]
    exact (isoH i).hom.naturality f)

private theorem cross {K : Shape} {H : DGCat.{0}} {x y z : Diag K H}
    (k : K.Obj) {f : x ⟶ y} (g : y ⟶ z) {u : x ⟶ x} (r : z ⟶ z)
    {F U} (hf : atV f k = F) (hu : atV u k = U)
    (h : Runs U (atV r k) (F ≫ atV g k)) :
    atV (u ≫ f ≫ g) k = atV ((f ≫ g) ≫ r) k := by
  rw [atV_comp, atV_comp, atV_comp, atV_comp, hf, hu]
  exact h

open Press Filter

private theorem checkCorners {B : Ac} [Tensor B] {T : Store} {Y : Stock B T}
    {H : DGCat.{0}} [Stable H] {R : Tincture Y H} (n : R.Discrete)
    {ι : Type} [Finite ι] {d : ι → ℕ} [Probe.SubLine.PatchAPI.{0}]
    {x y : (Probe.cat ℚ d H).Obj} {u v}
    (a : (R.probed d).Tag x u) (b : (R.probed d).Tag y v) {f g : x ⟶ y}
    (h : ∀ᶠ j : Level ι in atTop, atV f (Probe.corner d j) = atV g (Probe.corner d j)) :
    f = g :=
  (n.reads d).checks a b h

variable {A B : Ac} [Tensor A] [Tensor B] {S T : Store}
  {X : Stock A S} {Y : Stock B T} {g : Gate X Y}
  {E : Ac} [QLinear E] {p : AF X.wired E} {Λ : Type} {u : Λ → AT p p} (a : Etch p u)
  {F : Enh (Db X.C) (Db Y.C)} (h : (stain X).Dilute (stain Y) g.recipe F)
  {v : Λ → Shelf Y} {q : AF E Y.C} {b : Plate q} {i : b.t.comp a.t ≅ F}
  {ι : Type} [Finite ι] {d : ι → ℕ}
  [Db.Law] [Probe.SubLine.PatchAPI.{0}]

theorem read
    {W : (Probe.cat ℚ d (Db X.C)).Obj} {page : Level ι → A}
    (tag : ((stain X).probed d).Tag W page)
    {Z} (e : (beam _ F).obj W ≅ Z)
    (edge : EdgeLine a h v b i)
    {l} {r : Z ⟶ Z}
    (spell : let t := (tag.change (h.wash d)).carry e
             t.Spells t r (fun j => action Y (v l) (g.j (page j)))) :
    Runs ((beam _ b.t).map ((glint _ (a.mark l)).app W)) r
      ((spiral _ i).hom.app W ≫ e.hom) := by
  let t := (tag.change (h.wash d)).carry e
  let c := (spiral _ i).app W ≪≫ e
  have neg' : (stain Y).Discrete := fun x y => neg (Y.F x) (Y.F y)
  apply checkCorners neg' (t.carry c.symm) t
  filter_upwards [spell, tag.high] with j hj tj
  let k := Probe.corner d j
  refine cross k e.hom r (atV_spiral _ i W k)
    ((atV_post_enh b.t _ k).trans (congrArg b.t.h.map (atV_glint _ (a.mark l) W k))) ?_
  exact ink (braid i) (natH (a.mark l)) (tag.ink j) tj (h.cmp (page j)) (atV e.hom k)
    (edge l _) hj

end Edge
end OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP
