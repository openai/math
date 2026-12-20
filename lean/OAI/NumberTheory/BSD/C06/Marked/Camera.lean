module
public import OAI.NumberTheory.BSD.C06.Transfer.Spec
public import OAI.NumberTheory.BSD.C06.Transfer.TileWall
public import OAI.NumberTheory.BSD.C06.Symm.SymPacket
public import OAI.NumberTheory.BSD.C04.RF.Neutral
import OAI.NumberTheory.BSD.C04.Herm.Order
import OAI.NumberTheory.BSD.C06.Transfer.Structure
/-!
# Model for transfer from a symmetric packet system

The raw diagram on atoms extends to the additive seed; here we
develop its charts, especially splitting coherence for adjoining
an extra tile. `Camera` records the initial model together with its
natural isomorphism at atoms.

This file also handles coefficient scaling, including when
appending a dummy with coefficient.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.C06.Marked

open ShaFiniteness Stage Obj Transfer RankCircuits.EC
open scoped ShaFiniteness.AddSeed

section
variable {C D : Stage} {F : AddFun C D} {X Y A B : C.Obj}

lemma scale_rk {c : ℝ} (h : F.Scales c) [F.RExact] (f : X ⟶ₒ Y) :
    (F.map f).rk = c * f.rk := by
  rw [Hom.rk_eq, ← F.cut_range, h.len_cut]
  rfl

lemma sq_rk {e : A ≅ₒ X} {d : B ≅ₒ Y} {f : A ⟶ₒ B} {g : X ⟶ₒ Y} (h : Sq e.hom d.hom f g) :
    f.rk = g.rk := by rw [← d.rk_post f, h.w, e.rk_pre]

end

section
variable {S : AddSeed} {C : Stage} (M : S.Model C) {a b x y : S.Obj}

lemma model_sq {e : a ⟶ₚ x} {d : b ⟶ₚ y} {f : a ⟶ₚ b} {g : x ⟶ₚ y}
    (h : d ∘ₚ f = g ∘ₚ e) : Sq (M.map e) (M.map d) (M.map f) (M.map g) :=
  ⟨by rw [← M.map_comp, h, M.map_comp]⟩

lemma proj_ext {ι : Type} [Fintype ι] {A : ι → S.Obj} (p : S.Biproduct a A)
    {Z : C.Obj} {f g : Z ⟶ₒ M.obj a}
    (h : ∀ i, M.map (p.proj i) ∘ₒ f = M.map (p.proj i) ∘ₒ g) : f = g := by
  ext z
  apply (p.piIso M).injective
  funext i
  exact DFunLike.congr_fun (h i) z

lemma inv_sq {e : a ≅ₚ x} {d : b ≅ₚ y} {f : a ⟶ₚ b} {g : x ⟶ₚ y}
    (h : d.hom ∘ₚ f = g ∘ₚ e.hom) :
    d.inv ∘ₚ g = f ∘ₚ e.inv := by
  rw [← e.comp_hom_inv g, ← h, ← S.assoc, d.inv_hom_comp]

variable [S.Tensor]

lemma swap (f : a ⟶ₚ b) (g : x ⟶ₚ y) :
    S.id b ⊗ₘₚ g ∘ₚ f ⊗ₘₚ S.id x = f ⊗ₘₚ S.id y ∘ₚ S.id a ⊗ₘₚ g := by
  simp only [← S.tens_comp, S.id_comp, S.comp_id]

lemma reassoc_nat {z : S.Obj} (e : x ≅ₚ y ⊗ₚ z) (f : a ⟶ₚ b) :
    (reassoc b e).hom ∘ₚ f ⊗ₘₚ S.id x =
      (f ⊗ₘₚ S.id y) ⊗ₘₚ S.id z ∘ₚ (reassoc a e).hom := by
  have h := inv_sq (S.assoc_nat f (S.id y) (S.id z))
  rw [S.id_tens_id] at h
  change ((S.associator b y z).inv ∘ₚ S.id b ⊗ₘₚ e.hom) ∘ₚ _ = _
  rw [S.assoc, swap, ← S.assoc, h, S.assoc]
  rfl

lemma reassoc_rk {z : S.Obj} (e : x ≅ₚ y ⊗ₚ z) (f : a ⟶ₚ b) :
    (M.map (f ⊗ₘₚ S.id x)).rk =
      (M.map ((f ⊗ₘₚ S.id y) ⊗ₘₚ S.id z)).rk :=
  sq_rk (e := M.mapIso _) (d := M.mapIso _) (model_sq M (reassoc_nat e f))

end

variable [RFClosed] {S : ArithSys} {E : Geo} {K : ℝ}
  (P : Shape S.A.N) (w : SymPacket S E K)
  {a a' b b' : Tile ℚ} {X X' : S.A.N.Obj}

/-- The raw diagram. -/
@[implicit_reducible] def scene : Diagram S.A.N (S.R E) where
  obj a X := (w.obj a.A).rfTen X
  map f u := (w.map f).rfTen u
  map_id a X := by rw [SymWall.map_id, Hom.id_rfTen_id]
  map_comp g f v u := by rw [SymWall.map_comp, Hom.rfTen_comp_rfTen]
  map_add f u v := Hom.rfTen_add ..

structure Camera where
  free : P.Free
  M : P.S.Model (S.R E)
  lens (a : Tile ℚ) (X : S.A.N.Obj) : (scene w).obj a X ≅ₒ M.obj (P.atom a X)
  natural {a a' : Tile ℚ} {X X' : S.A.N.Obj} (f : a.Edge a') (u : X ⟶ₒ X') :
    Sq (lens a X).hom (lens a' X').hom ((scene w).map f u) (M.map (P.map f u))

theorem get_camera (h : P.Free) : Nonempty (Camera P w) := by
  obtain ⟨M,t,ht⟩ := h.lift (scene w)
  exact ⟨h,M, fun a X => (t a X).symm, fun f u => .vinv ⟨ht f u⟩⟩

namespace Camera
variable {P w} (c : Camera P w)

lemma vol_atom (a : Tile ℚ) (X : S.A.N.Obj) :
    (c.M.obj (P.atom a X)).vol = atomVol a X := by
  rw [← (c.lens a X).vol_eq]
  change ((w.obj a.A).rfTen X).vol = _
  rw [vol_rfTen, (w.sys _).vol, one_mul]
  rfl

omit [RFClosed] in
private lemma one_empty : (1 : Herm Empty ℚ) = 0 := by ext i; cases i

lemma coeff_rank (u : X ⟶ₒ X') :
    (c.M.map (P.map (Tile.unit ℚ).id u)).rk = 1 * u.rk := by
  rw [← sq_rk (c.natural _ u)]
  change ((w.map (Tile.unit ℚ).id).rfTen u).rk = _
  rw [SymWall.map_id]
  refine (scale_rk (rfTenLeft_scales (w.obj (0 : Herm Empty ℚ))) u).trans ?_
  rw [(w.sys _).vol, ← one_empty, Herm.delta_one, map_one, mul_one]

/-- Uncurry a view on adjoining a tile. -/
def view (a b : Tile ℚ) (X : S.A.N.Obj) :
    (scene w).obj (a.block b) X ≅ₒ c.M.obj (P.atom a X ⊗ₚ P.gen b) :=
  (c.lens (a.block b) X).trans (c.M.mapIso (P.split a b X))

lemma view_hom (a b : Tile ℚ) (X : S.A.N.Obj) :
    (c.view a b X).hom = c.M.map (P.split a b X).hom ∘ₒ (c.lens (a.block b) X).hom :=
  rfl

lemma view_nat (f : a.Edge a') (g : b.Edge b') (u : X ⟶ₒ X') :
    Sq (c.view a b X).hom (c.view a' b' X').hom
      ((scene w).map (f.block g) u)
      (c.M.map (P.map f u ⊗ₘₚ P.genMap g)) :=
  (c.natural (f.block g) u).vert (model_sq c.M (P.split_nat f g u))

lemma view_assoc (a b r : Tile ℚ) (X : S.A.N.Obj) :
    c.M.map (reassoc (P.atom a X) (P.genSplit b r)).hom ∘ₒ
        (c.view a (b.block r) X).hom ∘ₒ (scene w).map (Tile.assoc a b r) X.id =
    c.M.map ((P.split a b X).hom ⊗ₘₚ P.S.id (P.gen r)) ∘ₒ
        (c.view (a.block b) r X).hom := by
  rw [c.view_hom, c.view_hom, Hom.assoc (c.M.map (P.split ..).hom),
      (c.natural _ _).w]
  simp only [← Hom.assoc, ← c.M.map_comp]
  apply congrArg (fun f => c.M.map f ∘ₒ _)
  dsimp only [reassoc, AddSeed.Iso.trans_hom, AddSeed.Iso.symm_hom,
    AddSeed.Iso.tens, AddSeed.Iso.refl_hom]
  simp only [P.S.assoc, P.split_assoc, AddSeed.Iso.inv_hom_comp]

omit [RFClosed] in
private lemma split_scalar (P : Shape S.A.N) (a b : Tile ℚ)
    (X : S.A.N.Obj) (r : Kalg) :
    (P.split a b X).hom ∘ₚ P.map (a.block b).id (S.k.N.map X r) =
      P.S.id (P.atom a X) ⊗ₘₚ P.scalarMap S.k.N.toScalars b r ∘ₚ (P.split a b X).hom := by
  rw [P.split_hom, P.S.assoc, ← P.map_comp, Tile.id_comp, S.k.N.comm, ← Tile.id_block_id,
    S.k.N.map_tens']
  rw [show a.id.block b.id = (a.id.block b.id).comp (a.id.block b.id) by simp,
    P.map_comp, ← P.S.assoc, P.tens_nat, P.map_id, P.S.assoc, Tile.id_block_id, Tile.id_comp]
  rfl

private lemma scene_scalar (w : SymPacket S E K) (a : Tile ℚ) (X : S.A.N.Obj) (r : Kalg) :
    (scene w).map a.id (S.k.N.map X r) = (S.kRF E).map _ r := by
  change (w.map a.id).rfTen _ = _
  rw [SymWall.map_id]
  exact S.k.linear_rfTenLeft (w.obj a.A) X r

private lemma scalar_atom (a b : Tile ℚ) (X : S.A.N.Obj) (r : Kalg) :
    c.M.map (P.S.id (P.atom a X) ⊗ₘₚ P.scalarMap S.k.N.toScalars b r) =
      (S.kRF E).map _ r := by
  have h : Sq (c.view a b X).hom (c.view a b X).hom _ _ :=
    (c.natural (a.block b).id _).vert (model_sq c.M (split_scalar P a b X r))
  rw [scene_scalar] at h
  exact (Hom.cancel_right (f := (c.view a b X).hom) (c.view a b X).surjective).mp
    (h.w.symm.trans ((S.kRF E).comm ..))

lemma scalar (d : P.S.Obj) (b : Tile ℚ) (r : Kalg) :
    c.M.map (P.S.id d ⊗ₘₚ P.scalarMap S.k.N.toScalars b r) =
      (S.kRF E).map _ r := by
  obtain ⟨s⟩ := c.free.sheet d
  refine proj_ext (rear c.M (P.gen b)) s.bip (fun i => ?_)
  rw [rear_map, ← c.M.map_comp, ← swap, c.M.map_comp, c.scalar_atom, (S.kRF E).comm]
  rfl

variable {d : P.S.Obj}

abbrev casts (w : SymPacket S E K) (s : P.Sheet d) (b : Tile ℚ) (i : s.I) :=
  (scene w).obj ((s.a i).block b) (s.X i)

/-- View all summands together as the realization with one appended tile. -/
def screen (s : P.Sheet d) (b : Tile ℚ) :
    c.M.obj (d ⊗ₚ P.gen b) ≅ₒ (S.R E).pi (casts w s b) :=
  (s.bip.piIso (rear c.M (P.gen b))).trans
    (Iso.pi (fun i => (c.view (s.a i) b (s.X i)).symm))

lemma eval_screen (s : P.Sheet d) (b : Tile ℚ) (i : s.I) :
    eval _ i ∘ₒ (c.screen s b).hom =
      (c.view (s.a i) b (s.X i)).symm.hom ∘ₒ (rear c.M (P.gen b)).map (s.bip.proj i) :=
  rfl

lemma view_right (a : Tile ℚ) (g : b.Edge b') (X : S.A.N.Obj) :
    Sq (c.view a b X).hom (c.view a b' X).hom
      ((scene w).map (a.id.block g) X.id)
      (c.M.map (P.S.id (P.atom a X) ⊗ₘₚ P.genMap g)) := by
  rw [← P.map_id]
  exact c.view_nat ..

lemma screen_nat (s : P.Sheet d) (g : b.Edge b') :
    Sq (c.screen s b).hom (c.screen s b').hom
      ((P.rep (front c.M d)).map g)
      (Hom.piMap fun i => (scene w).map ((s.a i).id.block g) (s.X i).id) := by
  refine Sq.of_apply (fun x => funext fun i => ?_)
  have h := (model_sq c.M (swap (s.bip.proj i) (P.genMap g)).symm).vert
    (c.view_right (s.a i) g (s.X i)).vinv
  exact h.w_apply x

section Dummy

variable (ι : Type) [Finite ι]
abbrev dummyTile := (1 : Herm ι ℚ).tile

def pad (w : SymPacket S E K) (a : Tile ℚ) : w.obj a.A ≅ₒ w.obj (a.block (dummyTile ι)).A :=
  w.dummy.app rfl

lemma pad_nat (w : SymPacket S E K) (f : a.Edge a') :
    Sq (pad ι w a).hom (pad ι w a').hom (w.map f) (w.map (f.block (dummyTile ι).id)) := by
  let e := f.e.sumCongr (.refl ι)
  have he : (a.block (dummyTile ι)).A.reindex e = (a.A.reindex f.e).block 1 :=
    Tile.block_reindex ..
  have hw : (f.block (dummyTile ι).id).w = WallPos.pad (a'.inl (dummyTile ι)) f.w := by
    simp only [Tile.Edge.block_w, Tile.id_w, map_zero, add_zero]
  rw [SymWall.map_eq _ f rfl, SymWall.map_eq _ (f.block (dummyTile ι).id) he, hw]
  exact Sq.horiz ⟨w.dummy.perm f.e rfl rfl rfl he⟩ ⟨w.dummy.wall f.w rfl rfl⟩

lemma pad_scene (w : SymPacket S E K) (f : a.Edge a') (u : X ⟶ₒ X') :
    Sq ((pad ι w a).rfTen (.refl X)).hom ((pad ι w a').rfTen (.refl X')).hom
      ((scene w).map f u) ((scene w).map (f.block (dummyTile ι).id) u) := by
  change Sq ((pad ι w a).hom.rfTen X.id) ((pad ι w a').hom.rfTen X'.id)
    ((w.map f).rfTen u) ((w.map (f.block (dummyTile ι).id)).rfTen u)
  constructor
  rw [Hom.rfTen_comp_rfTen, Hom.rfTen_comp_rfTen, (pad_nat ι w f).w]
  rfl

lemma scene_assoc (w : SymPacket S E K) (f : a.Edge a') (u : X ⟶ₒ X') (Y : S.A.N.Obj) :
    Sq ((w.obj a.A).rfAssoc X Y).hom ((w.obj a'.A).rfAssoc X' Y).hom
      ((rfTenRight _ Y).map ((scene w).map f u)) ((scene w).map f (u ⊗ₕ Y.id)) := by
  rw [rfTenRight_map]
  exact ⟨rfAssoc_nat (w.map f) u Y.id⟩

/-- Realization with a dummy and coefficient appended. -/
def spool (Y : S.A.N.Obj) (a : Tile ℚ) (X : S.A.N.Obj) :
    (c.M.obj (P.atom a X)).rfTen Y ≅ₒ c.M.obj (P.atom a X ⊗ₚ P.atom (dummyTile ι) Y) :=
  ((rfTenRight _ Y).mapIso (c.lens a X).symm).trans <|
  ((w.obj a.A).rfAssoc X Y).trans <|
  ((pad ι w a).rfTen (.refl _)).trans <|
  (c.lens _ _).trans
  (c.M.mapIso (P.tens a (dummyTile ι) X Y))

lemma spool_nat (Y : S.A.N.Obj) (f : a.Edge a') (u : X ⟶ₒ X') :
    Sq (c.spool ι Y a X).hom (c.spool ι Y a' X').hom
      ((rfTenRight _ Y).map (c.M.map (P.map f u)))
      (c.M.map (P.map f u ⊗ₘₚ P.S.id (P.atom (dummyTile ι) Y))) := by
  rw [← P.map_id]
  exact ((c.natural f u).vinv.map (rfTenRight _ Y)).vert <|
    (scene_assoc w f u Y).vert <|
    (pad_scene ι w f (u ⊗ₕ Y.id)).vert <|
    (c.natural _ _).vert
    (model_sq c.M (P.tens_nat f (dummyTile ι).id u Y.id))

lemma dummy_rk {e : P.S.Obj} (f : d ⟶ₚ e) (Y : S.A.N.Obj) :
    (c.M.map (f ⊗ₘₚ P.S.id (P.atom (dummyTile ι) Y))).rk =
      (c.M.map f).rk * Y.vol := by
  obtain ⟨u,_⟩ := c.free.liftIso (c.M.post (rfTenRight _ Y))
    (rear c.M (P.atom (dummyTile ι) Y)) (c.spool ι Y) (fun f g => (c.spool_nat ι Y f g).w)
  rw [mul_comm, ← scale_rk (rfTenRight_scales _ Y)]
  exact (sq_rk ⟨u.naturality f⟩).symm

end Dummy

/-- Rank consistency for arbitrary atom follows from the case of adding a pure tile. -/
lemma append
    (h : ∀ {d e : P.S.Obj} (f : d ⟶ₚ e) (a : Tile ℚ),
      (c.M.map (f ⊗ₘₚ P.S.id (P.gen a))).rk =
        (c.M.map f).rk * algebraMap ℚ ℝ a.A.delta)
    {e : P.S.Obj} (f : d ⟶ₚ e) (a : Tile ℚ) (X : S.A.N.Obj) :
    (c.M.map (f ⊗ₘₚ P.S.id (P.atom a X))).rk = (c.M.map f).rk * atomVol a X := by
  rw [reassoc_rk c.M (P.factor a X), h]
  have eq : P.coeffFunctor.obj X = P.atom (dummyTile Empty) X := by
    rw [dummyTile, one_empty]; rfl
  rw [eq, c.dummy_rk, mul_assoc, mul_comm X.vol]
  rfl

end Camera
end OAI.NumberTheory.BSD.C06.Marked
