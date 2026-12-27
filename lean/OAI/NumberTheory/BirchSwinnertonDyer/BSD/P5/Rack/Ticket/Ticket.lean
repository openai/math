module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Core
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Slice.Basic

/-!
# Gated removal calculus

At a retained attachment with known time lying in a gate,
we can remove a leaf even if coverage compares poorly on
other times. The clipped removal still satisfies section,
square and commutation laws, all with appropriate sector
projections.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Rack.Ticket

open P3.Stars P4 P4.Slice CategoryTheory

variable {r : Rack} {M : Type} {W : M → Window}
variable {a b c d : Test r} {t u : Ticket M}

variable {C : Type*} [Category* C] [Preadditive C]
variable {X : Pond r.domain W C} (l : X.Laws)
include l

@[reassoc]
lemma run_region (h : t.Ok W b) (g : a.Graft b t.j) :
    run X h g ≫ X.cut a (t.region r) = run X h g := by
  simp only [run, Category.assoc, l.toLaws.cut_idem (h.clip g).sector]

@[reassoc]
lemma run_clip (h : t.Ok W b) (g : a.Graft b t.j) :
    run X h g ≫ X.arr (h.clip g).le =
      X.arr (t.gate.test_shrink b t.i).le ≫
        X.remove t.m (h.covered g) ≫ X.cut (t.clipped a) (t.region r) := by
  simp only [run, Category.assoc]
  rw [l.toLaws.cut_arr _ (h.clip g).sector, l.inv_arr_assoc, l.toLaws.cut_idem (h.clip g).sector']


/-- Compatibility across jointly valid clipped tests. -/
@[reassoc]
lemma run_arr (h : t.Ok W b) (h' : t.Ok W d)
    (g : a.Graft b t.j) (g' : c.Graft d t.j)
    (k : b.Restrict d) :
    run X h g ≫ X.arr (Test.restrict_base g g' k).le =
      X.arr k.le ≫ run X h' g' := by
  let f := Test.restrict_base g g' k
  apply l.toLaws.arr_ext (h'.clip g')
  · rw [Category.assoc, l.arr_cut _ (h.clip g).sector, run_region_assoc l]
  · rw [Category.assoc, run_region l]
  rw [Category.assoc, l.toLaws.arr_arr,
    l.arr_trans (h.clip g).le (t.gate.test_restrict f t.i).le,
    run_clip_assoc l, Category.assoc, run_clip l,
    l.toLaws.cut_arr _ (h.clip g).sector',
    l.remove_arr_assoc _ _ (h'.covered g') _ (t.gate.test_restrict k t.i).le,
    l.toLaws.arr_arr_assoc, l.toLaws.arr_arr_assoc]

@[reassoc]
lemma run_cut (h : t.Ok W b) (g : a.Graft b t.j)
    {s} (hs : IsSector a.face s) :
    run X h g ≫ X.cut a s = X.cut b s ≫ run X h g := by
  apply l.toLaws.arr_ext (h.clip g)
  · rw [Category.assoc, l.toLaws.cut_comm hs (h.clip g).sector, run_region_assoc l]
  · rw [Category.assoc, run_region l]
  let hc : IsSector (t.clipped a).face s := hs
  rw [Category.assoc, l.toLaws.cut_arr _ hs, run_clip_assoc l,
    Category.assoc, run_clip l, l.toLaws.cut_comm (h.clip g).sector' hc,
    l.remove_cut_assoc _ _ hc, l.arr_cut_assoc _ (hs.mono g.restrict.sub)]


@[reassoc]
lemma region_run (h : t.Ok W b) (g : a.Graft b t.j) :
    X.cut b (t.region r) ≫ run X h g = run X h g := by
  rw [← run_cut l h g (h.clip g).sector, run_region l]

@[reassoc]
lemma section_run (h : t.Ok W b) (g : a.Graft b t.j) :
    X.arr g.le ≫ run X h g = X.cut a (t.region r) := by
  simp only [run]
  rw [l.toLaws.arr_arr_assoc,
    l.arr_trans (h.clip g).le (h.covered g).le, Category.assoc,
    l.section_remove_assoc, l.arr_inv_assoc,
    l.toLaws.cut_idem (h.clip g).sector]

/-- If the guard holds globally, no clipping needed. -/
lemma run_direct (h : t.Ok W b) (g : a.Cover b t.j t.i (W t.m)) :
    run X h g.toGraft = X.remove t.m g ≫ X.cut a (t.region r) := by
  rw [run, ← l.remove_arr_assoc _ g _ (h.clip g.toGraft).le, l.arr_inv_assoc,
    l.toLaws.cut_idem (h.clip g.toGraft).sector]

section
omit l

/-- Validity when moving to another test with no loss of coverage. -/
lemma Ok.change (h : t.Ok W b)
    (leaf : d.Leaf t.j)
    (attach : t.i ∈ d.face)
    (le : b.wind t.j ≤ d.wind t.j)
    (shr : t.i ≠ r.center → d.wind t.i ≤ b.wind t.i) :
    t.Ok W d where
  leaf := leaf
  attach := attach
  ne := h.ne
  center e := (h.center e).trans le
  cover e x y hx hy :=
    have hs := t.gate.wind_mono (shr e) x
    (add_le_add_left (mul_le_mul_of_nonneg_left hs (Real.exp_pos _).le) _).trans
      ((h.cover e x y (hx.trans_le hs) hy).trans (le _))


lemma Ok.restrict (h : t.Ok W b) (f : b.Restrict d)
    (same : d.wind t.j = b.wind t.j) : t.Ok W d :=
  h.change (f.leaf h.leaf) (f.sub h.attach) same.ge
    (fun ne => f.wind (Test.leaf_iff.mpr ⟨h.attach,ne⟩))

lemma Ok.sprout (h : t.Ok W b) (f : b.Sprout d) : t.Ok W d :=
  h.restrict f.restrict (f.wind h.leaf)

lemma Ok.unsprout (h : t.Ok W d) (f : b.Sprout d)
    (jm : t.j ∈ b.face) (im : t.i ∈ b.face) : t.Ok W b :=
  have leaf := Test.leaf_iff.mpr ⟨jm,(Test.leaf_iff.mp h.leaf).2⟩
  h.change leaf im (f.wind leaf).le
    (fun ne => (f.wind (Test.leaf_iff.mpr ⟨im,ne⟩)).ge)

lemma Ok.drop (h : t.Ok W d) {j} (f : b.Graft d j) (nj : t.j ≠ j) (ni : t.i ≠ j) :
    t.Ok W b :=
  h.unsprout (Test.sprout_of_graft f)
    ((Finset.mem_insert.mp (f.face ▸ h.leaf.1)).resolve_left nj)
    ((Finset.mem_insert.mp (f.face ▸ h.attach)).resolve_left ni)

lemma Ok.clipBy (h : t.Ok W b) (u : Ticket M) (ne : t.j ≠ u.i) :
    t.Ok W (u.clipped b) :=
  h.restrict (u.gate.test_shrink b u.i).toRestrict (u.gate.test_ne b ne)
end


omit l in
lemma clipped_cover {j i : ℝ} {w} (g : a.Cover b j i w)
    (ne : j ≠ t.i) :
    (t.clipped a).Cover (t.clipped b) j i w where
  toGraft := t.gate.test_graft g.toGraft _
  attach := g.attach
  atCenter e := by
    rw [clipped,Gate.test_ne _ _ ne]
    exact g.atCenter (e.trans a.root.symm)
  atLeaf e x y hx hy := by
    rw [clipped,clipped,Gate.test_ne _ _ ne]
    have hi : a.Leaf i := Test.leaf_iff.mpr ⟨g.attach,e⟩
    have le : (t.clipped a).wind i x ≤ _ := (t.gate.test_shrink a t.i).wind hi x
    exact (add_le_add_left (mul_le_mul_of_nonneg_left le (Real.exp_pos _).le) _).trans
      (g.atLeaf hi.2 _ _ (hx.trans_le le) hy)

@[reassoc]
lemma run_remove (h : t.Ok W b) (h' : t.Ok W d)
    (g : a.Graft b t.j) (g' : c.Graft d t.j) (m : M)
    {j i} (f : a.Cover c j i (W m)) (f' : b.Cover d j i (W m)) :
    run X h' g' ≫ X.remove m f =
      X.remove m f' ≫ run X h g := by
  have ne := Ne.symm (ne_of_mem_of_not_mem (h.mem g) f.fresh)
  apply l.toLaws.arr_ext (h.clip g)
  · rw [Category.assoc, l.remove_cut _ _ (h.clip g).sector, run_region_assoc l]
  · rw [Category.assoc, run_region l]
  rw [Category.assoc, l.remove_arr _ _ (clipped_cover f ne) _
      (t.gate.test_shrink c t.i).le,
    run_clip_assoc l, Category.assoc, run_clip l]

  rw [← l.remove_cut m (clipped_cover f ne) (h.clip g).sector',
    l.remove_comm_assoc _ _ (h.covered g) _ _ (clipped_cover f' ne),
    l.remove_arr_assoc m f' (clipped_cover f' ne) _
      (t.gate.test_shrink d t.i).le]

@[reassoc]
lemma run_run (h : t.Ok W b) (h' : t.Ok W d)
    (k : u.Ok W c) (k' : u.Ok W d)
    (g : a.Graft b t.j) (g' : c.Graft d t.j)
    (f : a.Graft c u.j) (f' : b.Graft d u.j) :
    run X h' g' ≫ run X k f =
      run X k' f' ≫ run X h g := by
  have ne := Ne.symm (ne_of_mem_of_not_mem (k.mem f) g.fresh)
  apply l.toLaws.arr_ext (k.clip f)
  · rw [Category.assoc, run_region l]
  · rw [Category.assoc, run_cut l _ _ (k.clip f).sector, run_region_assoc l]
  rw [Category.assoc, run_clip l,
    run_arr_assoc l _ (h'.clipBy u ne) _ (u.gate.test_graft g' _) (u.gate.test_shrink d _).toRestrict,
    Category.assoc,
    run_arr l h (h.clipBy u ne) _ (u.gate.test_graft g _) (u.gate.test_shrink b _).toRestrict,
    run_clip_assoc l,
    run_remove_assoc l (h.clipBy u ne) _ (u.gate.test_graft g _) _ _ _ (k'.covered f'),
    run_cut l _ _ (k.clip f).sector']


lemma reset_eq (h : t.Ok W b) (g : a.Graft b t.j) :
    reset X h = run X h g ≫ X.arr g.le := by
  let k := b.graft_erase h.leaf
  rw [reset,l.arr_trans (Test.restrict_base k g (Slice.Test.Restrict.refl b)).le g.le,
    run_arr_assoc l _ h _ g (Slice.Test.Restrict.refl b), l.arr_refl, Category.id_comp]

@[reassoc]
lemma reset_cut (h : t.Ok W b) {s} (hs : IsSector (b.face.erase t.j) s) :
    reset X h ≫ X.cut b s = X.cut b s ≫ reset X h := by
  have hs' : IsSector (b.erase h.leaf).face s := hs
  rw [reset,Category.assoc,l.arr_cut _ hs',run_cut_assoc l _ _ hs']

@[reassoc]
lemma region_reset (h : t.Ok W b) : X.cut b (t.region r) ≫ reset X h = reset X h := by
  rw [reset, region_run_assoc l]

@[reassoc]
lemma reset_region (h : t.Ok W b) : reset X h ≫ X.cut b (t.region r) = reset X h := by
  rw [reset_cut l _ (show IsSector (b.face.erase t.j) _ from
    (h.clip (b.graft_erase h.leaf)).sector), region_reset l]

@[reassoc]
lemma arr_reset (h : t.Ok W b) (g : a.Graft b t.j) :
    X.arr g.le ≫ reset X h = X.arr g.le ≫ X.cut b (t.region r) := by
  rw [reset_eq l _ g, section_run_assoc l, l.arr_cut _ (h.clip g).sector]

@[reassoc]
lemma reset_same (h : t.Ok W b) (k : u.Ok W b) (eq : t.j = u.j) :
    reset X h ≫ reset X k = reset X h ≫ X.cut b (u.region r) := by
  have g : (b.erase h.leaf).Graft b u.j := by rw [← eq]; exact b.graft_erase _
  rw [reset, Category.assoc, arr_reset l k g, Category.assoc]

@[reassoc]
lemma reset_idem (h : t.Ok W b) : reset X h ≫ reset X h = reset X h := by
  rw [reset_same l h h rfl, reset_region l h]

@[reassoc]
lemma reset_arr (h : t.Ok W b) (h' : t.Ok W d) (g : b.Restrict d) :
    reset X h ≫ X.arr g.le = X.arr g.le ≫ reset X h' := by
  rw [reset, Category.assoc, l.toLaws.arr_arr, reset,
    ← run_arr_assoc l h h' _ _ g, l.toLaws.arr_arr]

@[reassoc]
lemma reset_run (h : t.Ok W d) (k : u.Ok W d)
    (apart : t.Apart u) (f : b.Graft d u.j) :
    reset X h ≫ run X k f =
      run X k f ≫ reset X (h.drop f apart.ne apart.left) := by
  let h' := h.drop f apart.ne apart.left
  let g := d.graft_erase h.leaf
  let g' := b.graft_erase h'.leaf
  have k' := k.drop g apart.ne.symm apart.right
  have q : (b.erase h'.leaf).Graft (d.erase h.leaf) u.j := by
    refine ⟨fun e => f.fresh (g'.restrict.sub e), ?_,rfl,fun i hi => f.wind (g'.restrict.leaf hi)⟩
    change d.face.erase _ = insert u.j (b.face.erase _)
    rw [f.face, Finset.erase_insert_of_ne apart.ne.symm]
  rw [reset_eq l _ g, Category.assoc,
    ← run_arr l k' k q f g.restrict,
    run_run_assoc l h' h k' k g' g q f, reset_eq l h' g']

@[reassoc]
lemma reset_comm (h : t.Ok W b) (k : u.Ok W b)
    (apart : t.Apart u) :
    reset X h ≫ reset X k = reset X k ≫ reset X h := by
  let f := b.graft_erase k.leaf
  rw [reset_eq l k f, reset_run_assoc l h k apart,
    reset_arr l _ h f.restrict, Category.assoc]


/-- Changing gates, cutting to a subsector. -/
lemma run_change_gate {G : Gate} (h : t.Ok W b)
    (k : ({t with gate := G} : Ticket M).Ok W b)
    (g : a.Graft b t.j)
    {s} (hs : IsSector a.face s)
    (sub : s ⊆ t.region r) (sub' : s ⊆ G.region r t.i) :
    run X h g ≫ X.cut a s = run X k g ≫ X.cut a s := by
  let t' : Ticket M := {t with gate := G}
  apply l.toLaws.cut_eq_of_arr ((h.clip g).mono hs sub)
  have k' := k.clipBy t (show t'.j ≠ t.i from h.ne.symm)
  rw [run_clip_assoc l h,
    run_arr_assoc l k k' g (h.covered g).toGraft (t.gate.test_shrink b t.i).toRestrict,
    run_direct l k' (show (t.clipped a).Cover (t.clipped b) t'.j t'.i (W t'.m) from h.covered g),
    Category.assoc]
  congr 2
  let P := l.toLaws.proj (t.clipped a)
  exact (P.comp_of_superset hs (h.clip g).sector sub).trans
    (P.comp_of_superset hs (k.clip g).sector sub').symm

@[reassoc]
lemma reset_change_gate {G : Gate} (h : t.Ok W b)
    (k : ({t with gate := G} : Ticket M).Ok W b)
    {s} (hs : IsSector (b.face.erase t.j) s)
    (sub : s ⊆ t.region r) (sub' : s ⊆ G.region r t.i) :
    reset X h ≫ X.cut b s = reset X k ≫ X.cut b s := by
  let g := b.graft_erase h.leaf
  rw [reset_eq l h g, reset_eq l k g, Category.assoc, Category.assoc,
    l.arr_cut g.le hs, ← Category.assoc, ← Category.assoc (run X k g),
    run_change_gate l h k g hs sub sub']

lemma run_eq_remove (h : t.Ok W b) (hall : t.gate = .all)
    (g : a.Cover b t.j t.i (W t.m)) :
    run X h g.toGraft = X.remove t.m g := by
  rw [run_direct l h g, region, hall]
  exact (congrArg (_ ≫ ·) (l.cut_univ _)).trans (Category.comp_id _)

omit l in
lemma Ok.cover_of_all (h : t.Ok W b) (hall : t.gate = .all)
    (g : a.Graft b t.j) : a.Cover b t.j t.i (W t.m) where
  toGraft := g
  attach := h.mem g
  atCenter e := h.center (e.trans a.root)
  atLeaf e := by
    have hi : a.Leaf t.i := ⟨h.mem g,e⟩
    simpa only [hall, Gate.wind_all, g.wind hi] using h.cover (Test.leaf_iff.mp hi).2

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Rack.Ticket
