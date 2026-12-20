module
public import OAI.NumberTheory.BSD.C10.Sec.ActualAPI
public import OAI.NumberTheory.BSD.C09.Vol.ArenaAPI
public import OAI.NumberTheory.BSD.C09.Vol.SectionAPI
import OAI.NumberTheory.BSD.C10.Sec.Scene
import OAI.NumberTheory.BSD.C10.Sec.Calculation

set_option autoImplicit false

open OAI.NumberTheory.ShaFiniteness Stage Transport External Function

namespace OAI.NumberTheory.BSD.C10.Actual

section
variable {a b c d : Cfg} {n : ℕ}

theorem node_node (f : a.Hom b) (g : b.Hom c) (v : a.NodeAll n) :
    g.nodeAll (f.nodeAll v) = (f.trans g).nodeAll v := by
  rw [Config.Hom.trans_nodeAll]
  rfl

theorem node_back {f : a.Hom b} {g : c.Hom d} (i : a.Iso c) (j : b.Iso d)
    (h : f.trans j.toHom = i.toHom.trans g) (v : c.NodeAll n) :
    j.back (g.nodeAll v) = f.nodeAll (i.back v) := by
  apply j.nodeAll.injective
  rw [j.nodeAll_back, node_node, h, ← node_node, i.nodeAll_back]

theorem node_detached {p : Pack palette}
    {f : Face a b p} {g : Face c d p} {j : b.Hom d}
    (h : f.rest.trans j.pack = g.rest) (v : p.Node n) :
    j.nodeAll (f.detached v) = g.detached v := by
  rw [Face.detached_apply, Face.detached_apply, Config.Hom.nodeAll_viaNode, ← h,
    Pack.Hom.trans_node]
  rfl

end

theorem iso_ext {b : EngineBase} {X Y : b.P.External} {f g : X ≅ₓ Y}
    (h : f.hom = g.hom) : f = g :=
  Iso.ext fun i => Obj.Iso.ext_hom (congrArg (·.fin i) h)

open Scene
variable {G : PhaseGroup} {D : Deck G} (A : Actual D) [A.Genuine]

theorem rename_refl (c : Cfg) :
    A.engine.rename (.refl c) = .refl _ := by
  refine iso_ext ((A.tracks_rename _).eq (.id _) (fun _ r => funext fun v => congrArg r ?_))
  apply (Config.Iso.refl c).nodeAll.injective
  rw [Config.Iso.nodeAll_back]
  change v = c.id.nodeAll v
  rw [Config.Hom.id_nodeAll]
  rfl

theorem rename_trans {c d z : Cfg} (f : c.Iso d) (g : d.Iso z) :
    A.engine.rename (f.trans g) = (A.engine.rename f).trans (A.engine.rename g) := by
  refine iso_ext ((A.tracks_rename _).eq
    ((A.tracks_rename f).trans (A.tracks_rename g))
    (fun _ r => funext fun v => congrArg r ?_))
  apply (f.trans g).nodeAll.injective
  rw [Config.Iso.nodeAll_back]
  change v = (f.toHom.trans g.toHom).nodeAll _
  rw [← node_node, f.nodeAll_back, g.nodeAll_back]

theorem split_flip {c d z : Cfg} (f : Block c d z) :
    A.engine.split f.flip = (A.engine.split f).trans (braid _ _) :=
  iso_ext ((A.tracks_split _).eq
    ((A.tracks_split f).trans (.braid _ _)) (fun _ _ => rfl))

theorem split_rename {c d z c' d' z' : Cfg}
    (f : Block c d z) (g : Block c' d' z')
    (i : c.Iso c') (j : d.Iso d') (k : z.Iso z')
    (h : f.toHom.trans j.toHom = i.toHom.trans g.toHom)
    (h' : f.rest.trans j.toHom = k.toHom.trans g.rest) :
    (A.engine.rename j).trans (A.engine.split g) =
      (A.engine.split f).trans ((A.engine.rename i).tens (A.engine.rename k)) :=
  iso_ext <| Tracks.eq
    ((A.tracks_rename j).trans (A.tracks_split g))
    ((A.tracks_split f).trans ((A.tracks_rename i).tens (A.tracks_rename k)))
    (fun _ r => Prod.ext
      (funext fun v => congrArg r (node_back i j h v))
      (funext fun v => congrArg r (node_back k j h' v)))

theorem split_nil_left {c d : Cfg}
    (f : Block (.blank palette .empty) d c)
    (i : c.Iso d) (h : f.rest = i.toHom) :
    (((A.engine.rename i).trans (A.engine.split f)).trans (A.engine.nil.tens (.refl _))) =
      (unitLeft _).symm := by
  refine iso_ext <| Tracks.eq
    (((A.tracks_rename i).trans (A.tracks_split f)).trans (A.tracks_nil.tens (.id _)))
    (.unitLeft_symm _) (fun _ r => Prod.ext rfl (funext fun v => congrArg r ?_))
  rw [h, i.back_nodeAll]

theorem split_nil_right {c d : Cfg}
    (f : Block c d (.blank palette .empty))
    (i : c.Iso d) (h : f.toHom = i.toHom) :
    (((A.engine.rename i).trans (A.engine.split f)).trans ((Iso.refl _).tens A.engine.nil)) =
      (unitRight _).symm := by
  refine iso_ext <| Tracks.eq
    (((A.tracks_rename i).trans (A.tracks_split f)).trans
      ((Tracks.id _).tens A.tracks_nil))
    (.unitRight_symm _) (fun _ r => Prod.ext (funext fun v => congrArg r ?_) rfl)
  rw [h, i.back_nodeAll]

theorem split_assoc {a b c ab bc abc : Cfg}
    (f : Block a ab b) (g : Block ab abc c)
    (f' : Block b bc c) (g' : Block a abc bc)
    (ha : f.toHom.trans g.toHom = g'.toHom)
    (hb : f.rest.trans g.toHom = f'.toHom.trans g'.rest)
    (hc : g.rest = f'.rest.trans g'.rest) :
    ((A.engine.split g).trans ((A.engine.split f).tens (.refl _))).trans (assoc _ _ _) =
      (A.engine.split g').trans ((Iso.refl _).tens (A.engine.split f')) := by
  refine iso_ext <| Tracks.eq
    (((A.tracks_split g).trans ((A.tracks_split f).tens (.id _))).trans (.assoc _ _ _))
    ((A.tracks_split g').trans ((Tracks.id _).tens (A.tracks_split f')))
    (fun _ r => Prod.ext (funext fun v => congrArg r ?_)
      (Prod.ext (funext fun v => congrArg r ?_) (funext fun v => congrArg r ?_)))
  · rw [node_node, ha]
  · rw [node_node, node_node, hb]
  · rw [node_node, hc]

theorem π_refl {p : Pack palette} (x : Exit p) : A.engine.π (le_refl x) = (A.engine.out x).id :=
  (A.tracks_π _).eq (.id _) (fun _ _ => rfl)

theorem π_comp {p : Pack palette} {x y z : Exit p} (h : x ≤ y) (g : y ≤ z) :
    A.engine.π h ∘ₓ A.engine.π g = A.engine.π (h.trans g) :=
  ((A.tracks_π g).trans (A.tracks_π h)).eq (A.tracks_π _) (fun _ _ => rfl)

theorem π_exit {c d : Cfg} {p : Pack palette}
    (f : Face c d p) {x y : Exit p} (h : x ≤ y) :
    (A.engine.sec c).id ⊗ₕₓ A.engine.π h ∘ₓ A.engine.exit f y = A.engine.exit f x :=
  ((A.tracks_exit f y).trans ((Tracks.id _).tens (A.tracks_π h))).eq
    (A.tracks_exit f x) (fun _ _ => rfl)

theorem π_fin_surj {p : Pack palette} {x y : Exit p} (h : x ≤ y) (i : Ind) :
    Surjective ((A.engine.π h).fin i) := by
  intro z
  obtain ⟨w,rfl⟩ := A.take_surjective x i z
  exact ⟨_, DFunLike.congr_fun (A.π_take h i) w⟩

theorem π_lim_surj {p : Pack palette} {x y : Exit p} (h : x ≤ y) :
    Surjective (A.engine.π h).lim :=
  (A.engine.π h).link.surjective (A.π_fin_surj h)

theorem exit_square {a b c d : Cfg} {p q : Pack palette}
    {f : Face a b p} {f' : Face c d p} {g : Face a c q} {g' : Face b d q}
    (s : f.Square f' g g') (x : Exit p) (y : Exit q) :
    A.engine.exit f x ⊗ₕₓ (A.engine.out y).id ∘ₓ A.engine.exit g' y =
      (rightComm _ _ _).hom ∘ₓ A.engine.exit g y ⊗ₕₓ (A.engine.out x).id ∘ₓ A.engine.exit f' x := by
  refine Tracks.eq
    ((A.tracks_exit g' y).trans ((A.tracks_exit f x).tens (.id _)))
    (((A.tracks_exit f' x).trans ((A.tracks_exit g y).tens (.id _))).trans
      (.rightComm _ _ _))
    (fun _ r => Prod.ext (Prod.ext (funext fun v => congrArg r ?_)
      (funext fun v => congrArg r ?_)) (funext fun v => congrArg r ?_))
  · rw [node_node, node_node, s.comm]
  · exact node_detached s.rest v
  · exact (node_detached s.cross v).symm

theorem exit_blockSquare {a b c d z : Cfg} {p : Pack palette}
    {f : Face a b p} {f' : Face c d p} {g : Block a c z} {g' : Block b d z}
    (s : f.BlockSquare f' g g') (x : Exit p) :
    (A.engine.split g).hom ⊗ₕₓ (A.engine.out x).id ∘ₓ A.engine.exit f' x =
      (rightComm _ _ _).hom ∘ₓ A.engine.exit f x ⊗ₕₓ (A.engine.sec z).id ∘ₓ
        (A.engine.split g').hom := by
  refine Tracks.eq
    ((A.tracks_exit f' x).trans ((A.tracks_split g).tens (.id _)))
    (((A.tracks_split g').trans ((A.tracks_exit f x).tens (.id _))).trans
      (.rightComm _ _ _))
    (fun _ r => Prod.ext (Prod.ext (funext fun v => congrArg r ?_)
      (funext fun v => congrArg r ?_)) (funext fun v => congrArg r ?_))
  · rw [node_node, node_node, s.comm]
  · rw [node_node, s.cross]
  · exact (node_detached s.rest v).symm

theorem exit_rename {a b c d : Cfg} {p : Pack palette}
    {f : Face a b p} {g : Face c d p}
    (i : a.Iso c) (j : b.Iso d) (s : f.Sq g i.toHom j.toHom) (x : Exit p) :
    A.engine.exit g x ∘ₓ (A.engine.rename j).hom =
      (A.engine.rename i).hom ⊗ₕₓ (A.engine.out x).id ∘ₓ A.engine.exit f x := by
  refine Tracks.eq
    ((A.tracks_rename j).trans (A.tracks_exit g x))
    ((A.tracks_exit f x).trans ((A.tracks_rename i).tens (.id _)))
    (fun _ r => Prod.ext (funext fun v => congrArg r (node_back i j s.comm v))
      (funext fun v => congrArg r ?_))
  apply j.nodeAll.injective
  rw [j.nodeAll_back]
  exact (node_detached s.rest v).symm

theorem out_unit {p : Pack palette} [IsEmpty p.aux.ix] [IsEmpty p.ord.ix] (x : Exit p) :
    ∃ u : A.engine.out x ≅ₓ A.engine.P.unit,
    ∀ {c d : Cfg} (f : Face c d p) (i : c.Iso d), f.toHom = i.toHom →
      (unitRight _).hom ∘ₓ (A.engine.sec c).id ⊗ₕₓ u.hom ∘ₓ A.engine.exit f x =
        (A.engine.rename i).symm.hom := by
  obtain ⟨u,hu⟩ := A.tracks_out_unit x
  refine ⟨u, fun f i h => Tracks.eq
    (((A.tracks_exit f x).trans ((Tracks.id _).tens hu)).trans (.unitRight _))
    (A.tracks_rename_symm i) (fun _ r => funext fun v => congrArg r ?_)⟩
  rw [h]

theorem out_reindex {p q : Pack palette} {i : p.Hom q}
    (hi : i.Bij) {x : Exit p} {y : Exit q} (h : y.res i = x) :
    ∃ u : A.engine.out x ≅ₓ A.engine.out y,
    ∀ {c d : Cfg} {f : Face c d p} {g : Face c d q},
      f.toHom = g.toHom → f.rest = i.trans g.rest →
      (A.engine.sec c).id ⊗ₕₓ u.hom ∘ₓ A.engine.exit f x = A.engine.exit g y := by
  let e (k : Ind) : q.Node (spanN k) ≃ p.Node (spanN k) :=
    (Equiv.ofBijective i.node ⟨i.node.injective, hi.node _⟩).symm
  have he (k : Ind) (v) : i.node (e k v) = v := (e k).symm_apply_apply v
  obtain ⟨u,hu⟩ := A.tracks_out_reorder (x := x) (y := y) e
    (fun k v => by rw [← i.width_node, he]) (fun k v => by rw [← h, ← y.portion_node, he])
  refine ⟨u, fun {_ _ f g} h₁ h₂ => Tracks.eq
    ((A.tracks_exit f x).trans ((Tracks.id _).tens hu))
    (A.tracks_exit g y)
    (fun k r => Prod.ext (funext fun v => congrArg r ?_) (funext fun v => congrArg r ?_))⟩
  · rw [h₁]
  · simp [Face.detached_apply, h₂, he]

theorem out_split {p q r : Pack palette} {i : p.Hom r} {j : q.Hom r}
    (s : Pack.Partitioned i j) {x : Exit p} {y : Exit q} {z : Exit r}
    (hx : z.res i = x) (hy : z.res j = y) :
    ∃ u : A.engine.out z ≅ₓ A.engine.out x ⊗ₓ A.engine.out y,
    ∀ {a b c : Cfg} {f : Face a b p} {g : Face b c q} {h : Face a c r},
      f.Composite g h i j →
      (A.engine.sec a).id ⊗ₕₓ u.hom ∘ₓ A.engine.exit h z =
        (assoc _ _ _).hom ∘ₓ A.engine.exit f x ⊗ₕₓ (A.engine.out y).id ∘ₓ A.engine.exit g y := by
  obtain ⟨u,hu⟩ := A.tracks_out_split s hx hy
  refine ⟨u, fun {_ _ _ f g h} t => Tracks.eq
    ((A.tracks_exit h z).trans ((Tracks.id _).tens hu))
    (((A.tracks_exit g y).trans ((A.tracks_exit f x).tens (.id _))).trans
      (.assoc _ _ _))
    (fun _ L => Prod.ext (funext fun v => congrArg L ?_)
      (Prod.ext (funext fun v => congrArg L ?_) (funext fun v => congrArg L ?_)))⟩
  · rw [node_node, t.comm]
  · rw [Face.detached_apply, Face.detached_apply, Config.Hom.nodeAll_viaNode]
    apply congrArg
    simpa only [Pack.Hom.trans_node, Embedding.trans_apply] using
      congrArg (fun l => Pack.Hom.node l v) t.left.symm
  · simp [Face.detached_apply, t.right]

variable [A.player.Full] [C09.ArenaAPI]

theorem coherent : A.engine.Coherent where
  rename_refl := A.rename_refl
  rename_trans := A.rename_trans
  split_flip := A.split_flip
  split_rename := A.split_rename
  split_nil_left := A.split_nil_left
  split_nil_right := A.split_nil_right
  split_assoc := A.split_assoc
  π_refl := A.π_refl
  π_comp := A.π_comp
  π_exit := A.π_exit
  π_fin_surj := A.π_fin_surj
  π_lim_surj := A.π_lim_surj
  exit_square := A.exit_square
  exit_blockSquare := A.exit_blockSquare
  exit_rename := A.exit_rename
  out_unit := A.out_unit
  out_reindex := A.out_reindex
  out_split := A.out_split
  full_fin_inj := A.full_fin_inj
  full_lim_inj := A.full_lim_inj
  out_fin_vol_le := A.out_fin_vol_le
  out_lim_vol_le := A.out_lim_vol_le
  out_fin_vol := A.out_fin_vol
  out_lim_vol := A.out_lim_vol
  out_small := A.out_small

public theorem full_of_genuine : A.Full where
  toGenuine := inferInstance
  playerFull := inferInstance
  engineGood := { toCoherent := A.coherent, toRanks := A.ranks }

end OAI.NumberTheory.BSD.C10.Actual

namespace OAI.NumberTheory.BSD.C10

public theorem actualAPI [C09.ArenaAPI] [C09.SectionAPI] : ActualAPI where
  realize s hs := by
    obtain ⟨rep,h⟩ := s.exists_genuine
    have : (Actual.mk s rep).player.Full := hs
    exact ⟨rep, Actual.full_of_genuine _⟩

end OAI.NumberTheory.BSD.C10
