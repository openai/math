module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PMatRepr
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.FrameGrid
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.SplitMV
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Descend
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.ModelRig

/-! The two-topping pushout after tagging. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Double.CoverM

open _root_.CategoryTheory CategoryTheory Limits SharedCat P2 QSlot

section
variable {C : Type*} [Category* C] [Abelian C]
variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]

variable {ps qs : List (Cut T)}

lemma res_map {X Y : T ⥤ C} (f : X ⟶ Y) (hx : Restr X ps qs) (hy : Restr Y ps qs) :
    res X ps qs hx ≫ map qs f = map ps f ≫ res Y ps qs hy := by
  rw [← cancel_epi (π X ps),π_res_assoc,π_map,π_map_assoc,π_res]

lemma map_iso {X Y : T ⥤ C} {f : X ⟶ Y} (hx : Restr X ps qs) (hy : Restr Y ps qs)
    (iso : IsIso (map ps f)) : IsIso (map qs f) := by
  have e : (absorbIso hx).hom ≫ map qs f = map qs (map ps f) ≫ (absorbIso hy).hom := by
    rw [← cancel_epi (π (QSlot X ps) qs),π_absorbIso_hom_assoc,res_map _ hx hy,π_map_assoc,
      π_absorbIso_hom]
  have : IsIso (map qs (map ps f)) := (mapIso qs (asIso (map ps f))).isIso_hom
  rw [← isIso_comp_left_iff ((absorbIso hx).hom),e]
  infer_instance

variable {I : Type} [Finite I]

abbrev gridMap {X Y : Sh I T C} (f : X ⟶ Y) (ps : List (Cut T)) (d : T) :=
  (Γmap (QSlot.map ps f)).app d

lemma grid_square {X Y : Sh I T C} (f : X ⟶ Y) (h : ps ⊆ qs) (d) :
    gridRes X d ps qs h ≫ gridMap f qs d =
    gridMap f ps d ≫ gridRes Y d ps qs h := by
  rw [gridRes,gridRes,gridMap,gridMap,← NatTrans.comp_app,← NatTrans.comp_app,
    ← Γmap_comp,← Γmap_comp,res_map _ _ (killed_of_subset _ h)]

lemma grid_iso {X Y : Sh I T C} {f : X ⟶ Y} (iso : IsIso (map ps f)) (d : T) :
    IsIso (gridMap f ps d) := by unfold gridMap; infer_instance

end

section
variable {C : Type*} [Category* C] [Abelian C]

@[reassoc] lemma π_cok {U U' V V' : C} {a : U ⟶ U'} {b : V ⟶ V'} {f : U ⟶ V} {g : U' ⟶ V'}
    (w : a ≫ g = f ≫ b) :
    cokernel.π a ≫ cokernel.map _ _ _ _ w = g ≫ cokernel.π b :=
  cokernel.π_desc ..

private lemma coker_exact
    {U U' V V' W W' : C} {a : U ⟶ U'} {b : V ⟶ V'} {c : W ⟶ W'}
    {f : U ⟶ V} {g : U' ⟶ V'} {p : V ⟶ W} {q : V' ⟶ W'}
    (h : IsSES f p) (k : IsSES g q)
    (w : a ≫ g = f ≫ b) (v : b ≫ q = p ≫ c)
    (m : Mono (cokernel.map _ _ _ _ w)) :
    IsSES (cokernel.map _ _ _ _ w) (cokernel.map _ _ _ _ v) := by
  have := h.epi
  have := k.epi
  have := epi_of_epi_fac (π_cok v)
  have z : cokernel.map _ _ _ _ w ≫ cokernel.map _ _ _ _ v = 0 := by
    rw [← cancel_epi (cokernel.π a), π_cok_assoc, π_cok, k.zero_assoc, zero_comp, comp_zero]
  refine ⟨.of_isCokernel z (CokernelCofork.IsColimit.ofπ' _ _ ?_), m, this⟩
  intro A f hf
  let e := k.desc (cokernel.π b ≫ f) (by
    rw [← π_cok_assoc w, hf, comp_zero])
  have eq : q ≫ e = _ := k.g_desc ..
  have hz : c ≫ e = 0 := by
    rw [← cancel_epi p, ← Category.assoc, ← v, Category.assoc, eq, cokernel.condition_assoc,
      zero_comp, comp_zero]
  exact ⟨cokernel.desc c e hz, by rw [← cancel_epi (cokernel.π b), π_cok_assoc, cokernel.π_desc, eq]⟩

end

section
variable {P T : Type*} {I : Type} [Category* P] [Preadditive P]
variable [Finite I] [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {X Y : Sh I T (Obj P)} (f : X ⟶ Y) {ps qs : List (Cut T)} {p q : Cut T} {a b c d : T}

abbrev port (f : X ⟶ Y) (ps : List (Cut T)) (le : a ≤ b) :
    cokernel (gridMap f ps a) ⟶ cokernel (gridMap f ps b) :=
  cokernel.map _ _ _ _ ((Γmap (map ps f)).naturality (homOfLE le)).symm

abbrev stall (f : X ⟶ Y) (h : ps ⊆ qs) (d : T) :
    cokernel (gridMap f ps d) ⟶ cokernel (gridMap f qs d) :=
  cokernel.map _ _ _ _ (grid_square f h d).symm

private lemma port_comp (ps) (h : a ≤ b) (k : b ≤ c) :
    port f ps h ≫ port f ps k = port f ps (h.trans k) := by
  unfold port
  rw [← cancel_epi (cokernel.π (gridMap f ps a)), π_cok_assoc, π_cok, π_cok,
    ← Category.assoc, ← Functor.map_comp]
  rfl

private lemma stall_sq (le : a ≤ b) (h : ps ⊆ qs) :
    stall f h a ≫ port f qs le = port f ps le ≫ stall f h b := by
  unfold port stall
  rw [← cancel_epi (cokernel.π (gridMap f ps a)), π_cok_assoc, π_cok, π_cok_assoc, π_cok]
  unfold gridRes
  rw [NatTrans.naturality_assoc]

variable [LinearOrder I]

private lemma contact_ses (le : a ≤ b) (e : b - q.val = a)
    (rx : Reg (QSlot X ps) q) (cx : Concentrated (QSlot X ps) a) :
    IsSES ((Γ (QSlot X ps)).map (homOfLE le)) (gridRes X b ps (q::ps) (by simp)) := by
  subst a
  rw [gridRes_cons]
  exact rx.ses_sections cx

private lemma stall_ses (le : a ≤ b) (e : b - q.val = a)
    (rx : Reg (QSlot X ps) q) (ry : Reg (QSlot Y ps) q)
    (cx : Concentrated (QSlot X ps) a) (cy : Concentrated (QSlot Y ps) a)
    (m : Mono (port f ps le)) :
    IsSES (port f ps le) (stall f (show ps ⊆ q::ps by simp) b) :=
  coker_exact (contact_ses le e rx cx) (contact_ses le e ry cy) _ _ m

variable {W : Type} [AddCommGroup W] [PartialOrder W] [IsOrderedAddMonoid W] [IsDirectedOrder W]
  {r : RayData I W T}
variable [HasFiniteBiproducts P] [IsIdempotentComplete P]

/-- Cokernel on the step, unchanged across q on the ps-slot when
the step is invertible on q :: ps. -/
lemma seam_pushout (hx : IsPMat r X)
    (le : a ≤ b) (e : b - q.val = a)
    (rx : Regular X (q::ps)) (ry : Regular Y (q::ps))
    (cx : Concentrated (QSlot X ps) a) (cy : Concentrated (QSlot Y ps) a)
    (dx : Concentrated (QSlot X ps) b)
    (iso : IsIso (map (q::ps) f)) :
    IsPushout (gridMap f ps a) ((Γ (QSlot X ps)).map (homOfLE le))
      ((Γ (QSlot Y ps)).map (homOfLE le)) (gridMap f ps b) := by
  have s := contact_ses le e rx.head cx
  have := s.mono
  have hx' := hx.qslot rx.tail
  have := grid_iso iso b
  exact (SplitMV.of_ses (asIso (gridMap f (q::ps) b)) s (contact_ses le e ry.head cy)
    ((Γmap (map ps f)).naturality (homOfLE le)) (grid_square ..)
    (Obj.splitMono (hx'.repr cx) (hx'.repr dx) _)).flip.isPushout

/-- The two-cut square with step cokernel taken at every corner.
Vertices a b c d on a row-major grid. Horizontal addition p,
vertical q; f invertible at full contact. -/
lemma dish (hx : IsPMat r X)
    (ab : a ≤ b) (ac : a ≤ c) (bd : b ≤ d) (cd : c ≤ d)
    (eb : b - p.val = a) (ed : d - p.val = c) (eq : d - q.val = b)
    (rx : Regular X [q,p]) (ry : Regular Y [q,p])
    (xa : Concentrated X a) (xb : Concentrated X b)
    (xc : Concentrated X c) (xd : Concentrated X d)
    (ya : Concentrated Y a) (yb : Concentrated Y b) (yc : Concentrated Y c)
    (iso : IsIso (map [q,p] f))
    (h : IsSplitMono (port f [] ab)) (k : Mono (port f [] cd)) :
    SplitMV (port f [] ab) (port f [] ac) (port f [] bd) (port f [] cd) := by
  have t := stall_ses f ab eb rx.tail.head ry.tail.head xa ya (by infer_instance)
  have s := stall_ses f cd ed rx.tail.head ry.tail.head xc yc k
  have cx := rx.tail.concentrated (d := b) (by simp [Corners.cons, Corners.nil, eb, xa, xb])
  have cy := ry.tail.concentrated (d := b) (by simp [Corners.cons, Corners.nil, eb, ya, yb])
  have dx := rx.tail.concentrated (d := d) (by simp [Corners.cons, Corners.nil, ed, xc, xd])
  have : IsIso (port f [p] bd) :=
    isIso_cokernel_map_of_isPushout (seam_pushout f hx bd eq rx ry cx cy dx iso)
  exact SplitMV.of_ses (asIso (port f [p] bd)) t s (by rw [port_comp, port_comp]) (stall_sq ..) h

end

variable {A C : Type*} [Category* A] [Category* C] [Preadditive A] [Preadditive C]
variable {F : A ⥤ C} [F.Additive] {X Y Z V : C}
variable {x : Rig F X} {y : Rig F Y} {z : Rig F Z} {v : Rig F V} {U : A}

/-- On a split Mayer–Vietoris corner, lift a sensed arrow by its restrictions. -/
lemma lift_of_corner
    {a : U ⟶ x.rep} {b : U ⟶ y.rep} {c : x.rep ⟶ z.rep} {d : y.rep ⟶ z.rep}
    {α : X ⟶ Z} {β : Y ⟶ Z} {p : Z ⟶ V}
    (h : SplitMV a b c d)
    (hα : x.ap z c = α) (hβ : y.ap z d = β)
    (hx : x.Lift v (α ≫ p)) (hy : y.Lift v (β ≫ p)) :
    z.Lift v p := by
  obtain ⟨k,l,e⟩ := h.span
  subst α β
  have e' := congrArg (z.ap z) e
  rw [Rig.ap_id, Rig.ap_add, Rig.ap_comp _ x, Rig.ap_comp _ y] at e'
  rw [← Category.id_comp p, ← e', Preadditive.add_comp, Category.assoc, Category.assoc]
  exact ((Rig.lift_ap ..).comp hx).add ((Rig.lift_ap ..).comp hy)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Double.CoverM
