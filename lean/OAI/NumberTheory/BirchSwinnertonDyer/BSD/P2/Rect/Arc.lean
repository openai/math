module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect.Split
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect.Tile

/-!
Consequences of the binary and full-slot rules in one variable.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P2.Rect

open Arc
variable {C : Type*} [Category* C] [Preadditive C]

open Category
-- uniformity of group assumptions

variable {P W : Type*}
  [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
  [AddCommGroup W] [Lattice W] [IsOrderedAddMonoid W] [Mass P W]
  {o : W}
  {a b c d : P}

variable {D : Type*} [Category* D] [Preadditive D] (F : C ⥤ D) [F.Additive]

namespace Binary

variable {V : P ⥤ C} (hV : Binary o V)
include hV

omit hV in
theorem post
    {P W : Type*} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    [AddCommGroup W] [Lattice W] [IsOrderedAddMonoid W] [Mass P W] {o : W}
    {D : Type*} [Category* D] [Preadditive D] (F : C ⥤ D) [F.Additive]
    {V : P ⥤ C} (hV : Binary o V) : Binary o (V ⋙ F) where
  zero a w := F.map_isZero (hV.zero a w)
  duo t w := (hV.duo t w).map F
  same h w := by
    change IsIso (F.map (V.go h))
    have := hV.same h w
    infer_instance

omit hV in
theorem of_iso
    {P W : Type*} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    [AddCommGroup W] [Lattice W] [IsOrderedAddMonoid W] [Mass P W] {o : W}
    {V : P ⥤ C} (hV : Binary o V) {V' : P ⥤ C} (e : V' ≅ V) : Binary o V' where
  zero a w := (hV.zero a w).of_iso (e.app a)
  duo t w := (hV.duo t w).of_iso (e.hom.app _) (e.hom.app _) (e.hom.app _)
    (e.hom.go_naturality _) (e.hom.go_naturality _)
  same h w := iso_square (by infer_instance) (by infer_instance) (hV.same h w)
    (e.hom.go_naturality _)

theorem split [Flexible P] (h : a ≤ b) : IsSplitMono (V.go h) := by
  obtain ⟨c,hc,w⟩ := exists_cap o a
  have iso := hV.same hc (by rw [w,posPart_eq_self.mpr (posPart_nonneg _)])
  obtain ⟨_,_,t,q⟩ := critical_tile (show c ≤ b ⊔ c from le_sup_right) (by rw [w]; exact posPart_nonneg _)
  have := (hV.duo t.flip q).split
  apply splitMono_left _ (V.go (show b ≤ b ⊔ c from le_sup_left))
  rw [V.go_go,V.go_via _ hc t.cd]
  infer_instance

end Binary

theorem Binary.of_linear {W : Type*} [AddCommGroup W] [LinearOrder W]
    [IsOrderedAddMonoid W] [Mass P W] [Flexible P] {o : W} {V : P ⥤ C}
    (zero : ∀ a, mass a + o ≤ 0 → IsZero (V.obj a))
    (duo : ∀ {a b c d} (t : Tile a b c d), mass a + o = 0 → Duo (V.go t.bd) (V.go t.cd)) :
    Binary o V :=
  ⟨zero,duo,by
    intro a b h hw
    rcases le_total (mass a + o) 0 with w|w
    · exact (zero a w).isIso
        (zero b (posPart_eq_zero.mp (hw.symm.trans (posPart_eq_zero.mpr w)))) _
    · obtain ⟨r,s,t,q⟩ := critical_tile h w
      apply (duo t.flip q).isIso
      rw [posPart_eq_self.mpr w,posPart_eq_self.mpr (width_mp w h)] at hw
      apply zero
      have k := congrArg mass t.diff
      rw [gain o,gain o,q,sub_zero,hw,sub_self] at k
      exact k.ge⟩

namespace Arced
variable {V : Arc P ⥤ C} (hV : Arced o V)
include hV

omit hV in
theorem post
    {P W : Type*} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    [AddCommGroup W] [Lattice W] [IsOrderedAddMonoid W] [Mass P W] {o : W}
    {D : Type*} [Category* D] [Preadditive D] (F : C ⥤ D) [F.Additive]
    {V : Arc P ⥤ C} (hV : Arced o V) : Arced o (V ⋙ F) where
  null b a := show F.map (V.go _) = 0 by rw [hV.null,F.map_zero]
  slot_zero h w := F.map_isZero (hV.slot_zero h w)
  excision t := by
    change IsIso (F.map (V.go t.shift)); have := hV.excision t; infer_instance
  crit_eval h w := by
    change IsIso (F.map (V.go (evalLE h))); have := hV.crit_eval h w; infer_instance
  crit_conn h w := by
    change IsIso (F.map (V.go (connLE h))); have := hV.crit_conn h w; infer_instance
  ses_slot h g := (hV.ses_slot h g).map F

omit hV in
theorem of_iso
    {P W : Type*} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    [AddCommGroup W] [Lattice W] [IsOrderedAddMonoid W] [Mass P W] {o : W}
    {V : Arc P ⥤ C} (hV : Arced o V) {V' : Arc P ⥤ C} (e : V' ≅ V) : Arced o V' where
  null b a := by
    rw [← cancel_mono (e.hom.app _),e.hom.go_naturality,hV.null,comp_zero,zero_comp]
  slot_zero h w := (hV.slot_zero h w).of_iso (e.app _)
  excision t := iso_square (by infer_instance) (by infer_instance) (hV.excision t)
    (e.hom.go_naturality _)
  crit_eval h w := iso_square (by infer_instance) (by infer_instance) (hV.crit_eval h w)
    (e.hom.go_naturality _)
  crit_conn h w := iso_square (by infer_instance) (by infer_instance) (hV.crit_conn h w)
    (e.hom.go_naturality _)
  ses_slot h g := (hV.ses_slot h g).of_iso (e.hom.app _) (e.hom.app _) (e.hom.app _)
    (e.hom.go_naturality _) (e.hom.go_naturality _)

omit hV in
theorem diag
    {P W : Type*} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    [AddCommGroup W] [Lattice W] [IsOrderedAddMonoid W] [Mass P W] {o : W}
    {V : Arc P ⥤ C} (hV : Arced o V) (a : P) : IsZero (V.obj (slot a a le_rfl)) :=
  hV.slot_zero _ (by simp)

theorem via_diag {x y : Arc P} {a : P} (l : x ≤ slot a a le_rfl) (r : slot a a le_rfl ≤ y) :
    V.go (l.trans r) = 0 := by
  rw [V.go_via _ l r, (hV.diag a).eq_of_src (V.go r) 0,comp_zero]

theorem eval_zero (h : a ≤ b) :
    V.go ((secLE h).trans (evalLE h)) = 0 :=
  hV.via_diag (evalLE le_rfl) (incLE le_rfl h)

theorem conn_zero (h : a ≤ b) :
    V.go ((connLE h).trans (obsLE h)) = 0 :=
  hV.via_diag (dropLE h le_rfl) (connLE le_rfl)

theorem sec_zero (w : mass a + o ≤ 0) : IsZero (V.obj (sec a)) := by
  have e := hV.crit_eval (le_refl a) (by simp [posPart_eq_zero.mpr w])
  exact (hV.diag a).of_iso (asIso (V.go (evalLE le_rfl)))

theorem obs_zero (w : 0 ≤ mass a + o) : IsZero (V.obj (obs a)) := by
  have e := hV.crit_conn (le_refl a) (by simp [negPart_eq_zero.mpr w])
  exact (hV.diag a).of_iso (asIso (V.go (connLE le_rfl))).symm

theorem eval_iso (h : a ≤ b) (w : mass a + o = 0) : IsIso (V.go (evalLE h)) :=
  hV.crit_eval h (by rw [gain o,w,sub_zero,posPart_eq_self.mpr (width_mp w.ge h)])

theorem conn_iso (h : a ≤ b) (w : mass b + o = 0) : IsIso (V.go (connLE h)) :=
  hV.crit_conn h (cap_iff.mpr (by
    rw [w,posPart_eq_zero.mpr ((width_mono o h).trans w.le)]))

theorem rep_iso (R : RepSlot o a b) : IsIso (V.go R.arrow) := by
  rw [V.go_via _ (evalLE R.fromRep.ab) R.fromRep.shift]
  exact iso_comp (hV.eval_iso R.fromRep.ab R.critical) (hV.excision R.fromRep)

omit hV in
/-- Support dissection into two pieces. -/
theorem duo
    {P W : Type*} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    [AddCommGroup W] [Lattice W] [IsOrderedAddMonoid W] [Mass P W] {o : W}
    {a b c d : P} {V : Arc P ⥤ C} (hV : Arced o V) (t : Tile a b c d) :
    Duo (V.go (incLE t.ab t.bd)) (V.go (incLE t.ac t.cd)) :=
  (hV.ses_slot _ _).duo _ (by rw [V.go_go]; exact hV.excision t.flip)

variable [Flexible P]

theorem ses_eval (h : a ≤ b) (w : 0 ≤ mass a + o) :
    Ses (V.go (secLE h)) (V.go (evalLE h)) := by
  obtain ⟨c,l,p⟩ := exists_zero_below w
  have := hV.eval_iso l p
  have := hV.eval_iso (l.trans h) p
  exact (hV.ses_slot l h).of_iso (V.go (evalLE l)) (V.go (evalLE (l.trans h))) (𝟙 _)
    (by simp) (by simp)

theorem ses_conn (h : a ≤ b) (w : mass b + o ≤ 0) :
    Ses (V.go (connLE h)) (V.go (obsLE h)) := by
  obtain ⟨c,l,p⟩ := exists_cap o b
  rw [posPart_eq_zero.mpr w] at p
  have := hV.conn_iso l p
  have := hV.conn_iso (h.trans l) p
  exact (hV.ses_slot h l).of_iso' (𝟙 _) (V.go (connLE (h.trans l))) (V.go (connLE l))
    (by simp) (by simp)

omit [Flexible P] in
/-- Projection to the slot realizes the binary projection. -/
theorem sec_duo [Flexible P] (t : Tile a b c d) (w : mass a + o = 0) :
    Duo (V.go (secLE t.bd)) (V.go (secLE t.cd)) := by
  have := hV.eval_iso t.ab w
  have := hV.eval_iso t.ac w
  have := hV.eval_iso t.ad w
  exact (hV.duo t).of_iso (V.go (evalLE t.ab)) (V.go (evalLE t.ac)) (V.go (evalLE t.ad))
    (by simp) (by simp)

theorem sec_same (h : a ≤ b) (w : (mass a + o)⁺ = (mass b + o)⁺) :
    IsIso (V.go (secLE h)) := by
  obtain ⟨p,g,m⟩ := fresh (sub_nonneg.mpr h) (posPart_nonneg (mass a + o))
  have t := g.tile_sub.flip
  apply iso_square (hV.crit_eval t.ab (by simpa))
    (hV.crit_eval t.cd (by rw [← w]; simpa)) (hV.excision t)
  simp

theorem binary : Binary o (secs P ⋙ V) where
  zero _ := hV.sec_zero
  duo := hV.sec_duo
  same := hV.sec_same

theorem sec_split (h : a ≤ b) : IsSplitMono (V.go (secLE h)) :=
  hV.binary.split h

variable [Fine P]

omit [Flexible P] [Fine P] in
theorem ses_mid [Flexible P] [Fine P] (h : a ≤ b) (wa : mass a + o ≤ 0) (wb : 0 ≤ mass b + o) :
    Ses (V.go (evalLE h)) (V.go (connLE h)) := by
  obtain ⟨c,l,r,w⟩ := cut_width h wa wb
  have s := (hV.ses_slot l r).duo (V.go (evalLE h)) (by
    rw [V.go_go]
    exact hV.eval_iso r w)
  exact s.symm.ses_of_iso _ (by rw [V.go_go]; exact hV.null ..)
    (by rw [V.go_go]; exact hV.conn_iso l w)

omit [Flexible P] [Fine P] in
theorem conn_split [Flexible P] [Fine P] (h : a ≤ b) (w : 0 ≤ mass b + o) :
    IsSplitEpi (V.go (connLE h)) := by
  obtain ⟨c,l,r,g⟩ := cut_width h (le_posPart (mass a + o))
    (sup_le (width_mono _ h) w)
  apply splitEpi_right (V.go (incLE l r))
  rw [V.go_go]; have := hV.crit_conn l (cap_iff.mpr g)
  infer_instance

omit [Flexible P] [Fine P] in
theorem eval_split [Flexible P] [Fine P] (h : a ≤ b) (w : mass a + o ≤ 0) :
    IsSplitMono (V.go (evalLE h)) := by
  have g : -(mass b + o)⁻ = (mass b + o) ⊓ 0 := by
    change -(-(mass b + o) ⊔ 0) = _
    rw [neg_sup,neg_neg,neg_zero]
  obtain ⟨c,l,r,k⟩ := cut_width h (le_inf (width_mono o h) w) inf_le_left
  apply splitMono_left _ (V.go (dropLE l r))
  rw [V.go_go]; have := hV.crit_eval r (cap_iff'.mpr (k.trans g.symm))
  infer_instance

/-- At nonnegative top width the obstruction is a split cokernel. -/
theorem conn_cokernel (h : a ≤ b) (w : 0 ≤ mass b + o) :
    ∃ u v, u ≫ V.go (evalLE h) + V.go (connLE h) ≫ v = 𝟙 _ := by
  obtain ⟨c,l,r,g⟩ := cut_width h (le_posPart (mass a + o)) (sup_le (width_mono _ h) w)
  have := (hV.ses_eval r (g.symm ▸ posPart_nonneg _)).splitEpi
  have := hV.crit_conn l (cap_iff.mpr g)
  have d := (hV.ses_slot l r).duo (section_ (V.go (evalLE r)) ≫ V.go (evalLE h))
    (by rw [assoc, V.go_go, IsSplitEpi.id]; infer_instance)
  refine ⟨V.go (dropLE l r) ≫ section_ (V.go (evalLE r)), inv (V.go (connLE l)) ≫ V.go (incLE l r), d.desc_ext ?_ ?_⟩
  · simp only [Preadditive.comp_add,assoc]
    rw [reassoc_of% (hV.ses_slot l r).zero,V.go_go_assoc,IsIso.hom_inv_id_assoc]
    simp
  · simp only [Preadditive.comp_add,assoc]
    rw [V.go_go_assoc, IsSplitEpi.id_assoc,V.go_go_assoc, hV.null]
    simp

theorem conn_desc (h : a ≤ b) (w : 0 ≤ mass b + o)
    {T : C} (f : V.obj (slot a b h) ⟶ T) (hf : V.go (evalLE h) ≫ f = 0) :
    ∃ g, V.go (connLE h) ≫ g = f := by
  obtain ⟨u,v,e⟩ := hV.conn_cokernel h w
  exact ⟨v ≫ f, by simpa [hf] using congrArg (· ≫ f) e⟩

end Arced

theorem Calibrated.post {C : Type*} [Category* C] [Preadditive C]
    {P W : Type*} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    [AddCommGroup W] [Lattice W] [IsOrderedAddMonoid W] [Mass P W] {o : W}
    {D : Type*} [Category* D] [Preadditive D] (F : C ⥤ D) [F.Additive]
    {z : Zoom P o} {V : Arc P ⥤ C} (hV : Calibrated z V) :
    Calibrated z (V ⋙ F) where
  slot_eq h := by
    obtain ⟨e,k⟩ := hV.slot_eq h
    exact ⟨congrArg F.obj e,show F.map (V.go _) = _ by rw [k,F.map_comp,eqToHom_map]; rfl⟩
  obs_eq a := by
    obtain ⟨e,k⟩ := hV.obs_eq a
    exact ⟨congrArg F.obj e,show F.map (V.go _) = _ by rw [k,eqToHom_map]⟩

end BSD.P2.Rect

end OAI.NumberTheory.BirchSwinnertonDyer
