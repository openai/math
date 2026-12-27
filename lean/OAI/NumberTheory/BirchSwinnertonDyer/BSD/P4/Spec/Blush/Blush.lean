module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Enter
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.PortalAccessor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Fever

/-!
# Heat integral bands on the arch deck
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P4.Spec.Blush

open Pin Wide P3.Raw P2 Common

variable {C : Context} (D E : Sheet C) (a : Wheel C (.laur arch))
  (A : Primary) (c : ℝ) (p : Nat.Primes) (n : ℕ)

abbrev pink (i : A.obj.ι) (t : rainbow) : flake p n ⟶ A.obj.floe p n :=
  Frost.column A.obj p n i ≫ (A.obj.ice p n).spin (sector t)⁻¹

lemma pink_lc (i) : IsLocallyConstant (pink A p n i) :=
  ((A.obj.ice p n).lc_spin.comp_continuous
    (continuous_subtype_val.comp ArchSector.toPlace.symm.continuous).inv).comp
    (Frost.column A.obj p n i ≫ ·)

@[reassoc] lemma enter_drawing :
    D.enter a A c p n ≫ (D.drawing a A c p n).hom = D.aurora a A.obj p n := by
  change (torch C arch).map (D.portal ..) ≫ _ = _
  rw [Sheet.portal_eq_gate, Sheet.gate_glass]

@[reassoc] lemma tint_enter (i) :
    D.tint a (pink A p n i) ≫ D.enter a A c p n =
    (D.pageSocket a p n).hom ≫ D.pageCol a A c p n i := by
  rw [← cancel_mono (D.drawing a A c p n).hom,Category.assoc, Category.assoc,
    enter_drawing, Sheet.aurora, Sheet.tint_tint _ _ (pink_lc A p n i) (lc_alpha _ _ _),
    Sheet.pageCol_drawing, Iso.hom_inv_id_assoc]
  simp [pink,alpha, ← FRep.spin_mul]

section Joint
variable {W : Type*} [Category* W] [Preadditive W]
variable {I : Type*} [Fintype I]

variable {X Y : Band W}

abbrev col (k l : ℝ) {u : X ⟶ Y} (h : u.Fits 1) :=
  u.app (h.refl k) (h.refl l)

lemma fills_col {u : I → (X ⟶ Y)} {r : I → (Y ⟶ X)}
    (hu : ∀ i, (u i).Fits 1) (hr : ∀ i, (r i).Fits 1)
    (e : ∑ i, r i ≫ u i = 𝟙 _) (k l) :
    ∑ i, col k l (hr i) ≫ col k l (hu i) = 𝟙 _ := by
  simp only [col,Band.Hom.app_app]
  rw [← Band.Hom.app_sum,Band.Hom.congr_app e,Band.Hom.app_id_self]

end Joint

section Thaw

abbrev source := (D.source a.val).band arch
abbrev target := (D.insert a.val A c).arch C

abbrev column (i : A.obj.ι) : source D a ⟶ target D a A c :=
  Ribbon.betaCol C (D.ribbon a.val) A c i

lemma fits (i) : (column D a A c i).Fits 1 :=
  Ribbon.betaCol_fits (D.valid a.valid) A c i

section
variable (k l : ℝ)
variable (f : E.lamp ⟶ (source D a).B k l) (r : (source D a).B k l ⟶ E.lamp)

def start (i : A.obj.ι) : E.lamp ⟶ (target D a A c).B k l :=
  f ≫ col k l (fits D a A c i)

def rake (i : A.obj.ι) : (target D a A c).B k l ⟶ E.lamp :=
  col k l (Ribbon.betaRow_fits (D.valid a.valid) A c i) ≫ r

lemma fills (eq : r ≫ f = 𝟙 _) :
    ∑ i, rake D E a A c k l r i ≫ start D E a A c k l f i = 𝟙 _ := by
  simp only [rake,start,Category.assoc, ←Category.assoc r, eq,Category.id_comp]
  exact fills_col _ _ (Ribbon.sum_betaRow_col (D.valid a.valid) A c) k l
end

abbrev glacier := (D.wide a.val (flake p n)).band arch
abbrev haven := (D.deck a.val A c p n).band arch

abbrev can₂ : (target D a A c).CanPush (eval C p n) :=
  ((D.insert a.val A c).canFreeze C p n).band arch

abbrev can₁ : (source D a).CanPush (eval C p n) :=
  (D.can a.val (flake p n)).band arch

abbrev push (i : A.obj.ι) : (source D a).push _ (can₁ D a p n) ⟶ haven D a A c p n :=
  (column D a A c i).push _ (can₁ ..) (can₂ ..)

lemma push_fits (i) : (push D a A c p n i).Fits 1 :=
  (fits D a A c i).push _ _ _

abbrev melt (i : A.obj.ι) : glacier D a p n ⟶ haven D a A c p n :=
  ((D.connect a.val (flake p n)).hom.localMap arch) ≫ push D a A c p n i

lemma melts (i) : (melt D a A c p n i).Fits 1 := by
  simpa using (D.fits_connect_hom _ _ arch).comp (push_fits D a A c p n i)

lemma melt_L (i) :
    D.tint a (pink A p n i) ≫ D.enter a A c p n = (melt D a A c p n i).mapL := by
  rw [tint_enter,melt,Band.Hom.mapL_comp]
  rfl

lemma melt_col (k l i) :
    (D.evalB a.val (flake p n) arch k l).hom ≫
      (eval C p n).map (col k l (fits D a A c i)) =
    col k l (melts D a A c p n i) := by
  rw [← Sheet.connect_app,col, ← Band.Hom.push_app _ (can₁ D a p n) (can₂ ..),
    Band.Hom.app_app]

end Thaw

variable (k l : ℝ)

/-- Scalar heat produces a basis-indexed family of dressed projective
arrows (`start`). At each finite reduction they are
the window readouts forced by the tap and root phase.
If scalar heat is split epi, the family fills the arch
band, jointly split (see `fills` above). -/
lemma blush (f : E.lamp ⟶ (source D a).B k l)
    (H : Feed a.val D E arch k l f) (p n) :
    ∃ u : E.W.obj (flake p n).obj ⟶ (D.V a).obj (flake p n),
      u ≫ ((D.shift E a.val a.val (flake p n)).localMap arch).mapL = E.tap a (flake p n) ∧
      ∀ i, ∃ j : E.W.obj (flake p n).obj ⟶ (haven D a A c p n).J k,
        u ≫ D.tint a (pink A p n i) ≫ D.enter a A c p n =
          j ≫ (haven D a A c p n).jetι k ∧
        (E.litAt _).hom ≫ (eval C p n).map (start D E a A c k l f i) =
          j ≫ (haven D a A c p n).jetπ k l := by
  obtain ⟨u,e,w⟩ := H (flake p n)
  refine ⟨u ≫ (glacier D a p n).jetι k,?_,fun i => ?_⟩
  · rw [Category.assoc]
    exact e.trans (E.kindling_tap ..)
  refine ⟨u ≫ (melt D a A c p n i).mapJ ((melts D a A c p n i).refl k),?_,?_⟩
  · rw [melt_L,Category.assoc,Category.assoc,Band.Hom.jetι_mapL _ ((melts D a A c p n i).refl k)]
  rw [start,Functor.map_comp,← Category.assoc,w]
  simp only [Category.assoc]
  rw [melt_col,col, ← Band.Hom.mapJ_π]

end BSD.P4.Spec.Blush

end OAI.NumberTheory.BirchSwinnertonDyer
