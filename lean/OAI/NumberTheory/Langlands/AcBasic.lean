module

public import OAI.NumberTheory.Langlands.Ac

/-!
# Basic additive category identities
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open scoped Ac

variable {C : Ac} {X Y Z W U V : C}

namespace Mor

/-- Congruence by precomposition. -/
theorem pre (f : Mor X Y) {g g' : Mor Y Z} (h : g = g') : f ≫ₐ g = f ≫ₐ g' :=
  h ▸ rfl

/-- Congruence by postcomposition. -/
theorem post {f f' : Mor X Y} (h : f = f') (g : Mor Y Z) : f ≫ₐ g = f' ≫ₐ g :=
  h ▸ rfl

def preHom (f : Mor X Y) : Mor Y Z →+ Mor X Z where
  toFun := (f ≫ₐ ·)
  map_zero' := seq_zero f _
  map_add' := seq_add f

def postHom (g : Mor Y Z) : Mor X Y →+ Mor X Z where
  toFun := (· ≫ₐ g)
  map_zero' := zero_seq _ g
  map_add' := fun f f' => add_seq f f' g

@[simp] theorem neg_seq (f : Mor X Y) (g : Mor Y Z) :
    (-f) ≫ₐ g = -(f ≫ₐ g) := g.postHom.map_neg f

@[simp] theorem seq_neg (f : Mor X Y) (g : Mor Y Z) :
    f ≫ₐ (-g) = -(f ≫ₐ g) := f.preHom.map_neg g

theorem sub_seq (f f' : Mor X Y) (g : Mor Y Z) :
    (f - f') ≫ₐ g = f ≫ₐ g - f' ≫ₐ g := g.postHom.map_sub f f'

theorem seq_sub (f : Mor X Y) (g g' : Mor Y Z) :
    f ≫ₐ (g - g') = f ≫ₐ g - f ≫ₐ g' := f.preHom.map_sub g g'

/-- Invertibility (without typeclass search). -/
def IsIso (f : Mor X Y) : Prop :=
  ∃ g : Mor Y X, f ≫ₐ g = aid _ ∧ g ≫ₐ f = aid _

theorem left_inv_eq {f : Mor X Y} {g h : Mor Y X}
    (hg : f ≫ₐ g = aid _) (hh : h ≫ₐ f = aid _) : g = h := by
  calc
    g = (h ≫ₐ f) ≫ₐ g := by rw [hh, aid_seq]
    _ = h := by rw [seq_assoc, hg, seq_aid]

end Mor

namespace IsoA

theorem ext {e e' : IsoA X Y} (h : e.hom = e'.hom) : e = e' := by
  have hi : e.inv = e'.inv := Mor.left_inv_eq e.hom_inv (h.symm ▸ e'.inv_hom)
  cases e; cases e'; congr

@[simp] theorem refl_hom (X : C) : (refl X).hom = aid X := rfl
@[simp] theorem refl_inv (X : C) : (refl X).inv = aid X := rfl
@[simp] theorem symm_hom (e : IsoA X Y) : e.symm.hom = e.inv := rfl
@[simp] theorem symm_inv (e : IsoA X Y) : e.symm.inv = e.hom := rfl
@[simp] theorem trans_hom (e : IsoA X Y) (f : IsoA Y Z) :
    (e.trans f).hom = e.hom ≫ₐ f.hom := rfl
@[simp] theorem trans_inv (e : IsoA X Y) (f : IsoA Y Z) :
    (e.trans f).inv = f.inv ≫ₐ e.inv := rfl

@[simp] theorem symm_symm (e : IsoA X Y) : e.symm.symm = e := rfl
@[simp] theorem refl_trans (e : IsoA X Y) : (refl X).trans e = e := ext (by simp)
@[simp] theorem trans_refl (e : IsoA X Y) : e.trans (refl Y) = e := ext (by simp)
@[simp] theorem symm_trans_self (e : IsoA X Y) : e.symm.trans e = refl Y := ext (by simp)
@[simp] theorem self_trans_symm (e : IsoA X Y) : e.trans e.symm = refl X := ext (by simp)

theorem trans_assoc (e : IsoA X Y) (f : IsoA Y Z) (g : IsoA Z W) :
    (e.trans f).trans g = e.trans (f.trans g) := ext (by simp)

theorem hom_isIso (e : IsoA X Y) : e.hom.IsIso := ⟨e.inv, e.hom_inv, e.inv_hom⟩
theorem inv_isIso (e : IsoA X Y) : e.inv.IsIso := e.symm.hom_isIso

-- Move isomorphisms across an equation.
theorem hom_seq_eq_iff (e : IsoA X Y) {f : Mor Y Z} {g : Mor X Z} :
    e.hom ≫ₐ f = g ↔ f = e.inv ≫ₐ g := by
  constructor
  · rintro rfl; simp
  · rintro rfl; simp

theorem seq_hom_eq_iff (e : IsoA X Y) {f : Mor Z X} {g : Mor Z Y} :
    f ≫ₐ e.hom = g ↔ f = g ≫ₐ e.inv := by
  constructor
  · rintro rfl; simp
  · rintro rfl; simp

def ofEq (h : X = Y) : IsoA X Y := h ▸ refl X
@[simp] theorem ofEq_rfl : ofEq (X := X) rfl = refl X := rfl

end IsoA

namespace Mor.IsIso

theorem aid (X : C) : (Langlands.aid X).IsIso := (IsoA.refl X).hom_isIso

/-- A bundled isomorphism, with given forward map. -/
noncomputable def iso {f : Mor X Y} (hf : f.IsIso) : IsoA X Y :=
  ⟨f, hf.choose, hf.choose_spec.1, hf.choose_spec.2⟩

-- deliberately not simp to support simp cancellation e.iso.hom ≫ₐ e.iso.inv.
theorem iso_hom {f : Mor X Y} (hf : f.IsIso) : hf.iso.hom = f := rfl

theorem seq {f : Mor X Y} {g : Mor Y Z} (hf : f.IsIso) (hg : g.IsIso) :
    (f ≫ₐ g).IsIso := (hf.iso.trans hg.iso).hom_isIso

theorem cancel_left {f : Mor X Y} (hf : f.IsIso) {g g' : Mor Y Z} :
    f ≫ₐ g = f ≫ₐ g' ↔ g = g' := by
  change hf.iso.hom ≫ₐ g = hf.iso.hom ≫ₐ g' ↔ _
  rw [hf.iso.hom_seq_eq_iff, hf.iso.inv_hom_seq]

theorem cancel_right {g : Mor Y Z} (hg : g.IsIso) {f f' : Mor X Y} :
    f ≫ₐ g = f' ≫ₐ g ↔ f = f' := by
  change f ≫ₐ hg.iso.hom = f' ≫ₐ hg.iso.hom ↔ _
  rw [hg.iso.seq_hom_eq_iff, seq_assoc, hg.iso.hom_inv, seq_aid]

theorem of_seq_left {f : Mor X Y} {g : Mor Y Z} (h : (f ≫ₐ g).IsIso) (hg : g.IsIso) :
    f.IsIso := by
  change (f ≫ₐ hg.iso.hom).IsIso at h
  simpa using h.seq hg.iso.inv_isIso

theorem of_seq_right {f : Mor X Y} {g : Mor Y Z} (h : (f ≫ₐ g).IsIso) (hf : f.IsIso) :
    g.IsIso := by
  change (hf.iso.hom ≫ₐ g).IsIso at h
  simpa using hf.iso.inv_isIso.seq h

end Mor.IsIso

/-- A zero object. -/
def IsZeroA (X : C) : Prop := aid X = 0

namespace IsZeroA

theorem zero (C : Ac) : IsZeroA (0 : C) := Mor.aid_zero C

theorem eq_from (h : IsZeroA X) (f : Mor X Y) : f = 0 := by
  calc
    f = aid X ≫ₐ f := by simp
    _ = 0 := by rw [h, Mor.zero_seq]

theorem eq_to (h : IsZeroA X) (f : Mor Y X) : f = 0 := by
  calc
    f = f ≫ₐ aid X := by simp
    _ = 0 := by rw [h, Mor.seq_zero]

def iso (h : IsZeroA X) (h' : IsZeroA Y) : IsoA X Y :=
  ⟨0, 0, by rw [Mor.seq_zero, h], by rw [Mor.seq_zero, h']⟩

def isoZero (h : IsZeroA X) : IsoA X (0 : C) := h.iso (zero C)

theorem of_iso (h : IsZeroA X) (e : IsoA Y X) : IsZeroA Y := by
  unfold IsZeroA
  rw [← e.hom_inv, h.eq_from e.inv, Mor.seq_zero]

end IsZeroA

namespace bip

theorem via_fst_snd (f : Mor (bip X Y) Z) :
    f = fst ≫ₐ inl ≫ₐ f + snd ≫ₐ inr ≫ₐ f := by
  rw [← Mor.seq_assoc, ← Mor.seq_assoc, ← Mor.add_seq, total, Mor.aid_seq]

theorem via_inl_inr (f : Mor Z (bip X Y)) :
    f = f ≫ₐ fst ≫ₐ inl + f ≫ₐ snd ≫ₐ inr := by
  rw [← Mor.seq_add, total, Mor.seq_aid]

theorem ext_out {f g : Mor (bip X Y) Z}
    (h₁ : inl ≫ₐ f = inl ≫ₐ g) (h₂ : inr ≫ₐ f = inr ≫ₐ g) : f = g := by
  rw [via_fst_snd f, via_fst_snd g, h₁, h₂]

theorem ext_in {f g : Mor Z (bip X Y)}
    (h₁ : f ≫ₐ fst = g ≫ₐ fst) (h₂ : f ≫ₐ snd = g ≫ₐ snd) : f = g := by
  rw [via_inl_inr f, via_inl_inr g]
  simp only [← Mor.seq_assoc, h₁, h₂]

@[simp] theorem inl_fst_seq (Y) (f : Mor X Z) :
    (inl : Mor X (bip X Y)) ≫ₐ fst ≫ₐ f = f := by
  rw [← Mor.seq_assoc, inl_fst, Mor.aid_seq]
@[simp] theorem inl_snd_seq (X) (f : Mor Y Z) :
    (inl : Mor X (bip X Y)) ≫ₐ snd ≫ₐ f = 0 := by
  rw [← Mor.seq_assoc, inl_snd, Mor.zero_seq]

@[simp] theorem inr_fst_seq (Y) (f : Mor X Z) :
    (inr : Mor Y (bip X Y)) ≫ₐ fst ≫ₐ f = 0 := by
  rw [← Mor.seq_assoc, inr_fst, Mor.zero_seq]
@[simp] theorem inr_snd_seq (X) (f : Mor Y Z) :
    (inr : Mor Y (bip X Y)) ≫ₐ snd ≫ₐ f = f := by
  rw [← Mor.seq_assoc, inr_snd, Mor.aid_seq]

@[simp] theorem lift_fst (f : Mor X Y) (g : Mor X Z) :
    lift f g ≫ₐ fst = f := by
  simp [lift, Mor.add_seq]
@[simp] theorem lift_fst_seq (f : Mor X Y) (g : Mor X Z) (h : Mor Y V) :
    lift f g ≫ₐ fst ≫ₐ h = f ≫ₐ h := by
  rw [← Mor.seq_assoc, lift_fst]

@[simp] theorem inl_desc (f : Mor Y X) (g : Mor Z X) :
    inl ≫ₐ desc f g = f := by
  simp [desc, Mor.seq_add]
@[simp] theorem inl_desc_seq (f : Mor Y X) (g : Mor Z X) (h : Mor X V) :
    inl ≫ₐ desc f g ≫ₐ h = f ≫ₐ h := by
  rw [← Mor.seq_assoc, inl_desc]

@[simp] theorem lift_snd (f : Mor X Y) (g : Mor X Z) :
    lift f g ≫ₐ snd = g := by
  simp [lift, Mor.add_seq]
@[simp] theorem lift_snd_seq (f : Mor X Y) (g : Mor X Z) (h : Mor Z V) :
    lift f g ≫ₐ snd ≫ₐ h = g ≫ₐ h := by
  rw [← Mor.seq_assoc, lift_snd]

@[simp] theorem inr_desc (f : Mor Y X) (g : Mor Z X) :
    inr ≫ₐ desc f g = g := by
  simp [desc, Mor.seq_add]
@[simp] theorem inr_desc_seq (f : Mor Y X) (g : Mor Z X) (h : Mor X V) :
    inr ≫ₐ desc f g ≫ₐ h = g ≫ₐ h := by
  rw [← Mor.seq_assoc, inr_desc]

@[simp] theorem map_fst (f : Mor X Y) (g : Mor Z W) :
    map f g ≫ₐ fst = fst ≫ₐ f := by
  simp [map]
@[simp] theorem map_fst_seq (f : Mor X Y) (g : Mor Z W) (h : Mor Y V) :
    map f g ≫ₐ fst ≫ₐ h = fst ≫ₐ f ≫ₐ h := by
  rw [← Mor.seq_assoc, map_fst, Mor.seq_assoc]

@[simp] theorem map_snd (f : Mor X Y) (g : Mor Z W) :
    map f g ≫ₐ snd = snd ≫ₐ g := by
  simp [map]
@[simp] theorem map_snd_seq (f : Mor X Y) (g : Mor Z W) (h : Mor W V) :
    map f g ≫ₐ snd ≫ₐ h = snd ≫ₐ g ≫ₐ h := by
  rw [← Mor.seq_assoc, map_snd, Mor.seq_assoc]

@[simp] theorem inl_map (f : Mor X Y) (g : Mor Z W) :
    inl ≫ₐ map f g = f ≫ₐ inl := by
  apply ext_in <;> simp
@[simp] theorem inl_map_seq (f : Mor X Y) (g : Mor Z W) (h : Mor (bip Y W) V) :
    inl ≫ₐ map f g ≫ₐ h = f ≫ₐ inl ≫ₐ h := by
  rw [← Mor.seq_assoc, inl_map, Mor.seq_assoc]

@[simp] theorem inr_map (f : Mor X Y) (g : Mor Z W) :
    inr ≫ₐ map f g = g ≫ₐ inr := by
  apply ext_in <;> simp
@[simp] theorem inr_map_seq (f : Mor X Y) (g : Mor Z W) (h : Mor (bip Y W) V) :
    inr ≫ₐ map f g ≫ₐ h = g ≫ₐ inr ≫ₐ h := by
  rw [← Mor.seq_assoc, inr_map, Mor.seq_assoc]

@[simp] theorem lift_eta (f : Mor X (bip Y Z)) :
    lift (f ≫ₐ fst) (f ≫ₐ snd) = f := by apply ext_in <;> simp
@[simp] theorem desc_eta (f : Mor (bip Y Z) X) :
    desc (inl ≫ₐ f) (inr ≫ₐ f) = f := by apply ext_out <;> simp

@[simp] theorem lift_fst_snd (X Y : C) : lift fst snd = aid (bip X Y) := by
  apply ext_in <;> simp
@[simp] theorem desc_inl_inr (X Y : C) : desc inl inr = aid (bip X Y) := by
  apply ext_out <;> simp

theorem seq_lift (h : Mor W X) (f : Mor X Y) (g : Mor X Z) :
    h ≫ₐ lift f g = lift (h ≫ₐ f) (h ≫ₐ g) := by apply ext_in <;> simp

theorem desc_seq (f : Mor Y X) (g : Mor Z X) (h : Mor X W) :
    desc f g ≫ₐ h = desc (f ≫ₐ h) (g ≫ₐ h) := by apply ext_out <;> simp

theorem lift_desc (f : Mor X Y) (g : Mor X Z) (h : Mor Y W) (k : Mor Z W) :
    lift f g ≫ₐ desc h k = f ≫ₐ h + g ≫ₐ k := by simp [lift, Mor.add_seq]

theorem map_eq_desc (f : Mor X Y) (g : Mor Z W) :
    map f g = desc (f ≫ₐ inl) (g ≫ₐ inr) := by apply ext_out <;> simp

@[simp] theorem map_aid (X Y : C) : map (aid X) (aid Y) = aid _ := by
  apply ext_in <;> simp

theorem map_seq_map (f : Mor X Y) (g : Mor U V) (h : Mor Y Z) (k : Mor V W) :
    map f g ≫ₐ map h k = map (f ≫ₐ h) (g ≫ₐ k) := by apply ext_in <;> simp

def iso (e : IsoA X Y) (e' : IsoA Z W) : IsoA (bip X Z) (bip Y W) :=
  ⟨map e.hom e'.hom, map e.inv e'.inv,
    by simp [map_seq_map], by simp [map_seq_map]⟩

def swap (X Y : C) : IsoA (bip X Y) (bip Y X) :=
  ⟨lift snd fst, lift snd fst,
    by apply ext_in <;> simp, by apply ext_in <;> simp⟩

def assoc (X Y Z : C) : IsoA (bip (bip X Y) Z) (bip X (bip Y Z)) :=
  ⟨lift (fst ≫ₐ fst) (lift (fst ≫ₐ snd) snd), lift (lift fst (snd ≫ₐ fst)) (snd ≫ₐ snd),
    by apply ext_in; · apply ext_in <;> simp;
       · simp,
    by apply ext_in; · simp
       · apply ext_in <;> simp⟩

end bip

variable {D : Ac} {E : Ac}

namespace AF

@[simp] theorem map_zero (F : AF C D) (X Y : C) :
    F.map (0 : Mor X Y) = 0 :=
  add_left_cancel ((F.map_add (0 : Mor X Y) 0).symm.trans (by simp))

def mapHom (F : AF C D) (X Y : C) : Mor X Y →+ Mor (F X) (F Y) where
  toFun := F.map
  map_zero' := F.map_zero X Y
  map_add' := F.map_add

@[simp] theorem map_neg (F : AF C D) (f : Mor X Y) :
    F.map (-f) = - F.map f := (F.mapHom X Y).map_neg f
@[simp] theorem map_sub (F : AF C D) (f g : Mor X Y) :
    F.map (f - g) = F.map f - F.map g := (F.mapHom X Y).map_sub f g

theorem map_isZero (F : AF C D) {X : C} (h : IsZeroA X) :
    IsZeroA (F X) := by
  unfold IsZeroA
  rw [← F.map_aid, h, F.map_zero]

def zeroIso (F : AF C D) : IsoA (F 0) 0 :=
  (F.map_isZero (IsZeroA.zero C)).isoZero

@[simp] theorem id_obj (X : C) : AF.id C X = X := rfl
@[simp] theorem id_map (f : Mor X Y) : (AF.id C).map f = f := rfl
@[simp] theorem seq_obj (F : AF C D) (G : AF D E) (X : C) :
    F.seq G X = G (F X) := rfl
@[simp] theorem seq_map (F : AF C D) (G : AF D E) (f : Mor X Y) :
    (F.seq G).map f = G.map (F.map f) := rfl

theorem map_isIso (F : AF C D) {f : Mor X Y} (h : f.IsIso) :
    (F.map f).IsIso := (F.iso h.iso).hom_isIso

-- images of biproducts

theorem map_bip_total (F : AF C D) (X Y : C) :
    F.map bip.fst ≫ₐ F.map bip.inl + F.map bip.snd ≫ₐ F.map bip.inr =
      aid (F (bip X Y)) := by
  simp only [← F.map_seq, ← F.map_add, bip.total, F.map_aid]

open bip

def bipIso (F : AF C D) (X Y : C) :
    IsoA (F (bip X Y)) (bip (F X) (F Y)) where
  hom := lift (F.map fst) (F.map snd)
  inv := desc (F.map inl) (F.map inr)
  hom_inv := by rw [lift_desc, map_bip_total]
  inv_hom := by
    apply ext_out <;> apply ext_in <;>
      simp only [Mor.seq_assoc, lift_fst, lift_snd, inl_desc_seq, inr_desc_seq, Mor.aid_seq]
        <;> rw [← F.map_seq] <;> simp

@[simp] theorem bipIso_hom_fst (F : AF C D) (X Y : C) :
    (F.bipIso X Y).hom ≫ₐ fst = F.map fst := by
  simp [bipIso]
@[simp] theorem bipIso_hom_fst_seq (F : AF C D) (X Y : C) {V : D} (h : Mor (F X) V) :
    (F.bipIso X Y).hom ≫ₐ fst ≫ₐ h = F.map fst ≫ₐ h := by
  rw [← Mor.seq_assoc, bipIso_hom_fst]

@[simp] theorem bipIso_inl_inv (F : AF C D) (X Y : C) :
    inl ≫ₐ (F.bipIso X Y).inv = F.map inl := by
  simp [bipIso]
@[simp] theorem bipIso_inl_inv_seq (F : AF C D) (X Y : C) {V : D} (h : Mor (F (bip X Y)) V) :
    inl ≫ₐ (F.bipIso X Y).inv ≫ₐ h = F.map inl ≫ₐ h := by
  rw [← Mor.seq_assoc, bipIso_inl_inv]

@[simp] theorem bipIso_inv_fst (F : AF C D) (X Y : C) :
    (F.bipIso X Y).inv ≫ₐ F.map fst = fst := by
  rw [← F.bipIso_hom_fst, IsoA.inv_hom_seq]
@[simp] theorem bipIso_inv_fst_seq (F : AF C D) (X Y : C) {V : D} (h : Mor (F X) V) :
    (F.bipIso X Y).inv ≫ₐ F.map fst ≫ₐ h = fst ≫ₐ h := by
  rw [← Mor.seq_assoc, bipIso_inv_fst]

@[simp] theorem bipIso_inl_hom (F : AF C D) (X Y : C) :
    F.map inl ≫ₐ (F.bipIso X Y).hom = inl := by
  rw [← F.bipIso_inl_inv, Mor.seq_assoc, IsoA.inv_hom, Mor.seq_aid]
@[simp] theorem bipIso_inl_hom_seq (F : AF C D) (X Y : C) {V : D} (h : Mor (bip (F X) (F Y)) V) :
    F.map inl ≫ₐ (F.bipIso X Y).hom ≫ₐ h = inl ≫ₐ h := by
  rw [← Mor.seq_assoc, bipIso_inl_hom]

@[simp] theorem bipIso_hom_snd (F : AF C D) (X Y : C) :
    (F.bipIso X Y).hom ≫ₐ snd = F.map snd := by
  simp [bipIso]
@[simp] theorem bipIso_hom_snd_seq (F : AF C D) (X Y : C) {V : D} (h : Mor (F Y) V) :
    (F.bipIso X Y).hom ≫ₐ snd ≫ₐ h = F.map snd ≫ₐ h := by
  rw [← Mor.seq_assoc, bipIso_hom_snd]

@[simp] theorem bipIso_inr_inv (F : AF C D) (X Y : C) :
    inr ≫ₐ (F.bipIso X Y).inv = F.map inr := by
  simp [bipIso]
@[simp] theorem bipIso_inr_inv_seq (F : AF C D) (X Y : C) {V : D} (h : Mor (F (bip X Y)) V) :
    inr ≫ₐ (F.bipIso X Y).inv ≫ₐ h = F.map inr ≫ₐ h := by
  rw [← Mor.seq_assoc, bipIso_inr_inv]

@[simp] theorem bipIso_inv_snd (F : AF C D) (X Y : C) :
    (F.bipIso X Y).inv ≫ₐ F.map snd = snd := by
  rw [← F.bipIso_hom_snd, IsoA.inv_hom_seq]
@[simp] theorem bipIso_inv_snd_seq (F : AF C D) (X Y : C) {V : D} (h : Mor (F Y) V) :
    (F.bipIso X Y).inv ≫ₐ F.map snd ≫ₐ h = snd ≫ₐ h := by
  rw [← Mor.seq_assoc, bipIso_inv_snd]

@[simp] theorem bipIso_inr_hom (F : AF C D) (X Y : C) :
    F.map inr ≫ₐ (F.bipIso X Y).hom = inr := by
  rw [← F.bipIso_inr_inv, Mor.seq_assoc, IsoA.inv_hom, Mor.seq_aid]
@[simp] theorem bipIso_inr_hom_seq (F : AF C D) (X Y : C) {V : D} (h : Mor (bip (F X) (F Y)) V) :
    F.map inr ≫ₐ (F.bipIso X Y).hom ≫ₐ h = inr ≫ₐ h := by
  rw [← Mor.seq_assoc, bipIso_inr_hom]

theorem bipIso_lift (F : AF C D) (f : Mor X Y) (g : Mor X Z) :
    F.map (lift f g) ≫ₐ (F.bipIso Y Z).hom = lift (F.map f) (F.map g) := by
  apply ext_in
  · rw [Mor.seq_assoc, bipIso_hom_fst, ← F.map_seq]; simp
  · rw [Mor.seq_assoc, bipIso_hom_snd, ← F.map_seq]; simp

theorem bipIso_desc (F : AF C D) (f : Mor Y X) (g : Mor Z X) :
    (F.bipIso Y Z).inv ≫ₐ F.map (desc f g) = desc (F.map f) (F.map g) := by
  apply ext_out
  · rw [bipIso_inl_inv_seq, ← F.map_seq]; simp
  · rw [bipIso_inr_inv_seq, ← F.map_seq]; simp

theorem bipIso_natural (F : AF C D) (f : Mor X Y) (g : Mor Z W) :
    F.map (bip.map f g) ≫ₐ (F.bipIso Y W).hom =
      (F.bipIso X Z).hom ≫ₐ bip.map (F.map f) (F.map g) := by
  unfold bip.map
  rw [bipIso_lift, seq_lift]
  simp

def Faithful (F : AF C D) : Prop :=
  ∀ ⦃X Y⦄ ⦃f g : Mor X Y⦄, F.map f = F.map g → f = g
def Full (F : AF C D) : Prop :=
  ∀ ⦃X Y⦄ (h : Mor (F X) (F Y)), ∃ f, F.map f = h
def EssSurj (F : AF C D) : Prop :=
  ∀ Y, ∃ X, Nonempty (IsoA (F X) Y)

end AF

end OAI.NumberTheory.Langlands
