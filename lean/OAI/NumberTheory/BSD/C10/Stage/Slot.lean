module

public import OAI.NumberTheory.BSD.C08.Slot.Pair
public import OAI.NumberTheory.BSD.C08.Slot.Action
public import OAI.NumberTheory.BSD.Cat.External.Interchange

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Stage.Transport.External
variable {ι : Type*} {C : ι → Stage} {D : Stage} {P : Transport C D}
variable [∀ i, (C i).Tensor] [D.Tensor] [P.Monoidal]
variable {X Y Z A B S T : P.External}

/-- A slot pointing to an X factor inside Y, with external factorization. -/
structure Slot (X Y : P.External) where
  fin : ∀ i, Stage.Slot (X.fin i) (Y.fin i)
  lim : Stage.Slot X.lim Y.lim
  witness : ∃ (S : P.External) (e : X ⊗ₓ S ≅ₓ Y),
    (∀ i, Stage.Slot.of (e.fin i) = fin i) ∧ Stage.Slot.of e.lim = lim

namespace Slot

theorem swap_link (p : X.Slot Y) :
    (X ⊗ₓ Y).link.relHom (X ⊗ₓ Y).link (fun i => (p.fin i).swap) p.lim.swap := by
  obtain ⟨S, e, h₁, h₂⟩ := p.witness
  simp only [← h₁, ← h₂]
  exact (X.id ⊗ₕₓ e.hom ∘ₓ (X.assoc X S).hom ∘ₓ (X.braid X).hom ⊗ₕₓ S.id ∘ₓ
    (X.assoc X S).symm.hom ∘ₓ X.id ⊗ₕₓ e.symm.hom).link

@[ext] theorem ext {p q : X.Slot Y} (h : ∀ i, p.fin i = q.fin i) : p = q := by
  have hl : p.lim = q.lim := by
    have hp := p.swap_link
    simp only [h] at hp
    exact Stage.Slot.swap_injective (hp.symm.trans q.swap_link)
  cases p
  cases q
  cases funext h
  cases hl
  rfl

def of (e : X ⊗ₓ S ≅ₓ Y) : X.Slot Y where
  fin i := Stage.Slot.of (e.fin i)
  lim := Stage.Slot.of e.lim
  witness := ⟨S, e, fun _ => rfl, rfl⟩

@[simp, extproj] theorem of_fin (e : X ⊗ₓ S ≅ₓ Y) (i : ι) :
    (of e).fin i = Stage.Slot.of (e.fin i) := rfl
@[simp, extproj] theorem of_lim (e : X ⊗ₓ S ≅ₓ Y) :
    (of e).lim = Stage.Slot.of e.lim := rfl

def Backed (p : X.Slot Y) (S : P.External) : Prop :=
  ∃ e : X ⊗ₓ S ≅ₓ Y, of e = p

theorem backed_of (e : X ⊗ₓ S ≅ₓ Y) : (of e).Backed S :=
  ⟨e, rfl⟩

theorem Backed.fin {p : X.Slot Y} (hp : p.Backed S) (i : ι) :
    (p.fin i).Backed (S.fin i) := by
  obtain ⟨e, rfl⟩ := hp
  exact Stage.Slot.backed_of _

theorem Backed.lim {p : X.Slot Y} (hp : p.Backed S) :
    p.lim.Backed S.lim := by
  obtain ⟨e, rfl⟩ := hp
  exact Stage.Slot.backed_of _

theorem rep (p : X.Slot Y) : ∃ (S : P.External) (e : X ⊗ₓ S ≅ₓ Y), of e = p := by
  obtain ⟨S, e, h, _⟩ := p.witness
  exact ⟨S, e, ext h⟩

def aux (p : X.Slot Y) : P.External :=
  p.rep.choose

def fac (p : X.Slot Y) : X ⊗ₓ p.aux ≅ₓ Y :=
  p.rep.choose_spec.choose

theorem of_fac (p : X.Slot Y) : of p.fac = p :=
  p.rep.choose_spec.choose_spec

theorem backed_aux (p : X.Slot Y) : p.Backed p.aux :=
  ⟨_, p.of_fac⟩

def iso (e : X ≅ₓ Y) : X.Slot Y :=
  of (X.unitRight.trans e)

@[simp, extproj] theorem iso_fin (e : X ≅ₓ Y) (i : ι) :
    (iso e).fin i = Stage.Slot.iso (e.fin i) := rfl
@[simp, extproj] theorem iso_lim (e : X ≅ₓ Y) :
    (iso e).lim = Stage.Slot.iso e.lim := rfl

theorem backed_iso (e : X ≅ₓ Y) : (iso e).Backed P.unit :=
  backed_of _

def id (X : P.External) : X.Slot X :=
  iso (.refl X)

@[simp, extproj] theorem id_fin (X : P.External) (i : ι) :
    (id X).fin i = Stage.Slot.id (X.fin i) := rfl
@[simp, extproj] theorem id_lim (X : P.External) :
    (id X).lim = Stage.Slot.id X.lim := rfl

theorem backed_id (X : P.External) : (id X).Backed P.unit :=
  backed_of _

def unit (X : P.External) : P.unit.Slot X :=
  of X.unitLeft

@[simp, extproj] theorem unit_fin (X : P.External) (i : ι) :
    (unit X).fin i = Stage.Slot.unit (X.fin i) := rfl
@[simp, extproj] theorem unit_lim (X : P.External) :
    (unit X).lim = Stage.Slot.unit X.lim := rfl

theorem backed_unit (X : P.External) : (unit X).Backed X :=
  backed_of _

def left (X Y : P.External) : X.Slot (X ⊗ₓ Y) :=
  of (.refl _)

@[simp, extproj] theorem left_fin (X Y : P.External) (i : ι) :
    (left X Y).fin i = Stage.Slot.left (X.fin i) (Y.fin i) := rfl
@[simp, extproj] theorem left_lim (X Y : P.External) :
    (left X Y).lim = Stage.Slot.left X.lim Y.lim := rfl

theorem backed_left (X Y : P.External) : (left X Y).Backed Y :=
  backed_of _

def right (X Y : P.External) : Y.Slot (X ⊗ₓ Y) :=
  of (Y.braid X)

@[simp, extproj] theorem right_fin (X Y : P.External) (i : ι) :
    (right X Y).fin i = Stage.Slot.right (X.fin i) (Y.fin i) := rfl
@[simp, extproj] theorem right_lim (X Y : P.External) :
    (right X Y).lim = Stage.Slot.right X.lim Y.lim := rfl

theorem backed_right (X Y : P.External) : (right X Y).Backed X :=
  backed_of _

def compFac (f : Y ⊗ₓ T ≅ₓ Z) (e : X ⊗ₓ S ≅ₓ Y) : X ⊗ₓ S ⊗ₓ T ≅ₓ Z :=
  (X.assoc S T).symm.trans ((e.tens (.refl _)).trans f)

@[simp, extproj] theorem compFac_fin (f : Y ⊗ₓ T ≅ₓ Z) (e : X ⊗ₓ S ≅ₓ Y) (i : ι) :
    (compFac f e).fin i = Stage.Slot.compFac (f.fin i) (e.fin i) := rfl
@[simp, extproj] theorem compFac_lim (f : Y ⊗ₓ T ≅ₓ Z) (e : X ⊗ₓ S ≅ₓ Y) :
    (compFac f e).lim = Stage.Slot.compFac f.lim e.lim := rfl

def comp (q : Y.Slot Z) (p : X.Slot Y) : X.Slot Z :=
  of (compFac q.fac p.fac)

@[simp, extproj] theorem comp_fin [∀ i, Stage.Slot.Core (C i)]
    (q : Y.Slot Z) (p : X.Slot Y) (i : ι) :
    (q.comp p).fin i = (q.fin i).comp (p.fin i) := by
  rw [comp, of_fin, compFac_fin, ← Stage.Slot.comp_of,
    ← of_fin, ← of_fin, of_fac, of_fac]

@[simp, extproj] theorem comp_lim [Stage.Slot.Core D]
    (q : Y.Slot Z) (p : X.Slot Y) :
    (q.comp p).lim = q.lim.comp p.lim := by
  rw [comp, of_lim, compFac_lim, ← Stage.Slot.comp_of,
    ← of_lim, ← of_lim, of_fac, of_fac]

def tensFac (e : X ⊗ₓ S ≅ₓ A) (f : Y ⊗ₓ T ≅ₓ B) :
    (X ⊗ₓ Y) ⊗ₓ S ⊗ₓ T ≅ₓ A ⊗ₓ B :=
  let mid := (Y.assoc S T).symm.trans (((Y.braid S).tens (.refl _)).trans (S.assoc Y T))
  (X.assoc Y _).trans (((Iso.refl X).tens mid).trans ((X.assoc _ _).symm.trans (e.tens f)))

@[simp, extproj] theorem tensFac_fin (e : X ⊗ₓ S ≅ₓ A) (f : Y ⊗ₓ T ≅ₓ B) (i : ι) :
    (tensFac e f).fin i = Stage.Slot.tensFac (e.fin i) (f.fin i) := rfl
@[simp, extproj] theorem tensFac_lim (e : X ⊗ₓ S ≅ₓ A) (f : Y ⊗ₓ T ≅ₓ B) :
    (tensFac e f).lim = Stage.Slot.tensFac e.lim f.lim := rfl

def tens (p : X.Slot A) (q : Y.Slot B) : (X ⊗ₓ Y).Slot (A ⊗ₓ B) :=
  of (tensFac p.fac q.fac)

@[simp, extproj] theorem tens_fin [∀ i, Stage.Slot.Core (C i)]
    (p : X.Slot A) (q : Y.Slot B) (i : ι) :
    (p.tens q).fin i = (p.fin i).tens (q.fin i) := by
  rw [tens, of_fin, tensFac_fin, ← Stage.Slot.tens_of,
    ← of_fin, ← of_fin, of_fac, of_fac]

@[simp, extproj] theorem tens_lim [Stage.Slot.Core D]
    (p : X.Slot A) (q : Y.Slot B) :
    (p.tens q).lim = p.lim.tens q.lim := by
  rw [tens, of_lim, tensFac_lim, ← Stage.Slot.tens_of,
    ← of_lim, ← of_lim, of_fac, of_fac]

@[simp] theorem iso_refl (X : P.External) : iso (.refl X) = id X := rfl

section Core
variable [∀ i, Stage.Slot.Core (C i)]

theorem comp_of (f : Y ⊗ₓ T ≅ₓ Z) (e : X ⊗ₓ S ≅ₓ Y) :
    (of f).comp (of e) = of (compFac f e) := by
  ext i : 1; simp only [extproj, Stage.Slot.comp_of]

theorem tens_of (e : X ⊗ₓ S ≅ₓ A) (f : Y ⊗ₓ T ≅ₓ B) :
    (of e).tens (of f) = of (tensFac e f) := by
  ext i : 1; simp only [extproj, Stage.Slot.tens_of]

theorem iso_comp_left (e : X ⊗ₓ Y ≅ₓ Z) :
    (iso e).comp (left X Y) = of e := by
  ext i : 1; simp only [extproj, Stage.Slot.iso_comp_left]

@[simp] theorem comp_assoc (p : Z.Slot A) (q : Y.Slot Z) (r : X.Slot Y) :
    (p.comp q).comp r = p.comp (q.comp r) := by
  ext i : 1; simp only [extproj, Stage.Slot.comp_assoc]

@[simp] theorem id_comp (p : X.Slot Y) : (id Y).comp p = p := by
  ext i : 1; simp only [extproj, Stage.Slot.id_comp]

@[simp] theorem comp_id (p : X.Slot Y) : p.comp (id X) = p := by
  ext i : 1; simp only [extproj, Stage.Slot.comp_id]

theorem ext_lr {p q : (X ⊗ₓ Y).Slot A}
    (l : p.comp (left X Y) = q.comp (left X Y))
    (r : p.comp (right X Y) = q.comp (right X Y)) : p = q := by
  ext i : 1
  simp only [extproj]
  apply Stage.Slot.ext_lr
  · simpa only [extproj] using congrArg (·.fin i) l
  · simpa only [extproj] using congrArg (·.fin i) r

theorem ext_unit (p q : P.unit.Slot X) : p = q :=
  ext fun _ => Stage.Slot.ext_unit _ _

instance : Subsingleton (P.unit.Slot X) := ⟨ext_unit⟩

@[simp] theorem comp_unit (p : X.Slot A) : p.comp (unit X) = unit A :=
  ext_unit _ _

@[simp] theorem tens_comp_left (p : X.Slot A) (q : Y.Slot B) :
    (p.tens q).comp (left X Y) = (left A B).comp p := by
  ext i : 1; simp only [extproj, Stage.Slot.tens_comp_left]

@[simp] theorem tens_comp_right (p : X.Slot A) (q : Y.Slot B) :
    (p.tens q).comp (right X Y) = (right A B).comp q := by
  ext i : 1; simp only [extproj, Stage.Slot.tens_comp_right]

@[simp] theorem tens_comp_left_assoc (p : X.Slot A) (q : Y.Slot B) (r : Z.Slot X) :
    (p.tens q).comp ((left X Y).comp r) = (left A B).comp (p.comp r) := by
  rw [← comp_assoc, tens_comp_left, comp_assoc]

@[simp] theorem tens_comp_right_assoc (p : X.Slot A) (q : Y.Slot B) (r : Z.Slot Y) :
    (p.tens q).comp ((right X Y).comp r) = (right A B).comp (q.comp r) := by
  rw [← comp_assoc, tens_comp_right, comp_assoc]

@[simp] theorem tens_id_id (X Y : P.External) : (id X).tens (id Y) = id (X ⊗ₓ Y) := by
  apply ext_lr <;> simp

theorem tens_comp (p : X.Slot A) (f : S.Slot X) (q : Y.Slot B) (g : T.Slot Y) :
    (p.comp f).tens (q.comp g) = (p.tens q).comp (f.tens g) := by
  apply ext_lr <;> simp

@[simp] theorem iso_trans (e : X ≅ₓ Y) (f : Y ≅ₓ Z) :
    iso (e.trans f) = (iso f).comp (iso e) := by
  ext i : 1; simp only [extproj, Stage.Slot.iso_trans]

@[simp] theorem iso_tens (e : X ≅ₓ A) (f : Y ≅ₓ B) :
    iso (e.tens f) = (iso e).tens (iso f) := by
  ext i : 1; simp only [extproj, Stage.Slot.iso_tens]

@[simp] theorem iso_assoc_comp_ll (X Y Z : P.External) :
    (iso (X.assoc Y Z)).comp ((left _ _).comp (left X Y)) = left _ _ := by
  ext i : 1; simp only [extproj, Stage.Slot.iso_assoc_comp_ll]

@[simp] theorem iso_assoc_comp_lr (X Y Z : P.External) :
    (iso (X.assoc Y Z)).comp ((left _ _).comp (right X Y)) =
    (right _ _).comp (left Y Z) := by
  ext i : 1; simp only [extproj, Stage.Slot.iso_assoc_comp_lr]

@[simp] theorem iso_assoc_comp_r (X Y Z : P.External) :
    (iso (X.assoc Y Z)).comp (right _ _) = (right _ _).comp (right Y Z) := by
  ext i : 1; simp only [extproj, Stage.Slot.iso_assoc_comp_r]

@[simp] theorem iso_braid_comp_left (X Y : P.External) :
    (iso (X.braid Y)).comp (left X Y) = right Y X := by
  ext i : 1; simp only [extproj, Stage.Slot.iso_braid_comp_left]

@[simp] theorem iso_braid_comp_right (X Y : P.External) :
    (iso (X.braid Y)).comp (right X Y) = left Y X := by
  ext i : 1; simp only [extproj, Stage.Slot.iso_braid_comp_right]

@[simp] theorem iso_unitLeft_comp_right (X : P.External) :
    (iso X.unitLeft).comp (right P.unit X) = id X := by
  ext i : 1; simp only [extproj, Stage.Slot.iso_unitLeft_comp_right]

@[simp] theorem iso_unitRight_comp_left (X : P.External) :
    (iso X.unitRight).comp (left X P.unit) = id X := by
  ext i : 1; simp only [extproj, Stage.Slot.iso_unitRight_comp_left]

@[simp] theorem iso_comp_symm (e : X ≅ₓ Y) :
    (iso e).comp (iso e.symm) = id Y := by
  ext i : 1; simp only [extproj, Stage.Slot.iso_comp_symm]

@[simp] theorem iso_symm_comp (e : X ≅ₓ Y) :
    (iso e.symm).comp (iso e) = id X := by
  ext i : 1; simp only [extproj, Stage.Slot.iso_symm_comp]

@[simp] theorem iso_comp_symm_assoc (e : X ≅ₓ Y) (r : A.Slot Y) :
    (iso e).comp ((iso e.symm).comp r) = r := by
  rw [← comp_assoc, iso_comp_symm, id_comp]

@[simp] theorem iso_symm_comp_assoc (e : X ≅ₓ Y) (r : A.Slot X) :
    (iso e.symm).comp ((iso e).comp r) = r := by
  rw [← comp_assoc, iso_symm_comp, id_comp]

theorem comp_iso_injective (e : X ≅ₓ Y) :
    Function.Injective (fun p : Y.Slot A => p.comp (iso e)) := by
  intro p q h
  simpa using congrArg (fun r => r.comp (iso e.symm)) h

theorem iso_comp_injective (e : X ≅ₓ Y) :
    Function.Injective ((iso e).comp : A.Slot X → A.Slot Y) := by
  intro p q h
  simpa using congrArg (iso e.symm).comp h

@[simp] theorem iso_unitLeft_comp_right_assoc (X : P.External) (p : A.Slot X) :
    (iso X.unitLeft).comp ((right P.unit X).comp p) = p := by
  rw [← comp_assoc, iso_unitLeft_comp_right, id_comp]

@[simp] theorem iso_unitRight_comp_left_assoc (X : P.External) (p : A.Slot X) :
    (iso X.unitRight).comp ((left X P.unit).comp p) = p := by
  rw [← comp_assoc, iso_unitRight_comp_left, id_comp]

@[simp] theorem iso_unitLeft_symm (X : P.External) :
    iso X.unitLeft.symm = right P.unit X := by
  apply iso_comp_injective X.unitLeft
  simp

@[simp] theorem iso_unitRight_symm (X : P.External) :
    iso X.unitRight.symm = left X P.unit := by
  apply iso_comp_injective X.unitRight
  simp

@[simp] theorem iso_braid_comp_left_assoc (X Y : P.External) (p : A.Slot X) :
    (iso (X.braid Y)).comp ((left _ _).comp p) = (right _ _).comp p := by
  simpa only [comp_assoc] using
    congrArg (fun q => q.comp p) (iso_braid_comp_left X Y)

@[simp] theorem iso_braid_comp_right_assoc (X Y : P.External) (p : A.Slot Y) :
    (iso (X.braid Y)).comp ((right _ _).comp p) = (left _ _).comp p := by
  simpa only [comp_assoc] using
    congrArg (fun q => q.comp p) (iso_braid_comp_right X Y)

@[simp] theorem iso_braid_symm (X Y : P.External) :
    iso (X.braid Y).symm = iso (Y.braid X) := by
  apply iso_comp_injective (X.braid Y)
  rw [iso_comp_symm]
  apply ext_lr <;> simp

@[simp] theorem iso_assoc_comp_ll_assoc (X Y Z : P.External) (p : A.Slot X) :
    (iso (X.assoc Y Z)).comp ((left _ _).comp ((left _ _).comp p)) = (left _ _).comp p := by
  simpa only [comp_assoc] using
    congrArg (fun q => q.comp p) (iso_assoc_comp_ll X Y Z)

@[simp] theorem iso_assoc_comp_lr_assoc (X Y Z : P.External) (p : A.Slot Y) :
    (iso (X.assoc Y Z)).comp ((left _ _).comp ((right _ _).comp p)) =
    (right _ _).comp ((left _ _).comp p) := by
  simpa only [comp_assoc] using
    congrArg (fun q => q.comp p) (iso_assoc_comp_lr X Y Z)

@[simp] theorem iso_assoc_comp_r_assoc (X Y Z : P.External) (p : A.Slot Z) :
    (iso (X.assoc Y Z)).comp ((right _ _).comp p) =
    (right _ _).comp ((right _ _).comp p) := by
  simpa only [comp_assoc] using
    congrArg (fun q => q.comp p) (iso_assoc_comp_r X Y Z)

@[simp] theorem iso_assoc_symm_comp_l (X Y Z : P.External) :
    (iso (X.assoc Y Z).symm).comp (left _ _) = (left _ _).comp (left _ _) := by
  apply iso_comp_injective (X.assoc Y Z)
  simp

@[simp] theorem iso_assoc_symm_comp_l_assoc (X Y Z : P.External) (p : A.Slot X) :
    (iso (X.assoc Y Z).symm).comp ((left _ _).comp p) =
    (left _ _).comp ((left _ _).comp p) := by
  simpa only [comp_assoc] using
    congrArg (fun q => q.comp p) (iso_assoc_symm_comp_l X Y Z)

@[simp] theorem iso_assoc_symm_comp_rl (X Y Z : P.External) :
    (iso (X.assoc Y Z).symm).comp ((right _ _).comp (left _ _)) =
    (left _ _).comp (right _ _) := by
  apply iso_comp_injective (X.assoc Y Z)
  simp

@[simp] theorem iso_assoc_symm_comp_rl_assoc (X Y Z : P.External) (p : A.Slot Y) :
    (iso (X.assoc Y Z).symm).comp ((right _ _).comp ((left _ _).comp p)) =
    (left _ _).comp ((right _ _).comp p) := by
  simpa only [comp_assoc] using
    congrArg (fun q => q.comp p) (iso_assoc_symm_comp_rl X Y Z)

@[simp] theorem iso_assoc_symm_comp_rr (X Y Z : P.External) :
    (iso (X.assoc Y Z).symm).comp ((right _ _).comp (right _ _)) = right _ _ := by
  apply iso_comp_injective (X.assoc Y Z)
  simp

@[simp] theorem iso_assoc_symm_comp_rr_assoc (X Y Z : P.External) (p : A.Slot Z) :
    (iso (X.assoc Y Z).symm).comp ((right _ _).comp ((right _ _).comp p)) =
    (right _ _).comp p := by
  simpa only [comp_assoc] using
    congrArg (fun q => q.comp p) (iso_assoc_symm_comp_rr X Y Z)

theorem of_change (e : S ≅ₓ T) (f : X ⊗ₓ T ≅ₓ Y) :
    of (((Iso.refl X).tens e).trans f) = of f := by
  rw [← iso_comp_left, ← iso_comp_left]
  simp

theorem iso_comp_of (e : Y ≅ₓ Z) (f : X ⊗ₓ S ≅ₓ Y) :
    (iso e).comp (of f) = of (f.trans e) := by
  rw [← iso_comp_left, ← iso_comp_left]
  simp

theorem of_comp_iso (f : X ⊗ₓ S ≅ₓ Y) (e : Z ≅ₓ X) :
    (of f).comp (iso e) = of ((e.tens (.refl S)).trans f) := by
  rw [← iso_comp_left, ← iso_comp_left]
  simp

theorem Backed.iso {p : X.Slot Y} (hp : p.Backed S) (e : S ≅ₓ T) : p.Backed T := by
  obtain ⟨f, rfl⟩ := hp
  exact ⟨_, of_change e.symm f⟩

theorem Backed.comp {p : X.Slot A} {q : Y.Slot X}
    (hp : p.Backed S) (hq : q.Backed T) :
    (p.comp q).Backed (T ⊗ₓ S) := by
  obtain ⟨f, rfl⟩ := hp
  obtain ⟨e, rfl⟩ := hq
  exact ⟨_, (comp_of f e).symm⟩

theorem Backed.iso_comp {p : X.Slot Y} (hp : p.Backed S) (e : Y ≅ₓ Z) :
    ((Slot.iso e).comp p).Backed S :=
  ((backed_iso e).comp hp).iso S.unitRight

theorem Backed.comp_iso {p : X.Slot Y} (hp : p.Backed S) (e : Z ≅ₓ X) :
    (p.comp (Slot.iso e)).Backed S :=
  (hp.comp (backed_iso e)).iso S.unitLeft

theorem Backed.tens {p : X.Slot A} {q : Y.Slot B}
    (hp : p.Backed S) (hq : q.Backed T) :
    (p.tens q).Backed (S ⊗ₓ T) := by
  obtain ⟨e, rfl⟩ := hp
  obtain ⟨f, rfl⟩ := hq
  exact ⟨_, (tens_of e f).symm⟩

theorem backed_unit_iff (p : X.Slot Y) :
    p.Backed P.unit ↔ ∃ e : X ≅ₓ Y, iso e = p := by
  constructor
  · rintro ⟨f, rfl⟩
    exact ⟨X.unitRight.symm.trans f, by rw [iso_trans, iso_unitRight_symm, iso_comp_left]⟩
  · rintro ⟨e, rfl⟩
    exact backed_iso e

end Core

/-- Tensor-apartness of two slots, i.e. they are the left and right
components of a single slot. -/
def Apart (p : X.Slot A) (q : Y.Slot A) : Prop :=
  ∃ r : (X ⊗ₓ Y).Slot A, r.comp (left X Y) = p ∧ r.comp (right X Y) = q

/-- Combine two apart slots in the same ambient to get a joint slot there. -/
def pair (p : X.Slot A) (q : Y.Slot A) (h : p.Apart q) : (X ⊗ₓ Y).Slot A :=
  h.choose

@[simp] theorem pair_comp_left (p : X.Slot A) (q : Y.Slot A) (h : p.Apart q) :
    (p.pair q h).comp (left X Y) = p :=
  h.choose_spec.1

@[simp] theorem pair_comp_right (p : X.Slot A) (q : Y.Slot A) (h : p.Apart q) :
    (p.pair q h).comp (right X Y) = q :=
  h.choose_spec.2

section Pair
variable [∀ i, Stage.Slot.Core (C i)]
variable {p : X.Slot A} {q : Y.Slot A}

@[simp] theorem pair_comp_left_assoc (p : X.Slot A) (q : Y.Slot A) (h : p.Apart q)
    (r : Z.Slot X) :
    (p.pair q h).comp ((left X Y).comp r) = p.comp r := by
  rw [← comp_assoc, pair_comp_left]

@[simp] theorem pair_comp_right_assoc (p : X.Slot A) (q : Y.Slot A) (h : p.Apart q)
    (r : Z.Slot Y) :
    (p.pair q h).comp ((right X Y).comp r) = q.comp r := by
  rw [← comp_assoc, pair_comp_right]

theorem Apart.symm (h : p.Apart q) : q.Apart p :=
  ⟨(p.pair q h).comp (iso (Y.braid X)), by simp, by simp⟩

theorem apart_comm : p.Apart q ↔ q.Apart p :=
  ⟨Apart.symm, Apart.symm⟩

theorem Apart.pre (h : p.Apart q) (f : S.Slot X) (g : T.Slot Y) :
    (p.comp f).Apart (q.comp g) :=
  ⟨(p.pair q h).comp (f.tens g), by simp, by simp⟩

theorem Apart.pre_left (h : p.Apart q) (f : S.Slot X) :
    (p.comp f).Apart q := by
  simpa using h.pre f (id Y)

theorem Apart.pre_right (h : p.Apart q) (g : T.Slot Y) :
    p.Apart (q.comp g) := by
  simpa using h.pre (id X) g

theorem Apart.post (h : p.Apart q) (f : A.Slot B) :
    (f.comp p).Apart (f.comp q) :=
  ⟨f.comp (p.pair q h), by simp, by simp⟩

theorem comp_pair (f : A.Slot B) (p : X.Slot A) (q : Y.Slot A) (h : p.Apart q) :
    f.comp (p.pair q h) = (f.comp p).pair (f.comp q) (h.post f) := by
  apply ext_lr <;> simp

theorem pair_comp_tens (p : X.Slot A) (q : Y.Slot A) (h : p.Apart q)
    (f : S.Slot X) (g : T.Slot Y) :
    (p.pair q h).comp (f.tens g) = (p.comp f).pair (q.comp g) (h.pre f g) := by
  apply ext_lr <;> simp

theorem Apart.tens {s : S.Slot B} {t : T.Slot B} (h : p.Apart q) (k : s.Apart t) :
    (p.tens s).Apart (q.tens t) := by
  refine ⟨((p.pair q h).tens (s.pair t k)).comp
    (iso (tensFac (.refl (X ⊗ₓ Y)) (.refl (S ⊗ₓ T)))), ?_, ?_⟩
  all_goals apply ext_lr <;> simp [tensFac]

theorem apart_left_right (X Y : P.External) : (left X Y).Apart (right X Y) :=
  ⟨id _, id_comp _, id_comp _⟩

@[simp] theorem pair_left_right (X Y : P.External) :
    (left X Y).pair (right X Y) (apart_left_right X Y) = id _ := by
  apply ext_lr <;> simp

theorem apart_left_right_comp (p : X.Slot A) (q : Y.Slot B) :
    ((left A B).comp p).Apart ((right A B).comp q) :=
  (apart_left_right A B).pre p q

@[simp] theorem pair_left_right_comp (p : X.Slot A) (q : Y.Slot B) :
    ((left A B).comp p).pair ((right A B).comp q) (apart_left_right_comp p q) = p.tens q := by
  apply ext_lr <;> simp

theorem apart_unit_left (p : X.Slot A) : (unit A).Apart p :=
  ⟨p.comp (iso X.unitLeft), ext_unit _ _, by simp⟩

theorem apart_unit_right (p : X.Slot A) : p.Apart (unit A) :=
  (apart_unit_left p).symm

theorem pair_unit_left (p : X.Slot A) :
    (unit A).pair p (apart_unit_left p) = p.comp (iso X.unitLeft) :=
  ext_lr (ext_unit _ _) (by simp)

theorem pair_unit_right (p : X.Slot A) :
    p.pair (unit A) (apart_unit_right p) = p.comp (iso X.unitRight) :=
  ext_lr (by simp) (ext_unit _ _)

end Pair

variable {p : X.Slot A} {q : Y.Slot A}

theorem Apart.fin [∀ i, Stage.Slot.Core (C i)] (h : p.Apart q) (i : ι) :
    (p.fin i).Apart (q.fin i) := by
  obtain ⟨r, rfl, rfl⟩ := h
  simp only [extproj]
  exact ⟨r.fin i, rfl, rfl⟩

theorem Apart.lim [Stage.Slot.Core D] (h : p.Apart q) :
    p.lim.Apart q.lim := by
  obtain ⟨r, rfl, rfl⟩ := h
  simp only [extproj]
  exact ⟨r.lim, rfl, rfl⟩

@[simp, extproj] theorem pair_fin [∀ i, Stage.Slot.Core (C i)]
    (p : X.Slot A) (q : Y.Slot A) (h : p.Apart q) (i : ι) :
    (p.pair q h).fin i = (p.fin i).pair (q.fin i) (h.fin i) := by
  apply Stage.Slot.ext_lr
  · rw [Stage.Slot.pair_comp_left]
    simpa only [extproj] using congrArg (·.fin i) (pair_comp_left p q h)
  · rw [Stage.Slot.pair_comp_right]
    simpa only [extproj] using congrArg (·.fin i) (pair_comp_right p q h)

@[simp, extproj] theorem pair_lim [Stage.Slot.Core D]
    (p : X.Slot A) (q : Y.Slot A) (h : p.Apart q) :
    (p.pair q h).lim = p.lim.pair q.lim h.lim := by
  apply Stage.Slot.ext_lr
  · rw [Stage.Slot.pair_comp_left]
    simpa only [extproj] using congrArg lim (pair_comp_left p q h)
  · rw [Stage.Slot.pair_comp_right]
    simpa only [extproj] using congrArg lim (pair_comp_right p q h)

section Interchange
variable [∀ i, Stage.Slot.Core (C i)]

@[simp] theorem iso_interchange_comp_left (X Y Z T : P.External) :
    (iso (X.interchange Y Z T)).comp (left _ _) = (left X Z).tens (left Y T) := by
  ext i : 1; simp only [extproj, Stage.Slot.iso_interchange_comp_left]

@[simp] theorem iso_interchange_comp_right (X Y Z T : P.External) :
    (iso (X.interchange Y Z T)).comp (right _ _) = (right X Z).tens (right Y T) := by
  ext i : 1; simp only [extproj, Stage.Slot.iso_interchange_comp_right]

@[simp] theorem iso_interchange_comp_left_assoc
    (X Y Z T : P.External) (p : A.Slot (X ⊗ₓ Y)) :
    (iso (X.interchange Y Z T)).comp ((left _ _).comp p) =
      ((left X Z).tens (left Y T)).comp p := by
  rw [← comp_assoc, iso_interchange_comp_left]

@[simp] theorem iso_interchange_comp_right_assoc
    (X Y Z T : P.External) (p : A.Slot (Z ⊗ₓ T)) :
    (iso (X.interchange Y Z T)).comp ((right _ _).comp p) =
      ((right X Z).tens (right Y T)).comp p := by
  rw [← comp_assoc, iso_interchange_comp_right]

@[simp] theorem iso_interchange_symm (X Y Z T : P.External) :
    iso (X.interchange Y Z T).symm = iso (X.interchange Z Y T) := by
  apply iso_comp_injective (X.interchange Y Z T)
  rw [iso_comp_symm]
  apply ext_lr <;> apply ext_lr <;> simp

theorem pair_tens {s : S.Slot B} {t : T.Slot B} (h : p.Apart q) (k : s.Apart t) :
    (p.tens s).pair (q.tens t) (h.tens k) =
    ((p.pair q h).tens (s.pair t k)).comp (iso (X.interchange S Y T)) := by
  apply ext_lr <;> apply ext_lr <;> simp

end Interchange

/-! ### Action on cuts -/

theorem Backed.fin_vol [∀ i, (C i).TensorVol]
    {p : X.Slot Y} (hp : p.Backed S) (i : ι) :
    (Y.fin i).vol = (X.fin i).vol * (S.fin i).vol :=
  (hp.fin i).vol

theorem Backed.lim_vol [D.TensorVol]
    {p : X.Slot Y} (hp : p.Backed S) :
    Y.lim.vol = X.lim.vol * S.lim.vol :=
  hp.lim.vol

variable [P.Exact] [∀ i, (C i).TensorVol] [∀ i, (C i).Strict] [D.TensorVol] [D.Strict]

/-- Slot cylinder. Unlike slot composition, projects definitionally. -/
@[implicit_reducible] def cut (p : X.Slot Y) (U : X.Cut) : Y.Cut where
  fin i := (p.fin i).cut (U.fin i)
  lim := p.lim.cut U.lim
  link := by
    obtain ⟨S, e, rfl⟩ := p.rep
    simp only [of_fin, of_lim, Stage.Slot.of_cut]
    exact (e.hom.map (U ⊗ₛₓ ⊤)).link

@[simp, extproj] theorem cut_fin (p : X.Slot Y) (U : X.Cut) (i : ι) :
    (p.cut U).fin i = (p.fin i).cut (U.fin i) := rfl

@[simp, extproj] theorem cut_lim (p : X.Slot Y) (U : X.Cut) :
    (p.cut U).lim = p.lim.cut U.lim := rfl

theorem cut_mono (p : X.Slot Y) : Monotone p.cut :=
  fun _ _ h i => (p.fin i).cut_mono (h i)

@[simp] theorem cut_top (p : X.Slot Y) : p.cut ⊤ = ⊤ :=
  Cut.ext fun i => (p.fin i).cut_top

@[simp] theorem cut_bot (p : X.Slot Y) : p.cut ⊥ = ⊥ :=
  Cut.ext fun i => (p.fin i).cut_bot

@[simp] theorem cut_sup (p : X.Slot Y) (U V : X.Cut) :
    p.cut (U ⊔ V) = p.cut U ⊔ p.cut V :=
  Cut.ext fun i => (p.fin i).cut_sup _ _

@[simp] theorem cut_inf [∀ i, (C i).TensorFlat]
    (p : X.Slot Y) (U V : X.Cut) :
    p.cut (U ⊓ V) = p.cut U ⊓ p.cut V :=
  Cut.ext fun i => (p.fin i).cut_inf _ _

theorem of_cut (e : X ⊗ₓ S ≅ₓ Y) (U : X.Cut) :
    (of e).cut U = e.hom.map (U ⊗ₛₓ ⊤) :=
  Cut.ext fun i => Stage.Slot.of_cut (e.fin i) _

@[simp] theorem left_cut (U : X.Cut) (Y : P.External) :
    (left X Y).cut U = U ⊗ₛₓ ⊤ :=
  Cut.ext fun i => Stage.Slot.left_cut (U.fin i) _

@[simp] theorem right_cut (X : P.External) (V : Y.Cut) :
    (right X Y).cut V = ⊤ ⊗ₛₓ V :=
  Cut.ext fun i => Stage.Slot.right_cut _ (V.fin i)

@[simp] theorem iso_cut (e : X ≅ₓ Y) (U : X.Cut) :
    (iso e).cut U = e.hom.map U :=
  Cut.ext fun i => Stage.Slot.iso_cut (e.fin i) _

@[simp] theorem id_cut (U : X.Cut) : (id X).cut U = U :=
  Cut.ext fun i => Stage.Slot.id_cut (U.fin i)

theorem Backed.len_lim_cut {p : X.Slot Y} (hp : p.Backed S) (U : X.Cut) :
    HeckeWeil.AR.len (p.cut U).lim = HeckeWeil.AR.len U.lim * S.lim.vol :=
  hp.lim.len_cut U.lim

variable [∀ i, Stage.Slot.Core (C i)]

@[simp] theorem comp_cut (q : Y.Slot Z) (p : X.Slot Y) (U : X.Cut) :
    (q.comp p).cut U = q.cut (p.cut U) := by
  ext i : 1
  simp only [extproj, Stage.Slot.comp_cut]

@[simp] theorem tens_cut (p : X.Slot A) (q : Y.Slot B) (U : X.Cut) (V : Y.Cut) :
    (p.tens q).cut (U ⊗ₛₓ V) = p.cut U ⊗ₛₓ q.cut V := by
  ext i : 1
  simp only [extproj, Stage.Slot.tens_cut]

@[simp] theorem tens_cut_cross (p : X.Slot A) (q : Y.Slot B) (U : X.Cut) (V : Y.Cut) :
    (p.tens q).cut (U.cross V) = (p.cut U).cross (q.cut V) := by
  ext i : 1
  simp only [extproj, Stage.Slot.tens_cut_cross]

end Slot
end OAI.NumberTheory.ShaFiniteness.Stage.Transport.External
