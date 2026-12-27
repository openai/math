module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Laws
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Elementary

/-!
# Cloud linear algebra via carry relations
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

open H2 H.Row Mat

variable {A B C D : Slot} [Live A] [Live B] [Live C] [Live D] {e : Env}
variable {X X' : Cloud e A} {Y Y' : Cloud e B} {Z : Cloud e C} {f : Op B A}

namespace Cloud

theorem Carry.of_le (h : X ≤ X') : X.Carry 1 X' := carry_one.mpr h
theorem Carry.one : X.Carry 1 X := .of_le le_rfl

theorem Carry.mono (h : X.Carry f Y) (hX : X' ≤ X) (hY : Y ≤ Y') : X'.Carry f Y' := by
  simpa using ((Carry.of_le hX).mm h).mm (.of_le hY)

theorem extend_le (h : e.Admits f) :
    X.extend f Y ≤ Y' ↔ X.Carry f Y' ∧ Y ≤ Y' := by
  rw [← carry_one, carry_extend h, one_mm, carry_one]

theorem le_cut (h : e.Admits f) :
    X' ≤ X.cut f Y ↔ X' ≤ X ∧ X'.Carry f Y := by
  rw [← carry_one, carry_cut h, mm_one, carry_one]

theorem Carry.extend (h : e.Admits f) (X : Cloud e A) (Y : Cloud e B) :
    X.Carry f (X.extend f Y) := ((extend_le h).mp le_rfl).1

theorem le_extend (h : e.Admits f) (X : Cloud e A) (Y : Cloud e B) : Y ≤ X.extend f Y :=
  ((extend_le h).mp le_rfl).2

theorem Carry.cut (h : e.Admits f) (X : Cloud e A) (Y : Cloud e B) :
    (X.cut f Y).Carry f Y := ((le_cut h).mp le_rfl).2

theorem cut_le (h : e.Admits f) (X : Cloud e A) (Y : Cloud e B) : X.cut f Y ≤ X :=
  ((le_cut h).mp le_rfl).1

theorem Carry.cut_eq (h : X.Carry f Y) : X.cut f Y = X :=
  le_antisymm (cut_le h.admits X Y) ((le_cut h.admits).mpr ⟨le_rfl, h⟩)

theorem extend_mono (h : e.Admits f) (hX : X ≤ X') (hY : Y ≤ Y') :
    X.extend f Y ≤ X'.extend f Y' :=
  (extend_le h).mpr ⟨(Carry.extend h X' Y').mono hX le_rfl, hY.trans (le_extend h X' Y')⟩

theorem cut_mono (h : e.Admits f) (hX : X ≤ X') (hY : Y ≤ Y') :
    X.cut f Y ≤ X'.cut f Y' :=
  (le_cut h).mpr ⟨(cut_le h X Y).trans hX, (Carry.cut h X Y).mono le_rfl hY⟩

end Cloud

open Cloud

namespace Env.Admits

theorem zero (h : e.Peers A B) : e.Admits (0 : Op B A) := Env.admits h .zero
theorem one : e.Admits (1 : Op A A) := Env.admits .refl .one

theorem mm {g : Op C B} (hg : e.Admits g) (hf : e.Admits f) : e.Admits (g ◆ f) :=
  ((Carry.extend hf 0 0).mm (Carry.extend hg _ 0)).admits

theorem kron {g : Op D C} (hf : e.Admits f) (hg : e.Admits g) : e.Admits (f ⍟ g) :=
  ((Carry.extend hf 0 0).kron (Carry.extend hg 0 0)).admits

theorem add {g} (hf : e.Admits f) (hg : e.Admits g) : e.Admits (f + g) :=
  (((Carry.extend hf 0 0).mono le_rfl (le_extend hg 0 _)).add (Carry.extend hg 0 _)).admits

theorem neg (hf : e.Admits f) : e.Admits (-f) := by
  simpa using hf.mm (Env.admits .refl (.neg .one))

end Env.Admits

namespace Cloud

@[simp] theorem extend_one (X X' : Cloud e A) : X.extend 1 X' = X ⊔ X' :=
  eq_of_forall_ge_iff fun _ => by rw [extend_le .one, carry_one, sup_le_iff]

@[simp] theorem cut_one (X X' : Cloud e A) : X.cut 1 X' = X ⊓ X' :=
  eq_of_forall_le_iff fun _ => by rw [le_cut .one, carry_one, le_inf_iff]

@[simp] theorem carry_sup :
    (X ⊔ X').Carry f Y ↔ X.Carry f Y ∧ X'.Carry f Y := by
  rw [← extend_one, carry_extend .one, mm_one]

@[simp] theorem carry_inf :
    X.Carry f (Y ⊓ Y') ↔ X.Carry f Y ∧ X.Carry f Y' := by
  rw [← cut_one, carry_cut .one, one_mm]

theorem extend_sup_left (h : e.Admits f) (X X' : Cloud e A) (Y : Cloud e B) :
    (X ⊔ X').extend f Y = X.extend f Y ⊔ X'.extend f Y :=
  eq_of_forall_ge_iff fun _ => by simp only [extend_le h, carry_sup, sup_le_iff]; tauto

theorem extend_sup_right (h : e.Admits f) (X : Cloud e A) (Y Y' : Cloud e B) :
    X.extend f (Y ⊔ Y') = X.extend f Y ⊔ Y' :=
  eq_of_forall_ge_iff fun _ => by simp only [extend_le h, sup_le_iff, and_assoc]

theorem cut_inf_right (h : e.Admits f) (X : Cloud e A) (Y Y' : Cloud e B) :
    X.cut f (Y ⊓ Y') = X.cut f Y ⊓ X.cut f Y' :=
  eq_of_forall_le_iff fun _ => by simp only [le_cut h, carry_inf, le_inf_iff]; tauto

theorem cut_inf_left (h : e.Admits f) (X X' : Cloud e A) (Y : Cloud e B) :
    (X ⊓ X').cut f Y = X ⊓ X'.cut f Y :=
  eq_of_forall_le_iff fun _ => by simp only [le_cut h, le_inf_iff, and_assoc]

end Cloud

/-! Carry isomorphisms witnessed by a pair of relations. -/

namespace Env.Ready

variable {u : BasisChange B A}

theorem tame (hu : e.Tame u.mat) (hi : e.Tame u.inv) : e.Ready u :=
  (Env.ready_iff _).mpr ⟨Env.admits (.change u.symm) hu, Env.admits (.change u) hi⟩

theorem unitary (hu : u.Unitary) : e.Ready u :=
  tame (Place.Cost.unitary hu).tame (Place.Cost.unitary hu.symm).tame

theorem refl : e.Ready (.refl A) := unitary .refl

theorem perm (e' : Reindex A B) : e.Ready (.perm e') := unitary (.perm e')

theorem admits (h : e.Ready u) : e.Admits u.mat := ((Env.ready_iff _).mp h).1

theorem symm (h : e.Ready u) : e.Ready u.symm :=
  (Env.ready_iff _).mpr ((Env.ready_iff _).mp h).symm

theorem mul (h : e.Ready u) {v : BasisChange A C} (g : e.Ready v) : e.Ready (u.mul v) :=
  (Env.ready_iff _).mpr ⟨h.admits.mm g.admits, g.symm.admits.mm h.symm.admits⟩

theorem kron (h : e.Ready u) {v : BasisChange D C} (g : e.Ready v) : e.Ready (u.kron v) :=
  (Env.ready_iff _).mpr ⟨h.admits.kron g.admits, h.symm.admits.kron g.symm.admits⟩

end Env.Ready

namespace Cloud

/-- Characterize a register isomorphism by mutual carry. -/
structure Matches (X : Cloud e A) (u : BasisChange B A) (Y : Cloud e B) : Prop where
  fwd : X.Carry u.mat Y
  bwd : Y.Carry u.inv X

variable {u : BasisChange B A}

namespace Matches

theorem ready (h : X.Matches u Y) : e.Ready u :=
  (Env.ready_iff _).mpr ⟨h.fwd.admits, h.bwd.admits⟩

theorem refl (X : Cloud e A) : X.Matches (.refl A) X := ⟨.one, .one⟩

theorem act (hu : e.Ready u) (X : Cloud e A) : X.Matches u (act u X) :=
  ⟨(carry_act hu X).1, (carry_act hu X).2⟩

theorem symm (h : X.Matches u Y) : Y.Matches u.symm X := ⟨h.bwd, h.fwd⟩

theorem trans (h : X.Matches u Y) {v} (g : Y.Matches v Z) : X.Matches (v.mul u) Z :=
  ⟨h.fwd.mm g.fwd, g.bwd.mm h.bwd⟩

theorem kron (h : X.Matches u Y) {W : Cloud e D} {v} (g : Z.Matches v W) :
    (X.ten Z).Matches (u.kron v) (Y.ten W) :=
  ⟨h.fwd.kron g.fwd, h.bwd.kron g.bwd⟩

theorem out (h : X.Matches u Y) {g : Op C B} :
    Y.Carry g Z ↔ X.Carry (g ◆ u.mat) Z := by
  refine ⟨h.fwd.mm, fun k => ?_⟩
  simpa using h.bwd.mm k

theorem into (h : X.Matches u Y) {g : Op A C} :
    Z.Carry (u.mat ◆ g) Y ↔ Z.Carry g X := by
  refine ⟨fun k => ?_, fun k => k.mm h.fwd⟩
  simpa using k.mm h.bwd

theorem le_iff (h : X.Matches u Y) (h' : X'.Matches u Y') : Y ≤ Y' ↔ X ≤ X' := by
  rw [← carry_one, h.out, one_mm, ← carry_one, h'.into.symm, mm_one]

theorem act_eq (h : X.Matches u Y) : Cloud.act u X = Y := by
  have g := act h.ready X
  exact le_antisymm ((g.le_iff h).mpr le_rfl) ((h.le_iff g).mpr le_rfl)

theorem perm (s : Reindex A B) (X : Cloud e A) :
    X.Matches (.perm s) (Cloud.perm s X) := act (.perm s) _

theorem lift (s) (X : Cloud e A) : X.Matches (e.lift A s) (shift s X) :=
  ⟨carry_lift s _, by simpa using carry_lift (-s) (shift s X)⟩

end Matches

@[simp] theorem act_refl (X : Cloud e A) : act (.refl A) X = X := (Matches.refl X).act_eq

theorem act_mul {v : BasisChange C B} (hv : e.Ready v) (hu : e.Ready u) (X : Cloud e A) :
    act (v.mul u) X = act v (act u X) :=
  ((Matches.act hu _).trans (.act hv _)).act_eq

theorem act_kron (hu : e.Ready u) {v : BasisChange D C} (hv : e.Ready v)
    (X : Cloud e A) (Z : Cloud e C) :
    act (u.kron v) (X.ten Z) = (act u X).ten (act v Z) :=
  ((Matches.act hu _).kron (.act hv _)).act_eq

theorem act_symm_act (hu : e.Ready u) (X : Cloud e A) : act u.symm (act u X) = X :=
  (Matches.act hu X).symm.act_eq

theorem act_act_symm (hu : e.Ready u) (Y : Cloud e B) : act u (act u.symm Y) = Y :=
  act_symm_act hu.symm Y

theorem act_le (hu : e.Ready u) : act u X ≤ act u X' ↔ X ≤ X' :=
  (Matches.act hu _).le_iff (.act hu _)

/-- Action as order isomorphism. -/
@[expose] def actIso (hu : e.Ready u) : Cloud e A ≃o Cloud e B where
  toFun := act u
  invFun := act u.symm
  left_inv := act_symm_act hu
  right_inv := act_act_symm hu
  map_rel_iff' := act_le hu

theorem act_sup (hu : e.Ready u) (X X' : Cloud e A) :
    act u (X ⊔ X') = act u X ⊔ act u X' := (actIso hu).map_sup X X'

theorem act_inf (hu : e.Ready u) (X X' : Cloud e A) :
    act u (X ⊓ X') = act u X ⊓ act u X' := (actIso hu).map_inf X X'

theorem act_zero (hu : u.Unitary) : act (e:=e) u 0 = 0 := by
  apply Matches.act_eq
  constructor
  · simpa using Carry.cost (e:=e) (.change u.symm) (.unitary hu)
  · simpa using Carry.cost (e:=e) (.change u) (.unitary hu.symm)

@[simp] theorem perm_zero (s : Reindex A B) : perm (e:=e) s 0 = 0 :=
  act_zero (.perm s)

theorem vol_act_unitary (hu : u.Unitary) (X : Cloud e A) : vol (act u X) = vol X := by
  have h := vol_act (e:=e) (.unitary hu) 0
  rw [act_zero hu, vol_zero, vol_zero, zero_add] at h
  rw [vol_act (.unitary hu), ← h, add_zero]

@[simp] theorem vol_perm (s : Reindex A B) (X : Cloud e A) : vol (perm s X) = vol X :=
  vol_act_unitary (.perm s) _

@[simp] theorem perm_refl (X : Cloud e A) : perm (.refl A) X = X := by
  have h : BasisChange.perm (.refl A) = .refl A := by apply BasisChange.ext; simp
  simp [perm, h]

@[simp] theorem perm_symm_perm (s : Reindex A B) (X : Cloud e A) : perm s.symm (perm s X) = X :=
  act_symm_act (.perm s) X

@[simp] theorem perm_perm_symm (s : Reindex A B) (Y : Cloud e B) : perm s (perm s.symm Y) = Y :=
  act_act_symm (.perm s) Y

theorem perm_trans (s : Reindex A B) (t : Reindex B C) (X : Cloud e A) :
    perm (s.trans t) X = perm t (perm s X) := by
  unfold perm
  rw [← act_mul (.perm t) (.perm s)]
  congr 1
  apply BasisChange.ext
  simp

variable {X₂ : Cloud e C} {Y₂ : Cloud e D}

section
variable {u : BasisChange C A} {v : BasisChange D B} {g : Op D C}

/-- Change of coordinates. -/
theorem Matches.carry
    (h : X.Matches u X₂) (k : Y.Matches v Y₂) (comm : v.mat ◆ f = g ◆ u.mat) :
    X₂.Carry g Y₂ ↔ X.Carry f Y := by rw [h.out, ← comm, k.into]

theorem admits_change (hu : e.Ready u) (hv : e.Ready v) (hf : e.Admits f)
    (comm : v.mat ◆ f = g ◆ u.mat) : e.Admits g := by
  have h := (hv.admits.mm hf).mm hu.symm.admits
  rwa [comm, BasisChange.symm_mat, mm_assoc, u.mi, mm_one] at h

theorem Matches.extend (h : X.Matches u X₂) (k : Y.Matches v Y₂) (hf : e.Admits f)
    (comm : v.mat ◆ f = g ◆ u.mat) :
    (X.extend f Y).Matches v (X₂.extend g Y₂) := by
  have hg := admits_change h.ready k.ready hf comm
  constructor
  · rw [carry_extend hf, comm]
    exact ⟨h.fwd.mm (.extend hg ..), k.fwd.mono le_rfl (le_extend hg ..)⟩
  · rw [carry_extend hg, h.out, mm_assoc, ← comm, v.im_assoc]
    exact ⟨.extend hf .., k.bwd.mono le_rfl (le_extend hf ..)⟩

theorem Matches.cut (h : X.Matches u X₂) (k : Y.Matches v Y₂) (hf : e.Admits f)
    (comm : v.mat ◆ f = g ◆ u.mat) :
    (X.cut f Y).Matches u (X₂.cut g Y₂) := by
  have hg := admits_change h.ready k.ready hf comm
  constructor
  · rw [carry_cut hg, ← comm, k.into]
    exact ⟨h.fwd.mono (cut_le hf ..) le_rfl, .cut hf ..⟩
  · rw [carry_cut hf, ← k.into, ← mm_assoc, comm, mm_assoc, u.mi, mm_one]
    exact ⟨h.bwd.mono (cut_le hg ..) le_rfl, .cut hg ..⟩

theorem Matches.leak (h : X.Matches u X₂) (k : Y.Matches v Y₂) (hf : e.Admits f)
    (comm : v.mat ◆ f = g ◆ u.mat) : X₂.leak g Y₂ = X.leak f Y := by
  unfold Cloud.leak
  rw [← (h.extend k hf comm).act_eq, ← k.act_eq, vol_act k.ready, vol_act k.ready]
  abel

end

theorem carry_act_iff (hu : e.Ready u) : X.Carry u.mat Y ↔ act u X ≤ Y := by
  rw [← carry_one, (Matches.act hu X).out, one_mm]

theorem extend_act (hu : e.Ready u) (X : Cloud e A) (Y : Cloud e B) :
    X.extend u.mat Y = act u X ⊔ Y :=
  eq_of_forall_ge_iff fun _ => by rw [extend_le hu.admits, carry_act_iff hu, sup_le_iff]

theorem leak_act (hu : e.Ready u) (X : Cloud e A) (Y : Cloud e B) :
    X.leak u.mat Y = gap (act u X) Y := by rw [leak, extend_act hu]; rfl

@[simp] theorem leak_one : X.leak 1 X' = gap X X' := by rw [leak, extend_one]; rfl

@[simp] theorem act_lift (s) (X : Cloud e A) : act (e.lift A s) X = shift s X :=
  (Matches.lift s X).act_eq

@[simp] theorem carry_shift_shift (s) :
    (shift s X).Carry f (shift s Y) ↔ X.Carry f Y :=
  (Matches.lift ..).carry (.lift ..) (by simp)

theorem Carry.shift (h : X.Carry f Y) (s) : (shift s X).Carry f (shift s Y) := by simpa

theorem Matches.shift (h : X.Matches u Y) (s) : (shift s X).Matches u (shift s Y) :=
  ⟨h.fwd.shift _, h.bwd.shift _⟩

theorem act_shift (hu : e.Ready u) (s) (X : Cloud e A) :
    act u (shift s X) = shift s (act u X) :=
  ((Matches.act hu _).shift _).act_eq

theorem carry_coin (s) :
    X.Carry (e.coin s • f) Y ↔ (shift s X).Carry f Y := by
  rw [(Matches.lift s X).out]; simp

theorem extend_shift (hf : e.Admits f) (s) (X : Cloud e A) (Y : Cloud e B) :
    (shift s X).extend f (shift s Y) = shift s (X.extend f Y) := by
  rw [← act_lift s (X.extend f Y)]
  exact ((Matches.lift ..).extend (.lift ..) hf (by simp)).act_eq.symm

theorem cut_shift (hf : e.Admits f) (s) (X : Cloud e A) (Y : Cloud e B) :
    (shift s X).cut f (shift s Y) = shift s (X.cut f Y) := by
  rw [← act_lift s (X.cut f Y)]
  exact ((Matches.lift ..).cut (.lift ..) hf (by simp)).act_eq.symm

theorem leak_shift (hf : e.Admits f) (s) (X : Cloud e A) (Y : Cloud e B) :
    (shift s X).leak f (shift s Y) = X.leak f Y :=
  (Matches.lift ..).leak (.lift ..) hf (by simp)

end Cloud

theorem Env.Ready.lift (s) : e.Ready (e.lift A s) :=
  (Matches.lift s (0 : Cloud e A)).ready

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
