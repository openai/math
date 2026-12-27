module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Localize

/-!
# Pullback on derived morphisms
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box

open Plate CategoryTheory

variable {X Y Z : Land} {A B C : Box X} {i j k : ℤ}

def pullOp (f : Y ⟶ X) : RawOp (pull f) where
  map := rp f
  map_rid := by intro A; rfl
  map_comp := by intros; rfl

theorem clean_pull (f : Y ⟶ X) (A : Box X) : (pullOp f).Clean A :=
  (A.qi_embed.rp f).iso

/-- Pullback on derived morphisms. -/
def pb (f : Y ⟶ X) : (A ⟶ B) →+ (pull f A ⟶ pull f B) :=
  (pullOp f).act

@[simp] theorem pb_id (f : Y ⟶ X) (A : Box X) : pb f (𝟙 A) = 𝟙 (pull f A) :=
  (pullOp f).act_id (clean_pull ..)

@[reassoc, simp] theorem pb_comp (f : Y ⟶ X) (s : A ⟶ B) (t : B ⟶ C) :
    pb f (s ≫ t) = pb f s ≫ pb f t :=
  (pullOp f).act_comp (clean_pull ..) (clean_pull ..) s t

instance (f : Y ⟶ X) (s : A ⟶ B) [IsIso s] : IsIso (pb f s) :=
  (pullOp f).isIso_act (clean_pull ..) (clean_pull ..) s

@[simp] theorem pb_inv (f : Y ⟶ X) (s : A ⟶ B) [IsIso s] :
    pb f (inv s) = inv (pb f s) := by
  rw [← cancel_epi (pb f s), ← pb_comp]
  simp

@[simp] theorem pb_eqToHom (f : Y ⟶ X) (e : A = B) :
    pb f (eqToHom e) = eqToHom (congrArg (pull f) e) := by
  subst e
  exact pb_id ..

theorem Deg.pb {s : A ⟶ B} (ds : Deg i s) (f : Y ⟶ X) :
    Deg i (pb f s) :=
  (pullOp f).deg_act ds

@[simp] theorem part_pb (f : Y ⟶ X) (i) (s : A ⟶ B) :
    part i (pb f s) = pb f (part i s) :=
  (pullOp f).part_act i s

@[simp] theorem odd_pb (f : Y ⟶ X) (s : A ⟶ B) : odd (pb f s) = pb f (odd s) :=
  (pullOp f).odd_act s

@[simp] theorem par_pb (f : Y ⟶ X) (i) (s : A ⟶ B) :
    par i (pb f s) = pb f (par i s) :=
  (pullOp f).par_act i s

def pbHom (f : Y ⟶ X) : (A.D B).Hom ((pull f A).D (pull f B)) :=
  (pullOp f).actHom

@[simp] theorem pbHom_apply (f : Y ⟶ X) (s : A ⟶ B) : pbHom f s = pb f s := rfl

@[simp] theorem pb_toD (f : Y ⟶ X) (u : (A.raw B).H) :
    pb f (toD u) = toD ((rp f).H u) :=
  (pullOp f).act_toD (clean_pull ..) u

@[reassoc] theorem pb_dcl (f : Y ⟶ X) {u : A.raw B} (hu : (A.raw B).Cycle u) :
    pb f (dcl u) = dcl (rp f u) :=
  (pullOp f).act_dcl (clean_pull ..) hu

@[simp] theorem id_pb (s : A ⟶ B) : pb (𝟙 X) s = s := by
  obtain ⟨u, hu, e⟩ := exists_rep s
  have r : pb (𝟙 X) (dcl B.embed) = dcl B.embed :=
    pb_dcl _ B.closed_embed.cyc
  apply (cancel_mono (pb (𝟙 X) (dcl B.embed))).mp
  rw [← pb_comp, ← e, pb_dcl _ hu, r]
  exact e

private theorem pb_pb_dcl (g : Z ⟶ Y) (f : Y ⟶ X) {u : A.raw B}
    (hu : (A.raw B).Cycle u) :
    pb g (pb f (dcl u)) = pb (g ≫ f) (dcl u) := by
  rw [pb_dcl _ hu, pb_dcl _ ((rp f).cycle hu), pb_dcl _ hu]
  rfl

@[reassoc] theorem pb_pb (g : Z ⟶ Y) (f : Y ⟶ X) (s : A ⟶ B) :
    pb g (pb f s) = pb (g ≫ f) s := by
  obtain ⟨u, hu, e⟩ := exists_rep s
  apply (cancel_mono (pb g (pb f (dcl B.embed)))).mp
  rw [← pb_comp, ← pb_comp, ← e, pb_pb_dcl _ _ hu,
    pb_pb_dcl _ _ B.closed_embed.cyc, e, pb_comp]

@[reassoc] theorem comp_pb (g : Z ⟶ Y) (f : Y ⟶ X) (s : A ⟶ B) :
    pb (g ≫ f) s = pb g (pb f s) :=
  (pb_pb ..).symm

/-! ## Transport -/

variable {f g h : Y ⟶ X}

/-- The identification on pullback along equal base arrows.
Defeq `eqToHom` (so just identity if the pullbacks already agree
definitionally). -/
@[instance_reducible]
def reindex (e : f=g) (A : Box X) : pull f A ⟶ pull g A :=
  eqToHom (congrArg (fun t => pull t A) e)

@[simp] theorem reindex_refl (f : Y ⟶ X) (A : Box X) :
    reindex (rfl : f=f) A = 𝟙 _ := rfl

instance (e : f=g) (A : Box X) : IsIso (reindex e A) := by
  subst e
  rw [reindex_refl]
  infer_instance

@[simp] theorem deg_reindex (e : f=g) (A : Box X) : Deg 0 (reindex e A) :=
  deg_eqToHom _

@[simp] theorem inv_reindex (e : f=g) (A : Box X) :
    inv (reindex e A) = reindex e.symm A := by
  subst e; simp

@[reassoc (attr := simp)] theorem reindex_trans (e : f=g) (e' : g=h) (A : Box X) :
    reindex e A ≫ reindex e' A = reindex (e.trans e') A := by
  subst e; subst e'; simp

@[simp] theorem pb_reindex (k : Z ⟶ Y) (e : f=g) (A : Box X) :
    pb k (reindex e A) = reindex (congrArg (k ≫ ·) e) A := by
  subst e; exact pb_id ..

theorem reindex_pull (e : f=g) (k : X ⟶ Z) (A : Box Z) :
    reindex e (pull k A) = reindex (congrArg (· ≫ k) e) A := rfl

@[reassoc] theorem pb_reindex_comm (e : f=g) (s : A ⟶ B) :
    pb f s ≫ reindex e B = reindex e A ≫ pb g s := by
  subst e; simp

theorem pb_congr (e : f=g) (s : A ⟶ B) :
    pb f s = reindex e A ≫ pb g s ≫ reindex e.symm B := by
  subst e; simp

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box
