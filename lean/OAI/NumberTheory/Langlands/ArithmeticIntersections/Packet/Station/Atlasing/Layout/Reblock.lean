module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Station.Atlasing.Layout
public import OAI.NumberTheory.Langlands.ArrayBasic
public import OAI.NumberTheory.Langlands.RawPP.Hom.PPHomBasic

import OAI.NumberTheory.Langlands.PP.CutsBasic
import OAI.NumberTheory.Langlands.RawPP.Hom.HomFinset

/-!
# Copying predicates between blocked contexts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Station.Atlasing

open Set
open scoped Ac

namespace Layout

open Mat

variable (L : Layout) {X Y Z : Word} {a b : Mat}

/-- Read arrays in blocks of the word shape. -/
@[implicit_reducible] def block (X : Word) : AF Mat Mat where
  obj a := Mat.prod a (L.mat X)
  map u := kron u (aid _)
  map_aid _ := kron_aid
  map_seq _ _ := by rw [kron_seq, Mor.aid_seq]
  map_add _ _ := add_kron ..

variable {L} {f : X.Ar Y}

def Copy.axis (u : L.Copy f) (a : Mat) :
    Idx (L.block X a) → Idx (L.block Y a) :=
  fun p => (p.1, u.run p.2)

theorem axis_joint {u v : L.Copy f} {p q} (e : u.axis a p = v.axis a q) :
    u = v ∧ p = q := by
  obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
  obtain ⟨uv, pq⟩ := joint e₂
  exact ⟨uv, Prod.ext e₁ pq⟩

theorem pull_axis (u : L.Copy f) (a : Mat) :
    pull (u.axis a) = kron (aid a) (pull u.run) := by
  rw [← pull_id]
  exact (kron_ext_pull _ _ _ (fun _ _ => rfl)).symm

variable (L)

/-- Copies in the new word split it as a direct sum. -/
def split (f : X.Ar Y) (a : Mat) :
    BiproData (fun _ : L.Copy f => L.block X a) where
  obj := L.block Y a
  proj u := pull (u.axis a)
  incl u := push (u.axis a)
  diag _ := push_pull (fun _ _ h => (axis_joint h).2)
  off {u v} h := by
    apply Mat.ext
    intro i j
    rw [get_seq_pull, get_push, get_zero]
    exact ite_eq_right (fun e => h (axis_joint e.symm).1)
  ext_out {b} {g h} e := by
    refine Mat.ext ?_
    rintro i ⟨j, y⟩
    obtain ⟨u, x, rfl⟩ := L.exists_copy f y
    change get g i (u.axis a (j, x)) = get h i (u.axis a (j, x))
    erw [← get_push_seq (u.axis a) g, e, get_push_seq]

theorem natural (u : L.Copy f) (g : Mor a b) :
    (L.block Y).map g ≫ₐ (L.split f b).proj u =
      (L.split f a).proj u ≫ₐ (L.block X).map g := by
  change kron g (aid (L.mat Y)) ≫ₐ pull (u.axis b) =
    pull (u.axis a) ≫ₐ kron g (aid (L.mat X))
  rw [pull_axis, pull_axis, kron_seq, kron_seq]
  simp only [Mor.aid_seq, Mor.seq_aid]

variable (S : PP Mat)

/-- Copy the physical predicate across passive axes. -/
def extend (f : X.Ar Y) (p : S.pred (L.block X a)) : S.pred (L.block Y a) :=
  S.block (L.split f a) (fun _ => p)

theorem le_extend (f : X.Ar Y) {p : S.pred (L.block X a)} {q} :
    q ≤ L.extend S f p ↔ ∀ u : L.Copy f, S.map (pull (u.axis a)) q ≤ p :=
  S.le_block (L.split f a) _

theorem extend_refl (p : S.pred (L.block X a)) :
    L.extend S X.refl p = p := by
  refine eq_of_forall_le_iff fun q => ?_
  have e (u : L.Copy X.refl) : u.axis a = id := by unfold Copy.axis; rw [u.refl]; rfl
  simp [le_extend, e]

theorem extend_seq (f : X.Ar Y) (g : Y.Ar Z) (p : S.pred (L.block X a)) :
    L.extend S (f.seq g) p = L.extend S g (L.extend S f p) := by
  refine eq_of_forall_le_iff fun q => ?_
  simp only [le_extend, ← S.map_seq, ← pull_comp]
  constructor
  · exact fun h v u => h (u.seq v)
  · intro h w
    obtain ⟨u, v, rfl⟩ := exists_seq w
    exact h v u

def hom (f : X.Ar Y) :
    (S.pull (L.block X)).Hom (S.pull (L.block Y)) where
  app := L.extend S f
  app_top := S.block_top _
  app_bot := S.block_bot _
  app_sup p q := S.block_sup _ (fun _ => p) (fun _ => q)
  app_inf p q := S.block_inf _ (fun _ => p) (fun _ => q)
  app_map {a b} g p := (S.map_block (L.split f a) (fun _ => p) (L.split f b)
    ((L.block Y).map g) (fun _ => (L.block X).map g) (fun u => L.natural u g)).symm
  app_pre {a b} g p := (S.pre_block (L.split f a) (L.split f b) (fun _ => p)
    ((L.block Y).map g) (fun _ => (L.block X).map g) (fun u => L.natural u g)).symm

theorem app_extend (f : X.Ar Y) {T : PP Mat} (g : S.Hom T)
    (p : S.pred (L.block X a)) :
    g (L.extend S f p) = L.extend T f (g p) := by
  change g (S.block (L.split f a) _) = T.block _ _
  simp [RawPP.block, g.app_finset_inf]

end Layout
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Station.Atlasing
