module
public import OAI.NumberTheory.HeckeWeil.G.Ops
public import OAI.NumberTheory.HeckeWeil.G.Power
public import OAI.NumberTheory.HeckeWeil.G.Recode

/-!
# Recoding by tensor powers

A monoidal recoding of frames obtained by running gates on each
of n replicas in parallel. The corresponding map on points
(tensor powers) respects gates and tensor.
-/

@[expose] public section
set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.HeckeWeil.G

variable {F : Frame}

namespace Recode

/-- Empty replication (constant unit register). -/
abbrev nil (F : Frame) : Recode F F where
  obj _ := F.unit
  map _ := F.id _
  zip _ _ := F.unitor _
  start := F.id _
  map_id _ := rfl
  map_seq _ _ := by simp
  zip_par _ _ := by simp
  zip_swap _ _ := F.faithful fun _ _ => Subsingleton.elim ..
  zip_assoc _ _ _ := F.faithful fun _ _ => Subsingleton.elim ..
  zip_unitor _ := F.faithful fun _ _ => Subsingleton.elim ..

/-- Prepend one copy to the recoding. -/
abbrev cons (r : Recode F F) : Recode F F where
  obj A := A ▣ r A
  map g := g ⊠ᵍ r.map g
  zip A B := F.shuffle _ _ _ _ ≫ᵍ F.id (A ▣ B) ⊠ᵍ r.zip A B
  start := (F.unitor F.unit)⁻¹ᵍ ≫ᵍ F.id _ ⊠ᵍ r.start
  map_id _ := by rw [map_id, Frame.par_id]
  map_seq _ _ := by rw [map_seq, Frame.par_seq]
  zip_par _ _ := by chase_gate
  zip_swap _ _ := by chase_gate
  zip_assoc _ _ _ := by chase_gate
  zip_unitor _ := by chase_gate

end Recode

namespace Replica

-- Boilerplate to make object part `powReg` definitionally.
/-- Recodings with fixed object part. -/
abbrev Fixed (f : F → F) := {r : Recode F F // r.obj = f}

/-- Rebuild with definitionally specified object part. -/
@[implicit_reducible]
def rebuild (r : Recode F F) {f : F → F} (e : r.obj = f) : Recode F F where
  obj := f
  map g := e ▸ r.map g
  zip A B := e ▸ r.zip A B
  start := e ▸ r.start
  map_id _ := by subst f; exact r.map_id _
  map_seq _ _ := by subst f; exact r.map_seq ..
  zip_par _ _ := by subst f; exact r.zip_par ..
  zip_swap _ _ := by subst f; exact r.zip_swap ..
  zip_assoc _ _ _ := by subst f; exact r.zip_assoc ..
  zip_unitor _ := by subst f; exact r.zip_unitor ..

/-- Extract recoding with definitionally specified object part. -/
abbrev get {f : F → F} (r : Fixed f) := rebuild r.val r.property

/-- Recursive construction with prescribed tensor-power objects. -/
@[implicit_reducible]
def go (F : Frame) : (n : ℕ) → Fixed (fun A : F => powReg A n) :=
  Nat.rec ⟨.nil F, rfl⟩ fun _ r => ⟨(get r).cons, rfl⟩

end Replica

/-- Tensor power recoding. -/
@[implicit_reducible]
def powRecode (F : Frame) (n : ℕ) : Recode F F :=
  Replica.get (Replica.go F n)

lemma powRecode_obj (A : F) (n : ℕ) : powRecode F n A = powReg A n := rfl
lemma powRecode_zero : powRecode F 0 = .nil F := rfl
lemma powRecode_succ (n : ℕ) : powRecode F (n + 1) = (powRecode F n).cons := rfl

variable {W : Web F} {A B : F}

lemma powRecode_map_succ (n : ℕ) (g : A ⟶ᵍ B) :
    (powRecode F (n + 1)).map g = g ⊠ᵍ (powRecode F n).map g := rfl

lemma powRecode_zip_succ (n : ℕ) (A B : F) :
    (powRecode F (n + 1)).zip A B =
      F.shuffle _ _ _ _ ≫ᵍ F.id _ ⊠ᵍ (powRecode F n).zip A B := rfl

lemma powPt_act (g : A ⟶ᵍ B) (x : W A) (n : ℕ) :
    powPt (g ▷ᵍ x) n = (powRecode F n).map g ▷ᵍ powPt x n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [powPt_succ, ih, powRecode_map_succ, powPt_succ]
    exact (W.act_par ..).symm

lemma powPt_ten (x : W A) (y : W B) (n : ℕ) :
    powPt (x ⊗ᵍ y) n =
      (powRecode F n).zip A B ▷ᵍ (powPt x n ⊗ᵍ powPt y n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [powPt_succ, ih, powRecode_zip_succ, powPt_succ, powPt_succ,
      Web.act_seq, Web.act_shuffle, Web.act_par, Web.act_id]

end OAI.NumberTheory.HeckeWeil.G
