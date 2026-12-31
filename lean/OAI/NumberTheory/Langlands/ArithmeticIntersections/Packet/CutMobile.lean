module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutRekey
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.RawSpace
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Key.KeyRename

/-!
# Action on untyped arrays

The Sym-action renames coordinates and predicates together.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

variable {a : Mat}

namespace Frame

instance : SMul Sym (Frame a) where
  smul g := rekey (Key.rename g).toEquiv.toEmbedding

@[simp] theorem smul_apply (g : Sym) (e : Frame a) (i) :
    (g • e) i = Key.rename g (e i) := rfl

instance : MulAction Sym (Frame a) where
  one_smul e := Frame.ext fun i => by simp
  mul_smul g h e := Frame.ext fun i => by simp only [smul_apply, Key.rename_mul]

end Frame

variable {R : Type} [CommRing R] [LinearOrder R]
variable {S : MobilePP R}

namespace Cut

instance : SMul Sym (Cut S) where
  smul g X := rekey (Key.rename g).toEquiv.toEmbedding (X.map (S.rename g))

theorem smul_def (g : Sym) (X : Cut S) :
    g • X = rekey (Key.rename g).toEquiv.toEmbedding (X.map (S.rename g)) := rfl

@[simp] theorem smul_place (g : Sym) (e : Frame a) (p : S.pred a) :
    g • place e p = place (g • e) (g • p) := by
  rw [smul_def, map_place, rekey_place]
  rfl

instance : MulAction Sym (Cut S) where
  one_smul X := by obtain ⟨_, _, _, rfl⟩ := X.exists_place; simp
  mul_smul g h X := by obtain ⟨_, _, _, rfl⟩ := X.exists_place; simp [mul_smul]

theorem smul_mono (g : Sym) : Monotone (fun X : Cut S => g • X) := by
  intro X Y h
  dsimp only
  rw [smul_def, smul_def, rekey_le_rekey]
  exact map_mono _ h

@[simp] theorem rk_smul (g : Sym) (X : Cut S) : (g • X).rk = X.rk := by
  obtain ⟨_, _, _, rfl⟩ := X.exists_place
  rw [smul_place, rk_place, rk_place, MobilePP.len_smul]

end Cut
namespace Ivl

instance : MulAction Sym (Ivl S) where
  smul g I := ⟨g • I.lo, g • I.hi, Cut.smul_mono g I.le⟩
  one_smul _ := Ivl.ext (one_smul ..) (one_smul ..)
  mul_smul _ _ _ := Ivl.ext (mul_smul ..) (mul_smul ..)

@[simp] theorem smul_lo (g : Sym) (I : Ivl S) : (g • I).lo = g • I.lo := rfl
@[simp] theorem smul_hi (g : Sym) (I : Ivl S) : (g • I).hi = g • I.hi := rfl

end Ivl
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
