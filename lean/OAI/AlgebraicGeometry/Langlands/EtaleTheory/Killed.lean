module

public import Mathlib.Data.ZMod.Basic
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sh.Sh

/-! # Coefficients killed by a scalar -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory

namespace Sh

variable {S : Site} {X Y : Spc} {A B C : Sh S X} {m n : ℕ}

namespace Hom

def ptMap (p) : A.Hom B →+ A.pt p →+ B.pt p :=
  .mk' (fun f => f.pt p) (fun _ _ => rfl)

def Hmap (i) : A.Hom B →+ A.H i →+ B.H i :=
  .mk' (fun f => f.H i) (fun _ _ => add_H ..)

def Rmap : A.Hom B →+ A.R.Hom B.R :=
  .mk' (fun f => f.R) add_R

def RmapAt (i) : A.Hom B →+ A.R.X i →+ B.R.X i :=
  .mk' (fun f => f.R.f i) (fun _ _ => by rw [add_R, Cx.Hom.add_f])

variable (n) (f : A.Hom B)

@[simp] lemma nsmul_pt (p) : (n • f).pt p = n • f.pt p := map_nsmul (ptMap p) _ _

lemma nsmul_H (i) : (n • f).H i = n • f.H i := map_nsmul (Hmap i) _ _

lemma nsmul_R : (n • f).R = n • f.R := map_nsmul Rmap _ _

end Hom

/-- Stalks killed by n. -/
def Killed (A : Sh S X) (n : ℕ) := ∀ (p) (x : A.pt p), n • x = 0

lemma killed_iff : A.Killed n ↔ n • A.id = 0 := by
  constructor
  · intro h; ext p x
    simpa using h p x
  · intro h p x
    simpa using congrArg (fun f => f.pt p x) h

namespace Killed

lemma dvd (h : A.Killed m) (e : m ∣ n) : A.Killed n := by
  obtain ⟨k,rfl⟩ := e
  intro p x
  rw [mul_comm, mul_smul, h, smul_zero]

lemma of_injective {f : A.Hom B} (h : B.Killed n) (hf : f.Injective) : A.Killed n :=
  fun p _ => hf p (by rw [map_nsmul, h, map_zero])

lemma of_surjective {f : A.Hom B} (h : A.Killed n) (hf : f.Surjective) : B.Killed n := by
  intro p y
  obtain ⟨x,rfl⟩ := hf p y
  rw [← map_nsmul, h, map_zero]

lemma extension {f : A.Hom B} {g : B.Hom C} (h : A.Killed m) (k : C.Killed n)
    (s : Exact f g) : B.Killed (m*n) := by
  intro p y
  obtain ⟨x,e⟩ := (s p (n • y)).mp (by rw [map_nsmul, k])
  rw [mul_smul, ← e, ← map_nsmul, h, map_zero]

variable (h : A.Killed n)
include h

lemma pull (u : Y ⟶ X) : (A.pull u).Killed n := fun p => h (p.map u)

lemma id : n • A.id = 0 := killed_iff.mp h

lemma domain (f : A.Hom B) : n • f = 0 := by
  ext p x
  simpa using congrArg (f.pt p) (h p x)

lemma codomain (f : B.Hom A) : n • f = 0 := by
  ext p x
  simpa using h p (f.pt p x)

lemma gamma (x : A.Γ) : n • x = 0 := by
  ext p
  simpa using h p (x.1 p)

lemma R (i) (x : A.R.X i) : n • x = 0 := by
  have e := map_nsmul (Hom.RmapAt i) n A.id
  rw [h.id, map_zero] at e
  change 0 = n • A.id.R.f i at e
  rw [id_R, Cx.id_f] at e
  simpa using DFunLike.congr_fun e.symm x

lemma H (i) (x : A.H i) : n • x = 0 := by
  have e := Hom.nsmul_H n A.id i
  rw [h.id, Hom.zero_H, id_H] at e
  simpa using DFunLike.congr_fun e.symm x

end Killed

/-! ## Pairings with constants -/

variable {M N P : Ab}

set_option backward.isDefEq.respectTransparency.types false in
def pairConstLeft (p : M →+ A.Hom B) : (const S X M).Pair A B where
  pt q := (Hom.ptMap q).comp p
  mem := by
    intro U u s t hs ht
    change B.Mem u (fun q => (p (s q)).pt _ (t q))
    refine B.mem_local _ fun q => ((const_mem_iff _ _).mp hs q).mono ?_
    intro V v h
    convert (p (s q)).mem (A.mem_pull ht v) using 1
    funext r
    rw [h]
    rfl

lemma pairConstLeft_pt (p : M →+ A.Hom B) (q m) :
    (pairConstLeft p).pt q m = (p m).pt q := rfl

variable (S X)

def constHom : (M →+ N) →+ (const S X M).Hom (const S X N) :=
  .mk' (constMap S X) (fun _ _ => rfl)

def constPair (p : M →+ N →+ P) : (const S X M).Pair (const S X N) (const S X P) :=
  pairConstLeft ((constHom S X).comp p)

lemma constPair_pt (p : M →+ N →+ P) (q) : (constPair S X p).pt q = p := rfl

end Sh

/-! ## Constant ℤ/n -/

namespace Ab

abbrev residue (n : ℕ) := Ab.ul (ZMod n)

variable {m n : ℕ}

lemma killed_residue (x : residue n) : n • x = 0 :=
  ZModModule.char_nsmul_eq_zero n x

lemma residue_int_surjective (n) : Function.Surjective (Int.cast : ℤ → residue n) := by
  rintro ⟨x⟩
  obtain ⟨z,rfl⟩ := ZMod.intCast_surjective x
  exact ⟨z,rfl⟩

def residueCast (h : m ∣ n) : residue n →+* residue m :=
  ULift.ringEquiv.symm.toRingHom.comp ((ZMod.castHom h _).comp ULift.ringEquiv.toRingHom)

variable {M : Type*} [AddCommGroup M]

def residueLift (x : M) (hx : n • x = 0) : residue n →+ M := by
  let f := AddMonoidHom.mk' (fun z : ℤ => z • x) (fun _ _ => add_smul ..)
  exact (ZMod.lift n ⟨f, (natCast_zsmul x n).trans hx⟩).comp
    ULift.ringEquiv.toAddEquiv.toAddMonoidHom

lemma residueLift_int (x : M) (hx : n • x = 0) (z : ℤ) :
    residueLift x hx z = z • x := by
  unfold residueLift
  dsimp only [AddMonoidHom.coe_comp, Function.comp_apply]
  rw [show (ULift.ringEquiv.toAddEquiv.toAddMonoidHom : residue n →+ ZMod n) z = z from rfl,
    ZMod.lift_coe]
  rfl

lemma residueLift_one (x : M) (hx : n • x = 0) :
    residueLift x hx 1 = x := by
  rw [← Int.cast_one, residueLift_int, one_smul]

lemma residue_ext {f g : residue n →+ M} (h : f 1 = g 1) : f = g := by
  apply AddMonoidHom.ext; intro x
  obtain ⟨z,rfl⟩ := residue_int_surjective n x
  rw [← zsmul_one, map_zsmul, map_zsmul, h]

end Ab

namespace Sh

variable (S : Site) (X : Spc) (n : ℕ)

abbrev residue := Sh.const S X (Ab.residue n)

lemma killed_residue : (residue S X n).Killed n :=
  fun _ => Ab.killed_residue

def residueUnit : (residue S X n).gammaObj :=
  ⟨fun _ => (1 : Ab.residue n), const_mem S (𝟙 X) _⟩

def residueMul : (residue S X n).Pair (residue S X n) (residue S X n) :=
  constPair S X AddMonoidHom.mul

variable {n} {m : ℕ}

def residueCast (h : m ∣ n) : (residue S X n).Hom (residue S X m) :=
  constMap S X (Ab.residueCast h).toAddMonoidHom

lemma residueCast_unit (h : m ∣ n) :
    (residueCast S X h).gamma (residueUnit S X n) = residueUnit S X m :=
  Subtype.ext (funext fun _ => map_one (Ab.residueCast h))

lemma residueCast_mul (h : m ∣ n) :
    (residueMul S X n).Comm (residueMul S X m)
      (residueCast S X h) (residueCast S X h) (residueCast S X h) :=
  fun _ => map_mul (Ab.residueCast h)

variable {S X} {A B : Sh S X}

namespace Killed

def action (h : A.Killed n) : (residue S X n).Pair A A :=
  pairConstLeft (Ab.residueLift A.id h.id)

lemma action_one (h : A.Killed n) (p x) :
    h.action.pt p (1 : Ab.residue n) x = x := by
  rw [action, pairConstLeft_pt, Ab.residueLift_one]
  rfl

lemma action_int (h : A.Killed n) (p) (z : ℤ) (x) :
    h.action.pt p (z : Ab.residue n) x = z • x := by
  rw [action, pairConstLeft_pt, Ab.residueLift_int]
  change (Hom.ptMap p (z • _)) x = _
  rw [map_zsmul, AddMonoidHom.smul_apply]
  rfl

lemma comm_action (e : m ∣ n) (h : A.Killed n) (k : B.Killed m) (f : A.Hom B) :
    h.action.Comm k.action (residueCast S X e) f f := by
  intro p a x
  obtain ⟨z,rfl⟩ := Ab.residue_int_surjective n a
  change _ = k.action.pt p (Ab.residueCast e z) _
  rw [map_intCast, action_int, action_int, map_zsmul]

lemma comm_action_same (h : A.Killed n) (k : B.Killed n) (f : A.Hom B) :
    h.action.Comm k.action (Sh.id _) f f := by
  intro p a x
  obtain ⟨z,rfl⟩ := Ab.residue_int_surjective n a
  rw [id_pt, AddMonoidHom.id_apply, action_int, action_int, map_zsmul]

end Killed

lemma residue_pair_ext {p q : (residue S X n).Pair A B}
    (h : ∀ r x, p.pt r (1 : Ab.residue n) x = q.pt r (1 : Ab.residue n) x) : p = q :=
  Pair.ext (funext fun r => Ab.residue_ext (AddMonoidHom.ext (h r)))

lemma action_residue :
    (killed_residue S X n).action = residueMul S X n :=
  residue_pair_ext fun r x =>
    ((killed_residue S X n).action_one r x).trans
      (@one_mul (Ab.residue n) _ x).symm

lemma Killed.pull_action {Y : Spc} (h : A.Killed n) (u : Y ⟶ X) :
    h.action.pull u = (h.pull u).action :=
  residue_pair_ext fun r x =>
    (h.action_one (r.map u) x).trans ((h.pull u).action_one r x).symm

lemma Killed.action_mul (h : A.Killed n) (p) (a b : Ab.residue n) (x) :
    h.action.pt p (a*b) x = h.action.pt p a (h.action.pt p b x) := by
  obtain ⟨i,rfl⟩ := Ab.residue_int_surjective n a
  obtain ⟨j,rfl⟩ := Ab.residue_int_surjective n b
  rw [← Int.cast_mul, action_int, action_int, action_int, mul_smul]

end Sh
end OAI.AlgebraicGeometry.Langlands.EtaleTheory
