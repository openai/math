module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SelmerComplexes.PocketComp

/-!
# Addition of pocket morphisms

Addition, subtraction and scalar multiples always make sense. For zero
(and thus `AddCommGroup`) we need agreement of base maps; use
`Pocket.SameBase`. The latter holds automatically for endomorphisms;
also every pocket morphism gives a proof (`f.sameBase`).
-/

@[expose] public noncomputable section

open OAI.NumberTheory.Transcendence Cx

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Sel

variable {S : Site} {T : Bool → Site}

universe u v

namespace Pocket

class SameBase (A : Pocket S T) (B : Pocket S T) : Prop where
  eq (v : Bool) : (A.res v).base = (B.res v).base

instance (A : Pocket S T) : SameBase A A := ⟨fun _ => rfl⟩

namespace Hom

variable {A : Pocket S T} {B : Pocket S T}

lemma sameBase (f : A.Hom B) : SameBase A B := by
  constructor
  intro v
  have h := congrArg AbSh.Arrow.base (f.res v)
  simpa [AbSh.Arrow.comp_base, AbSh.Hom.arrow] using h.symm

private lemma congr_apply {T : Site} {F : AbSh S} {G : AbSh T} {f g : F.Arrow G}
    (h : f = g) (p : T.pt) (e : f.base p = g.base p) (x) :
    f.app p x = g.app p (e ▸ x) := by cases h; rfl

lemma res_apply (f : A.Hom B) (v : Bool) (p : (T v).pt)
    (e : (B.res v).base p = (A.res v).base p) (x) :
    (B.res v).app p (f.U.app _ x) = (f.L v).app p ((A.res v).app p (e ▸ x)) :=
  congr_apply (f.res v) p e x

def mkApp (h : SameBase A B) (U : A.U.Hom B.U) (L : ∀ v, (A.L v).Hom (B.L v))
    (comm : ∀ v p (e : (B.res v).base p = (A.res v).base p) x,
      (B.res v).app p (U.app _ x) = (L v).app p ((A.res v).app p (e ▸ x))) :
    A.Hom B where
  U := U
  L := L
  res v := AbSh.Arrow.ext_apply
    (by simp [AbSh.Arrow.comp_base, AbSh.Hom.arrow]; exact (@SameBase.eq _ _ _ _ h v).symm) (comm v)

instance [SameBase A B] : Zero (A.Hom B) :=
  ⟨mkApp inferInstance 0 0 (fun _ _ _ _ => by simp)⟩

instance : Add (A.Hom B) :=
  ⟨fun f g => mkApp f.sameBase (f.U + g.U) (f.L + g.L)
    fun v p e x => by simp; rw [f.res_apply v p e x, g.res_apply v p e x]⟩

instance : Sub (A.Hom B) :=
  ⟨fun f g => mkApp f.sameBase (f.U - g.U) (f.L - g.L)
    fun v p e x => by simp; rw [f.res_apply v p e x, g.res_apply v p e x]⟩

instance : Neg (A.Hom B) :=
  ⟨fun f => mkApp f.sameBase (-f.U) (-f.L)
    fun v p e x => by simp; rw [f.res_apply v p e x]⟩

instance : SMul ℕ (A.Hom B) :=
  ⟨fun n f => mkApp f.sameBase (n • f.U) (n • f.L)
    fun v p e x => by simp; rw [f.res_apply v p e x]⟩

instance : SMul ℤ (A.Hom B) :=
  ⟨fun n f => mkApp f.sameBase (n • f.U) (n • f.L)
    fun v p e x => by simp; rw [f.res_apply v p e x]⟩

instance [SameBase A B] : AddCommGroup (A.Hom B) :=
  Function.Injective.addCommGroup (fun f => (f.U, f.L))
    (fun _ _ h => ext (congrArg Prod.fst h) (congrFun (congrArg Prod.snd h)))
    rfl (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl)

@[simp] lemma zero_U [SameBase A B] :
    (0 : A.Hom B).U = 0 := rfl

@[simp] lemma add_U (f g : A.Hom B) :
    (f + g).U = f.U + g.U := rfl

@[simp] lemma neg_U (f : A.Hom B) :
    (-f).U = -f.U := rfl

@[simp] lemma sub_U (f g : A.Hom B) :
    (f - g).U = f.U - g.U := rfl

@[simp] lemma nsmul_U (n : ℕ) (f : A.Hom B) :
    (n • f).U = n • f.U := rfl

@[simp] lemma zsmul_U (n : ℤ) (f : A.Hom B) :
    (n • f).U = n • f.U := rfl

@[simp] lemma zero_L [SameBase A B] :
    (0 : A.Hom B).L = 0 := rfl

@[simp] lemma add_L (f g : A.Hom B) :
    (f + g).L = f.L + g.L := rfl

@[simp] lemma neg_L (f : A.Hom B) :
    (-f).L = -f.L := rfl

@[simp] lemma sub_L (f g : A.Hom B) :
    (f - g).L = f.L - g.L := rfl

@[simp] lemma nsmul_L (n : ℕ) (f : A.Hom B) :
    (n • f).L = n • f.L := rfl

@[simp] lemma zsmul_L (n : ℤ) (f : A.Hom B) :
    (n • f).L = n • f.L := rfl


private lemma bank_C_add {X : Bank} {Y : Bank} (f g t : X.Hom Y)
    (h : t.U = f.U + g.U) (k : ∀ v, t.L v = f.L v + g.L v) :
    t.C = f.C + g.C := by
  ext i x
  · exact congrArg (fun u => u.f i (fiber.fst x)) h
  · rename_i v
    exact congrArg (fun u => u.f _ (pi.eval v (fiber.snd x))) (k v)

@[simp] lemma add_C (f g : A.Hom B) : (f+g).C = f.C + g.C := by
  refine bank_C_add _ _ _ ?_ (fun v => ?_)
  · rw [bank_U, bank_U, bank_U, add_U, AbSh.Hom.single_add, CxSh.Hom.rg_add]
  · rw [bank_L, bank_L, bank_L, add_L, Pi.add_apply, AbSh.Hom.single_add, CxSh.Hom.rg_add]

def CAdd (A : Pocket S T) (B : Pocket S T) [SameBase A B] :
    (A.Hom B) →+ (A.C ⟶ₖ B.C) := AddMonoidHom.mk' C add_C

@[simp] lemma zero_C [SameBase A B] : (0 : A.Hom B).C = 0 :=
  map_zero (CAdd A B)

@[simp] lemma neg_C (f : A.Hom B) : (-f).C = -f.C :=
  have := f.sameBase
  map_neg (CAdd A B) f

@[simp] lemma sub_C (f g : A.Hom B) : (f - g).C = f.C - g.C :=
  have := f.sameBase
  map_sub (CAdd A B) f g

@[simp] lemma nsmul_C (n : ℕ) (f : A.Hom B) : (n • f).C = n • f.C :=
  have := f.sameBase
  map_nsmul (CAdd A B) n f

@[simp] lemma zsmul_C (n : ℤ) (f : A.Hom B) : (n • f).C = n • f.C :=
  have := f.sameBase
  map_zsmul (CAdd A B) n f

end Hom
end Pocket
end OAI.AlgebraicGeometry.FunctionFieldBSD.Sel
