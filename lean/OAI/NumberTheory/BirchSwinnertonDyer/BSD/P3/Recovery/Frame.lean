module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery.Principal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery.Cell
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.FM.Symbol

/-!
# Reading homogeneous Galois cochains

In the local ambient complex we use tuples in G=G_ℚ. Values in the
frame at the first letter of that tuple. Wires read by exact functor:
on cochains coming from finite modules, not only are the values meaningful,
they suffice.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery

open Raw P2 P4 Common _root_.CategoryTheory CategoryTheory Limits _root_.HomologicalComplex HomologicalComplex SharedCat FM

variable {C : Context} {S : Finset Nat.Primes} {F : Level}
variable (M : FRep (GalS ℚ S)) (v : Place ℚ)

def shift (g : G) : M.ab ⟶ M.ab := M.spin (GalS.proj ℚ S g)

lemma shift_one : shift M 1 = 𝟙 _ := by simp [shift]

lemma shift_mul (g h) : shift M (g * h) = shift M h ≫ shift M g := by
  simp [shift,FRep.spin_mul]

lemma shift_unwind (g h) : shift M h ≫ shift M (g*h⁻¹) = shift M g := by
  rw [←shift_mul,inv_mul_cancel_right]

private lemma shift_inj (g : G) : Function.Injective (shift M g).hom :=
  Function.LeftInverse.injective (g := (shift M g⁻¹).hom) fun x => by
    have h : shift M g ≫ shift M g⁻¹ = 𝟙 _ := by rw [←shift_mul,inv_mul_cancel,shift_one]
    exact congrArg (fun f => f.hom x) h

attribute [local instance 1] AddCommGroup.toIntModule

def char (n : ℕ) (g : G) (p : Fin (n+1) → G) :
    (RoomAt M v).X n ⟶ M.ab.obj :=
  ModuleCat.ofHom ⟨⟨fun a => a.val p, fun _ _ => rfl⟩,fun _ _ => rfl⟩ ≫ (shift M g).hom

abbrev glyph (n : ℕ) (p : Fin (n+1) → G) := char M v n (p 0) p

lemma other_frame (n : ℕ) (g : G) (p : Fin (n+1) → G) :
    char M v n g p =
      glyph M v n p ≫ (shift M (g * (p 0)⁻¹)).hom := by
  unfold glyph char
  rw [Category.assoc]
  congr 1
  exact congrArg (fun f => f.hom) (shift_unwind ..).symm

lemma char_d0 (g u w : G) :
    (RoomAt M v).d 0 1 ≫ char M v 1 g ![u,w] =
      char M v 0 g ![w] - char M v 0 g ![u] := by
  erw [CRep.ambient_d 0]
  refine ConcreteCategory.hom_ext _ _ (fun x => ?_)
  change (shift M g).hom (Simplex.δ x.val ![u,w]) =
    (shift M g).hom (x.val ![w]) - (shift M g).hom (x.val ![u])
  rw [← map_sub]
  simp [Simplex.δ, Fin.sum_univ_two, sub_eq_add_neg]
  rw [show ![u,w] ∘ Fin.succ = ![w] from funext fun i => by fin_cases i; rfl,
    show ![u,w] ∘ Fin.succAbove 1 = ![u] from funext fun i => by fin_cases i; rfl]

lemma char_d1 (g u w z : G) :
    (RoomAt M v).d 1 2 ≫ char M v 2 g ![u,w,z] =
      char M v 1 g ![w,z] - char M v 1 g ![u,z] + char M v 1 g ![u,w] := by
  erw [CRep.ambient_d 1]
  refine ConcreteCategory.hom_ext _ _ (fun x => ?_)
  change (shift M g).hom (Simplex.δ x.val ![u,w,z]) =
    (shift M g).hom (x.val ![w,z]) - (shift M g).hom (x.val ![u,z]) +
    (shift M g).hom (x.val ![u,w])
  norm_num [Simplex.δ, Fin.sum_univ_succ, sub_eq_add_neg]
  rw [show ![u,w,z] ∘ Fin.succ = ![w,z] from funext fun i => by fin_cases i <;> rfl,
    show ![u,w,z] ∘ Fin.succAbove 1 = ![u,z] from funext fun i => by fin_cases i <;> rfl,
    show ![u,w,z] ∘ Fin.succAbove 2 = ![u,w] from funext fun i => by fin_cases i <;> rfl,
    add_assoc]

variable {M v} {A : ModuleCat.{0} ℤ}

lemma char_reverse (f : A ⟶ (RoomAt M v).X 1) (hf : f ≫ (RoomAt M v).d 1 2 = 0)
    (g u w : G) :
    f ≫ char M v 1 g ![u,w] = -(f ≫ char M v 1 g ![w,u]) := by
  have l (a b c : G) : f ≫ char M v 1 g ![b,c] - f ≫ char M v 1 g ![a,c] +
      f ≫ char M v 1 g ![a,b] = 0 := by
    rw [← Preadditive.comp_sub,← Preadditive.comp_add,← char_d1,← Category.assoc,hf,zero_comp]
  have e := l w w w
  rw [sub_self,zero_add] at e
  refine eq_neg_of_add_eq_zero_left ?_
  nth_rw 1 [← sub_zero (f ≫ char M v 1 g ![u,w])]
  nth_rw 1 [← e]
  exact l w u w

abbrev RoomW (D : Sheet C) (M : FRep (GalS ℚ S)) (v : Place ℚ) :=
  D.CW.obj (RoomAt M v)

variable {D : Sheet C} {n : ℕ}

def read (n : ℕ) (p : Fin (n+1) → G) :
    El ((RoomW D M v).X n) →ₗ[R (Book C)] Thread D M.ab :=
  ap (D.PW.map (glyph M v n p))

abbrev Heard (i : ℤ) (x : El ((RoomW D M v).X i)) := Supported D.PW x

lemma read_zero {x : El ((RoomW D M v).X n)} (s : Heard _ x)
    (e : ∀ p, read n p x = 0) : x = 0 :=
  s.zero (fun _ r => Subtype.ext (ContinuousMap.ext fun p =>
    shift_inj M (p 0) ((r (glyph M v n p) (e p)).trans (map_zero _).symm)))

lemma read_zero0 {x : El ((RoomW D M v).X 0)} (s : Heard 0 x)
    (e : ∀ g, read 0 ![g] x = 0) : x = 0 :=
  read_zero (n:=0) s (fun p => by rw [show p = ![p 0] from funext fun i => by fin_cases i; rfl]; apply e)

lemma read_zero1 {x : El ((RoomW D M v).X 1)} (s : Heard 1 x)
    (e : ∀ g h, read 1 ![g,h] x = 0) : x = 0 :=
  read_zero (n:=1) s (fun p => by
    rw [show p = ![p 0,p 1] from funext fun i => by fin_cases i <;> rfl]; apply e)

lemma read_d0 (x : El ((RoomW D M v).X 0)) (g h) :
    read 1 ![g,h] (ap ((RoomW D M v).d 0 1) x) =
      dye (shift M (g * h⁻¹)) (read 0 ![h] x) - read 0 ![g] x := by
  unfold read glyph
  erw [← ap_comp (D.PW.map _), ← D.PW.map_comp, char_d0,D.PW.map_sub,ap_sub,
    other_frame _ _ 0 _ ![h], D.PW.map_comp,ap_comp]
  rfl

lemma read_cycle {x : El ((RoomW D M v).X 1)} (s : Heard 1 x)
    (h : ∀ g k l, read 1 ![g,l] x = read 1 ![g,k] x + dye (shift M (g*k⁻¹)) (read 1 ![k,l] x)) :
    IsCycle (RoomW D M v) 1 x := by
  rw [isCycle_iff _ 1 2 (by simp)]
  suffices t : ∀ g k l, read 2 ![g,k,l] (ap ((RoomW D M v).d 1 2) x) = 0 from
    read_zero (n:=2) (s.map _) (fun p => by
      rw [show p = ![p 0,p 1,p 2] from funext fun i => by fin_cases i <;> rfl]; apply t)
  intro g k l
  unfold read glyph
  erw [← ap_comp (D.PW.map _), ← D.PW.map_comp, char_d1,D.PW.map_add,D.PW.map_sub,ap_add,ap_sub,
    other_frame _ _ 1 _ ![k,l], D.PW.map_comp,ap_comp]
  rw [sub_add_eq_add_sub,sub_eq_zero,add_comm]
  exact (h g k l).symm

/-- Generating a heard cochain (knowing the module-level values). -/
lemma read_make (n : ℕ) (a : A ⟶ (RoomAt M v).X n) (x : El (D.PW.obj A))
    (p) :
    read n p (ap (D.PW.map a) x) = ap (D.PW.map (a ≫ glyph M v n p)) x := by
  rw [D.PW.map_comp,ap_comp]; rfl

/-! ## Place coordinates -/

open Filter

lemma shift_lc (M : FRep (GalS ℚ S)) : IsLocallyConstant (shift M) :=
  M.lc_spin.comp_continuous (GalS.proj ℚ S).continuous

lemma shift_mul_apply (g h : G) (x : M.ab.obj) :
    (shift M g).hom ((shift M h).hom x) = (shift M (g*h)).hom x := by
  rw [shift_mul]; rfl

private lemma stable_cell (x : (RoomAt M v).X 0) :
    ∀ᶠ F in atTop, Function.FactorsThrough (fun g => glyph M v 0 ![g] x) (cell F v) := by
  have k : IsLocallyConstant (fun g => (x.val ![g] : M.obj)) :=
    (IsLocallyConstant.iff_continuous _).mpr (x.val.continuous.comp
      (show Continuous (fun g : G => ![g]) by
        exact continuous_pi (A:=fun _ => G) (T:=fun _ => inferInstance) (fun i => by fin_cases i; exact continuous_id)))
  obtain ⟨E,h⟩ := lc_level (f:=fun g => glyph M v 0 ![g] x)
    (((shift_lc M).prodMk k).comp (fun p => p.1.hom p.2))
  filter_upwards [eventually_ge_atTop E] with F ef g l e
  obtain ⟨_,⟨d,rfl⟩,p⟩ := (cell_eq F).mp e
  refine Eq.trans ?_ (h (show E.res (g*v.loc d) = _ by simpa using congrArg (Level.restr ef) p))
  change (shift M g).hom (x.val ![g]) = (shift M (g*v.loc d)).hom (x.val ![g*v.loc d])
  have a : x.val ![g*v.loc d] =
      (shift M ((v.loc d)⁻¹)).hom (x.val ![g]) := by
    rw [show ![g*v.loc d] = fun i => ![g] i * v.loc d from funext (fun i => by fin_cases i; rfl),
      ← map_inv]
    exact CRep.Amb.equivariance x _ d
  rw [a,shift_mul_apply,mul_inv_cancel_right]

def Resolves (F : Level) (x : El ((RoomW D M v).X 0)) :=
  Function.FactorsThrough (fun g => read 0 ![g] x) (cell F v)

/-- For a finite parameter, read the values at a common finite level. -/
theorem resolves [Finite A] (f : A ⟶ (RoomAt M v).X 0) :
    ∀ᶠ F in atTop, ∀ x, Resolves (D:=D) F (ap (D.PW.map f) x) := by
  filter_upwards [eventually_all.mpr (fun a => stable_cell (f a))] with F k x g h e
  refine (read_make 0 f x _).trans (Eq.trans ?_ (read_make 0 f x _).symm)
  rw [show f ≫ glyph M v 0 ![g] = f ≫ glyph M v 0 ![h] from
    ConcreteCategory.hom_ext _ _ (fun a => k a e)]

lemma eventually_resolves {x : El ((RoomW D M v).X 0)} (s : Heard 0 x) :
    ∀ᶠ F in atTop, Resolves F x := by
  obtain ⟨_,_,z,f,rfl⟩ := s
  exact (resolves (D:=D) f).mono fun _ k => k z

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery
