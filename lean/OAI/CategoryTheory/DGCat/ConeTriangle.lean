import OAI.CategoryTheory.DGCat.Octahedron

/-!
Cone triangles in the homotopy category admit rotations and morphisms extending commutative squares.
-/

namespace OAI.CategoryTheory.DGCat.HomotopyCategory.Triangles

open OAI.Algebra.BigradedComplex BigradedDG

open ChainLevel
noncomputable section
open scoped Classical

variable {A : DGCategory} {V' W' X' Y' Z' X Y Z : Objects A}
local infixl:70 " ⦒ " => compose
namespace ConeData
variable {f : homComplex X Y} (R : ConeData A X Y Z f) {f' : homComplex X' Y'}
  (U : ConeData A X' Y' Z' f')
namespace ConeMap

structure CompatibleMap (a : homComplex X X') (b : homComplex Y Y') (c : homComplex Z Z') where
 cycle : c ∈ (homComplex Z Z').cx.cycles 0
 second_square : R.second ⦒ c = b ⦒ U.second
 third_square : c ⦒ U.third = R.third ⦒ a

def coneMap (a : homComplex X X') (b : homComplex Y Y') (η : homComplex X Y') : homComplex Z Z' :=
 R.snd ⦒ b ⦒ U.second + R.third ⦒ a ⦒ U.inl + R.third ⦒ η ⦒ U.second

lemma compatible_coneMap (a : homComplex X X') (ea : a ∈ (homComplex X X').cx.cycles 0)
    (b : homComplex Y Y') (eb : b ∈ (homComplex Y Y').cx.cycles 0)
    (t : Homotopy (compose f b) (compose a f')) : CompatibleMap R U a b
      (coneMap R U a b t.homotopy) := by
 let n := t.homotopy
 refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
 · apply Submodule.add_mem
   · refine Submodule.add_mem _ ?_ ?_
     · exact ChainLevel.compose_degree (ChainLevel.compose_degree R.snd_degree eb.1)
         U.second_cycle.1
     convert ChainLevel.compose_degree (ChainLevel.compose_degree R.third_cycle.1 ea.1) U.inl_degree; simp; rfl
   convert ChainLevel.compose_degree (ChainLevel.compose_degree R.third_cycle.1 t.deg) U.second_cycle.1; simp; rfl
 · change (homComplex Z Z').d (R.snd ⦒ b ⦒ U.second + R.third ⦒ a ⦒ U.inl +
       R.third ⦒ n ⦒ U.second) = 0
   have d1 := (homComplex _ _).cx.mem_cycles.mp eb |>.2; have d2 := (homComplex _ _).cx.mem_cycles.mp ea |>.2
   have d3 : (homComplex X Y').d n = _ := t.diff
   rw [map_add, map_add, ChainLevel.d_compose U.second_cycle.1,
       ChainLevel.d_compose U.second_cycle.1, ChainLevel.d_compose U.inl_degree,
       ChainLevel.d_compose eb.1, ChainLevel.d_compose ea.1, ChainLevel.d_compose
       (show n ∈ (homComplex X Y').G (0-step) from t.deg)]

   rw [(homComplex _ _).cx.mem_cycles.mp U.second_cycle|>.2,
       (homComplex _ _).cx.mem_cycles.mp R.third_cycle |>.2, R.d_snd, U.d_inl, d3, d1, d2]
   simp only [zero_right, zero_left, zero_add, add_zero, sign_neg, sign_step, sign_zero, one_smul,
       smul_zero, neg_left, zero_add]
   simp [ChainLevel.assoc, sub_eq_add_neg]; abel
 · unfold coneMap; simp only [add_right]; simp only [←ChainLevel.assoc, R.inr_fst, R.inr_snd, zero_left, add_zero, identity_compose]
 unfold coneMap; simp only [add_left]; simp only [ChainLevel.assoc, U.inr_fst, U.inl_fst, zero_right, add_zero, zero_add, compose_identity]

end ConeMap

variable (J : ChainShift A)

open _root_.CategoryTheory
open _root_.CategoryTheory.Pretriangulated

local infixl:70 " ▹ " => totalComp
lemma cycleClass_comp {a b c : Objects A} (x : (homComplex a b).cx.cycles 0)
    (y : (homComplex b c).cx.cycles 0) :
   HomotopyCategory.Triangles.cycleClass x ≫ HomotopyCategory.Triangles.cycleClass y =
     HomotopyCategory.Triangles.cycleClass ⟨x.val ⦒ y.val,
     ⟨ChainLevel.compose_degree x.prop.1 y.prop.1, (A.comp ..).deriv_closed y.prop.2 x.prop.2⟩⟩ := HomotopyCategory.Triangles.hom_ext rfl

lemma exists_cone_morphism (a : X ⟶ X') (b : Y⟶Y')
    (w : HomotopyCategory.Triangles.cycleClass ⟨f, R.first_cycle⟩ ≫ b = a ≫
        HomotopyCategory.Triangles.cycleClass ⟨f', U.first_cycle⟩) :
    letI : CategoryTheory.HasShift (Objects A) ℤ := hasShift J.toCohomologyShift
    ∃ h : (R.triangle J ⟶ U.triangle J), h.hom₁ = a ∧ h.hom₂ = b := by
 let : CategoryTheory.HasShift (Objects A) ℤ := hasShift J.toCohomologyShift
 obtain ⟨a, rfl⟩ := exists_cycle_representative a; obtain ⟨b, rfl⟩ := exists_cycle_representative b
 erw [cycleClass_comp, cycleClass_comp] at w
 obtain ⟨η⟩ := gradedClass_eq_iff_homotopy.mp w
 let u := ConeMap.compatible_coneMap R U a.val a.prop b.val b.prop η
 let c : ((homComplex Z Z').cx.cycles 0) := ⟨_, u.cycle⟩
 refine ⟨{ hom₁ := HomotopyCategory.Triangles.cycleClass a
           hom₂ := HomotopyCategory.Triangles.cycleClass b
           hom₃ := HomotopyCategory.Triangles.cycleClass c
           comm₁ := w
           comm₂ := ?_
           comm₃ := ?_ }, rfl, rfl⟩
 · apply hom_ext
   exact (homComplex ..).cl_congr u.second_square
 apply hom_ext

 let E := unitClass Y
 let Jhh := J.toCohomologyShift
 change (toTotal _) ▹ shiftHom Jhh (toTotal (HomotopyCategory.Triangles.cycleClass a)) 1 =
   (toTotal _) ▹ (toTotal _)
 rw [toTotal_mor₃, toTotal_mor₃]
 have w := Jhh.hom_inv_assoc 1
 change ((homComplex Z X).cl R.third R.third_cycle.2 ▹ (Jhh.hom 1 X).val) ▹
   ((Jhh.inv 1 X).val ▹ (toTotal (HomotopyCategory.Triangles.cycleClass a)) ▹ (Jhh.hom 1 X').val) =
   (toTotal (HomotopyCategory.Triangles.cycleClass c)) ▹
   ((homComplex Z' X').cl U.third U.third_cycle.2 ▹ _)
 simp only [totalComp_assoc]
 rw [show _ = _ from Jhh.hom_inv_assoc 1 X (toTotal (HomotopyCategory.Triangles.cycleClass a) ▹
       (Jhh.hom 1 X').val), ← totalComp_assoc _ _ (Jhh.hom 1 X').val]
 have m :
     (homComplex Z X).cl R.third R.third_cycle.2 ▹ toTotal
       (HomotopyCategory.Triangles.cycleClass a) = toTotal
       (HomotopyCategory.Triangles.cycleClass c) ▹ (homComplex Z' X').cl U.third U.third_cycle.2 :=
   (homComplex Z X').cl_congr u.third_square.symm
 exact (congrArg (fun t : totalHom Z X' => Triangles.totalComp t (Jhh.hom 1 X').val) m).trans
   (totalComp_assoc (toTotal (HomotopyCategory.Triangles.cycleClass c)) _ _)

end ConeData
end

end OAI.CategoryTheory.DGCat.HomotopyCategory.Triangles

namespace OAI.CategoryTheory

open scoped Classical
open OAI.Algebra.BigradedComplex BigradedDG _root_.CategoryTheory

open DGCat DGCat.HomotopyCategory DGCat.HomotopyCategory.Triangles
open DGCat.HomotopyCategory.Triangles.ChainLevel
noncomputable section
local infixl:70 " ⦒ " => compose
local infixl:70 " ⥽ " => DGCat.HomotopyCategory.Triangles.totalComp
variable {A : DGCat.DGCategory} {x y z d w : Objects A}

variable {f : homComplex x y} (q : ConeData A x y z f) (J : ChainShift A)

def DGCat.HomotopyCategory.Triangles.ConeData.liftToSecond {a : homComplex w z}
    (_u : a ∈ (homComplex w z).cx.cycles 0) (c : Homotopy (a ⦒ q.third) 0 step) :=
  a ⦒ q.snd + c.homotopy ⦒ f

lemma DGCat.HomotopyCategory.Triangles.ConeData.liftToSecond_cycle {a : homComplex w z}
    (u : a ∈ (homComplex w z).cx.cycles 0) (c : Homotopy (a ⦒ q.third) 0 step) :
    q.liftToSecond u c ∈ (homComplex w y).cx.cycles 0 := by
 refine (homComplex w y).cx.mem_cycles.mpr ⟨?_, ?_⟩
 · have ℓ : c.homotopy∈(homComplex w x).G 0:=by simpa using c.deg
   exact Submodule.add_mem _ (compose_degree u.1 q.snd_degree) (compose_degree ℓ q.first_cycle.1)
 rw [liftToSecond, map_add, d_compose q.snd_degree, d_compose q.first_cycle.1, q.d_snd, c.diff]
 rw [show (homComplex w z).d a = 0 from u.2, show (homComplex x y).d f = 0 from q.first_cycle.2]; simp

lemma DGCat.HomotopyCategory.Triangles.ConeData.homotopy_liftToSecond {a : homComplex w z}
    (u : a ∈ (homComplex w z).cx.cycles 0) (c : Homotopy (a ⦒ q.third) 0 step) :
    ∃ _t : Homotopy (q.liftToSecond u c ⦒ q.second) a 0, True := by
 use ⟨c.homotopy ⦒ q.inl, ?_ , ?_⟩
 · have p := compose_degree c.deg q.inl_degree; simpa using p
 rw [d_compose q.inl_degree, c.diff, q.d_inl]
 have p : a ⦒ q.snd ⦒ q.second + a ⦒ q.third ⦒ q.inl = a := by simp only [assoc,← add_right, q.total, compose_identity]
 unfold liftToSecond
 simp only [sub_zero, sign_neg, sign_step, one_smul, neg_smul, add_left, assoc]
 revert p; rw [assoc a q.snd, assoc a q.third]; intro p
 exact (show ∀ A B C D : homComplex w z, A+D = C →B + -D = A+B-C from fun a b c d e => by rw [←e];abel) _ _ _ _ p

lemma DGCat.HomotopyCategory.Triangles.ConeData.exact_second (a : w⟶ z)
    (v :  @DGCat.HomotopyCategory.Triangles.totalComp A w z x (toTotal a)
      ((homComplex z x).cl q.third q.third_cycle.2) = 0) :
    ∃ b : w⟶ y, b≫ DGCat.HomotopyCategory.Triangles.cycleClass ⟨q.second, q.second_cycle⟩ = a := by
 obtain ⟨⟨a, i, k⟩, rfl⟩ := exists_cycle_representative a
 have l : a ⦒ q.third ∈ (homComplex w x).cx.cycles step :=
   ⟨compose_degree i q.third_cycle.1, (A.comp ..).deriv_closed q.third_cycle.2 k⟩
 obtain ⟨t⟩ :=
   gradedClass_eq_iff_homotopy.mp (show gradedClass (i := step) (x := w) (y := x) ⟨a ⦒ q.third, l⟩ =
       gradedClass (i := step) (x := w) (y := x) 0 from Subtype.ext (by
    change (homComplex w x).cl (a ⦒ q.third) _ = (homComplex w x).cl 0 _
    erw [Cochain.cl_zero]; exact v))
 obtain ⟨u, -⟩ := q.homotopy_liftToSecond ⟨i, k⟩ t
 refine ⟨DGCat.HomotopyCategory.Triangles.cycleClass ⟨_, q.liftToSecond_cycle ⟨i, k⟩ t⟩, ?_⟩
 erw [cycleClass_comp, eq_comm]
 exact Eq.symm (gradedClass_eq_iff_homotopy.mpr ⟨u⟩)

lemma DGCat.HomotopyCategory.Triangles.ConeData.square_zero_of_class (a : z⟶z)
    (l : DGCat.HomotopyCategory.Triangles.cycleClass ⟨q.second, q.second_cycle⟩ ≫ a = 0)
 (r : @DGCat.HomotopyCategory.Triangles.totalComp A z z x (toTotal a)
     ((homComplex z x).cl q.third q.third_cycle.2) = 0) : a≫ a = 0 := by
 obtain ⟨b, t⟩ := q.exact_second a r
 calc _ = b ≫ DGCat.HomotopyCategory.Triangles.cycleClass ⟨q.second,q.second_cycle⟩ ≫ a := by rw [← Category.assoc,t]
      _ = _ := by simp [l]

lemma DGCat.HomotopyCategory.Triangles.ConeData.square_zero_of_triangle (a : z ⟶ z)
    (l : DGCat.HomotopyCategory.Triangles.cycleClass ⟨q.second, q.second_cycle⟩ ≫ a = 0)
 (v : letI := DGCat.HomotopyCategory.Triangles.ConeData.hasShift J.toCohomologyShift; a≫ (q.triangle J).mor₃ = 0) : a≫ a = 0 := by
 let := DGCat.HomotopyCategory.Triangles.ConeData.hasShift J.toCohomologyShift
 apply q.square_zero_of_class a l
 have e : toTotal (a≫(q.triangle J).mor₃) = 0 := congrArg toTotal v

 let t := (homComplex z x).cl _ q.third_cycle.2
 let j := J.toCohomologyShift
 erw [DGCat.HomotopyCategory.Triangles.toTotal_comp, q.toTotal_mor₃ J] at e
 change DGCat.HomotopyCategory.Triangles.totalComp (toTotal a)
   (DGCat.HomotopyCategory.Triangles.totalComp t (j.hom 1 x).val) = 0 at e
 rw [←totalComp_assoc] at e
 suffices k :
     ∀ H : DGCat.HomotopyCategory.Triangles.totalHom z x, DGCat.HomotopyCategory.Triangles.totalComp
       H (j.hom 1 x).val = 0 → H = 0 from k _ e
 intro m g
 have p : DGCat.HomotopyCategory.Triangles.totalComp (@DGCat.HomotopyCategory.Triangles.totalComp A z x (j.shiftObj 1 x) m (j.hom 1 x).val) (j.inv 1 x).val=0 := by rw [g]; exact map_zero ((A.comp ..).H.e _)
 rwa [totalComp_assoc, j.hom_inv, totalComp_unit] at p

open _root_.CategoryTheory
namespace DGCat
variable {C : Type} [Category C] [_root_.CategoryTheory.Preadditive C] {p : C} (a : p ⟶ p)

private theorem isIso_of_squareZero_sub_id (e : (a - 𝟙 p) ≫ (a - 𝟙 p) = 0) : IsIso a := by
 use (𝟙 p + (𝟙 p - a))
 rw [Preadditive.sub_comp, Preadditive.comp_sub, Category.comp_id, Category.id_comp] at e
 have v : a ≫ a = a+a-𝟙 p := by
    obtain b := sub_eq_zero.mp e
    rw [eq_add_of_sub_eq b];abel
 constructor
 · simp [v]; abel
 simp [v]; abel

end DGCat

lemma DGCat.HomotopyCategory.Triangles.ConeData.isIso_of_fixed_edges (a : z ⟶ z)
    (l : DGCat.HomotopyCategory.Triangles.cycleClass ⟨q.second, q.second_cycle⟩≫ a =
      DGCat.HomotopyCategory.Triangles.cycleClass ⟨q.second, q.second_cycle⟩)
    (v : letI := DGCat.HomotopyCategory.Triangles.ConeData.hasShift J.toCohomologyShift; a≫ (q.triangle J).mor₃ = (q.triangle J).mor₃) : IsIso a := by
 let := DGCat.HomotopyCategory.Triangles.ConeData.hasShift J.toCohomologyShift
 refine DGCat.isIso_of_squareZero_sub_id a (q.square_zero_of_triangle J (a-𝟙 _) (by rw [Preadditive.comp_sub, l]; simp) ?_)
 erw [Preadditive.sub_comp, v]; set_option backward.isDefEq.respectTransparency false in simp

private theorem DGCat.HomotopyCategory.Triangles.ConeData.isIso_third_of_id :
    letI := DGCat.HomotopyCategory.Triangles.ConeData.hasShift J.toCohomologyShift
    ∀ p : triangle J q ⟶ triangle J q, p.hom₁ = 𝟙 _ → p.hom₂=𝟙 _ → IsIso p.hom₃ := by
 let := DGCat.HomotopyCategory.Triangles.ConeData.hasShift J.toCohomologyShift
 intro p u v
 apply q.isIso_of_fixed_edges J
 · change (q.triangle J).mor₂ ≫ p.hom₃ = _
   rw [p.comm₂, v]; exact Category.id_comp _
 · change p.hom₃ ≫ (q.triangle J).mor₃ = (q.triangle J).mor₃
   rw [← p.comm₃,u]; exact by simp

private lemma DGCat.HomotopyCategory.Triangles.ConeData.inverse_square {C : Type*} [Category C]
    {X1 Y1 X2 Y2 : C}
 (g : X1⟶Y1) (t : X2⟶Y2) (x : X1⟶ X2) (y : Y1⟶Y2) [IsIso x] [IsIso y] (h : g≫y = x≫t) :
 t≫inv y=inv x≫g := by rw [← cancel_epi x,←Category.assoc,← h]; simp

private lemma DGCat.HomotopyCategory.Triangles.ConeData.isIso_of_composites {C : Type} [Category C]
    {X Y : C}
 (x : X⟶Y) (y : Y⟶X) (u : IsIso (x≫y)) (v : IsIso (y≫x)) : IsIso x := by
 let r := y≫ inv (x≫ y); let l := inv (y≫x) ≫ y
 have a : x≫ r=𝟙 _ := by rw [show r=y≫ _ from rfl,← Category.assoc]; simp
 have b : l ≫ x=𝟙 _ := by dsimp [l]; simp
 use r, a
 rw [show r=l from calc
        r=(l≫ x)≫ r:= by rw[b]; simp
        _=l:=by rw[Category.assoc,a,Category.comp_id]]; exact b

lemma DGCat.HomotopyCategory.Triangles.ConeData.isIso_third {x' y' z' : Objects A}
    {f' : homComplex x' y'} (U : ConeData A x' y' z' f') :
 letI := DGCat.HomotopyCategory.Triangles.ConeData.hasShift J.toCohomologyShift
 ∀ p : triangle J q ⟶ triangle J U, IsIso p.hom₁ → IsIso p.hom₂ → IsIso p.hom₃ := by
 let := DGCat.HomotopyCategory.Triangles.ConeData.hasShift J.toCohomologyShift
 intro p h b; classical
 have v := p.comm₁
 let r := inv p.hom₁
 let s := inv p.hom₂
 have k := inverse_square _ _ p.hom₁ p.hom₂ v
 obtain ⟨c, V, W⟩ := exists_cone_morphism U q J _ _ k
 have M : IsIso (p.hom₃ ≫ c.hom₃) :=
   isIso_third_of_id q J (p≫c) (by rw [Pretriangulated.comp_hom₁, V, IsIso.hom_inv_id])
     (by rw [Pretriangulated.comp_hom₂, W, IsIso.hom_inv_id])
 have N : IsIso (c.hom₃ ≫ p.hom₃) :=
   isIso_third_of_id U J (c≫p) (by rw [Pretriangulated.comp_hom₁, V, IsIso.inv_hom_id])
     (by rw [Pretriangulated.comp_hom₂, W, IsIso.inv_hom_id])
 exact isIso_of_composites p.hom₃ c.hom₃ M N

end

end OAI.CategoryTheory

namespace OAI.CategoryTheory.DGCat.HomotopyCategory.Triangles

open _root_.CategoryTheory _root_.CategoryTheory.Pretriangulated BigradedDG
  OAI.Algebra.BigradedComplex
noncomputable section

open ChainLevel
namespace ConeData
namespace Rotation
open scoped Classical
variable {A : DGCategory} {x y z k : Objects A} (J : ChainShift A) {f : homComplex x y}
  (s : ConeData A x y z f) (t : ConeData A y z k s.second)

local infixl:70 " ≽ " => compose
abbrev forward := t.snd ≽ s.third

abbrev backward := s.inl ≽ t.second - f ≽ t.inl

abbrev inverseHomotopy := t.snd ≽ s.snd ≽ t.inl

lemma forward_cycle : forward s t ∈ (homComplex k x).cx.cycles step := by
 refine ⟨ChainLevel.compose_degree t.snd_degree s.third_cycle.1, ?_⟩
 change (homComplex k x).d (t.snd ≽ s.third) = 0
 rw [ChainLevel.d_compose s.third_cycle.1, t.d_snd, (homComplex z x).cx.mem_cycles.mp
     s.third_cycle|>.2]
 simp [ChainLevel.assoc, s.inr_fst]

lemma backward_cycle : backward s t ∈ (homComplex x k).cx.cycles (-step) := by
 refine ⟨?_, ?_⟩
 · apply Submodule.sub_mem
   · convert ChainLevel.compose_degree s.inl_degree t.second_cycle.1; simp
   convert ChainLevel.compose_degree s.first_cycle.1 t.inl_degree; simp
 change (homComplex x k).d (s.inl ≽ t.second - f ≽ t.inl) = 0
 rw [map_sub, ChainLevel.d_compose t.second_cycle.1, ChainLevel.d_compose t.inl_degree, s.d_inl,
     t.d_inl,
    (homComplex z k).cx.mem_cycles.mp t.second_cycle|>.2, (homComplex x y).cx.mem_cycles.mp s.first_cycle|>.2]
 simp [ChainLevel.assoc]

lemma backward_forward : backward s t ≽ forward s t = ChainLevel.identity x := by
 unfold forward backward; rw [sub_eq_add_neg]
 simp only [add_left, neg_left]
 repeat rw [ChainLevel.assoc]
 simp only [← ChainLevel.assoc t.second t.snd, t.inr_snd, ← ChainLevel.assoc t.inl t.snd, t.inl_snd,
     zero_left, identity_compose]
 simp [s.inl_fst]

lemma forward_backward :
    forward s t ≽ backward s t - ChainLevel.identity k = -(homComplex _ _).d
      (inverseHomotopy s t) := by
 unfold inverseHomotopy backward forward
 rw [ChainLevel.d_compose t.inl_degree, ChainLevel.d_compose s.snd_degree, t.d_inl, t.d_snd,
     s.d_snd]
 have p :
     t.snd ≽ s.third ≽ s.inl ≽ t.second + t.snd ≽ s.snd ≽ s.second ≽ t.second =
       t.snd ≽ t.second := by
   rw [show t.snd ≽ s.third ≽ s.inl ≽ t.second = t.snd ≽ (s.third ≽s.inl)≽
       t.second from by simp only [ChainLevel.assoc], show t.snd ≽ s.snd ≽ s.second ≽ t.second = t.snd ≽(s.snd≽s.second) ≽t.second from by simp only [ChainLevel.assoc], ← add_left, ← add_right, add_comm (s.third ≽ s.inl), s.total, compose_identity]
 have q := t.total

 simp only [sub_eq_add_neg, ChainLevel.add_left, ChainLevel.add_right, ChainLevel.neg_right,
     ChainLevel.neg_left, ChainLevel.assoc, sign_zero, sign_neg, sign_step, neg_smul,
     one_smul] at p q ⊢
 rw [←ChainLevel.assoc s.second s.snd, s.inr_snd]
 rw [identity_compose, ←q, ←p]; abel

variable (J : ChainShift A)

private lemma class_eq_of_boundary {W U : Objects A} {P : ChainLevel.homComplex W U}
    {Q : ChainLevel.homComplex W U}
    (h : ∃ t, (homComplex W U).d t = P-Q) (e f) :
 (homComplex W U).cl P e = (homComplex W U).cl Q f := ((homComplex W U).cl_eq e f).2 h

open _root_.CategoryTheory

private def gradedIso : CohomologyShift.ShiftIso A k x 1 where
 hom := gradedClass ⟨forward s t, forward_cycle s t⟩
 inv := gradedClass ⟨backward s t, backward_cycle s t⟩
 hom_inv := class_eq_of_boundary ⟨-(inverseHomotopy s t), by rw [map_neg, forward_backward]⟩ _ _
 inv_hom := (homComplex x x).cl_congr (backward_forward s t)

private lemma one_add_neg_one : (1 : ℤ)+-1 = 0 := rfl

def shiftIso : k ≅ J.shiftObj 1 x :=
  ((gradedIso s t).trans one_add_neg_one (CohomologyShift.ShiftIso.ofShift J.toCohomologyShift x
        1)).iso

local infixl:70 " ⦒' " => Triangles.totalComp

lemma shiftIso_hom :
    toTotal (shiftIso s t J).hom = (homComplex _ _).cl (forward s t) (forward_cycle s t).2 ⦒'
      (J.toCohomologyShift.hom 1 x).val := rfl

lemma second_forward : t.second ≽ forward s t = s.third := by
  unfold forward; rw [←ChainLevel.assoc, t.inr_snd]; simp

lemma third_eq_neg_comp :
    (homComplex _ _).cl t.third t.third_cycle.2 = - ((homComplex _ _).cl (forward s t)
        (forward_cycle s t).2 ⦒' (homComplex x y).cl f s.first_cycle.2) := by
 let v : ((homComplex k y).d ((forward s t) ≽ f) = 0) :=
   (A.comp ..).deriv_closed (s.first_cycle.2) (forward_cycle s t).2
 apply eq_neg_iff_add_eq_zero.mpr
 change (homComplex k y).cl _ _ + (homComplex k y).cl _ v = 0
 erw [← Cochain.cl_add]; apply ((homComplex k y).cl_eq0 _).2
 use -(t.snd ≽ s.snd)
 rw [map_neg, ChainLevel.d_compose s.snd_degree, s.d_snd, t.d_snd]
 simp only [neg_right, neg_left, sign_zero, one_smul, ChainLevel.assoc]
 rw [s.inr_snd, compose_identity]
 abel

namespace Composition
local infixl:71 " › " => Triangles.totalComp
@[simp] lemma comp_neg {X Y Z : Objects A} (f : totalHom X Y) (g : totalHom Y Z) : f › (-g) = -(Triangles.totalComp f g) := map_neg ((A.comp _ _ _).H.e.flip _) g

@[simp] lemma neg_comp {X Y Z : Objects A} (f : totalHom X Y) (g : totalHom Y Z) : (-f) › g = -(Triangles.totalComp f g) := map_neg ((A.comp _ _ _).H.e _) f

end Composition

open _root_.CategoryTheory.Pretriangulated

private lemma first_square :
 letI := ConeData.hasShift J.toCohomologyShift; (triangle J t).mor₁ ≫ (𝟙 z) = (𝟙 y ≫ (s.triangle J).rotate.mor₁) := by
 let := ConeData.hasShift J.toCohomologyShift
 change HomotopyCategory.Triangles.cycleClass ⟨_, s.second_cycle⟩ ≫ 𝟙 z = 𝟙 y ≫
   HomotopyCategory.Triangles.cycleClass ⟨_, s.second_cycle⟩
 simp

private lemma second_shiftIso :
 (homComplex z k).cl _ t.second_cycle.2 ⦒' toTotal (shiftIso s t J).hom =
   ((homComplex z x).cl _ s.third_cycle.2) ⦒' (J.toCohomologyShift.hom 1 x).val := by
 rw [shiftIso_hom]
 exact (totalComp_assoc ((homComplex z k).cl t.second t.second_cycle.2)
     ((homComplex k x).cl _ (forward_cycle s t).2) (J.toCohomologyShift.hom 1 x).val).symm.trans
   (congrArg (fun q : totalHom z x => Triangles.totalComp q (J.toCohomologyShift.hom 1 x).val)
     (show Triangles.totalComp ((homComplex z k).cl t.second t.second_cycle.2)
       ((homComplex k x).cl (forward s t) (forward_cycle s t).2) =
       (homComplex z x).cl _ s.third_cycle.2 from (homComplex z x).cl_congr (second_forward s t)))

private lemma second_square :
  letI := ConeData.hasShift J.toCohomologyShift; (triangle J t).mor₂ ≫ (shiftIso s t J).hom = 𝟙 z ≫
    (s.triangle J).rotate.mor₂ := by
 let := ConeData.hasShift J.toCohomologyShift
 have h :
     toTotal (𝟙 z≫(s.triangle J).mor₃) = (homComplex z x).cl _ s.third_cycle.2 ⦒'
       (J.toCohomologyShift.hom 1 x).val :=
   (congrArg toTotal (Category.id_comp _)).trans (toTotal_mor₃ J s)
 exact Triangles.hom_ext ((second_shiftIso s t J).trans h.symm)

private lemma shifted_neg_comp (T : CohomologyShift A) (a : totalHom k x) (b : totalHom x y) :

 (a ⦒' (T.hom 1 x).val) ⦒' ( -shiftHom T b 1) = (-(a ⦒' b)) ⦒' (T.hom 1 y).val := by
 simp only [shiftHom, Composition.comp_neg, Composition.neg_comp, totalComp_assoc]
 congr 2
 exact T.hom_inv_assoc ..

private lemma third_square :
 letI := ConeData.hasShift J.toCohomologyShift; (triangle J t).mor₃ ≫ (𝟙 y)⟦1⟧' = (shiftIso s t J).hom ≫ (triangle J s).rotate.mor₃ := by
 let := ConeData.hasShift J.toCohomologyShift
 apply Triangles.hom_ext
 have f0 :
     toTotal (shiftIso s t J|>.hom) ⦒' (-shiftHom J.toCohomologyShift
         ((homComplex x y).cl f s.first_cycle.2) 1) = (homComplex k y).cl _ t.third_cycle.2 ⦒'
       (J.toCohomologyShift.hom 1 y).val := by
   rw [shiftIso_hom]
   exact (shifted_neg_comp J.toCohomologyShift ((homComplex k x).cl (forward s t)
         (forward_cycle s t).2) ((homComplex x y).cl f s.first_cycle.2)).trans
     (congrArg (fun a : totalHom k y => Triangles.totalComp a (J.toCohomologyShift.hom 1 y).val)
       (third_eq_neg_comp s t).symm)
 have v : toTotal ((triangle J t).mor₃ ≫ (𝟙 y)⟦1⟧') = toTotal ((triangle J t).mor₃) := by
   erw [CategoryTheory.Functor.map_id]; apply congrArg toTotal; exact Category.comp_id _
 rw [v, toTotal_mor₃]
 exact f0.symm

def rotateIso : letI := hasShift J.toCohomologyShift; t.triangle J ≅ (s.triangle J).rotate := by
 letI := hasShift J.toCohomologyShift
 exact Triangle.isoMk _ _ (.refl y) (.refl z) (shiftIso s t J) (first_square s t J)
   (second_square s t J) (third_square s t J)

end Rotation

lemma distinguished_rotate {A} (L : HasCones A) :
 letI := hasShift L.toCohomologyShift
 ∀ p : Triangle (Objects A), Distinguished L.toChainShift p →
   Distinguished L.toChainShift p.rotate := by
 let := hasShift L.toCohomologyShift
 rintro p ⟨x, y, z, f, s, ⟨r⟩⟩
 obtain ⟨w, ⟨t⟩⟩ := L.cone s.second s.second_cycle
 exact ⟨y, z, w, s.second, t, ⟨((Pretriangulated.rotate (Objects A)).mapIso r).trans
       ((Rotation.rotateIso s t L.toChainShift).symm)⟩⟩

end ConeData

end

end OAI.CategoryTheory.DGCat.HomotopyCategory.Triangles

namespace OAI.CategoryTheory.DGCat.HomotopyCategory.Triangles

open _root_.CategoryTheory _root_.CategoryTheory.Pretriangulated OAI.Algebra.BigradedComplex
  BigradedDG
noncomputable section
open scoped Classical
namespace ConeData
variable {A : DGCategory} {x y z x' y' z' : Objects A} (J : ChainShift A)

namespace TriangleMap
open _root_.CategoryTheory Limits

variable {𝒟 : Type} [Category 𝒟] [HasShift 𝒟 ℤ]

private theorem isIso_of_components {T T' : Triangle 𝒟} (f : T ⟶ T') [IsIso f.hom₁] [IsIso f.hom₂]
    [IsIso f.hom₃] :
    IsIso f := by
 let i := Triangle.isoMk T T' (asIso f.hom₁) (asIso f.hom₂) (asIso f.hom₃)
        (by exact f.comm₁) (by exact f.comm₂) (by exact f.comm₃)
 have e : f=i.hom:= by ext <;> rfl
 rw [e]; infer_instance

private def ExtendsSquares (T T' : Triangle 𝒟) :=
 ∀ (a : T.obj₁⟶T'.obj₁) (b : T.obj₂⟶T'.obj₂), T.mor₁ ≫ b = a≫ T'.mor₁→ ∃ c : T⟶T', c.hom₁ = a ∧
   c.hom₂ = b

variable {T T' S S' : Triangle 𝒟}

omit [HasShift 𝒟 ℤ] in
private lemma comp_cancel {X Y W E : 𝒟} {x : X ⟶Y} {x' : Y⟶X} {w : W⟶E} {w' : E⟶ W} (v : x≫ x'=𝟙 _)
    (g : w≫w'=𝟙 _) (a) :
 x≫(x'≫a≫w)≫w'=a := by simp [g]; rw [← Category.assoc,v,Category.id_comp]

private lemma extendsSquares_of_iso (e : T≅S) (f : T'≅S') (r : ExtendsSquares S S') :
    ExtendsSquares T T' := by
 intro a b w
 let a₁ := e.inv.hom₁ ≫ a ≫ f.hom.hom₁
 let a₂ := e.inv.hom₂ ≫ b ≫ f.hom.hom₂
 obtain ⟨c, C, K⟩ := r a₁ a₂ (by
   dsimp only [a₁, a₂]; rw [← Category.assoc, e.inv.comm₁, Category.assoc, ← Category.assoc T.mor₁, w, Category.assoc a, f.hom.comm₁]; simp)
 refine ⟨e.hom≫ c≫ f.inv, ?_, ?_⟩
 · rw [comp_hom₁, comp_hom₁, C]; dsimp only [a₁]
   exact TriangleMap.comp_cancel (by rw [← comp_hom₁, e.hom_inv_id, id_hom₁])
     (by rw [← comp_hom₁, f.hom_inv_id, id_hom₁]) _
 rw [comp_hom₂, comp_hom₂, K]; dsimp only [a₂]
 exact TriangleMap.comp_cancel (by rw [← comp_hom₂, e.hom_inv_id, id_hom₂])
   (by rw [← comp_hom₂, f.hom_inv_id, id_hom₂]) _

private theorem isIso_of_transport (e : T≅S) (f : T'≅S') (u : ∀ (p : S ⟶ S'), IsIso p.hom₁ →
      IsIso p.hom₂ → IsIso p) (p : T⟶T') (l : IsIso p.hom₁) (r : IsIso p.hom₂) :
    IsIso p := by
 have h := u (e.inv ≫ p≫ f.hom) (by simp; infer_instance) (by simp; infer_instance)
 rw [← Category.assoc] at h
 have : IsIso (e.inv ≫ p) := IsIso.of_isIso_comp_right (e.inv ≫ p) f.hom
 exact IsIso.of_isIso_comp_left e.inv p

end TriangleMap
universe u
section
variable (J : ChainShift A)

theorem exists_triangle_morphism : letI := hasShift J.toCohomologyShift
 ∀ T U : Triangle (Objects A), Distinguished J T → Distinguished J U →
 ∀ a b, T.mor₁ ≫ b = a≫ U.mor₁ → ∃ h : T⟶U, h.hom₁ = a ∧ h.hom₂ = b := by
 let := hasShift J.toCohomologyShift
 intro T U l v
 rcases l with ⟨x, y, z, f, s, ⟨e⟩⟩; rcases v with ⟨x', y', z', g, t, ⟨d⟩⟩
 exact TriangleMap.extendsSquares_of_iso e d (exists_cone_morphism s t J)

theorem exists_triangle_iso : letI := hasShift J.toCohomologyShift
 ∀ T U : Triangle (Objects A), Distinguished J T → Distinguished J U →
 ∀ (a : T.obj₁ ≅ U.obj₁) (b : T.obj₂ ≅ U.obj₂), T.mor₁ ≫ b.hom = a.hom≫ U.mor₁ → ∃ p : T⟶U,
   p.hom₁ = a.hom ∧ p.hom₂ = b.hom ∧ IsIso p := by
 let := hasShift J.toCohomologyShift
 intro T U l v a b e
 obtain ⟨p, f, g⟩ := exists_triangle_morphism J T U l v a.hom b.hom e
 refine ⟨p, f, g, ?_⟩
 rcases l with ⟨x, y, z, m, s, ⟨k⟩⟩; rcases v with ⟨x', y', z', m', t, ⟨r⟩⟩
 refine TriangleMap.isIso_of_transport k r (fun q h i => ?_ ) _ (by rw [f]; infer_instance) (by rw [g]; infer_instance)
 have I := s.isIso_third J t q h i
 exact TriangleMap.isIso_of_components q

private lemma distinguished_of_iso : letI := ConeData.hasShift J.toCohomologyShift
 ∀ T U : Triangle (Objects A), Distinguished J U → Nonempty (T≅U) → Distinguished J T := by
 let := ConeData.hasShift J.toCohomologyShift
 intro T U h e; obtain ⟨x, y, z, f, q, ⟨r⟩⟩ := h; exact ⟨x, y, z, f, q, ⟨(Classical.choice e).trans r⟩⟩

variable (L : HasCones A)

theorem exists_distinguished :
 letI := ConeData.hasShift L.toCohomologyShift
 ∀ x y (u : x ⟶ y), ∃ z g h, Distinguished L.toChainShift (Triangle.mk u g
     (show z⟶x⟦(1 : ℤ)⟧ from h)) := by
 let := ConeData.hasShift L.toCohomologyShift
 intro x y u; obtain ⟨m, rfl⟩ := exists_cycle_representative u
 obtain ⟨z, ⟨q⟩⟩ := L.cone m.val m.prop
 refine ⟨z, (q.triangle L.toChainShift).mor₂, (q.triangle L.toChainShift).mor₃, ?_⟩
 exact ⟨x, y, z, m.val, q, ⟨CategoryTheory.Iso.refl _⟩⟩

theorem distinguished_of_rotate (X Y Z : Objects A) :
 letI := ConeData.hasShift L.toCohomologyShift
 ∀ (u : X⟶Y) (v : Y⟶Z) (h : Z⟶ X⟦(1 : ℤ)⟧), Distinguished L.toChainShift
   (Triangle.mk u v h).rotate → Distinguished L.toChainShift (Triangle.mk u v h) := by
 let := ConeData.hasShift L.toCohomologyShift
 intro u v h q
 let K := Triangle.mk u v h
 obtain ⟨z', g', h', w⟩ := exists_distinguished L X Y u
 let M := Triangle.mk u g' h'
 let RR := Pretriangulated.rotate (Objects A)
 obtain ⟨p, e, f, i⟩ :=
   exists_triangle_iso L.toChainShift K.rotate.rotate.rotate M.rotate.rotate.rotate
    (distinguished_rotate L _ (distinguished_rotate L _ q)) (distinguished_rotate L _ (distinguished_rotate L _ (distinguished_rotate L _ w)))
    (show K.rotate.rotate.rotate.obj₁ ≅ M.rotate.rotate.rotate.obj₁ from .refl _) (show K.rotate.rotate.rotate.obj₂ ≅ M.rotate.rotate.rotate.obj₂ from .refl _) (by change (show (_ : Objects A)⟶ _ from _ ) ≫ (𝟙 _) = 𝟙 _ ≫ _; erw [Category.comp_id, Category.id_comp]; rfl)
 have ad (n:ℤ) : (shiftFunctor (Objects A) n).Additive := by exact inferInstanceAs ((shiftFun L.toCohomologyShift n).Additive)
 let r : Triangle (Objects A) ≌ Triangle (Objects A) := triangleRotation _
 apply distinguished_of_iso L.toChainShift _ _ w
 have v (T S : Triangle (Objects A)) (h : RR.obj T ≅ RR.obj S) : T≅S :=
   r.fullyFaithfulFunctor.preimageIso h
 exact ⟨v K M (v _ _ (v _ _ (@asIso (Triangle (Objects A)) _ _ _ p i)))⟩

open _root_.CategoryTheory.Limits OAI.Algebra.BigradedComplex ChainLevel

private lemma isZero_cone_identity (s : ConeData A x x z (ChainLevel.identity x)) : IsZero z := by
 rw [IsZero.iff_id_eq_zero]
 have g : Triangles.cycleClass ⟨s.second, s.second_cycle⟩ = (0 : x⟶z) :=
   hom_ext <| ((homComplex x z).cl_eq0 s.second_cycle.2).2 ⟨s.inl, show _ from by rw [s.d_inl, ChainLevel.identity_compose]⟩
 have h : (homComplex z x).cl _ s.third_cycle.2 = 0 := ((homComplex z x).cl_eq0 s.third_cycle.2).2 ⟨-s.snd, by rw [map_neg, s.d_snd, compose_identity];simp⟩
 suffices e : (𝟙 z) ≫ 𝟙 z = 0 by simpa using e
 apply s.square_zero_of_class (𝟙 z)
 · rw [Category.comp_id, g]

 rw [h]; simp [Triangles.totalComp]

open scoped _root_.OAI.CategoryTheory.DGCat.HomotopyCategory.Triangles.ZeroObject

lemma distinguished_contractible : letI := ConeData.hasShift L.toCohomologyShift
 ∀ [HasZeroObject (Objects A)], ∀ x : Objects A,
 Distinguished L.toChainShift (contractibleTriangle x) := by
 let := ConeData.hasShift L.toCohomologyShift
 intro v x
 obtain ⟨z, ⟨t⟩⟩ :=
   L.cone (ChainLevel.identity x) (show ChainLevel.identity x ∈
       (homComplex x x).cx.cycles 0 from ⟨A.unit_deg, A.unit_closed _⟩)
 apply distinguished_of_iso L.toChainShift _ _ (show Distinguished L.toChainShift
     (t.triangle L.toChainShift) from ⟨x, x, z, ChainLevel.identity x, t,
       ⟨CategoryTheory.Iso.refl _⟩⟩)
 have zIso := isZero_cone_identity t
 refine ⟨Triangle.isoMk _ _ (CategoryTheory.Iso.refl x) (CategoryTheory.Iso.refl x)
    ((Limits.isZero_zero _).iso zIso) ?_ ?_ ?_⟩
 · change 𝟙 x≫ 𝟙 x = 𝟙 x ≫ 𝟙 x; rfl
 · exact zIso.eq_of_tgt ..
 exact (Limits.isZero_zero _).eq_of_src ..

end
namespace Triangulation
variable {A : DGCategory} (L : HasCones A) [CategoryTheory.Limits.HasZeroObject (Objects A)]

omit [Limits.HasZeroObject (Objects A)] in
lemma shift_additive (L : HasCones A) :
  letI := hasShift L.toCohomologyShift; ∀ n : ℤ, (shiftFunctor (Objects A) n).Additive :=
    fun n => inferInstanceAs (shiftFun L.toCohomologyShift n).Additive

@[instance_reducible] def pretriangulated :
  letI := hasShift L.toCohomologyShift; letI := shift_additive L; Pretriangulated (Objects A) := by
 letI := hasShift L.toCohomologyShift
 letI := shift_additive L
 exact {
  distinguishedTriangles := {x | Distinguished L.toChainShift x}
  isomorphic_distinguished := fun _ h x e => distinguished_of_iso L.toChainShift x _ h ⟨e⟩
  contractible_distinguished := fun x => ConeData.distinguished_contractible L x
  distinguished_cocone_triangle := fun f => exists_distinguished ..
  rotate_distinguished_triangle := by
   intro T; constructor
   · exact distinguished_rotate L _
   intro r; cases T; exact distinguished_of_rotate L _ _ _ _ _ _ r
  complete_distinguished_triangle_morphism := by
   intro T₁ T₂ h d a b w
   obtain ⟨p, l, r⟩ := exists_triangle_morphism L.toChainShift T₁ T₂ h d a b w; rw [←l, ←r]; exact ⟨p.hom₃, p.comm₂, p.comm₃⟩ }

end Triangulation
end ConeData
end

end OAI.CategoryTheory.DGCat.HomotopyCategory.Triangles

namespace OAI.CategoryTheory.DGCat.HomotopyCategory.Triangles

open OAI.Algebra.BigradedComplex BigradedDG _root_.CategoryTheory
  _root_.CategoryTheory.Pretriangulated _root_.CategoryTheory.Limits

open ChainLevel
noncomputable section
variable {A : DGCategory}
namespace ConeData.Triangulation

lemma hasZeroObject (L : HasCones A) : HasZeroObject (Objects A) := by
 obtain ⟨z, q⟩ := L.zero; exact ⟨z, ZeroObject.isZero_of_chain z q⟩

theorem distinguished_cone [HasZeroObject (Objects A)] (L : HasCones A) {a b c : Objects A} {f}
    (q : ConeData A a b c f) :
    letI :=
  ConeData.hasShift L.toChainShift.toCohomologyShift;
                                                                                                 letI := shift_additive L;
                                                                                                 letI := pretriangulated L;
                                                                                                 q.triangle
                                                                                                   L.toChainShift ∈
                                                                                                   distTriang
                                                                                                   (Objects
                                                                                                     A) := by
 change Distinguished L.toChainShift _
 exact ⟨a, b, c, f, q, ⟨CategoryTheory.Iso.refl _⟩⟩

theorem triangulated (L : HasCones A) : letI := hasZeroObject L;
                                      letI := ConeData.hasShift L.toChainShift.toCohomologyShift;
                                      letI := shift_additive L;
                                      letI := pretriangulated L;
                                      CategoryTheory.IsTriangulated (Objects A) := by
 let := hasZeroObject L
 let := ConeData.hasShift L.toChainShift.toCohomologyShift
 let := shift_additive L
 let := pretriangulated L
 exact Octahedron.octahedral_axiom L fun x y z f s => distinguished_cone L s

end ConeData.Triangulation
end

end OAI.CategoryTheory.DGCat.HomotopyCategory.Triangles
