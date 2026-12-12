import OAI.CategoryTheory.Graded.BilinearExtension

/-!
Splitting idempotents in the root extension gives eigensummands for the central square roots.
-/

namespace OAI.CategoryTheory.Graded.ScalarExtension.GradedCategory

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG
set_option genInjectivity false

variable {S T U : GradedCategory}

variable {L M N : Type} [Fintype L] [Fintype M] [Fintype N]
variable {x y z : S}

namespace CentralFamily

variable (P : S.CentralFamily L)

abbrev splitExtension := P.rootExtension.Karoubi

def baseChange : S.GradedFunctor P.splitExtension := P.rootExtension.toKaroubi.after P.embedBase

lemma baseChange_injective (x y) : Function.Injective (P.baseChange.h (x := x) (y := y)) :=
  (Karoubi.toKaroubi_injective _ _).comp (P.embedBase_injective x y)

lemma hasDegree_iff (d) :
    P.splitExtension.HasDegree (P.baseChange.obj x) (P.baseChange.obj y) d ↔ S.HasDegree x y d := by
  rw [← P.hasDegree]
  refine ⟨?_, Karoubi.toKaroubi_reflects.hasDegree⟩
  rintro ⟨a, g, n⟩
  exact ⟨Karoubi.forgetHom a, g, fun e => n (Karoubi.ext e)⟩

lemma orthogonal_baseChange :
    P.splitExtension.Orthogonal (P.baseChange.obj x) (P.baseChange.obj y) ↔ S.Orthogonal x y := by
  simp only [Orthogonal, subsingleton_iff, hasDegree_iff]

lemma descend {Q}
    (h : P.splitExtension.GeneratedBy (P.baseChange.obj x) (fun z d => ∃ y, Q y d ∧ z =
          P.baseChange.obj y)) :
    S.GeneratedBy x Q := by
  apply P.map_generation
  apply Karoubi.map_generation
  exact h.mono (fun _ _ ⟨y, m, e⟩ => ⟨P.embedBase.obj y, ⟨y, m, rfl⟩, e⟩)

lemma descendGeneratedByOne {d}
    (h : P.splitExtension.GeneratedByOne (P.baseChange.obj x) (P.baseChange.obj y) d) :
    S.GeneratedByOne x y d := by
  unfold GeneratedByOne
  exact P.descend (h.use ⟨y, ⟨rfl, rfl⟩, rfl⟩)

lemma descendGeneratedTotalZero {p}
    (h : P.splitExtension.GeneratedInTotalZero (P.baseChange.obj x) (fun z => ∃ y, p y ∧ z =
          P.baseChange.obj y)) :
    S.GeneratedInTotalZero x p := by
  unfold GeneratedInTotalZero
  apply P.descend
  exact h.use (fun _ _ ⟨y, m, e⟩ g => ⟨y, ⟨m, g⟩, e⟩)

lemma descendTotalZeroSpan (h : P.splitExtension.TotalZeroSpan (P.baseChange.obj x)
      (P.baseChange.obj y)) :
    S.TotalZeroSpan x y :=
  P.descendGeneratedTotalZero (p := fun z => z = y) (h.use ⟨y, rfl, rfl⟩)

def extendKaroubiCenter : S.Center →ₐ[ℂ] P.splitExtension.Center :=
  (Karoubi.liftCenter P.rootExtension).comp P.extendCenter

def karoubiRoot (i : L) : P.splitExtension.Center :=
  Karoubi.liftCenter P.rootExtension (P.squareRoot i)

lemma sends (z : S.Center) : P.baseChange.Sends z (P.extendKaroubiCenter z) :=
  (P.sends_extendCenter z).trans (Karoubi.sends_liftCenter _)

lemma karoubiRoot_sq (i) : (P.karoubiRoot i)^2 = P.extendKaroubiCenter (P.element i) := by
  rw [karoubiRoot, ← map_pow, P.squareRoot_sq]
  rfl

def conjugateKaroubi : P.splitExtension.GradedFunctor P.splitExtension := P.flip.karoubi

lemma conjugateKaroubi_karoubiRoot (i) :
    P.conjugateKaroubi.Sends (P.karoubiRoot i) (-P.karoubiRoot i) := by
  rw [karoubiRoot, ← map_neg]
  exact (P.flip_squareRoot i).karoubi

lemma conjugateKaroubi_extendKaroubiCenter (z) :
    P.conjugateKaroubi.Sends (P.extendKaroubiCenter z) (P.extendKaroubiCenter z) :=
  (P.flip_extendCenter z).karoubi

private lemma resize (z : S.Karoubi.Center) (x : S) (p q : S.EndZero x) (e i) (h : p = q) :
    Karoubi.forgetHom (component (Karoubi.slice p e) z).cls = Karoubi.forgetHom
      (component (Karoubi.slice q i) z).cls := by
  subst q
  rfl

lemma descendCenter [Subsingleton L] {z : P.splitExtension.Center}
    (h : P.conjugateKaroubi.Sends z z)
    (x : S) :
    ∃ e : S.EndZero x, P.baseChange.endZero x e = component (P.baseChange.obj x) z := by
  let a : P.arrow x x := Karoubi.forgetHom (component (P.baseChange.obj x) z).cls
  have g : P.rootExtension.IsHomogeneous 0 a := (component (P.baseChange.obj x) z).grade
  have h' :
      P.conjugateHom _ _ a = Karoubi.forgetHom (component (P.conjugateKaroubi.obj
            (P.baseChange.obj x)) z).cls :=
    congrArg Karoubi.forgetHom (h.cls (P.baseChange.obj x))
  have fx : P.conjugateHom _ _ a = a :=
    h'.trans (resize z (P.embedBase.obj x) (P.flip.endZero (P.embedBase.obj x) 1) 1
      (P.conjugateKaroubi.obj (P.baseChange.obj x)).idem (P.baseChange.obj x).idem (map_one _))
  exact ⟨EndZero.mk (P.coefficient ∅ a) (P.coefficient_grade _ g),
      EndZero.ext (Karoubi.ext (P.fixed fx))⟩

end CentralFamily
variable {P : S.CentralFamily L} {Q : T.CentralFamily M} {R : U.CentralFamily N}

namespace PreservesFamily
variable {k : L → M} {F} (s : PreservesFamily P Q k F)

def extendFunctor : P.splitExtension.GradedFunctor Q.splitExtension :=
  s.lift.karoubi

lemma karoubiRoot (i) : s.extendFunctor.Sends (P.karoubiRoot i) (Q.karoubiRoot (k i)) :=
  (s.squareRoot i).karoubi

lemma extendKaroubiCenter {a b} (h : F.Sends a b) :
    s.extendFunctor.Sends (P.extendKaroubiCenter a) (Q.extendKaroubiCenter b) :=
  (s.extendCenter h).karoubi

lemma baseChange (x) : s.extendFunctor.obj (P.baseChange.obj x) = Q.baseChange.obj (F.obj x) :=
  s.lift.karoubi_toKaroubi (P.embedBase.obj x)

end PreservesFamily

namespace PreservesBoth
variable {l : L → N} {r : M → N} {m} (s : PreservesBoth P Q R l r m)

def extendFunctor : P.splitExtension.BilinearFunctor Q.splitExtension R.splitExtension :=
  s.lift.karoubi

lemma karoubiRootL (i) : s.extendFunctor.SendsL (P.karoubiRoot i) (R.karoubiRoot (l i)) :=
  (s.squareRootL i).karoubi

lemma karoubiRootR (i) : s.extendFunctor.SendsR (Q.karoubiRoot i) (R.karoubiRoot (r i)) :=
  (s.squareRootR i).karoubi

lemma extendKaroubiCenterL {a b} (h : m.SendsL a b) :
    s.extendFunctor.SendsL (P.extendKaroubiCenter a) (R.extendKaroubiCenter b) :=
  (s.extendCenterL h).karoubi

lemma extendKaroubiCenterR {a b} (h : m.SendsR a b) :
    s.extendFunctor.SendsR (Q.extendKaroubiCenter a) (R.extendKaroubiCenter b) :=
  (s.extendCenterR h).karoubi

lemma braid {a b c} (h : m.PreservesCenterProduct a b c) :
    s.extendFunctor.PreservesCenterProduct (P.extendKaroubiCenter a) (Q.extendKaroubiCenter b)
      (R.extendKaroubiCenter c) :=
  (s.preservesCenterProduct h).karoubi

lemma baseChange (x y) :
    s.extendFunctor.obj (P.baseChange.obj x) (Q.baseChange.obj y) = R.baseChange.obj (m.obj x y) :=
  s.lift.karoubi_toKaroubi (P.embedBase.obj x) (Q.embedBase.obj y)

end PreservesBoth

def IsoToId.extendFunctorL {m : S.BilinearFunctor T S} {y} (c : IsoToId (m.left y))
    {r : M → L} (s : PreservesBoth P Q P id r m) :
    IsoToId (s.extendFunctor.left (Q.baseChange.obj y)) :=
  (s.leftIsoToId c).karoubi

def IsoToId.extendFunctorR {m : S.BilinearFunctor T T} {x} (c : IsoToId (m.right x))
    {l : L → M} (s : PreservesBoth P Q Q l id m) :
    IsoToId (s.extendFunctor.right (P.baseChange.obj x)) :=
  (s.rightIsoToId c).karoubi

def Associator.extendFunctor {m : S.BilinearFunctor T S} {p} (c : Associator m p) {r : M → L}
    (s : PreservesBoth P Q P id r m) (t : PreservesBoth Q Q Q id id p) :
    Associator s.extendFunctor t.extendFunctor :=
  (c.lift s t).karoubi

def Interchange.extendFunctor {m n : S.BilinearFunctor T S} (c : Interchange m n) {r k : M → L}
    (s : PreservesBoth P Q P id r m) (t : PreservesBoth P Q P id k n) :
    Interchange s.extendFunctor t.extendFunctor :=
  (c.lift s t).karoubi

def CommutesLeft.extendFunctor {F : S.GradedFunctor S} {m : S.BilinearFunctor S S}
    (c : CommutesLeft F m)
    (s : PreservesFamily P P id F) (t : PreservesBoth P P P id id m) :
    CommutesLeft s.extendFunctor t.extendFunctor :=
  (c.lift s t).karoubi

/-! ## Edge of a triangle -/

def ExactTriangle (S : GradedCategory) (x y z : S) : Prop :=
  ∃ (f : S.h x y) (g : S.h y z) (h : S.h z x), S.IsHomogeneous 0 f ∧
    (∀ w d (a : S.h w y), S.IsHomogeneous d a → g ▪ a = 0 →
      ∃ b, S.IsHomogeneous d b ∧ f ▪ b = a) ∧
    (∀ w d (a : S.h x w), S.IsHomogeneous d a → a ▪ h = 0 →
      ∃ b, S.IsHomogeneous d b ∧ b ▪ f = a)

def AgreesOff (S : GradedCategory) (x y z : S) : Prop :=
  ∀ w, S.Orthogonal w z → ∀ d, S.GeneratedByOne w x d ↔ S.GeneratedByOne w y d

lemma AgreesOff.symm (h : S.AgreesOff x y z) : S.AgreesOff y x z :=
  fun w k d => (h w k d).symm

lemma ExactTriangle.agreesOff (e : S.ExactTriangle x y z) : S.AgreesOff x y z := by
  obtain ⟨f, g, h, r, p, q⟩ := e
  intro w k d
  constructor
  · intro v
    unfold GeneratedByOne
    refine GeneratedByList.map_generation (v.map_generation.test _ .zero
        (fun _ _ => GeneratedByList.add) ?_)
    rintro _ _ i a ⟨rfl, rfl⟩ gi ga
    obtain ⟨b, gb, rfl⟩ := q _ _ a ga (k.2.elim ..)
    rw [S.assoc]
    exact .factor ⟨rfl, rfl⟩ (r.mulL gi) gb

  · intro v
    unfold GeneratedByOne
    refine GeneratedByList.map_generation (v.map_generation.test _ .zero
        (fun _ _ => GeneratedByList.add) ?_)
    rintro _ _ i a ⟨rfl, rfl⟩ gi ga
    obtain ⟨b, gb, rfl⟩ := p _ _ i gi (k.1.elim ..)
    rw [← S.assoc]
    exact .factor ⟨rfl, rfl⟩ gb (ga.mulR r)

lemma ExactTriangle.rootExtension (e : S.ExactTriangle x y z) (P : S.CentralFamily L) :
    P.rootExtension.ExactTriangle (P.embedBase.obj x) (P.embedBase.obj y) (P.embedBase.obj z) := by
  obtain ⟨f, g, h, r, p, q⟩ := e
  refine ⟨P.embedBase.h f, P.embedBase.h g, P.embedBase.h h, P.embedBase.grade r, ?_, ?_⟩
  · intro w
    induction w using P.objInd
    rename_i w
    intro d a ga k
    have m (i) : g ▪ P.coefficient i a = 0 := by rw [← P.coefficient_left,k,map_zero]
    choose b gb hb using fun i => p _ _ _ (P.coefficient_grade i ga) (m i)
    refine ⟨b, gb, P.coefficient_ext (fun i => ?_)⟩
    erw [P.coefficient_left]; exact hb i
  · intro w
    induction w using P.objInd
    rename_i w
    intro d a ga k
    have m (i) : P.coefficient i a ▪ h = 0 := by rw [← P.coefficient_right,k,map_zero]
    choose b gb hb using fun i => q _ _ _ (P.coefficient_grade i ga) (m i)
    refine ⟨b, gb, P.coefficient_ext (fun i => ?_)⟩
    erw [P.coefficient_right]; exact hb i

lemma ExactTriangle.karoubi (e : S.ExactTriangle x y z) :
    S.Karoubi.ExactTriangle (S.toKaroubi.obj x) (S.toKaroubi.obj y) (S.toKaroubi.obj z) := by
  obtain ⟨f, g, h, r, p, q⟩ := e
  refine ⟨S.toKaroubi.h f, S.toKaroubi.h g, S.toKaroubi.h h, S.toKaroubi.grade r, ?_, ?_⟩
  · intro w d a ga k
    obtain ⟨b, gb, hb⟩ := p w.base d (Karoubi.forgetHom a) ga (congrArg Karoubi.forgetHom k)
    refine ⟨S.toKaroubi.h b ▪ Karoubi.inc w,
      (S.toKaroubi.grade gb).mulR (Karoubi.inc_grade w), Karoubi.ext ?_⟩
    change f ▪ b ▪ w.underlyingIdempotent = Karoubi.forgetHom a
    rw [← S.assoc, hb]
    exact Karoubi.right a
  · intro w d a ga k
    obtain ⟨b, gb, hb⟩ := q w.base d (Karoubi.forgetHom a) ga (congrArg Karoubi.forgetHom k)
    refine ⟨Karoubi.proj w ▪ S.toKaroubi.h b,
      (Karoubi.proj_grade w).mulL (S.toKaroubi.grade gb), Karoubi.ext ?_⟩
    change (w.underlyingIdempotent ▪ b) ▪ f = Karoubi.forgetHom a
    rw [S.assoc, hb]
    exact Karoubi.left a

lemma ExactTriangle.splitExtension (e : S.ExactTriangle x y z) (P : S.CentralFamily L) :
    P.splitExtension.ExactTriangle (P.baseChange.obj x) (P.baseChange.obj y) (P.baseChange.obj z) :=
  (e.rootExtension P).karoubi

end

end OAI.CategoryTheory.Graded.ScalarExtension.GradedCategory

/-! ## A pair of dual lines in a graded category -/

namespace OAI.CategoryTheory.Graded.ScalarExtension.GradedCategory

noncomputable section

variable {S T : GradedCategory}
variable {w x y z : S}

def DualSummand (z : S) (a b : S.EndZero x) : Prop :=
  ∃ (u : S.h z x) (v : S.h x z), S.IsHomogeneous 0 u ∧ S.IsHomogeneous 0 v ∧
    v ▪ u = S.one z + S.one z ∧ v ▪ a.cls ▪ u = 0 ∧
    a.cls ▪ (u ▪ v) + (u ▪ v) ▪ a.cls = a.cls + b.cls

namespace DualSummand
variable {a b : S.EndZero x}

lemma map (g : DualSummand z a b) (F : S.GradedFunctor T) :
    DualSummand (F.obj z) (F.endZero x a) (F.endZero x b) := by
  obtain ⟨u, v, gu, gv, id, tr, anti⟩ := g
  refine ⟨F.h u, F.h v, F.grade gu, F.grade gv, ?_, ?_, ?_⟩
  · rw [← F.comp, id, map_add, F.iden]
  · rw [F.endZero_cls, ← F.comp, ← F.comp, tr, map_zero]
  · rw [F.endZero_cls, F.endZero_cls, ← F.comp, ← F.comp, ← F.comp, ← map_add, anti, map_add]

lemma step (g : DualSummand z a b) (p : S.Iso x y) {c d : S.EndZero y}
    (h : p.Square p a.cls c.cls) (k : p.Square p b.cls d.cls) :
    DualSummand z c d := by
  obtain ⟨u, v, gu, gv, id, tr, anti⟩ := g
  refine ⟨_, _, p.hom_degree.mulL gu, gv.mulL p.inv_degree, ?_, ?_, ?_⟩
  · rw [S.assoc, ← S.assoc p.inv, p.inv_hom, S.one_mul, id]
  · rw [← S.assoc c.cls, ← h, S.assoc, S.assoc p.hom,
      ← S.assoc p.inv, p.inv_hom, S.one_mul, tr]
  · have e : (p.hom ▪ u) ▪ (v ▪ p.inv) = p.hom ▪ (u ▪ v) ▪ p.inv := by
      rw [S.assoc, S.assoc]
    rw [e, ← S.assoc c.cls, ← h, S.assoc p.hom, S.assoc p.hom,
      S.assoc (u ▪ v), h.inv, ← mul_add, ← S.assoc a.cls, ← S.assoc (u ▪ v),
      ← add_mul, anti, ← S.assoc, (h.add k), S.assoc, p.hom_inv, S.mul_one]

lemma vac (g : DualSummand z a b) (p : S.Iso z w) :
    DualSummand w a b := by
  obtain ⟨u, v, gu, gv, id, tr, anti⟩ := g
  refine ⟨_, _, gu.mulL p.inv_degree, p.hom_degree.mulL gv, ?_, ?_, ?_⟩
  · rw [S.assoc, ← S.assoc v, id, add_mul, S.one_mul, mul_add, p.hom_inv]
  · rw [S.assoc, ← S.assoc a.cls, ← S.assoc v, tr, zero_mul, mul_zero]
  · rw [S.assoc u, ← S.assoc p.inv, p.inv_hom, S.one_mul, anti]

lemma scale (g : DualSummand z a b) (s : S.Center) :
    DualSummand z (component x s * a) (component x s * b) := by
  obtain ⟨u, v, gu, gv, id, tr, anti⟩ := g
  refine ⟨u, v, gu, gv, id, ?_, ?_⟩
  · rw [EndZero.mul_cls, ← s.act_left, s.act_outer, s.act_inner, tr, map_zero]
  · rw [EndZero.mul_cls, EndZero.mul_cls, ← s.act_left, ← s.act_left,
      s.act_outer, s.act_inner, ← map_add, anti, map_add]

end DualSummand

section
variable {A : Type*} [Ring A] [_root_.Algebra ℂ A]

def projectorOfInvolution (a : A) : A :=
  (2⁻¹ : ℂ) • (1 + a)

lemma map_projectorOfInvolution {B : Type*} [Ring B] [_root_.Algebra ℂ B] (F : A →ₐ[ℂ] B) (a : A) :
    F (projectorOfInvolution a) = projectorOfInvolution (F a) := by rw [projectorOfInvolution,map_smul,map_add,map_one,projectorOfInvolution]

lemma projectorOfInvolution_add (a : A) :
    projectorOfInvolution a + projectorOfInvolution (-a) = 1 := by
  unfold projectorOfInvolution; module

lemma mul_projectorOfInvolution {a : A} (h : a * a = 1) :
    a * projectorOfInvolution a = projectorOfInvolution a := by
  rw [projectorOfInvolution, mul_smul_comm, _root_.mul_add, _root_.mul_one, h, add_comm]

lemma projectorOfInvolution_mul {a : A} (h : a * a = 1) :
    projectorOfInvolution a * a = projectorOfInvolution a := by
  rw [projectorOfInvolution, smul_mul_assoc, _root_.add_mul, _root_.one_mul, h, add_comm]

lemma projectorOfInvolution_sq {a : A} (h : a * a = 1) :
    projectorOfInvolution a * projectorOfInvolution a = projectorOfInvolution a := by
  nth_rw 1 [projectorOfInvolution]
  rw [smul_mul_assoc, _root_.add_mul, _root_.one_mul, mul_projectorOfInvolution h]
  module

lemma projectorOfInvolution_pair {a b c : A}
    (h : a * a = 1) (k : Commute a b) (t : a * c + c * a = a + b) :
    projectorOfInvolution a * c * projectorOfInvolution a = projectorOfInvolution a *
      projectorOfInvolution b := by
  have l : b * projectorOfInvolution a = projectorOfInvolution a * b := by
    rw [projectorOfInvolution, mul_smul_comm, smul_mul_assoc, _root_.mul_add, _root_.add_mul, k.eq,
      _root_.mul_one, _root_.one_mul]
  have j := congrArg (fun x => projectorOfInvolution a * x * projectorOfInvolution a) t
  rw [_root_.mul_add, _root_.add_mul, _root_.mul_add, _root_.add_mul,
    ← mul_assoc, projectorOfInvolution_mul h, ← mul_assoc (projectorOfInvolution a) c a,
    mul_assoc _ a (projectorOfInvolution a), mul_projectorOfInvolution h,
    projectorOfInvolution_sq h, mul_assoc _ b, l, ← mul_assoc _ (projectorOfInvolution a), projectorOfInvolution_sq h] at j
  rw [show projectorOfInvolution b = (2⁻¹ : ℂ) • (1+b) from rfl, mul_smul_comm, _root_.mul_add,
      _root_.mul_one, ← j]
  module

end

lemma Karoubi.slice_equivalentShift (m : S.Karoubi) {u : S.h z m.base} {v : S.h m.base z}
    (gu : S.IsHomogeneous 0 u) (gv : S.IsHomogeneous 0 v)
    (id : v ▪ u = S.one z) (pair : u ▪ v = m.underlyingIdempotent) :
    S.Karoubi.EquivalentShift m (S.toKaroubi.obj z) 0 := by
  let f := make (S.toKaroubi.obj z) m u
    (by erw [← pair, S.assoc, id, S.mul_one]) (S.mul_one _)
  let g := make m (S.toKaroubi.obj z) v
    (S.one_mul _) (by erw [← pair, ← S.assoc, id, S.one_mul])
  let i : S.Karoubi.Iso m (S.toKaroubi.obj z) := {
    hom := g
    inv := f
    hom_degree := gv
    inv_degree := gu
    inv_hom := Karoubi.ext pair
    hom_inv := Karoubi.ext id }
  exact i.equivalentShift

lemma DualSummand.pair (m : S.Karoubi) {a b : S.EndZero m.base}
    (g : DualSummand z a b) (h : a * a = 1) (k : Commute a b)
    (e : m.projector = projectorOfInvolution a * projectorOfInvolution b) :
    S.Karoubi.EquivalentShift m (S.toKaroubi.obj z) 0 := by
  obtain ⟨u, v, gu, gv, id, tr, anti⟩ := g
  apply Karoubi.slice_equivalentShift _ ((projectorOfInvolution a).grade.mulL gu)
    (gv.mulL (projectorOfInvolution a).grade)
  · rw [S.assoc, ← S.assoc (projectorOfInvolution a).cls, ← EndZero.mul_cls,
        projectorOfInvolution_sq h,
      projectorOfInvolution, EndZero.smul_cls, EndZero.add_cls, EndZero.one_cls,
      smul_mul, mul_smul, add_mul, S.one_mul, mul_add, tr, add_zero, id]
    module
  · let c := EndZero.mk _ (gu.mulL gv)
    have t : a * c + c * a = a + b := EndZero.ext anti
    erw [← S.assoc, S.assoc _ u v]
    change _ = m.projector.cls
    rw [e, ← projectorOfInvolution_pair h k t]
    rfl

def sector (a : S.EndZero x) (h : a*a = 1) : S.Karoubi :=
  Karoubi.slice (projectorOfInvolution a) (projectorOfInvolution_sq h)

lemma sector_component {d : S.Center} (h : component x d * component x d = 1) :
    component (sector _ h) (Karoubi.liftCenter S d) = 1 := by
  have t : component (sector _ h) (Karoubi.liftCenter S d) =
      component (sector _ h) (Karoubi.liftCenter S 1) := by
    apply Karoubi.liftCenter_eq
    rw [map_one, _root_.one_mul]
    exact mul_projectorOfInvolution h
  rw [t, map_one, map_one]

set_option backward.isDefEq.respectTransparency false in
lemma DualSummand.sectors (m : S.BilinearFunctor S S)
    {a : S.EndZero x} {b : S.EndZero y}
    (p : DualSummand z (m.leftEndZero y a) (m.rightEndZero x b))
    (h : a*a = 1) (k : b*b = 1) :
    S.Karoubi.EquivalentShift (m.karoubi.obj (sector a h) (sector b k)) (S.toKaroubi.obj z) 0 := by
  refine DualSummand.pair _ p ?_ (m.endZero_comm a b) ?_
  · erw [← map_mul (m.leftEndZero y) a a, h, map_one]
  · change m.mapEnd (projectorOfInvolution a) (projectorOfInvolution b) = _
    rw [m.mapEnd_lr, map_projectorOfInvolution, map_projectorOfInvolution]

lemma GradedFunctor.Sends.neg {F : S.GradedFunctor T} {s t}
    (h : F.Sends s t) : F.Sends (-s) (-t) := by
  intro x
  rw [map_neg, map_neg, map_neg, h x]

namespace CentralFamily
variable (P : S.CentralFamily Unit)
variable (u : IsUnit (P.element ()))

include u in
lemma squareRoot_unit : IsUnit (P.squareRoot ()) := by
  apply isUnit_of_mul_isUnit_left (y := P.squareRoot ())
  rw [← sq, P.squareRoot_sq]
  exact u.map P.extendCenter

def inverseRoot : P.rootExtension.Center := ↑((P.squareRoot_unit u).unit⁻¹)

def signedRoot : Bool → P.rootExtension.Center
  | true => P.inverseRoot u
  | false => -P.inverseRoot u

lemma inverseRoot_squareRoot : P.inverseRoot u * P.squareRoot () = 1 :=
  (P.squareRoot_unit u).unit.inv_mul

lemma signedRoot_sq (b) : P.signedRoot u b ^ 2 * P.extendCenter (P.element ()) = 1 := by
  have h : P.inverseRoot u ^ 2 * P.extendCenter (P.element ()) = 1 := by
    rw [← P.squareRoot_sq, ← mul_pow, P.inverseRoot_squareRoot, one_pow]
  cases b
  · rw [signedRoot, neg_sq, h]
  · exact h

lemma signedRoot_squareRoot (b) :
    (cond b (P.squareRoot ()) (-P.squareRoot ())) * P.signedRoot u b = 1 := by
  cases b <;> simp [signedRoot, mul_comm (P.squareRoot ()), P.inverseRoot_squareRoot]

lemma sends_signedRoot {F : P.rootExtension.GradedFunctor P.rootExtension}
    (e : F.Sends (P.squareRoot ()) (P.squareRoot ())) (b) :
    F.Sends (P.signedRoot u b) (P.signedRoot u b) := by
  have h : F.Sends (P.inverseRoot u) (P.inverseRoot u) := GradedFunctor.Sends.inv e
  cases b
  · exact h.neg
  · exact h

def signedRatio (d : S.Center) (b) := P.signedRoot u b * P.extendCenter d

def IsSquareRoot (x : S) (d : S.Center) :=
  component x (d ^ 2) = component x (P.element ())

variable {d : S.Center}

lemma signedRatio_sq (h : P.IsSquareRoot x d) (b) :
    component (P.embedBase.obj x) (P.signedRatio u d b) * component (P.embedBase.obj x)
      (P.signedRatio u d b) = 1 := by
  rw [signedRatio, ← map_mul, ← sq, mul_pow, ← map_pow, map_mul,
    (P.sends_extendCenter _).component_eq (P.sends_extendCenter _) h,
    ← map_mul, P.signedRoot_sq, map_one]

def eigensummand (h : P.IsSquareRoot x d) (b : Bool) : P.splitExtension :=
  sector _ (P.signedRatio_sq u h b)

lemma eigensummand_generatedTotalZero (h : P.IsSquareRoot x d) (b) :
    P.splitExtension.GeneratedByOne (P.eigensummand u h b) (P.baseChange.obj x) 0 :=
  Karoubi.generatedTotalZero _

lemma eigensummand_mapGeneration (h : P.IsSquareRoot x d) :
    P.splitExtension.GeneratedBy (P.baseChange.obj x) (fun r t => t = 0 ∧ ∃ b,
        r = P.eigensummand u h b) := by
  apply Karoubi.pair _ _ (projectorOfInvolution_sq (P.signedRatio_sq u h true))
    (projectorOfInvolution_sq (P.signedRatio_sq u h false))
  · have e : P.signedRatio u d false = -P.signedRatio u d true := by
      simp [signedRatio, signedRoot]
    rw [e, map_neg, projectorOfInvolution_add]
  · exact ⟨rfl, true, rfl⟩
  · exact ⟨rfl, false, rfl⟩

lemma eigensummand_component (h : P.IsSquareRoot x d) (b) :
    component (P.eigensummand u h b) (P.extendKaroubiCenter d) =
      component (P.eigensummand u h b) (cond b (P.karoubiRoot ()) (-P.karoubiRoot ())) := by
  have e : cond b (P.karoubiRoot ()) (-P.karoubiRoot ()) =
      Karoubi.liftCenter P.rootExtension (cond b (P.squareRoot ()) (-P.squareRoot ())) := by
    cases b
    · simp [karoubiRoot]
    · rfl
  have j :
      component (P.eigensummand u h b) (Karoubi.liftCenter P.rootExtension (P.signedRatio u d b)) =
        1 :=
    sector_component _
  have k :
      P.extendCenter d = (cond b (P.squareRoot ()) (-P.squareRoot ())) * P.signedRatio u d b := by
    rw [signedRatio, ← mul_assoc, P.signedRoot_squareRoot, _root_.one_mul]
  rw [e, extendKaroubiCenter, AlgHom.comp_apply, k, map_mul, map_mul, j, _root_.mul_one]

variable {m : S.BilinearFunctor S S} (s : PreservesBoth P P P id id m)
variable {d' : S.Center}

lemma lift_dualSummand
    (t : DualSummand z (m.leftEndZero y (component x d)) (m.rightEndZero x (component y d'))) :
    DualSummand (P.embedBase.obj z)
      (s.lift.leftEndZero (P.embedBase.obj y) (component (P.embedBase.obj x) (P.extendCenter d)))
      (s.lift.rightEndZero (P.embedBase.obj x) (component (P.embedBase.obj y)
            (P.extendCenter d'))) := by
  rw [← P.sends_extendCenter d x, ← P.sends_extendCenter d' y]
  have l : s.lift.leftEndZero (P.embedBase.obj y) (P.embedBase.endZero x (component x d)) =
      P.embedBase.endZero (m.obj x y) (m.leftEndZero y (component x d)) := by
    apply EndZero.ext
    rw [BilinearFunctor.leftEndZero, GradedFunctor.endZero_cls, GradedFunctor.endZero_cls,
        BilinearFunctor.left_h,
      ← P.embedBase.iden, s.lift_embedBase]
    rfl
  have r : s.lift.rightEndZero (P.embedBase.obj x) (P.embedBase.endZero y (component y d')) =
      P.embedBase.endZero (m.obj x y) (m.rightEndZero x (component y d')) := by
    apply EndZero.ext
    rw [BilinearFunctor.rightEndZero, GradedFunctor.endZero_cls, GradedFunctor.endZero_cls,
        BilinearFunctor.right_h,
      ← P.embedBase.iden, s.lift_embedBase]
    rfl
  rw [l, r]
  exact t.map _

lemma petals_pair (h : P.IsSquareRoot x d) (k : P.IsSquareRoot y d') (b)
    (t : DualSummand z (m.leftEndZero y (component x d)) (m.rightEndZero x (component y d'))) :
    P.splitExtension.EquivalentShift (s.extendFunctor.obj (P.eigensummand u h b)
        (P.eigensummand u k b)) (P.baseChange.obj z) 0 := by
  apply DualSummand.sectors s.lift
  rw [signedRatio, signedRatio, map_mul, map_mul, map_mul, map_mul, BilinearFunctor.leftEndZero,
      BilinearFunctor.rightEndZero,
    P.sends_signedRoot u (s.squareRootL () _) b _, P.sends_signedRoot u (s.squareRootR () _) b _]
  exact (P.lift_dualSummand s t).scale _

end CentralFamily

end

end OAI.CategoryTheory.Graded.ScalarExtension.GradedCategory
