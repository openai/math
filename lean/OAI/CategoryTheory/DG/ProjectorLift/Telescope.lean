import OAI.CategoryTheory.BigradedDG.Morita.Adjunction
import OAI.CategoryTheory.DG.BarBaseChange
import OAI.CategoryTheory.DG.BarExactness
import OAI.CategoryTheory.DG.ProjectorLift.Factorization

/-!
A sequential telescope lifts an idempotent along an adjunction when the associated composite
preserves its acyclic objects.
-/

namespace OAI.CategoryTheory.DG

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open _root_.CategoryTheory OAI.Algebra.BigradedComplex BigradedDG

set_option backward.isDefEq.respectTransparency false

/-! Composition, forward/backward graphs, zero criterion, `BeckChevalley`. -/

namespace ProjectorLift

open GraphBaseChange DerivedHom MoritaObj.Coherence MonoidalCategory Limits

/-- Strict bimodule. -/
abbrev Bimodule (A B : DG.DGCat) :=
  Morita.Bimodule (Morita.IndexedCategory.ofCategory A) (Morita.IndexedCategory.ofCategory B)

def Bimodule.setoid (A B : DG.DGCat) : Setoid (ProjectorLift.Bimodule A B) where
  r P Q := Nonempty (Ho.of P ≅ Ho.of Q)
  iseqv := ⟨fun _ => ⟨Iso.refl _⟩, by rintro _ _ ⟨i⟩; exact ⟨i.symm⟩,
    by rintro _ _ _ ⟨i⟩ ⟨j⟩; exact ⟨i ≪≫ j⟩⟩

def BimoduleClass (A B : DG.DGCat) := Quotient (Bimodule.setoid A B)

variable {A B C D A' B' C' : DG.DGCat}

namespace BimoduleClass

variable {P Q : ProjectorLift.Bimodule A B}

def mk (P : ProjectorLift.Bimodule A B) : BimoduleClass A B := Quotient.mk _ P

theorem eq_iff : mk P = mk Q ↔ Nonempty (Ho.of P ≅ Ho.of Q) :=
  ⟨Quotient.exact, fun h => @Quotient.sound _ (Bimodule.setoid A B) P Q h⟩

theorem of_iso (i : Ho.of P ≅ Ho.of Q) : mk P = mk Q :=
  eq_iff.mpr ⟨i⟩

@[elab_as_elim]
theorem ind {p : BimoduleClass A B → Prop} (h : ∀ P, p (mk P)) (x) : p x :=
  Quotient.inductionOn x h

def unit (A : DG.DGCat) : BimoduleClass A A := mk (Morita.IndexedCategory.ofCategory A).diagonal

def comp : BimoduleClass A B → BimoduleClass B C → BimoduleClass A C :=
  Quotient.lift₂ (fun P Q => mk (P ⊚ Q)) (by
    rintro X Y W Z ⟨i⟩ ⟨j⟩
    exact of_iso ((appending Y).mapIso i ≪≫ (prepending W).mapIso j))

scoped infixr:80 " ≫ₛ " => BimoduleClass.comp

theorem unit_comp (x : BimoduleClass A B) : unit A ≫ₛ x = x := by
  induction x using ind with | h P => exact of_iso (l P)

theorem comp_unit (x : BimoduleClass A B) : x ≫ₛ unit B = x := by
  induction x using ind with | h P => exact of_iso (r P)

theorem assoc (x : BimoduleClass A B) (y : BimoduleClass B C) (z : BimoduleClass C D) :
    (x ≫ₛ y) ≫ₛ z = x ≫ₛ y ≫ₛ z := by
  induction x using ind with | h P =>
    induction y using ind with | h Q =>
      induction z using ind with | h R =>
        exact of_iso (α P Q R)

/-- The kernel is zero. -/
def Vanishes : BimoduleClass A B → Prop :=
  Quotient.lift (fun P => IsZero (Ho.of P)) (by
    rintro _ _ ⟨i⟩
    exact propext ⟨fun h => h.of_iso i.symm, fun h => h.of_iso i⟩)

theorem vanishes_mk_iff : (mk P).Vanishes ↔ ∀ i j, Subsingleton (P.cohomology i j) :=
  Morita.Bimodule.ho_isZero_iff _

/-- Graph of a strict dg functor. -/
def graph (f : A ⟶ B) : BimoduleClass A B := mk (graphModule f)

/-- Right adjoint. -/
def rightGraph (f : A ⟶ B) : BimoduleClass B A := mk (cograph f)

theorem graph_id (A : DG.DGCat) : BimoduleClass.graph (𝟙 A) = unit A := rfl

theorem rightGraph_id (A : DG.DGCat) : rightGraph (𝟙 A) = unit A := rfl

theorem graph_res (f : A ⟶ B) (P : ProjectorLift.Bimodule B C) :
    BimoduleClass.graph f ≫ₛ mk P = mk (P.resL (strict f)) :=
  of_iso (P.asRestriction (strict f)).derivedIso.symm

theorem graph_comp (f : A ⟶ B) (g : B ⟶ C) :
    BimoduleClass.graph (f ≫ g) = BimoduleClass.graph f ≫ₛ BimoduleClass.graph g :=
  (graph_res f (graphModule g)).symm

abbrev adjunction (f : A ⟶ B) : Morita.RightAdjoint (GraphBaseChange.graph f) :=
  MarkedDG.strictRight (strict f)

theorem rightGraph_res (P : ProjectorLift.Bimodule C B) (f : A ⟶ B) :
    mk P ≫ₛ rightGraph f = mk (P.resR (strict f)) := by
  let u := MarkedDG.restrictionCounit P (strict f)
  have q : WeakEq u.barMap.asHom := by
    intro i j
    rw [quasi_iff_total]
    change Function.Bijective (u.barMap.mapCohomology (i := i) (j := j))
    apply (Function.Bijective.of_comp_iff _ ((adjunction f).enter_bij P i j)).mp
    have e :
        ∀ x : P.cohomology i (f.obj j), u.barMap.mapCohomology (x ⋈ (adjunction f).generator j) =
          x :=
      MarkedDG.restrictionCounit_generator P (strict f)
    rw [Function.comp_def, funext e]
    exact Function.bijective_id
  have := q.isIso
  exact of_iso (asIso (ho u.barMap.asHom))

theorem rightGraph_comp (f : A ⟶ B) (g : B ⟶ C) :
    rightGraph (f ≫ g) = rightGraph g ≫ₛ rightGraph f :=
  (rightGraph_res (cograph g) f).symm

theorem graph_rightGraph {f : A ⟶ B} (h : DGCat.QuasiFullyFaithful f) :
    BimoduleClass.graph f ≫ₛ rightGraph f = unit A := by
  have := (adjunction f).moritaUnit_iso ((DGCat.qff_iff_quasiFunctor f).mp h)
  exact of_iso (asIso (adjunction f).moritaUnit).symm

theorem graph_detect {f : A ⟶ B} (h : DGCat.SplitGenerates f) {x : BimoduleClass B C}
    (e : (BimoduleClass.graph f ≫ₛ x).Vanishes) : x.Vanishes := by
  induction x using ind with | h P =>
    rw [graph_res, vanishes_mk_iff] at e
    rw [vanishes_mk_iff]
    exact fun i j => (Morita.BundledCategory.Generates.builtFrom h i).left P j
      (by rintro _ ⟨a, rfl⟩; exact e a j)

theorem of_beckChevalley [BarBaseChange] {s : A ⟶ B} {t : A ⟶ C}
    {i : B ⟶ D} {j : C ⟶ D} (h : BeckChevalley s t i j) :
    BimoduleClass.graph j ≫ₛ rightGraph i = rightGraph t ≫ₛ BimoduleClass.graph s := by
  have w : WeakEq (barMap h.sq.w).asHom := h.barMap_quasi
  have := w.isIso
  exact (graph_res j (cograph i)).trans
    (of_iso (asIso (ho (barMap h.sq.w).asHom)).symm)

def changePrepend (D : DG.DGCat) (h : mk P = mk Q) :
    prepending (C := Morita.IndexedCategory.ofCategory D) P ≅ prepending Q :=
  let i := (eq_iff.mp h).some
  NatIso.ofComponents (fun X => (appending X.obj).mapIso i)
    (fun f => exchange i.hom f)

def idPrepend (A D : DG.DGCat) :
    prepending (C := Morita.IndexedCategory.ofCategory D)
      (Morita.IndexedCategory.ofCategory A).diagonal ≅ 𝟭 _ :=
  NatIso.ofComponents (fun X => l X.obj) (fun f => l_nat f)

def compPrepend (D : DG.DGCat) (P : ProjectorLift.Bimodule A B) (Q : ProjectorLift.Bimodule B C) :
    prepending (C := Morita.IndexedCategory.ofCategory D) Q ⋙ prepending P ≅ prepending (P ⊚ Q) :=
  NatIso.ofComponents (fun X => (α P Q X.obj).symm)
    (fun f => α_right P Q f)

def cancelPrepend (D : DG.DGCat) {P : ProjectorLift.Bimodule A B} {Q : ProjectorLift.Bimodule B A}
    (h : mk P ≫ₛ mk Q = unit A) :
    prepending (C := Morita.IndexedCategory.ofCategory D) Q ⋙ prepending P ≅ 𝟭 _ :=
  compPrepend D P Q ≪≫ changePrepend D h ≪≫ idPrepend A D

def inverseAdjunction (D : DG.DGCat) {P : ProjectorLift.Bimodule A B}
    {Q : ProjectorLift.Bimodule B A}
    (r : mk P ≫ₛ mk Q = unit A) (l : mk Q ≫ₛ mk P = unit B) :
    prepending (C := Morita.IndexedCategory.ofCategory D) Q ⊣ prepending P :=
  (CategoryTheory.Equivalence.mk _ _ (cancelPrepend D r).symm (cancelPrepend D l)).toAdjunction

def graphAdjunction (D : DG.DGCat) (u : A ⟶ B) :
    prepending (C := Morita.IndexedCategory.ofCategory D) (cograph u) ⊣ prepending
      (graphModule u) :=
  (adjunction u).leftAdj

def jointAdjunction (D : DG.DGCat) {P : ProjectorLift.Bimodule A B} {Q : ProjectorLift.Bimodule B A}
    (r : mk P ≫ₛ mk Q = unit A) (l : mk Q ≫ₛ mk P = unit B) (u : B ⟶ C) :
    prepending (C := Morita.IndexedCategory.ofCategory D) (cograph u ⊚ Q) ⊣ prepending
      (P ⊚ graphModule u) :=
  (((inverseAdjunction D r l).comp (graphAdjunction D u)).ofNatIsoLeft
    (compPrepend D (cograph u) Q)).ofNatIsoRight (compPrepend D P (graphModule u))

/-- The operation "conjugate and restrict" preserves acyclics of any pre-whiskering. -/
def PreservesVanishingOnRetracts (u : B ⟶ C) : Prop :=
  ∀ ⦃A D : DG.DGCat⦄ (q : BimoduleClass A B) (q' : BimoduleClass B A), q ≫ₛ q' = unit A →
    ∀ (k : BimoduleClass A A) (y : BimoduleClass A D), (k ≫ₛ y).Vanishes →
      (k ≫ₛ (q ≫ₛ BimoduleClass.graph u) ≫ₛ (rightGraph u ≫ₛ q') ≫ₛ y).Vanishes

end BimoduleClass
end ProjectorLift

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory

set_option backward.isDefEq.respectTransparency false

namespace ProjectorLift
open CofiberCalculus Category Limits Preadditive

variable {C D : Type*} [Category* C] [Category* D]
variable [Preadditive C] [Preadditive D] [CofiberCalculus C] [CofiberCalculus D]

variable {x y z : C} {f : x ⟶ y} {g : y ⟶ z}

theorem fiber (g : y ⟶ z) : ∃ (x : C) (f : x ⟶ y), ExactPair f g := by
  obtain ⟨u, l, gl⟩ := cone g
  obtain ⟨k, -, kg⟩ := rotate gl
  let i := susp.objObjPreimageIso u
  refine ⟨_, susp.preimage (i.hom ≫ k), (CofiberCalculus.shift _ _).mpr ?_⟩
  rw [Functor.map_preimage]
  apply iso kg i.symm (Iso.refl _) (Iso.refl _)
  · simp
  · simp

theorem isZero_iff_isIso (h : ExactPair f g) : IsZero x ↔ IsIso g := by
  obtain ⟨k, gk, kf⟩ := rotate h
  constructor
  · intro zx
    obtain ⟨r, hr⟩ := CofiberCalculus.right h (𝟙 y) (zx.eq_of_src _ _)
    obtain ⟨s, hs⟩ := CofiberCalculus.left gk (𝟙 z) ((susp.map_isZero zx).eq_of_tgt _ _)
    have e : s = r := by
      calc s = s ≫ g ≫ r := by rw [hr,comp_id]
           _ = r := by rw [← assoc,hs,id_comp]
    subst s
    exact ⟨r, hr, hs⟩
  · intro ig
    have zf : f = 0 := by rw [← cancel_mono g,zero_comp,CofiberCalculus.zero h]
    have zk : k = 0 := by rw [← cancel_epi g,comp_zero,CofiberCalculus.zero gk]
    obtain ⟨r, hr⟩ := CofiberCalculus.left kf (𝟙 _) (by rw [zf, Functor.map_zero, comp_zero])
    rw [IsZero.iff_id_eq_zero]
    apply (susp (C := C)).map_injective
    rw [susp.map_id, Functor.map_zero, ← hr, zk, comp_zero]

def IsTelescope {X : ℕ → C} (f : ∀ n, X n ⟶ X (n+1)) {Y : C}
    (b : ∀ n, X n ⟶ Y) : Prop :=
  ∃ (z : C) (a : ∀ n, X n ⟶ z) (d : z ⟶ z) (p : z ⟶ Y),
    IsSum a ∧ TelescopeDifferential a f d ∧ ExactPair d p ∧ ∀ n, a n ≫ p = b n

variable {X : ℕ → C} {f : ∀ n, X n ⟶ X (n+1)} {Y : C} {b : ∀ n, X n ⟶ Y}

theorem exists_telescope [HasCoproducts.{0} C] (f : ∀ n, X n ⟶ X (n+1)) :
    ∃ (Y : C) (b : ∀ n, X n ⟶ Y), IsTelescope f b := by
  obtain ⟨d, dd⟩ := (IsSum.sigma X).hasTelescopeDifferential f
  obtain ⟨Y, p, e⟩ := cone d
  exact ⟨_, _, _, _, _, _, IsSum.sigma X, dd, e, fun _ => rfl⟩

theorem IsTelescope.map [HasCoproducts.{0} C] (w : IsTelescope f b) {F : C ⥤ D}
    (s : Sums F) (e : Exact F) :
    IsTelescope (fun n => F.map (f n)) (fun n => F.map (b n)) := by
  obtain ⟨_, _, _, _, m, dd, h, fac⟩ := w
  have := s.additive
  exact ⟨_, _, _, _, s m, dd.map F, e h, fun n => by rw [← F.map_comp, fac]⟩

theorem IsTelescope.fac (w : IsTelescope f b) (n : ℕ) : f n ≫ b (n+1) = b n := by
  obtain ⟨_, _, _, _, _, dd, h, fac⟩ := w
  rw [← fac, dd.fac h n, fac]

theorem IsTelescope.zero (w : IsTelescope f b) (hf : ∀ n, f n = 0) :
    IsZero Y := by
  obtain ⟨z, a, d, p, m, dd, h, -⟩ := w
  have ed : d = 𝟙 z := by
    refine m.hom_ext (fun n => ?_)
    rw [dd, hf, zero_comp, sub_zero, comp_id]
  obtain ⟨k, -, hk⟩ := rotate h
  rw [isZero_iff_isIso hk, ed, susp.map_id]
  infer_instance

/-- Telescope of a sequence interleaving a constant tower. -/
theorem IsTelescope.interleave (w : IsTelescope f b) {L : C}
    (l : ∀ n, X n ⟶ L) (r : ∀ n, L ⟶ X (n+1))
    (lr : ∀ n, l n ≫ r n = f n) (rl : ∀ n, r n ≫ l (n+1) = 𝟙 L) :
    ∃ i : Y ≅ L, ∀ n, b n ≫ i.hom = l n := by
  have wb := w.fac
  obtain ⟨z, a, d, p, m, dd, e, fac⟩ := w
  let h : ℕ → (L ⟶ z) := Nat.rec 0 (fun n x => x - r n ≫ a (n+1))
  obtain ⟨t, ht⟩ := m.exists_desc (fun n => a n + l n ≫ h n)
  have t' (n : ℕ) : r n ≫ a (n+1) ≫ t = h n := by
    rw [ht, comp_add, ← assoc, rl, id_comp]
    exact add_sub_cancel _ _
  have dt : d ≫ t = 𝟙 z := by
    refine m.hom_ext (fun n => ?_)
    rw [comp_id, ← assoc, dd, sub_comp, assoc, ← lr, assoc, t', ht, add_sub_cancel_right]
  have ext (g : Y ⟶ Y) (hg : ∀ n, b n ≫ g = b n) : g = 𝟙 Y := by
    obtain ⟨q, pq, qd⟩ := rotate e
    have e0 : q = 0 := by
      calc q = q ≫ susp.map d ≫ susp.map t := by rw [← susp.map_comp,dt,susp.map_id,comp_id]
           _ = 0 := by rw [← assoc,CofiberCalculus.zero qd,zero_comp]
    obtain ⟨j, ej⟩ := CofiberCalculus.right pq (g - 𝟙 Y)
      (m.hom_ext (fun n => by rw [← assoc, fac, comp_zero, comp_sub, hg, comp_id, sub_self]))
    rw [← sub_eq_zero, ← ej, e0, zero_comp]
  obtain ⟨u, hu⟩ := dd.extend m e l (fun n => by rw [← lr, assoc, rl, comp_id])
  have hu' (n) : b n ≫ u = l n := by rw [← fac,assoc,hu]
  refine ⟨⟨u, r 0 ≫ b 1, ext _ ?_, by rw [assoc, hu', rl]⟩, hu'⟩
  intro n
  have const : r 0 ≫ b 1 = r n ≫ b (n+1) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [ih, ← wb (n+1), ← lr, assoc, ← assoc (r n), rl, id_comp]
  rw [const, ← assoc, hu', ← assoc, lr, wb]

theorem IsTelescope.split (w : IsTelescope f b) {L : ℕ → C}
    (l : ∀ n, X n ⟶ L n) (r : ∀ n, L n ⟶ X (n+1))
    (lr : ∀ n, l n ≫ r n = f n) (rl : ∀ n, IsIso (r n ≫ l (n+1))) :
    ∃ i : Y ≅ L 0, b 0 ≫ i.hom = l 0 := by
  let j : ∀ n, L 0 ≅ L n := Nat.rec (Iso.refl _) (fun n f => f ≪≫ asIso (r n ≫ l (n+1)))
  obtain ⟨i, hi⟩ := w.interleave (fun n => l n ≫ (j n).inv) (fun n => (j n).hom ≫ r n)
    (fun n => by rw [assoc, Iso.inv_hom_id_assoc, lr])
    (fun n => by
      rw [assoc, ← assoc (r n), ← assoc]
      exact (j (n+1)).hom_inv_id)
  exact ⟨i, (hi 0).trans (comp_id _)⟩

theorem IsTelescope.iso (w : IsTelescope f b) (hf : ∀ n, IsIso (f n)) : IsIso (b 0) := by
  obtain ⟨i, hi⟩ := w.split (fun n => 𝟙 _) f (fun _ => id_comp _)
    (fun _ => by rw [comp_id]; infer_instance)
  rw [show b 0 = i.inv by rw [← cancel_mono i.hom, hi, i.inv_hom_id]]
  infer_instance

section Lifting

variable {F : D ⥤ C} {R : C ⥤ D} {P : D ⥤ D}

theorem lift [HasCoproducts.{0} C] (a : F ⊣ R)
    (sr : Sums R) (er : Exact R) (ep : Exact P)
    (η : 𝟭 D ⟶ P)
    (ih : ∀ y, IsIso (η.app (P.obj y))) (hi : ∀ y, IsIso (P.map (η.app y)))
    (acyclic : ∀ y, IsZero (P.obj y) → IsZero (P.obj (R.obj (F.obj y))))
    (x : C) :
    ∃ (Y : C) (b : x ⟶ Y) (i : R.obj Y ≅ P.obj (R.obj x)),
      R.map b ≫ i.hom = η.app (R.obj x) := by
  have := sr.additive
  have step (X : C) :
      ∃ (Y : C) (f : X ⟶ Y) (r : P.obj (R.obj X) ⟶ R.obj Y),
        η.app (R.obj X) ≫ r = R.map f ∧ IsIso (r ≫ η.app (R.obj Y)) := by
    obtain ⟨y, g, w⟩ := fiber (η.app (R.obj X))
    obtain ⟨Y, f, v⟩ := cone ((a.homEquiv _ _).symm g)
    have hy := acyclic y ((isZero_iff_isIso (ep w)).mpr (hi _))
    have ip := (isZero_iff_isIso (ep (er v))).mp hy
    have gf : g ≫ R.map f = 0 := by
      have h := a.homEquiv_naturality_right ((a.homEquiv _ _).symm g) f
      rw [Equiv.apply_symm_apply, CofiberCalculus.zero v, a.homEquiv_unit, R.map_zero,
          comp_zero] at h
      exact h.symm
    obtain ⟨r, hr⟩ := CofiberCalculus.right w (R.map f) gf
    refine ⟨Y, f, r, hr, ?_⟩
    have ir : IsIso (P.map r) := by
      have : IsIso (P.map (η.app _) ≫ P.map r) := by
        rwa [← P.map_comp, hr]
      exact IsIso.of_isIso_comp_left (P.map (η.app (R.obj X))) _
    change IsIso ((𝟭 D).map r ≫ η.app _)
    rw [η.naturality]
    infer_instance
  choose next f r fac iso using step
  let X : ℕ → C := Nat.rec x (fun _ => next)
  obtain ⟨Y, b, w⟩ := exists_telescope (X := X) (fun n => f (X n))
  obtain ⟨i, hi⟩ := (w.map sr er).split (fun n => η.app _) (fun n => r (X n))
    (fun n => fac (X n)) (fun n => iso (X n))
  exact ⟨_, b 0, i, hi⟩

end Lifting

variable {E : Type*} [Category* E] [Preadditive E] [CofiberCalculus E]
variable {F : D ⥤ C} {R : C ⥤ D} {U : C ⥤ E}

theorem detectsVanishing [HasCoproducts.{0} C] (a : F ⊣ R)
    (sr : Sums R) (er : Exact R) (ef : Exact F)
    (reflects : ∀ x, IsZero (R.obj x) → IsZero x)
    (su : Sums U) (eu : Exact U)
    (stable : ∀ x, IsZero (U.obj (F.obj (R.obj x))) →
      IsZero (U.obj (F.obj (R.obj (F.obj (R.obj x))))))
    (x : C) (hx : IsZero (U.obj (F.obj (R.obj x)))) :
    IsZero (U.obj x) := by
  have := su.additive
  let T := R ⋙ F ⋙ U
  choose next f w using fun y => cone (a.counit.app y)
  let X : ℕ → C := Nat.rec x (fun _ => next)
  have zeroT (n : ℕ) : IsZero (T.obj (X n)) := by
    induction n with
    | zero => exact hx
    | succ n ih =>
      have : IsIso (T.map (f (X n))) :=
        (isZero_iff_isIso (eu (ef (er (w (X n)))))).mp (stable _ ih)
      exact ih.of_iso (asIso (T.map (f (X n)))).symm
  obtain ⟨Y, b, t⟩ := exists_telescope (X := X) (fun n => f (X n))
  have iz : IsIso (U.map (b 0)) := (t.map su eu).iso
    (fun n => (isZero_iff_isIso (eu (w (X n)))).mp (zeroT n))
  have zY : IsZero Y := by
    apply reflects
    apply (t.map sr er).zero
    intro n
    erw [← id_comp (R.map (f _)), ← a.right_triangle_components (X n),
      assoc, CofiberCalculus.zero (er (w (X n))), comp_zero]
  exact (U.map_isZero zY).of_iso (asIso (U.map (b 0)))

end ProjectorLift

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open _root_.CategoryTheory OAI.Algebra.BigradedComplex BigradedDG

set_option backward.isDefEq.respectTransparency false

/-! Apply projector telescope argument to bimodules on the match and seam. -/

namespace ProjectorLift

open BigradedDG.Morita.Pointed DerivedHom MoritaObj.Coherence Limits Category

variable {I J : Type} {A : Morita.IndexedCategory I} {B : Morita.IndexedCategory J}

theorem refines_of_markedMap {P Q : Morita.Bimodule A B} {i j} {x : P.cohomology i j}
    {y : Q.cohomology i j}
    (gx : Morita.Homogeneous 0 x) (gy : Morita.Homogeneous 0 y) (f : DerivedHom P Q)
      (h : fiberH f x = y) :
    (Morita.PointedBimodule.mk P x gx).kernelClass ≪ᶜ
      (Morita.PointedBimodule.mk Q y gy).kernelClass := by
  obtain ⟨z, rfl⟩ := exists_zigzag f
  exact KernelClass.refines_of_DerivedHom_raw gx gy z ((z.derivedHom_cohomology _).symm.trans h)

theorem eq_of_markedIso {P Q : Morita.Bimodule A B} {i j} {x : P.cohomology i j}
    {y : Q.cohomology i j}
    (gx : Morita.Homogeneous 0 x) (gy : Morita.Homogeneous 0 y) (f : DerivedHom P Q) [IsIso f]
      (h : fiberH f x = y) :
    (Morita.PointedBimodule.mk P x gx).kernelClass =
      (Morita.PointedBimodule.mk Q y gy).kernelClass := by
  obtain ⟨z, rfl⟩ := exists_zigzag f
  refine KernelClass.eq_of_DerivedHom_raw gx gy z (fun i j => ?_)
    ((z.derivedHom_cohomology _).symm.trans h)
  simpa only [funext (z.derivedHom_cohomology (i := i) (j := j))] using fiberH_bijective
    z.derivedHom i j

section ProjectorUnit

variable {P : Morita.Bimodule A A} (u : DerivedHom A.diagonal P)

attribute [local irreducible] Morita.Bimodule.comp α l DerivedHom.prepend DerivedHom.append

/-- Projector unit. -/
def tensorUnitMap : 𝟭 (Ho (Morita.Bimodule A B)) ⟶ prepending P where
  app X := (l X.obj).inv ≫ append u X.obj
  naturality {X Y} f := by
    change f ≫ (l Y.obj).inv ≫ append u Y.obj =
      ((l X.obj).inv ≫ append u X.obj) ≫ prepend P f
    rw [← cancel_epi (l X.obj).hom, ← l_nat_assoc, Iso.hom_inv_id_assoc,
      assoc, Iso.hom_inv_id_assoc, exchange]

theorem tensorUnitMap_h {i j} {X : Morita.Bimodule A B} (x : X.cohomology i j) :
    fiberH ((tensorUnitMap u).app (Ho.of X)) x = fiberH u (A.diagonalUnit i) ⋈ x := by
  change fiberH ((l X).inv ≫ append u X) x = _
  rw [fiberH_comp, fiberH_l_inv, append_barPair]

theorem tensorUnitMap_app_iso (h : IsIso (append u P)) (Y : Ho (Morita.Bimodule A B)) :
    IsIso ((tensorUnitMap u).app ((prepending P).obj Y)) := by
  have : IsIso (append u (P ⊚ Y.obj)) := by
    have : IsIso (append u (P ⊚ Y.obj) ≫ (α P P Y.obj).inv) := by
      rw [α_left]
      infer_instance
    exact IsIso.of_isIso_comp_right _ (α P P Y.obj).inv
  change IsIso ((l (P ⊚ Y.obj)).inv ≫ append u (P ⊚ Y.obj))
  infer_instance

theorem tensorUnitMap_map_iso (h : IsIso (prepend P u)) (Y : Ho (Morita.Bimodule A B)) :
    IsIso ((prepending P).map ((tensorUnitMap u).app Y)) := by
  have : IsIso (prepend P (append u Y.obj)) := by
    have : IsIso (prepend P (append u Y.obj) ≫ (α P P Y.obj).inv) := by
      rw [α_middle]
      infer_instance
    exact IsIso.of_isIso_comp_right _ (α P P Y.obj).inv
  change IsIso (prepend P ((l Y.obj).inv ≫ append u Y.obj))
  rw [prepend_comp]
  infer_instance

end ProjectorUnit

theorem projector_data {i} (k : KernelClass (atObject A i) (atObject A i)) (h : k.Projector) :
    ∃ (P : Morita.Bimodule A A) (u : DerivedHom A.diagonal P) (p : P.cohomology i i)
      (g : Morita.Homogeneous 0 p),
      fiberH u (A.diagonalUnit i) = p ∧ IsIso (append u P) ∧ IsIso (prepend P u) ∧
        k = (Morita.PointedBimodule.mk P p g).kernelClass := by
  obtain ⟨P, rfl, u, b, a⟩ := h
  refine ⟨P.bimodule, u.map.derivedHom, P.point, P.point_degree,
      (u.map.derivedHom_cohomology _).trans u.map_point, ?_, ?_, rfl⟩
  · erw [← Morita.Zigzag.append_derivedHom]
    refine isIso_of_fiberH _ (fun i j => ?_)
    rw [funext (Morita.Zigzag.derivedHom_cohomology _)]
    exact a i j
  · erw [← Morita.Zigzag.prepend_derivedHom]
    refine isIso_of_fiberH _ (fun i j => ?_)
    rw [funext (Morita.Zigzag.derivedHom_cohomology _)]
    exact b i j

section Mark

attribute [local irreducible] Morita.Bimodule.comp

variable {i : I} {j : J} {V : Morita.Bimodule A B} {v : V.cohomology i j}
variable {X Y : Morita.Bimodule B Morita.scalarAlgebra} {x : X.cohomology j ()}
variable {P : Morita.Bimodule A A} {p : P.cohomology i i}

private theorem exists_markedLift (gv : Morita.Homogeneous 0 v) (gx : Morita.Homogeneous 0 x)
    (gp : Morita.Homogeneous 0 p)
    (u : DerivedHom A.diagonal P) (m : fiberH u (A.diagonalUnit i) = p)
    (b : DerivedHom X Y) (f : DerivedHom (V ⊚ Y) (P ⊚ V ⊚ X)) [IsIso f]
    (w : prepend V b ≫ f = (tensorUnitMap u).app (Ho.of (V ⊚ X))) :
    ∃ y : KernelClass (atObject B j) atObjectUnit, (Morita.PointedBimodule.mk X x gx).kernelClass ≪ᶜ
      y ∧
      (Morita.PointedBimodule.mk V v gv).kernelClass ≫ᶜ y =
        (Morita.PointedBimodule.mk P p gp).kernelClass ≫ᶜ
          (Morita.PointedBimodule.mk V v gv).kernelClass ≫ᶜ
          (Morita.PointedBimodule.mk X x gx).kernelClass := by
  have gy := (fiberH b).map_degree gx
  refine ⟨(Morita.PointedBimodule.mk Y _ gy).kernelClass, refines_of_markedMap gx gy b rfl, ?_⟩
  rw [← KernelClass.comp_mk gv gy, ← KernelClass.comp_mk gv gx, ← KernelClass.comp_mk]
  apply eq_of_markedIso _ _ f
  rw [← prepend_barPair, ← fiberH_comp, w, tensorUnitMap_h, m]

theorem liftsProjectors_of_adjunction {W : Morita.Bimodule B A}
    (gv : Morita.Homogeneous 0 v)
    (a : prepending (C := Morita.scalarAlgebra) W ⊣ prepending V)
    (h : ∀ (k : Morita.Bimodule A A) (y : Morita.Bimodule A Morita.scalarAlgebra),
        IsZero (Ho.of (k ⊚ y)) →
       IsZero (Ho.of (k ⊚ V ⊚ W ⊚ y))) :
    LiftsProjectors (Morita.PointedBimodule.mk V v gv).kernelClass := by
  intro k hk X
  induction X using KernelClass.ind with | pt X =>
  obtain ⟨P, u, p, gp, m, ha, hp, rfl⟩ := projector_data k hk
  obtain ⟨Y, b, f, w⟩ := lift a (sums_prepending V) (exact_prepending V) (exact_prepending P)
    (tensorUnitMap u) (tensorUnitMap_app_iso u ha) (tensorUnitMap_map_iso u hp) (fun y => h _ y.obj) (Ho.of X.bimodule)
  exact exists_markedLift gv X.point_degree gp u m b f.hom w

end Mark

namespace BimoduleClass

/-- A kernel satisfying projector lifting by our general criterion. -/
def HasAcyclicAdjoint {S T : DG.DGCat} (v : BimoduleClass S T) : Prop :=
  ∀ (V : ProjectorLift.Bimodule S T), mk V = v →
    ∃ (W : ProjectorLift.Bimodule T S), Nonempty (prepending (C := Morita.scalarAlgebra) W ⊣
        prepending V) ∧
      ∀ (k : BimoduleClass S S) (y : BimoduleClass S atObjectUnit.dgc), (k ≫ₛ y).Vanishes →
        (k ≫ₛ v ≫ₛ mk W ≫ₛ y).Vanishes

theorem PreservesVanishingOnRetracts.hasAcyclicAdjoint {S T Z : DG.DGCat} {u : T ⟶ Z}
    (h : PreservesVanishingOnRetracts u)
    {q : BimoduleClass S T} {q' : BimoduleClass T S}
    (r : q ≫ₛ q' = unit S) (l : q' ≫ₛ q = unit T) :
    HasAcyclicAdjoint (q ≫ₛ graph u) := by
  induction q using ind with | h P =>
  induction q' using ind with | h Q =>
  intro V e
  exact ⟨_, ⟨(jointAdjunction atObjectUnit.dgc r l u).ofNatIsoRight
    (changePrepend atObjectUnit.dgc e.symm)⟩,
    h _ _ r⟩

variable {X Y Z : PointedCategory}

/-- Forget the mark. -/
def forgetMark : KernelClass X Y → BimoduleClass X.dgc Y.dgc :=
  Quotient.lift (fun P => mk P.bimodule) (by
    rintro _ _ ⟨e⟩
    exact of_iso e.map.derivedIso)

theorem forgetMark_unit (X : PointedCategory) :
    forgetMark (KernelClass.unit X) = unit X.dgc := rfl

theorem forgetMark_comp (p : KernelClass X Y) (q : KernelClass Y Z) :
    forgetMark (p ≫ᶜ q) = forgetMark p ≫ₛ forgetMark q := by
  induction p using KernelClass.ind
  induction q using KernelClass.ind
  rfl

theorem forgetMark_strict (u : X.dgc ⟶ Y.dgc) (m : u.obj X.basepoint = Y.basepoint) :
    forgetMark (PointedFunctor.strict X Y u m).kernel = graph u := by
  rw [PointedFunctor.strict, PointedFunctor.kernel_of]
  rfl

theorem liftsProjectors (v : KernelClass X Y) (h : HasAcyclicAdjoint (forgetMark v)) :
    LiftsProjectors v := by
  induction v using KernelClass.ind with | pt P =>
    obtain ⟨W, ⟨a⟩, w⟩ := h P.bimodule rfl
    exact liftsProjectors_of_adjunction P.point_degree a (fun k y => w (mk k) (mk y))

theorem PreservesVanishingOnRetracts.liftsProjectors {u : Y.dgc ⟶ Z.dgc}
    (h : PreservesVanishingOnRetracts u)
    (q : KernelClass X Y) (q' : KernelClass Y X)
    (r : q ≫ᶜ q' = KernelClass.unit X) (l : q' ≫ᶜ q = KernelClass.unit Y)
    (m : u.obj Y.basepoint = Z.basepoint) :
    LiftsProjectors (q ≫ᶜ (PointedFunctor.strict Y Z u m).kernel) := by
  apply BimoduleClass.liftsProjectors
  rw [forgetMark_comp, forgetMark_strict]
  exact h.hasAcyclicAdjoint (q' := forgetMark q') (by rw [← forgetMark_comp, r, forgetMark_unit])
    (by rw [← forgetMark_comp, l, forgetMark_unit])

end BimoduleClass
end ProjectorLift

end

end OAI.CategoryTheory.DG
