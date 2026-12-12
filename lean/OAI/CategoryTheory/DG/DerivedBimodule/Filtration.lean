import OAI.CategoryTheory.BigradedDG.Morita.Transposition
import OAI.CategoryTheory.HorizontalBar.FreeBasis

/-!
Sequential filtrations of bimodules are described by exhaustive embeddings and short exact sequences
for the successive quotients.
-/

/-! ## Exact rows after prepend -/

namespace OAI.CategoryTheory.DG.DerivedBimodule

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory OAI.Algebra.BigradedComplex BigradedDG Function

structure ShortExact {X Y Z : Cochain} (i : Hom X Y) (q : Hom Y Z) : Prop where
  injective : Injective i
  surjective : Surjective q
  zero (x) : q (i x) = 0
  exact {y} : q y = 0 → ∃ x, i x = y

namespace ShortExact

variable {X Y Z : Cochain} {i : Hom X Y} {q : Hom Y Z}

lemma proj_map (i : Hom X Y) (g : Degree) (x) :
    i (X.cx.proj g x) = Y.cx.proj g (i x) := by
  induction x using X.cx.toGrading.induction with
  | H j x hx =>
    by_cases same : g = j
    · subst j
      rw [X.cx.mem_component.mp hx, Y.cx.mem_component.mp (show i x ∈ _ from i.preservesDegree hx)]
    · rw [X.cx.proj_eq_zero_of_ne same hx, Y.cx.proj_eq_zero_of_ne same (show i x ∈
            _ from i.preservesDegree hx), i.map_zero]
  | A => simp [*]

lemma exists_graded_preimage (i : Hom X Y) {g y} (hy : y ∈ Y.G g) (e : ∃ x, i x = y) :
    ∃ x ∈ X.G g, i x = y := by
  obtain ⟨x, rfl⟩ := e
  exact ⟨X.cx.proj g x, ⟨x, rfl⟩, (proj_map i g x).trans (Y.cx.mem_component.mp hy)⟩

lemma connectivityBound (r : ShortExact i q) {n} (h : Morita.VanishesBelow Z n) :
    Morita.ConeBound n (Morita.CohomologyMap.ofMap i) := by
  rw [Morita.Cone.bound_iff, Morita.vanishesBelow_iff_lower]
  intro g l w hw
  obtain ⟨_, hw, e⟩ := i.mem_cone_cycles.mp hw
  have z : Z.cx.d (q w.2) = 0 := by
    have t := congrArg q e
    rwa [q.map_add, r.zero, zero_add, q.commute_d, q.map_zero] at t
  obtain ⟨b, hb, zb⟩ :=
    Z.cx.mem_boundaries.mp ((Morita.vanishesBelow_iff_lower.mp h) l ⟨q.preservesDegree hw, z⟩)
  obtain ⟨y, hy, rfl⟩ := exists_graded_preimage q hb (r.surjective b)
  have dy : Y.cx.d y ∈ Y.cx.component g := Y.cx.d_mem_component (sub_add_cancel g step).symm hy
  have lost : q (w.2 - Y.cx.d y) = 0 := by
    rw [q.map_sub, q.commute_d, zb]; exact sub_self (q w.2)
  obtain ⟨x, hx, v⟩ := exists_graded_preimage i ((Y.cx.component _).sub_mem hw dy) (r.exact lost)
  have eq : w.2 = i x + Y.cx.d y := by rw [v,sub_add_cancel]
  refine i.mem_cone_boundaries.mpr ⟨x, hx, y, hy, r.injective ?_, eq⟩
  rw [eq, map_add, Y.cx.d_sq, add_zero] at e
  rw [i.map_neg, i.commute_d]
  exact eq_neg_of_add_eq_zero_left e

lemma splits (r : ShortExact i q) :
    ∃ (p : Y →ₗ[ℂ] X) (s : Z →ₗ[ℂ] Y), ∀ y, i (p y) + s (q y) = y := by
  obtain ⟨p, hp⟩ := i.map.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr r.injective)
  obtain ⟨s, hs⟩ := q.map.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr r.surjective)
  refine ⟨p.comp (LinearMap.id - s.comp q.map), s, fun y => ?_⟩
  have k : q (s (q y)) = q y := DFunLike.congr_fun hs (q y)
  have z : q (y - s (q y)) = 0 := by rw [q.map_sub,k,sub_self]
  obtain ⟨x, h⟩ := r.exact z
  have px : p (i x) = x := DFunLike.congr_fun hp x
  change i (p (y - s (q y))) + _ = _
  rw [← h, px, h, sub_add_cancel]

end ShortExact

section
variable {D : Semicategory} (L K : LeftModule D)

structure LinearFamily where
  map : ∀ i, L.C i →ₗ[ℂ] K.C i

namespace LinearFamily
variable {L K} (R : RightModule D) (F : LinearFamily L K)

def path : ∀ n i, L.T n i →ₗ[ℂ] K.T n i
  | 0 => F.map
  | n+1 => fun b => TensorSum.extendL (fun i => (((K.cons n i b).e.flip).comp (path n i)).flip)

lemma path_cons (n b a x y) : F.path (n+1) b ((L.cons n a b).e x y) =
    (K.cons n a b).e x (F.path n a y) := by rw [path]; exact TensorSum.extendL_apply ..

lemma path_mapIndex {n a b} (s : BarWord D n a b) (x) :
    F.path n b (s.applyTo L x) = s.applyTo K (F.map a x) := by
  induction s with
  | nil => rfl
  | cons f s h => rw [BarWord.applyTo_cons,BarWord.applyTo_cons,path_cons,h]

local notation "X" => R.barData L
local notation "Y" => R.barData K

def layer (n) : (X).layer n →ₗ[ℂ] (Y).layer n :=
  TensorSum.extendL (fun i => ((((Y).pairLayer n i).e.flip).comp (F.path n i)).flip)

lemma layer_box (n b x y) : F.layer R n (((X).pairLayer n b).e x y) =
    ((Y).pairLayer n b).e x (F.path n b y) := TensorSum.extendL_apply ..

def total : (X).bar →ₗ[ℂ] (Y).bar :=
  (X).lengthComplex.caseL (fun n => ((Y).inc n).comp (F.layer R n))

lemma total_inc (n x) : F.total R ((X).inc n x) = (Y).inc n (F.layer R n x) :=
  (X).lengthComplex.caseL_inc ..

lemma layer_word {n a b} (s : BarWord D n a b) (z x) : F.layer R n ((X).word s z x) =
    (Y).word s z (F.map a x) := by rw [BarData.word_pairLayer, BarData.word_pairLayer, F.layer_box R,F.path_mapIndex]

lemma total_word {n a b} (s : BarWord D n a b) (z x) : F.total R ((X).inc n ((X).word s z x)) =
    (Y).inc n ((Y).word s z (F.map a x)) := by rw [total_inc,layer_word]

end LinearFamily
end

variable {I J K : Type} {A : Morita.IndexedCategory I} {B : Morita.IndexedCategory J}
  {C : Morita.IndexedCategory K}
variable (P : Morita.Bimodule A B) {X Y Z : Morita.Bimodule B C}

def mapBarRight {c : K} (u : ∀ b, X.c b c →ₗ[ℂ] Y.c b c) (a : I) :
    (P ⊚ X).c a c →ₗ[ℂ] (P ⊚ Y).c a c :=
  (⟨u⟩ : LinearFamily (X.underlying.left c) (Y.underlying.left c)).total (P.underlying.right a)

lemma mapBarRight_word {c : K} (u : ∀ b, X.c b c →ₗ[ℂ] Y.c b c) {n b b'}
    (s : BarWord B.semicategory n b b') (a) (x : P.c a b') (y : X.c b c) :
    mapBarRight P u a (P.word X s x y) = P.word Y s x (u b y) :=
  (⟨u⟩ : LinearFamily (X.underlying.left c) (Y.underlying.left c)).total_word
    (P.underlying.right a) s x y

lemma mapBarRight_inj {i : X ⟶ Y} (h : ∀ b c, Injective (i.app b c)) (a c) :
    Injective ((Morita.Bimodule.barMap (𝟙 P) i).app a c) := by
  choose p hp using fun b => (i.app b c).map.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (h b c))
  suffices LeftInverse (mapBarRight P p a) ((Morita.Bimodule.barMap (𝟙 P) i).app a
        c) from this.injective
  intro x
  induction x using Morita.Bimodule.wordInduction P X with
  | zero => simp
  | add => simp [*]
  | @word n b b' s x y =>
    have e : p b (i.app b c y) = y := DFunLike.congr_fun (hp b) y
    rw [Morita.Bimodule.barMap_word, Morita.Bimodule.id_app, mapBarRight_word, e]

lemma mapBarRight_surjective_unit {q : Y ⟶ Z} (h : ∀ b c, Surjective (q.app b c)) (a c) :
    Surjective ((Morita.Bimodule.barMap (𝟙 P) q).app a c) := by
  intro z
  induction z using Morita.Bimodule.wordInduction P Z with
  | zero => exact ⟨0,CochainMap.map_zero _⟩
  | add z w iz iw =>
    obtain ⟨x, rfl⟩ := iz
    obtain ⟨y, rfl⟩ := iw
    exact ⟨x+y, CochainMap.map_add ..⟩
  | @word n b b' s x z =>
    obtain ⟨y, rfl⟩ := h b c z
    exact ⟨P.word Y s x y, (Morita.Bimodule.barMap_word ..)⟩

lemma shortExact_bar {i : X ⟶ Y} {q : Y ⟶ Z} (h : ∀ b c, ShortExact (i.app b c) (q.app b c))
    (a c) :
    ShortExact ((Morita.Bimodule.barMap (𝟙 P) i).app a c)
      ((Morita.Bimodule.barMap (𝟙 P) q).app a c) where
  injective := mapBarRight_inj P (fun b c => (h b c).injective) a c
  surjective := mapBarRight_surjective_unit P (fun b c => (h b c).surjective) a c
  zero x := by
    induction x using Morita.Bimodule.wordInduction P X with
    | zero => simp
    | add => simp [*]
    | word => rw [Morita.Bimodule.barMap_word,Morita.Bimodule.barMap_word,(h ..).zero,map_zero]
  exact {y} hy := by
    choose p t e using fun b => (h b c).splits
    have k (x) :
        (Morita.Bimodule.barMap (𝟙 P) i).app a c (mapBarRight P p a x) +
          mapBarRight P t a ((Morita.Bimodule.barMap (𝟙 P) q).app a c x) = x := by
      induction x using Morita.Bimodule.wordInduction P Y with
      | zero => simp
      | add x y ix iy =>
        simp only [map_add, CochainMap.map_add]
        rw [add_add_add_comm, ix, iy]
      | word =>
        rw [mapBarRight_word, Morita.Bimodule.barMap_word, Morita.Bimodule.barMap_word,
            mapBarRight_word, ← map_add, e, Morita.Bimodule.id_app]
    specialize k y
    rw [hy, map_zero, add_zero] at k
    exact ⟨_, k⟩

end

end OAI.CategoryTheory.DG.DerivedBimodule

namespace OAI.CategoryTheory.DG.DerivedBimodule

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory OAI.Algebra.BigradedComplex BigradedDG Function

structure ExhaustiveEmbeddings {X : ℕ → Cochain} {T : Cochain} (f : ∀ n, Hom (X n) T) : Prop where
  injective (n) : Injective (f n)
  cover (y) : ∃ k, ∀ n, k ≤ n → ∃ x, f n x = y

namespace ExhaustiveEmbeddings

variable {X : ℕ → Cochain} {T : Cochain} {f : ∀ n, Hom (X n) T}

lemma stage (t : ExhaustiveEmbeddings f) (y) : ∃ n x, f n x = y := by
  obtain ⟨k, h⟩ := t.cover y
  exact ⟨k, h k le_rfl⟩

lemma lift (t : ExhaustiveEmbeddings f) (y : Morita.Cohomology T) (g)
    (hy : Morita.Homogeneous g y) :
    ∃ n x, Morita.Homogeneous g x ∧ mapH (f n) x = y := by
  obtain ⟨b, hb, rfl⟩ := T.surj y
  obtain ⟨n, x, rfl⟩ := t.stage b
  have hx : (X n).cx.d x = 0 := t.injective n
    (((f n).commute_d x).trans (hb.trans (f n).map_zero.symm))
  exact ⟨n, ShortExact.exists_graded_preimage (mapH (f n)) hy ⟨(X n).cl x hx, rfl⟩⟩

lemma ker (t : ExhaustiveEmbeddings f) (u : ∀ n, Hom (X 0) (X n))
    (h : ∀ n x, f n (u n x) = f 0 x)
    (x : Morita.Cohomology (X 0)) (e : mapH (f 0) x = 0) :
    ∃ n, mapH (u n) x = 0 := by
  obtain ⟨x, hx, rfl⟩ := (X 0).surj x
  obtain ⟨b, hb⟩ : f 0 x ∈ T.d.range := (T.cl_eq0 _).mp e
  obtain ⟨n, a, rfl⟩ := t.stage b
  have ha : (X n).d a = u n x :=
    t.injective n (((f n).commute_d _).trans (hb.trans (h n x).symm))
  exact ⟨n, ((X n).cl_eq0 _).mpr ⟨_, ha⟩⟩

end ExhaustiveEmbeddings

variable {I J K : Type} {A : Morita.IndexedCategory I} {B : Morita.IndexedCategory J}
  {C : Morita.IndexedCategory K}

lemma exhaustiveEmbeddings_bar {X : ℕ → Morita.Bimodule B C} {T : Morita.Bimodule B C}
    {f : ∀ n, X n ⟶ T}
    (h : ∀ b c, ExhaustiveEmbeddings (fun n => (f n).app b c)) (P : Morita.Bimodule A B) (a c) :
    ExhaustiveEmbeddings (fun n => (Morita.Bimodule.barMap (𝟙 P) (f n)).app a c) where
  injective n := mapBarRight_inj P (fun b c => (h b c).injective n) a c
  cover y := by
    induction y using Morita.Bimodule.wordInduction P T with
    | zero => exact ⟨0,fun n _ => ⟨0,CochainMap.map_zero _⟩⟩
    | add y z iy iz =>
      obtain ⟨k, f⟩ := iy
      obtain ⟨l, g⟩ := iz
      refine ⟨max k l, fun n hn => ?_⟩
      obtain ⟨y, rfl⟩ := f n (le_trans (le_max_left _ _) hn)
      obtain ⟨z, rfl⟩ := g n (le_trans (le_max_right _ _) hn)
      exact ⟨y+z, CochainMap.map_add ..⟩
    | @word n b b' s x y =>
      obtain ⟨k, e⟩ := (h b c).cover y
      refine ⟨k, fun m hm => ?_⟩
      obtain ⟨y, rfl⟩ := e m hm
      exact ⟨P.word _ s x y, Morita.Bimodule.barMap_word ..⟩

structure Filtration (T : Morita.Bimodule A B) where
  stage : ℕ → Morita.Bimodule A B
  layerSucc : ℕ → Morita.Bimodule A B
  step : ∀ n, stage n ⟶ stage (n+1)
  quotientMap : ∀ n, stage (n+1) ⟶ layerSucc n
  inclusion : ∀ n, stage n ⟶ T
  comm (n) : step n ≫ inclusion (n+1) = inclusion n
  exhaustiveEmbeddings (a b) : ExhaustiveEmbeddings (fun n => (inclusion n).app a b)
  shortExact (n a b) : ShortExact ((step n).app a b) ((quotientMap n).app a b)

namespace Filtration

open Category

variable {T : Morita.Bimodule A B} (s : Filtration T)

def initialMap : ∀ n, s.stage 0 ⟶ s.stage n
  | 0 => 𝟙 _
  | n+1 => initialMap n ≫ s.step n

lemma initialMap_inclusion : ∀ n, s.initialMap n ≫ s.inclusion n = s.inclusion 0
  | 0 => by rw [initialMap,Category.id_comp]
  | n+1 => by rw [initialMap,assoc,s.comm,initialMap_inclusion n]

def test {S T : Morita.Bimodule A B} (f : S ⟶ T) (M : Morita.RightModule A) :=
  Morita.Bimodule.barMap (𝟙 M) f

lemma test_mul {S T U : Morita.Bimodule A B} (f : S ⟶ T) (g : T ⟶ U) (M : Morita.RightModule A) :
    test f M ≫ test g M = test (f ≫ g) M := by
  rw [test, test, test, ← Morita.Bimodule.barMap_comp, Category.id_comp]

lemma test_h {S T : Morita.Bimodule A B} (f : S ⟶ T) (M : Morita.RightModule A) (j) :
    ((Morita.BimoduleMap.toZigzag f).prepend M).cohomMap (i := ()) (j := j) =
      Morita.CohomologyMap.ofMap ((test f M).app () j) := by
  rw [Morita.BimoduleMap.toZigzag, Morita.Zigzag.prepend]
  refine DFunLike.ext _ _ (fun x => ?_)
  rw [Morita.Zigzag.forward_cohomMap]
  rfl

lemma test_h_mul {S T U : Morita.Bimodule A B} (f : S ⟶ T) (g : T ⟶ U)
    (M : Morita.RightModule A) (j) (x : (M ⊚ S).cohomology () j) :
    ((Morita.BimoduleMap.toZigzag g).prepend M).cohomMap
      (((Morita.BimoduleMap.toZigzag f).prepend M).cohomMap x) =
      ((Morita.BimoduleMap.toZigzag (f ≫ g)).prepend M).cohomMap x := by
  rw [test_h, test_h, test_h, ← test_mul]
  exact (DFunLike.congr_fun
    (mapH_comp ((test g M).app () j) ((test f M).app () j)) x).symm

lemma test_exhaustiveEmbeddings (M : Morita.RightModule A) (j) :
    ExhaustiveEmbeddings (fun n => (test (s.inclusion n) M).app () j) :=
  exhaustiveEmbeddings_bar s.exhaustiveEmbeddings M () j

def derivedFiltration : Morita.SequentialFiltration T where
  stage := s.stage
  layerSucc := s.layerSucc
  step n := Morita.BimoduleMap.toZigzag (s.step n)
  fromInitial n := Morita.BimoduleMap.toZigzag (s.initialMap n)
  inclusion n := Morita.BimoduleMap.toZigzag (s.inclusion n)
  initial M j x := by
    rw [initialMap, test_h, test, Morita.Bimodule.barMap_id]
    exact DFunLike.congr_fun (mapH_id (X := (M ⊚ s.stage 0).c () j)) x
  compose M j x p := by
    rw [test_h_mul, initialMap]
  commute M j x p := by
    rw [test_h_mul, s.initialMap_inclusion]
  ker M j x e := by
    rw [test_h] at e
    simp only [test_h]
    apply (s.test_exhaustiveEmbeddings M j).ker _ _ x e
    intro n y
    exact congrArg (fun f => f.app () j y)
      ((test_mul _ _ M).trans (congrArg (test · M) (s.initialMap_inclusion n)))
  lift M j y g h := by
    simp only [test_h]
    exact (s.test_exhaustiveEmbeddings M j).lift y g h
  bound M j p _ h := by
    rw [test_h]
    exact (shortExact_bar M (s.shortExact p) () j).connectivityBound (h () j)

end Filtration

end

end OAI.CategoryTheory.DG.DerivedBimodule
