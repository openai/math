import OAI.CategoryTheory.BigradedDG.Morita.KernelRefinement
import OAI.CategoryTheory.BigradedDG.Morita.PerfectExtensions

/-!
Bounds for the bar tensor product and for the basepoint spectra of pointed functors on perfect
hulls.
-/

namespace OAI.CategoryTheory.BigradedDG.Morita.BarSupport

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.Algebra.BigradedComplex BigradedDG DoubleComplex

theorem support_tensorSum {ι : Type} {A B : ι → Cochain} {d}
    (h : d ∈ cohomSupport (tensorSum A B)) :
    ∃ i, ∃ a ∈ cohomSupport (A i), ∃ b ∈ cohomSupport (B i), d = a + b := by
  obtain ⟨z, g, n⟩ := h
  let C := (tensorSum A B).coh.cx.toGrading
  by_contra! f
  refine n ((C.mem_component.mp g).symm.trans ?_)
  clear n g
  induction z using TensorSum.H_induction A B with
  | _zero => exact map_zero _
  | _add _ _ ih il => rw [map_add, ih, il, add_zero]
  | _pack i x y =>
    induction x using (A i).coh.cx.toGrading.induction with
    | A _ _ i j => rw [map_add,LinearMap.add_apply,map_add,i,j,add_zero]
    | H a x xg =>
      induction y using (B i).coh.cx.toGrading.induction with
      | A _ _ i j => rw [map_add,map_add,i,j,add_zero]
      | H b y yg =>
        by_cases xn : x = 0
        · rw [xn, map_zero, LinearMap.zero_apply, map_zero]
        by_cases yn : y = 0
        · rw [yn, map_zero, map_zero]
        have e := f i a ⟨x, xg, xn⟩ b ⟨y, yg, yn⟩
        rw [← C.mem_component.mp ((TensorSum.wrap A B i).H.deg xg yg)]
        exact C.proj_orthogonal _ _ _ e

variable (D : DoubleComplex)

theorem homogeneous_component {d x} (n) (g : x ∈ D.tot.G d) :
    D.get n x ∈ (D.lv n).G (d - degreeShift n) := by
  refine D.part (fun y => D.get n y ∈ (D.lv n).G (d - degreeShift n)) (by simp) ?_
    (fun _ _ a b => by rw [map_add]; exact add_mem a b) g
  intro m y gy
  rcases eq_or_ne n m with rfl|h
  · rwa [get_same]
  rw [get_else _ _ _ _ h]; exact zero_mem _

theorem support_total {d} (h : d ∈ cohomSupport D.tot) :
    ∃ n, d - degreeShift n ∈ cohomSupport (D.lv n) := by
  obtain ⟨x, g, h⟩ := h
  by_contra! bad
  obtain ⟨y, gy, c, rfl⟩ := D.tot.surj_G g
  clear g
  apply h
  clear h
  obtain ⟨n, s⟩ := D.filtrationFinite y
  induction n generalizing y with
  | zero =>
    change y = 0 at s
    subst y; exact D.tot.cl_zero _
  | succ n ih =>
    obtain ⟨x, a, rfl, s⟩ := s
    have ca := D.filtration.top_closed n x a s c
    have ag := homogeneous_component D n gy
    change D.filtration.out n _ ∈ _ at ag
    rw [map_add, D.filtration.high le_rfl s, D.filtration.take, zero_add] at ag
    have ha : (D.lv n).cl a ca = 0 := not_not.mp fun ne => bad n
      ⟨_, (D.lv n).cl_G ca ag, ne⟩
    let p := primitiveOfEq ag (zero_mem _) (ha.trans ((D.lv n).cl_zero (map_zero _)).symm)
    let b := (-1 : ℂ)^n • p.val
    have hb : (-1 : ℂ)^n • (D.lv n).d b = a := by
      rw [show b = _ from rfl, map_smul, p.boundary, sub_zero, smul_smul,
        ← mul_pow, neg_mul_neg, one_mul, one_pow, one_smul]

    let v := D.filtration.put n b
    have gd : D.tot.d v ∈ D.tot.G d := by
      have bg := Submodule.smul_mem _ ((-1 : ℂ)^n) p.degree
      have e := D.tot.cx.d_mem (D.inc_G bg)
      rwa [show d - degreeShift n - step + degreeShift n + step = d by abel] at e
    have sh : D.filtration.Below n (x + D.filtration.put n a - D.tot.d v) := by
      obtain ⟨z, zs, e⟩ := D.filtration.delta n b
      unfold v
      rw [e, hb, add_sub_add_right_eq_sub]
      exact D.filtration.sub s zs
    refine Eq.trans ?_ (ih _ (sub_mem gy gd) (by rw [map_sub, c, D.tot.dd, sub_zero]) sh)
    exact (D.tot.cl_eq ..).mpr ⟨v, (sub_sub_cancel ..).symm⟩

theorem upperBound_tensorSum {ι : Type} (A B : ι → Cochain) {a b}
    (ha : ∀ i, HasUpperBound (cohomSupport (A i)) a)
    (hb : ∀ i, HasUpperBound (cohomSupport (B i)) b) : HasUpperBound (cohomSupport (tensorSum A B))
      (a+b) := by
  intro d hd
  obtain ⟨i, x, hx, y, hy, rfl⟩ := support_tensorSum hd
  exact add_le_add (ha i x hx) (hb i y hy)

variable {I J K : Type} {A : IndexedCategory I} {B : IndexedCategory J} {C : IndexedCategory K}
variable (M : Morita.Bimodule A B) (N : Morita.Bimodule B C) (i : I) (k : K)

theorem upperBound_bar {u v}
    (hM : ∀ j, HasUpperBound (cohomSupport (M.c i j)) u)
    (hN : ∀ j, HasUpperBound (cohomSupport (N.c j k)) v)
    (hB : ∀ j j', HasUpperBound (cohomSupport (B.homComplex j j')) 1) :
    HasUpperBound (cohomSupport ((M ⊚ N).c i k)) (u+v) := by
  intro d hd
  obtain ⟨n, h⟩ := support_total (N.underlying.barData M.underlying k i).lengthComplex hd
  have tail :
      ∀ (r : ℕ) j, HasUpperBound (cohomSupport ((N.underlying.left k).T r j)) ((r : ℤ)+v) := by
    intro r
    induction r with
    | zero =>
      rw [Nat.cast_zero, zero_add]
      exact hN
    | succ r ih =>
      intro j
      rw [show ((r+1 : ℕ) : ℤ)+v = 1+((r : ℤ)+v) by omega]
      exact upperBound_tensorSum _ _ (hB · j) ih
  have e := upperBound_tensorSum _ _ hM (tail n) _ h
  change d.1 - -(n : ℤ) ≤ _ at e
  omega

theorem nonpositive_bar
    (hM : ∀ j, HasUpperBound (cohomSupport (M.c i j)) 0)
    (hN : ∀ j, HasUpperBound (cohomSupport (N.c j k)) 0)
    (hB : ∀ j j', HasUpperBound (cohomSupport (B.homComplex j j')) 0) :
    HasUpperBound (cohomSupport ((M ⊚ N).c i k)) 0 :=
  upperBound_bar M N i k hM hN fun j j' d hd => le_trans (hB j j' d hd) (by decide)

end

end OAI.CategoryTheory.BigradedDG.Morita.BarSupport

/-! ## Morita equivalences of jetties -/

namespace OAI.CategoryTheory.BigradedDG.Morita.Pointed

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.Algebra.BigradedComplex BigradedDG Function

variable {W X Y Z : PointedCategory}

namespace PointedFunctor

def Range (v : PointedFunctor X Y) (y : Y) := ∃ x, v.Represents x y

def EssentiallySurjective (v : PointedFunctor X Y) := ∀ y, v.Range y

def Generates (v : PointedFunctor X Y) := ∀ y, Y.category.BuiltFrom v.Range y

structure IsMoritaEquivalence (v : PointedFunctor X Y) : Prop where
  fullyFaithful : v.FullyFaithful
  generates : v.Generates

structure IsEquivalence (v : PointedFunctor X Y) : Prop where
  fullyFaithful : v.FullyFaithful
  essentiallySurjective : v.EssentiallySurjective

variable {v : PointedFunctor X Y} {w : PointedFunctor Y Z}

lemma essentiallySurjective_of_represents (v : PointedFunctor X Y) (a : X → Y)
    (p : ∀ x, v.Represents x (a x)) :
    v.EssentiallySurjective ↔ ∀ y, ∃ x, Y.category.Isomorphic (a x) y :=
  ⟨fun h y => let ⟨x, q⟩ := h y; ⟨x, (p x).iso q⟩,
    fun h y => let ⟨x, q⟩ := h y; ⟨x, (p x).change_right q⟩⟩

lemma generates_of_represents (v : PointedFunctor X Y) (a : X → Y) (p : ∀ x, v.Represents x (a x)) :
    v.Generates ↔ Y.category.Generates a := by
  rw [BundledCategory.generates_iff]
  refine ⟨fun h y => (h y).bind ?_, fun h y => (h y).mono ?_⟩
  · rintro i ⟨x, q⟩
    exact (BundledCategory.BuiltFrom.of (P := Set.range a) ⟨x, rfl⟩).isomorphic ((p x).iso q)
  · rintro _ ⟨x, rfl⟩; exact ⟨x, p x⟩

section
variable {I J : Type} {A : IndexedCategory I} {B : IndexedCategory J} {a : I → J}

lemma generates_pointedFunctor (F : QuasiFunctor A B a) (i) :
    (F.pointed i).Generates ↔ B.bundled.Generates a :=
  generates_of_represents (F.pointed i) a (represents_pointedFunctor F i)

lemma essentiallySurjective_pointedFunctor (F : QuasiFunctor A B a) (i) :
    (F.pointed i).EssentiallySurjective ↔ ∀ y, ∃ x, B.bundled.Isomorphic (a x) y :=
  essentiallySurjective_of_represents (F.pointed i) a (represents_pointedFunctor F i)

end

lemma EssentiallySurjective.generates (h : v.EssentiallySurjective) : v.Generates :=
  fun y => .of (h y)

lemma IsEquivalence.morita (h : v.IsEquivalence) : v.IsMoritaEquivalence :=
  ⟨h.fullyFaithful, h.essentiallySurjective.generates⟩

lemma iso_unit (X : PointedCategory) : (unit X).IsEquivalence :=
  ⟨fullyFaithful_unit X, fun x => ⟨_, represents_unit X x⟩⟩

lemma EssentiallySurjective.compose_iff (h : v.EssentiallySurjective) :
    (v ≫ᵥ w).EssentiallySurjective ↔ w.EssentiallySurjective := by
  refine ⟨fun g z => ?_, fun g z => ?_⟩
  · obtain ⟨x, p⟩ := g z
    obtain ⟨y, q⟩ := v.representable x
    exact ⟨_, q.compose_iff.mp p⟩
  · obtain ⟨y, p⟩ := g z
    obtain ⟨x, q⟩ := h y
    exact ⟨_, represents_compose q p⟩

lemma build (v : PointedFunctor X Y) {p : X → Prop} {q : Y → Prop}
    {x y} (r : v.Represents x y) (b : X.category.BuiltFrom p x)
    (h : ∀ x, p x → ∀ y, v.Represents x y → Y.category.BuiltFrom q y) :
    Y.category.BuiltFrom q y := by
  induction v using ind with | ofPointedQuasiFunctor T a F =>
  have m := represents_pointedFunctor F X.basepoint
  exact (b.map ⟨a, F⟩ (fun i e => h i e _ (m i))).isomorphic ((m x).iso r)

lemma Generates.compose_iff (h : v.Generates) : (v ≫ᵥ w).Generates ↔ w.Generates := by
  refine ⟨fun g z => (g z).mono ?_, fun g z => (g z).bind ?_⟩
  · rintro z ⟨x, p⟩
    obtain ⟨y, q⟩ := v.representable x
    exact ⟨_, q.compose_iff.mp p⟩
  · rintro z ⟨y, p⟩
    apply w.build p (h y)
    rintro y ⟨x, q⟩ z r
    exact .of ⟨_, represents_compose q r⟩

lemma Generates.compose (h : v.Generates) (g : w.Generates) : (v ≫ᵥ w).Generates :=
  h.compose_iff.mpr g

lemma FullyFaithful.generates_of_compose (f : w.FullyFaithful) (g : (v ≫ᵥ w).Generates) :
    v.Generates := by
  induction w using ind with | ofPointedQuasiFunctor T a F =>
  rw [fullyFaithful_pointedFunctor] at f
  intro y
  apply (BundledCategory.BuiltFrom.map_iff ⟨a, F⟩ f).mp
  apply (g (a y)).bind
  rintro z ⟨x, p⟩
  obtain ⟨u, q⟩ := v.representable x
  refine BundledCategory.BuiltFrom.isomorphic ?_
    ((represents_compose q (represents_pointedFunctor F _ u)).iso p)
  exact .of ⟨u, ⟨x, q⟩, rfl⟩

lemma IsMoritaEquivalence.fullyFaithful_compose_iff (h : v.IsMoritaEquivalence) :
    (v ≫ᵥ w).FullyFaithful ↔ w.FullyFaithful := by
  refine ⟨fun k => ?_, h.fullyFaithful.compose⟩
  induction v using ind with | ofPointedQuasiFunctor T a F =>
  induction w using ind with | ofPointedQuasiFunctor U b G =>
  rw [← then_pointedFunctor, fullyFaithful_pointedFunctor] at k
  rw [fullyFaithful_pointedFunctor]
  have gen := (generates_pointedFunctor F X.basepoint).mp h.generates
  have ff := (fullyFaithful_pointedFunctor ..).mp h.fullyFaithful
  refine gen.fullyFaithful G (fun x y => ?_)
  apply (Bijective.of_comp_iff _ (ff x y)).mp
  dsimp only [Function.comp_def]
  rw [← funext (F.compose_h G)]
  exact k _ _

lemma IsMoritaEquivalence.compose_iff (h : v.IsMoritaEquivalence) :
    (v ≫ᵥ w).IsMoritaEquivalence ↔ w.IsMoritaEquivalence :=
  ⟨fun k => ⟨h.fullyFaithful_compose_iff.mp k.fullyFaithful,
        h.generates.compose_iff.mp k.generates⟩,
    fun k => ⟨h.fullyFaithful_compose_iff.mpr k.fullyFaithful, h.generates.compose k.generates⟩⟩

lemma IsMoritaEquivalence.compose (h : v.IsMoritaEquivalence) (k : w.IsMoritaEquivalence) :
    (v ≫ᵥ w).IsMoritaEquivalence :=
  h.compose_iff.mpr k

lemma IsMoritaEquivalence.compose_iff' (k : w.IsMoritaEquivalence) :
    (v ≫ᵥ w).IsMoritaEquivalence ↔ v.IsMoritaEquivalence :=
  ⟨fun h => ⟨k.fullyFaithful.compose_iff.mp h.fullyFaithful,
        k.fullyFaithful.generates_of_compose h.generates⟩,
    fun h => h.compose k⟩

lemma IsEquivalence.compose_iff (h : v.IsEquivalence) : (v ≫ᵥ w).IsEquivalence ↔ w.IsEquivalence :=
  ⟨fun k => ⟨h.morita.fullyFaithful_compose_iff.mp k.fullyFaithful,
        h.essentiallySurjective.compose_iff.mp k.essentiallySurjective⟩,
    fun k => ⟨h.morita.fullyFaithful_compose_iff.mpr k.fullyFaithful, h.essentiallySurjective.compose_iff.mpr k.essentiallySurjective⟩⟩

lemma IsEquivalence.compose (h : v.IsEquivalence) (k : w.IsEquivalence) : (v ≫ᵥ w).IsEquivalence :=
  h.compose_iff.mpr k

section

private lemma rightAdjoint_kernel_aux {I J : Type} {A : IndexedCategory I} {B : IndexedCategory J}
    {a : I → J} {F : QuasiFunctor A B a} (r : RightAdjoint F)
    (ff : F.FullyFaithful) (gen : B.bundled.Generates a) (i : I) :
    (F.pointed i).rightAdjoint ≫ᶜ (F.pointed i).kernel = KernelClass.unit (atObject B (a i)) := by
  have b (j k) : Bijective (r.counit.cohomMap (i := j) (j := k)) :=
    (gen.builtFrom j).testLeft r.counit k (by
      rintro _ ⟨x, rfl⟩; exact r.counit_bij_image ff x k)
  have g : Homogeneous 0 (B.diagonalUnit (a i)) := B.one_degree _
  have d :=
    KernelClass.eq_of_DerivedHom_raw ((r.generator_gr i).barPairing_zero (F.degree_mark i)) g
    r.counit b (r.generator_contract i)
  rw [rightAdjoint_pointedFunctor r, kernel_pointedFunctor]
  exact (KernelClass.comp_mk (r.generator_gr i) (F.degree_mark i)).symm.trans d

end

lemma IsMoritaEquivalence.kernel_rightAdjoint (h : v.IsMoritaEquivalence) :
    v.kernel ≫ᶜ v.rightAdjoint = KernelClass.unit X :=
  h.fullyFaithful.kernel_rightAdjoint

lemma IsMoritaEquivalence.rightAdjoint_kernel (h : v.IsMoritaEquivalence) :
    v.rightAdjoint ≫ᶜ v.kernel = KernelClass.unit Y := by
  induction v using ind with | ofPointedQuasiFunctor T a F =>
  exact rightAdjoint_kernel_aux F.rightAdjointData ((fullyFaithful_pointedFunctor ..).mp
      h.fullyFaithful)
    ((generates_pointedFunctor F X.basepoint).mp h.generates) _

lemma IsMoritaEquivalence.precancel_kernelClass (h : v.IsMoritaEquivalence)
    {c d : KernelClass Y Z} (e : v.kernel ≫ᶜ c = v.kernel ≫ᶜ d) : c = d := by
  simpa only [← KernelClass.assoc, h.rightAdjoint_kernel, KernelClass.unit_compose] using congrArg
    (v.rightAdjoint ≫ᶜ ·) e

lemma IsMoritaEquivalence.precancel (h : v.IsMoritaEquivalence)
    {w w' : PointedFunctor Y Z} (e : v ≫ᵥ w = v ≫ᵥ w') : w = w' :=
  ext (h.precancel_kernelClass (congrArg kernel e))

namespace IsEquivalence

def inv (h : v.IsEquivalence) : PointedFunctor Y X where
  kernel := v.rightAdjoint
  representsBasepoint := h.fullyFaithful.representsBasepoint
  representable y := let ⟨x, r⟩ := h.essentiallySurjective y; ⟨x, h.fullyFaithful.represents r⟩

lemma compose_inv (h : v.IsEquivalence) : v ≫ᵥ h.inv = unit X := ext h.morita.kernel_rightAdjoint

lemma inv_compose (h : v.IsEquivalence) : h.inv ≫ᵥ v = unit Y := ext h.morita.rightAdjoint_kernel

lemma iso_inv (h : v.IsEquivalence) : h.inv.IsEquivalence := by
  rw [← h.compose_iff, h.compose_inv]
  exact iso_unit _

lemma represents_inv (h : v.IsEquivalence) {x y} : h.inv.Represents y x ↔ v.Represents x y := by
  refine ⟨fun r => ?_, h.fullyFaithful.represents⟩
  obtain ⟨x', p⟩ := h.essentiallySurjective y
  exact p.change_left ((h.fullyFaithful.represents p).iso r)

end IsEquivalence

lemma IsMoritaEquivalence.iso (h : v.IsMoritaEquivalence) (d : X.category.IsComplete) :
    v.IsEquivalence := by
  induction v using ind with | ofPointedQuasiFunctor T a F =>
  refine ⟨h.fullyFaithful, (essentiallySurjective_pointedFunctor F X.basepoint).mpr ?_⟩
  have ff : (BundledCategory.QuasiFunctor.mk a F).underlying.FullyFaithful :=
    (fullyFaithful_pointedFunctor ..).mp h.fullyFaithful
  have gen := (generates_pointedFunctor F X.basepoint).mp h.generates
  intro y
  obtain ⟨x, p⟩ := d.essential ff (gen.builtFrom y)
  exact ⟨x, p.symm⟩

namespace IsMoritaEquivalence

def extend (h : v.IsMoritaEquivalence) (u : PointedFunctor X Z) (d : Z.category.IsComplete) :
    PointedFunctor Y Z where
  kernel := v.rightAdjoint ≫ᶜ u.kernel
  representsBasepoint := h.fullyFaithful.representsBasepoint.compose u.representsBasepoint
  representable y := by
    refine (h.generates y).represented (v.rightAdjoint ≫ᶜ u.kernel).rep.bimodule d ?_
    rintro z ⟨x, p⟩
    obtain ⟨t, q⟩ := u.representable x
    exact ⟨t, (h.fullyFaithful.represents p).compose q⟩

lemma compose_extend (h : v.IsMoritaEquivalence) (u : PointedFunctor X Z)
    (d : Z.category.IsComplete) :
    v ≫ᵥ h.extend u d = u := by
  apply ext
  change v.kernel ≫ᶜ v.rightAdjoint ≫ᶜ u.kernel = u.kernel
  rw [← KernelClass.assoc, h.kernel_rightAdjoint, KernelClass.unit_compose]

end IsMoritaEquivalence
end PointedFunctor

structure Completion (X : PointedCategory) where
  tgt : PointedCategory
  embed : PointedFunctor X tgt
  morita : embed.IsMoritaEquivalence
  complete : tgt.category.IsComplete

namespace Completion

def hull (X : PointedCategory) (H : PerfectHull X.A) : Completion X where
  tgt := ⟨H.category, H.includeObj X.basepoint⟩
  embed := H.inclusion.pointed X.basepoint
  morita := {
    fullyFaithful := (PointedFunctor.fullyFaithful_pointedFunctor ..).mpr H.fullyFaithful
    generates := (PointedFunctor.generates_pointedFunctor H.inclusion X.basepoint).mpr H.generates
  }
  complete := H.perfect

variable (S : Completion X) (T : Completion Y) (U : Completion Z)

def map (v : PointedFunctor X Y) : PointedFunctor S.tgt T.tgt :=
  S.morita.extend (v ≫ᵥ T.embed) T.complete

lemma embed_map (v : PointedFunctor X Y) :
    S.embed ≫ᵥ map S T v = v ≫ᵥ T.embed :=
  S.morita.compose_extend ..

end Completion

end

end OAI.CategoryTheory.BigradedDG.Morita.Pointed

namespace OAI.CategoryTheory.BigradedDG.Morita.Pointed.PointedFunctor

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Function

variable {W X Y Z : PointedCategory}

private lemma mixed {A B C D : Type} {f : A → B} {g : B → C} {h : C → D}
    (a : Bijective (g ∘ f)) (b : Bijective (h ∘ g)) : Bijective g :=
  ⟨b.1.of_comp, a.2.of_comp⟩

lemma fullyFaithful_outbound {f : PointedFunctor X Y} {g : PointedFunctor Y Z}
    {h : PointedFunctor Z W}
    (a : (f ≫ᵥ g).FullyFaithful) (b : (g ≫ᵥ h).FullyFaithful) :
    f.FullyFaithful := by
  obtain ⟨u, F, _, rfl⟩ := f.exists_present
  obtain ⟨w, G, k, rfl⟩ := g.exists_present
  obtain ⟨_, H, _, rfl⟩ := h.exists_present
  rw [← of_then, fullyFaithful_of] at a b
  rw [fullyFaithful_of]
  intro x y
  specialize a x y
  specialize b (u x) (u y)
  rw [funext (F.compose_h G)] at a
  rw [funext (G.compose_h H)] at b
  have c : Bijective (G.mapCohomology (i := u x) (i' := u y)) :=
    mixed (f := F.mapCohomology) (h := H.mapCohomology) a b
  exact (c.of_comp_iff' _).mp a

lemma iso_of_inverse {f : PointedFunctor X Y} {g : PointedFunctor Y X}
    (a : f ≫ᵥ g = unit _) (b : g ≫ᵥ f = unit _) : f.IsEquivalence := by
  have p : (f ≫ᵥ g).IsEquivalence := by rw [a]; exact iso_unit X
  have q : (g ≫ᵥ f).IsEquivalence := by rw [b]; exact iso_unit Y
  refine ⟨fullyFaithful_outbound p.fullyFaithful q.fullyFaithful, fun y => ?_⟩
  obtain ⟨y', e⟩ := q.essentiallySurjective y
  obtain ⟨x, d⟩ := g.representable y'
  exact ⟨x, d.compose_iff.mp e⟩

end

end OAI.CategoryTheory.BigradedDG.Morita.Pointed.PointedFunctor

namespace OAI.CategoryTheory.BigradedDG.Morita.Pointed

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.Algebra.BigradedComplex BigradedDG Function

variable {X Y Z : PointedCategory}

namespace KernelClass

private lemma subset_of_inj {A B : Cochain} (f : CohomologyMap A B) (h : Injective f) :
    cohomSupport A ⊆ cohomSupport B := by
  rintro d ⟨x, g, n⟩
  exact ⟨_, f.map_degree g, fun e => n (h (e.trans (map_zero f).symm))⟩

lemma sp_bij {A B : Cochain} (f : CohomologyMap A B) (h : Bijective f) :
    cohomSupport A = cohomSupport B :=
  Set.Subset.antisymm (subset_of_inj f h.injective)
    (subset_of_inj (f.inv h) (LeftInverse.injective (f.apply_inv h)))

def spectrum (c : KernelClass X Y) (x : X) (y : Y) : Set Degree :=
  cohomSupport (c.rep.bimodule.c x y)

lemma spectrum_pt {I J : Type} {A : IndexedCategory I} {B : IndexedCategory J} {i j}
    (P : PointedBimodule A B i j) (x y) :
    P.kernelClass.spectrum x y = cohomSupport (P.bimodule.c x y) := by
  obtain ⟨p⟩ := eq_iff.mp P.kernelClass.rep_eq
  exact sp_bij p.map.cohomMap (p.map.bijective x y)

lemma spectrum_unit (X : PointedCategory) (x y) :
    (unit X).spectrum x y = cohomSupport (X.A.homComplex y x) :=
  spectrum_pt (X.A.identity.pointedAt X.basepoint) x y

lemma Represents.spectrum_compose {c : KernelClass X Y} {x y} (r : c.Represents x y)
    (d : KernelClass Y Z) (z : Z) :
    (c ≫ᶜ d).spectrum x z = d.spectrum y z := by
  induction c using ind with | pt P =>
  induction d using ind with | pt Q =>
  obtain ⟨_, r⟩ := represents_iff.mp r
  rw [← comp_eq, spectrum_pt, spectrum_pt]
  exact (sp_bij (CohomologyMap.atLeft (P.bimodule.insertPair Q.bimodule x y z) r.gr)
    (r.barPairing_bij Q.bimodule z)).symm

lemma spectrum_iso_right {y y'} (h : Y.category.Isomorphic y' y)
    (c : KernelClass X Y) (x : X) :
    c.spectrum x y = c.spectrum x y' := by
  obtain ⟨p⟩ := h
  exact sp_bij (CohomologyMap.atRight (c.rep.bimodule.pairRight x y y') p.degree)
    (p.rightAction_bijective c.rep.bimodule x)

private lemma spectrum_pt_comp {I J K : Type} {A : IndexedCategory I} {B : IndexedCategory J}
    {C : IndexedCategory K}
    {i j k} {P : Morita.Bimodule A B} {Q : Morita.Bimodule B C} {t : P.cohomology i j}
      {s : Q.cohomology j k}
    (gt : Homogeneous 0 t) (gs : Homogeneous 0 s) (x z) :
    ((PointedBimodule.mk P t gt).kernelClass ≫ᶜ (PointedBimodule.mk Q s gs).kernelClass).spectrum x
      z =
      cohomSupport ((P ⊚ Q).c x z) := by
  rw [← comp_mk, spectrum_pt]

lemma spectrum_compose_rightAdjoint {v : PointedFunctor Z Y} {z y} (r : v.Represents z y)
    (c : KernelClass X Y) (x : X) :
    (c ≫ᶜ v.rightAdjoint).spectrum x z = c.spectrum x y := by
  induction v using PointedFunctor.ind with | ofPointedQuasiFunctor T a F =>
  rw [spectrum_iso_right ((PointedFunctor.represents_pointedFunctor ..).iso r)]
  induction c using ind with | pt P =>
  rw [PointedFunctor.rightAdjoint_pointedFunctor F.rightAdjointData, spectrum_pt]
  refine (spectrum_pt_comp P.point_degree (F.rightAdjointData.generator_gr _) _ _).trans ?_
  exact (sp_bij (CohomologyMap.atRight (P.bimodule.insertPair F.rightAdjointData.bimodule x (a z) z)
        (F.rightAdjointData.generator_gr z))
    (F.rightAdjointData.enter_bij P.bimodule x z)).symm

lemma Represents.spectrum {c : KernelClass X Y} {x y} (r : c.Represents x y) (y' : Y) :
    c.spectrum x y' = cohomSupport (Y.A.homComplex y' y) := by
  rw [← compose_unit c, r.spectrum_compose, spectrum_unit]

lemma spectrum_rightAdjoint {v : PointedFunctor X Y} {x y} (r : v.Represents x y) (y' : Y) :
    v.rightAdjoint.spectrum y' x = cohomSupport (Y.A.homComplex y y') := by
  rw [← unit_compose v.rightAdjoint, spectrum_compose_rightAdjoint r, spectrum_unit]

lemma upperBound_zero (c : KernelClass X Y) (d : KernelClass Y Z) (x : X) (z : Z)
    (hc : ∀ y, HasUpperBound (c.spectrum x y) 0)
    (hd : ∀ y, HasUpperBound (d.spectrum y z) 0)
    (hY : ∀ y y', HasUpperBound (cohomSupport (Y.A.homComplex y y')) 0) :
    HasUpperBound ((c ≫ᶜ d).spectrum x z) 0 := by
  induction c using ind with | pt P =>
  induction d using ind with | pt Q =>
  rw [← comp_eq, spectrum_pt]
  simp only [spectrum_pt] at hc hd
  exact BarSupport.nonpositive_bar P.bimodule Q.bimodule x z hc hd hY

private lemma subset_coprod (A : Cochain) :
    cohomSupport A ⊆ cohomSupport (coprod (fun _ : Unit => A)) := by
  let p := Coprod.put (fun _ : Unit => A) ()
  let q := Coprod.cases (A := fun _ : Unit => A) (fun _ => A.id)
  have h : LeftInverse (mapH q) (mapH p) := by
    intro x
    obtain ⟨x, _, rfl⟩ := A.surj x
    exact Cochain.cl_congr _ (Coprod.cases_put (A := fun _ : Unit => A) (fun _ => A.id) () x)
  rintro d ⟨x, g, n⟩
  exact ⟨_, (mapH p).preservesDegree g,
    fun e => n (h.injective (e.trans (map_zero (mapH p).map).symm))⟩

lemma upperBound_tensor {A B : Cochain} (ha : HasUpperBound (cohomSupport A) 0)
    (hb : HasUpperBound (cohomSupport B) 0) :
    HasUpperBound (cohomSupport (tensor A B)) 0 :=
  fun d hd => BarSupport.upperBound_tensorSum (fun _ : Unit => A) (fun _ => B)
    (fun _ => ha) (fun _ => hb) d (subset_coprod _ hd)

end KernelClass

end

end OAI.CategoryTheory.BigradedDG.Morita.Pointed
