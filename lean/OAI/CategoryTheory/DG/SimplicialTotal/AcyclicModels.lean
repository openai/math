import OAI.CategoryTheory.DG.ProjectiveCofibrations
import OAI.CategoryTheory.DG.SimplicialTotal.NormalizedChains

/-!
Homogeneous generators and acyclic models give existence and uniqueness criteria for natural chain
operations.
-/

namespace OAI.CategoryTheory.DG.SimplicialTotal

noncomputable section

open _root_.CategoryTheory MonoidalCategory Limits OAI.Algebra.BigradedComplex BigradedDG _root_.OAI.CategoryTheory.DG.DGCat
  Chains Simplicial Opposite

set_option backward.isDefEq.respectTransparency false

variable {J : Type} [SmallCategory J]

structure GradedGenerators (X : J ⥤ Cochain) (w : J → ℕ) where
  gen (j) : X.obj j
  level (j) : gen j ∈ (X.obj j).G (weight (w j))
  ind {i} (p : X.obj i → Prop) (zero : p 0)
      (add : ∀ x y, p x → p y → p (x+y))
      (smul : ∀ (a : ℂ) x, p x → p (a • x))
      (basic : ∀ ⦃j⦄ (f : j ⟶ i), p (X.map f (gen j))) (x) : p x

namespace GradedGenerators

variable {X : J ⥤ Cochain} {w} (s : GradedGenerators X w)

/-- To verify a linear property in a given degree, check it on generators. -/
lemma graded_ind {i} (k : Degree) (p : X.obj i → Prop) (zero : p 0)
    (add : ∀ x y, p x → p y → p (x+y))
    (smul : ∀ (a : ℂ) x, p x → p (a • x))
    (basic : ∀ ⦃j⦄ (_ : weight (w j) = k) (f : j ⟶ i), p (X.map f (s.gen j)))
    {x} (hx : x ∈ (X.obj i).G k) : p x := by
  let G := (X.obj i).cx.toGrading
  rw [← G.mem_component.mp hx]

  refine s.ind (fun x => p (G.proj k x)) (by rw [map_zero]; exact zero)
    (fun _ _ a b => by rw [map_add]; exact add _ _ a b)
    (fun _ _ a => by rw [map_smul]; exact smul _ _ a)
    ?_ x
  intro j f
  have h := (X.map f).preservesDegree (s.level j)
  rw [map_apply] at h
  by_cases e : k = weight (w j)
  · subst k; rw [G.mem_component.mp h]; exact basic rfl f
  · rw [G.proj_eq_zero_of_ne e h]; exact zero

/-- For the generator differential, enough check on lower-weight generators. -/
lemma d_ind {i} (p : X.obj i → Prop) (zero : p 0)
    (add : ∀ x y, p x → p y → p (x+y))
    (smul : ∀ (a : ℂ) x, p x → p (a • x))
    (basic : ∀ ⦃j⦄ (_ : w j < w i) (f : j ⟶ i), p (X.map f (s.gen j))) :
    p ((X.obj i).d (s.gen i)) :=
  s.graded_ind _ p zero add smul
    (fun _ e f => basic (by
      have := congrArg Prod.fst e
      simp [weight, step] at this
      omega) f)
    ((X.obj i).cx.d_mem (s.level i))

/-- Cycle-lifting half. -/
lemma fill_zero {U V : Cochain} {f : U ⟶ V} (hf : trivialFib Cochain f)
    {k} {x} (hx : x ∈ U.G (k+step)) (dx : U.d x = 0) (zero : f x = 0) :
    ∃ y ∈ U.G k, U.d y = x ∧ f y = 0 := by
  obtain ⟨e, h⟩ := (trivialFib_iff _).mp hf

  let s := exact_of_short (kernel_short f)
  obtain ⟨u, hu, eu⟩ := s.exact_at_middle _ x hx zero
  change (kernel f).V at u
  change kernel.ι f u = x at eu
  subst x
  have du : (kernel f).d u = 0 :=
    ((mono_iff (kernel.ι f)).mp inferInstance) (by rw [← diff_app, dx, map_zero])
  obtain ⟨v, hv, dv⟩ := (kernel f).cx.mem_boundaries.mp
    (((weakEq_iff_kernel f).mp h) _ (show u ∈ (kernel f).cx.cycles (k+step) from ⟨hu, du⟩))
  rw [add_sub_cancel_right] at hv
  exact ⟨kernel.ι f v,(kernel.ι f).preservesDegree hv,by rw [diff_app,dv],
    app_eq v (kernel.condition f)⟩

lemma fill {U V : Cochain} {f : U ⟶ V} (hf : trivialFib Cochain f)
    {k} {x} (hx : x ∈ U.G (k+step)) (dx : U.d x = 0)
    {z} (hz : z ∈ V.G k) (dz : V.d z = f x) :
    ∃ y ∈ U.G k, U.d y = x ∧ f y = z := by
  have := ((trivialFib_iff _).mp hf).1
  obtain ⟨g, hg, hfg⟩ := graded_section f
  obtain ⟨y, hy, dy, fy⟩ := fill_zero hf
    ((U.G _).sub_mem hx (U.cx.d_mem (hg hz)))
    (by rw [map_sub, U.dd, dx, sub_zero])
    (by rw [map_sub, ← diff_app, hfg, dz, sub_self])
  exact ⟨y + g z, (U.G k).add_mem hy (hg hz),
    by rw [map_add,dy,sub_add_cancel],
    by rw [map_add,fy,hfg,zero_add]⟩

include s in

theorem unique
    (Y : J ⥤ SSet.{0}) (bud : ∀ i, HasExtraDegeneracy (Y.obj i))
    (dim : ∀ i, (Y.obj i).HasDimensionLT (w i + 1))
    (p q : ∀ i, X.obj i ⟶ normalizedChains.obj (Y.obj i))
    (pn : ∀ ⦃i j⦄ (f : i ⟶ j), X.map f ≫ p j = p i ≫ normalizedChains.map (Y.map f))
    (qn : ∀ ⦃i j⦄ (f : i ⟶ j), X.map f ≫ q j = q i ≫ normalizedChains.map (Y.map f))
    (augree : ∀ i, p i ≫ aug _ = q i ≫ aug _)
    (i) : p i = q i := by
  have top : ∀ i, p i (s.gen i) = q i (s.gen i) := by
    intro i
    induction i using (measure w).wf.induction with
    | h i ih =>
      have d := s.d_ind (i := i) (fun x => p i x = q i x)
        (by simp)
        (by intros; rw [map_add, map_add]; congr 1)
        (by intros; rw [map_smul, map_smul]; congr 1)
        (fun j h f => by rw [← Chains.comp_apply,← Chains.comp_apply,
          pn, qn, Chains.comp_apply, Chains.comp_apply, ih j h])

      have xm : p i (s.gen i) - q i (s.gen i) ∈
          (normalizedChains.obj (Y.obj i)).G (weight (w i + 1) + step) := by
        rw [weight_succ]
        exact Submodule.sub_mem _ ((p i).preservesDegree (s.level i))
          ((q i).preservesDegree (s.level i))
      obtain ⟨y, hy, dy, _⟩ := fill_zero (bud i).trivialFib xm
        (by rw [map_sub, diff_app, diff_app, d, sub_self])
        (by rw [map_sub]; exact sub_eq_zero.mpr (app_eq _ (augree i)))
      let := dim i
      rw [vanishing _ (le_refl _) hy, map_zero] at dy
      exact sub_eq_zero.mp dy.symm
  exact DFunLike.ext _ _ (s.ind _ (by simp)
    (fun _ _ h k => by rw [map_add, map_add, h, k])
    (fun _ _ h => by rw [map_smul, map_smul, h])
    (fun j f => by rw [← Chains.comp_apply,← Chains.comp_apply,
      pn, qn, Chains.comp_apply, Chains.comp_apply, top j]))

def FreeGenerators : Prop :=
  ∀ {i : J} (Z : Type) [AddCommGroup Z] [Module ℂ Z]
    (g : ∀ j, (j ⟶ i) → Z),
    ∃ l : (X.obj i) →ₗ[ℂ] Z, ∀ j f, l (X.map f (s.gen j)) = g j f

end GradedGenerators

end

end OAI.CategoryTheory.DG.SimplicialTotal

namespace OAI.CategoryTheory.DG.SimplicialTotal

noncomputable section

open _root_.CategoryTheory MonoidalCategory Limits OAI.Algebra.BigradedComplex BigradedDG _root_.OAI.CategoryTheory.DG.DGCat
  Chains Simplicial Opposite

set_option backward.isDefEq.respectTransparency false

variable {J : Type} [SmallCategory J]

namespace GradedGenerators

omit [SmallCategory J] in
private theorem fixed {A : J → Type} [∀ j, Nonempty (A j)]
    (w : J → ℕ) (f : (∀ j, A j) → ∀ j, A j)
    (h : ∀ x y i, (∀ j, w j < w i → x j = y j) → f x i = f y i) :
    ∃ x, ∀ i, x i = f x i := by
  let F (i) (prev : ∀ j, w j < w i → A j) :=
    f (fun j => if e : w j < w i then prev j e else Classical.ofNonempty) i
  refine ⟨(measure w).wf.fix F, fun i => ?_⟩
  conv_lhs => rw [WellFounded.fix_eq]
  unfold F
  exact h _ _ i (fun j hj => dite_eq_left hj)

variable {X Y Z : J ⥤ Cochain} {w : J → ℕ}

theorem freeGenerators_lift (s : GradedGenerators X w) (ls : s.FreeGenerators) (p : Y ⟶ Z)
    (hp : ∀ i, trivialFib Cochain (p.app i))
    (g : X ⟶ Z) :
    ∃ f, f ≫ p = g := by
  classical
  let A (i) : Type := (Y.obj i).G (weight (w i))
  let a (y : ∀ i, A i) (i j) (f : j ⟶ i) := Y.map f (y j).val
  choose L eq using (fun y i => ls _ (a y i))

  change ∀ y i j f, L y i (X.map f (s.gen j)) = Y.map f (y j).val at eq
  have gen (y i) : L y i (s.gen i) = (y i).val := by
    simpa only [X.map_id, Y.map_id, Chains.id_apply] using eq y i i (𝟙 i)
  have graded (y i k x) (hx : x ∈ (X.obj i).G k) :
      L y i x ∈ (Y.obj i).G k := by
    refine s.graded_ind k (fun x => L y i x ∈ (Y.obj i).G k) (by simp)
      (fun _ _ h k => by rw [map_add]; exact Submodule.add_mem _ h k)
      (fun _ _ h => by rw [map_smul]; exact Submodule.smul_mem _ _ h)
      ?_ hx
    rintro j rfl f
    rw [eq]
    exact (Y.map f).preservesDegree (y j).property
  have nat (y i j) (f : i ⟶ j) (x) :
      L y j (X.map f x) = Y.map f (L y i x) := by
    induction x using s.ind with
    | zero => simp
    | add _ _ h k => rw [map_add,map_add,h,k,map_add,map_add]
    | smul _ _ h => rw [map_smul,map_smul,h,map_smul,map_smul]
    | basic r =>
      rw [eq, ← Chains.comp_apply, ← X.map_comp, eq, Y.map_comp, Chains.comp_apply]
  let bd (y i) := L y i ((X.obj i).d (s.gen i))
  let P (i) (x) (t : A i) :=
    (Y.obj i).d t.val = x ∧ p.app i t.val = g.app i (s.gen i)
  let F (y i) := Classical.epsilon (P i (bd y i))

  obtain ⟨y, fix⟩ : ∃ y, ∀ i, y i = F y i := by
    apply fixed w F
    intro y z i h
    have hb : bd y i = bd z i :=
      s.d_ind (fun x => L y i x = L z i x) (by simp)
        (fun _ _ h k => by rw [map_add, map_add, h, k])
        (fun _ _ h => by rw [map_smul, map_smul, h])
        (fun j hj f => by rw [eq, eq, h j hj])
    unfold F
    rw [hb]
  let good (i x) :=
    ((Y.obj i).d (L y i x) = L y i ((X.obj i).d x)) ∧
    (p.app i (L y i x) = g.app i x)
  have zero (i) : good i 0 := by simp [good]
  have add (i x z) : good i x → good i z → good i (x+z) := by
    rintro ⟨a, b⟩ ⟨c, d⟩
    simp only [good, map_add, a, b, c, d, true_and]
  have smul (i) (s : ℂ) (x) : good i x → good i (s • x) := by
    rintro ⟨a, b⟩
    simp only [good, map_smul, a, b, true_and]
  have nxt {i j} (f : i ⟶ j) (x) : good i x → good j (X.map f x) := by
    rintro ⟨a, b⟩
    constructor
    · rw [nat, diff_app, diff_app, nat, a]

    · rw [nat, ← Chains.comp_apply, p.naturality, Chains.comp_apply, b,
        ← Chains.comp_apply, ← g.naturality, Chains.comp_apply]
  have root (i) : good i (s.gen i) := by
    induction i using (measure w).wf.induction with
    | h i ih =>
      have dlo := s.d_ind (good i) (zero _) (add _) (smul _)
        (fun _ h f => nxt f _ (ih _ h))
      obtain ⟨t, ht, dt, pt⟩ := fill (hp i)
        (graded y i _ _ ((X.obj i).cx.d_mem (s.level i)))
        (by rw [dlo.1, (X.obj i).dd, map_zero])
        (show g.app i (s.gen i) ∈ _ from (g.app i).preservesDegree (s.level i))
        (by rw [diff_app, dlo.2])
      unfold good
      rw [gen, fix i]
      exact Classical.epsilon_spec (p := P i (bd y i)) ⟨⟨t, ht⟩, dt, pt⟩
  have ok (i x) : good i x := s.ind (good i) (zero _) (add _) (smul _)
    (fun j f => nxt f _ (root j)) x
  exact ⟨{
    app := fun i => {
      map := L y i
      preservesDegree := graded y i
      comm := fun x => (ok i x).1.symm }
    naturality := fun i j f => DFunLike.ext _ _ (nat y i j f)
  }, NatTrans.ext (funext fun i =>
      DFunLike.ext _ _ (fun x => (ok i x).2))⟩

end GradedGenerators

lemma cofibrant_iff (X : J ⥤ Cochain) :
    Cofibrant X ↔ ∀ {Y Z : J ⥤ Cochain} (p : Y ⟶ Z),
      (∀ i, trivialFib Cochain (p.app i)) →
      (g : X ⟶ Z) → ∃ f, f ≫ p = g := by
  constructor
  · intro h Y Z p hp g
    have sq : CommSq (initial.to Y) (initial.to X) p g :=
      ⟨initial.hom_ext ..⟩
    have := (h p ((trivialFib_iff_app _).mpr hp)).sq_hasLift sq
    exact ⟨_, sq.fac_right⟩
  · intro h Y Z p hp
    constructor
    intro _ g sq
    obtain ⟨f, hf⟩ := h p ((trivialFib_iff_app _).mp hp) g
    exact ⟨⟨⟨f, initial.hom_ext .., hf⟩⟩⟩

lemma GradedGenerators.cofibrant {X : J ⥤ Cochain} {w} (s : GradedGenerators X w)
    (ls : s.FreeGenerators) :
    Cofibrant X := (cofibrant_iff _).mpr (s.freeGenerators_lift ls)

lemma cofibrant_of_retract {X Y : J ⥤ Cochain} (r : Retract X Y)
    (h : Cofibrant Y) : Cofibrant X := by
  rw [cofibrant_iff] at *
  intro Z T p hp g
  obtain ⟨f, hf⟩ := h p hp (r.r ≫ g)
  exact ⟨r.i ≫ f, by simp [hf]⟩

end

end OAI.CategoryTheory.DG.SimplicialTotal

namespace OAI.CategoryTheory.DG.SimplicialTotal

noncomputable section

open _root_.CategoryTheory MonoidalCategory Limits OAI.Algebra.BigradedComplex BigradedDG _root_.OAI.CategoryTheory.DG.DGCat
  Chains Simplicial Opposite

set_option backward.isDefEq.respectTransparency false

def standard (b) : GradedGenerators (Δstd ⋙ chain b) SimplexCategory.len where
  gen n := top b n.len
  level n := top_mem ..
  ind p zero add smul basic x := by
    refine cell_induction b _ zero add smul ?_ x
    intro n y
    obtain ⟨f, rfl⟩ := exists_yoneda y
    rw [← map_top]
    exact basic f

abbrev standardGenerators : GradedGenerators standardChains SimplexCategory.len := standard true

private lemma cell_linear (X : SSet.{0}) (Z : Type) [AddCommGroup Z] [Module ℂ Z]
    (f : ∀ n, X _⦋n⦌ → Z) :
    ∃ L : ((chain false).obj X) →ₗ[ℂ] Z,
      ∀ n x, L (cell false X x) = f n x := by
  let φ (n x) : scalarModule ⟶ ModuleCat.of ℂ Z :=
    ModuleCat.ofHom (LinearMap.toSpanSingleton ℂ _ (f n x))
  choose k hk using fun n => incl_desc false X (φ n) (by simp)
  refine ⟨DirectSum.toModule ℂ _ _ (fun n => (k n).hom), ?_⟩
  intro n x
  unfold cell Regrade.ι
  erw [DirectSum.toModule_lof]
  change (incl false X x ≫ k n) 1 = _
  rw [hk]
  exact one_smul ℂ _

lemma freeGenerators_standard : (standard false).FreeGenerators := by
  intro i Z _ _ g
  obtain ⟨L, hL⟩ := cell_linear (Δstd.obj i) Z
    (fun n x => g _ (Δstd.preimage (SSet.yonedaEquiv.symm x)))

  refine ⟨L, ?_⟩
  rintro ⟨n⟩ f
  change L ((chain false).map (Δstd.map f) (top false n)) = _
  rw [map_top, hL, Equiv.symm_apply_apply, Δstd.preimage_map]

def retractW : Retract standardChains (Δstd ⋙ chain false) :=
  retract.map ((Functor.whiskeringLeft _ _ _).obj Δstd)

/-- Projective cofibrancy. -/
lemma cofibrant_standardChains : Cofibrant standardChains :=
  cofibrant_of_retract retractW ((standard false).cofibrant freeGenerators_standard)

variable {J K : Type} [SmallCategory J] [SmallCategory K]
  {X : J ⥤ Cochain} {Y : K ⥤ Cochain}

def external {C : Type*} [Category* C] [MonoidalCategory C]
    (F : J ⥤ C) (G : K ⥤ C) : J × K ⥤ C where
  obj j := F.obj j.1 ⊗ G.obj j.2
  map f := F.map f.1 ⊗ₘ G.map f.2

lemma tensor_tmul {U V U' V' : Cochain} (f : U ⟶ U') (g : V ⟶ V') (x : U) (y : V) :
    (f ⊗ₘ g) (tmul x y) = tmul (f x) (g y) := Tensor.map_prod ..

lemma GradedGenerators.linear_ind {Z : Type} [AddCommGroup Z] [Module ℂ Z] {w}
    (s : GradedGenerators X w) {i} (L : (X.obj i) →ₗ[ℂ] Z)
    (p : Z → Prop) (zero : p 0)
    (add : ∀ x y, p x → p y → p (x+y))
    (smul : ∀ (a : ℂ) x, p x → p (a • x))
    (basic : ∀ ⦃j⦄ (f : j ⟶ i), p (L (X.map f (s.gen j)))) (x) :
    p (L x) :=
  s.ind (fun x => p (L x)) (by rw [map_zero]; exact zero)
    (fun _ _ h k => by rw [map_add]; exact add _ _ h k)
    (fun _ _ h => by rw [map_smul]; exact smul _ _ h)
    basic x

def GradedGenerators.tensor {w v} (s : GradedGenerators X w) (t : GradedGenerators Y v) :
    GradedGenerators (external X Y) (fun ij => w ij.1 + v ij.2) where
  gen ij := tmul (s.gen ij.1) (t.gen ij.2)
  level ij := by
    rw [weight_add]
    exact (product _ _).deg (s.level _) (t.level _)
  ind {ij} p zero add smul basic x := by
    refine Tensor.ind x ?_ add
    intro a b _ _ _ _
    refine s.linear_ind ((product _ _).e.flip b) p zero add smul ?_ a
    intro i f
    refine t.linear_ind ((product _ _).e (X.map f (s.gen i))) p zero add smul ?_ b

    intro j g
    change p (tmul _ _)
    rw [← tensor_tmul]
    exact basic (j := (i, j)) (f, g)

lemma GradedGenerators.FreeGenerators.tensor {w v} {s : GradedGenerators X w}
    {t : GradedGenerators Y v}
    (hs : s.FreeGenerators) (ht : t.FreeGenerators) : (s.tensor t).FreeGenerators := by
  rintro ⟨i, j⟩ Z _ _ g
  choose L hL using fun i' (f : i' ⟶ i) =>
    ht Z (fun j' g' => g (i', j') (f, g'))
  obtain ⟨M, hM⟩ := hs _ L
  refine ⟨TensorProduct.lift M, ?_⟩
  rintro ⟨i', j'⟩ ⟨f, g'⟩
  change (TensorProduct.lift M) ((X.map f ⊗ₘ Y.map g') (tmul (s.gen i') (t.gen j'))) = _
  rw [tensor_tmul]
  change M (X.map f (s.gen i')) (Y.map g' (t.gen j')) = _
  rw [hM, hL]

def externalMap {C : Type*} [Category* C] [MonoidalCategory C]
    {F F' : J ⥤ C} {G G' : K ⥤ C} (f : F ⟶ F') (g : G ⟶ G') :
    external F G ⟶ external F' G' where
  app j := f.app j.1 ⊗ₘ g.app j.2
  naturality _ _ _ := by simp [external, tensorHom_comp_tensorHom]

def externalRetract {X' Y'} (r : Retract X X') (s : Retract Y Y') :
    Retract (external X Y) (external X' Y') where
  i := externalMap r.i s.i
  r := externalMap r.r s.r
  retract := by
    apply NatTrans.ext
    funext ij
    change (_ ⊗ₘ _) ≫ (_ ⊗ₘ _) = _
    have h := NatTrans.congr_app r.retract ij.1
    have k := NatTrans.congr_app s.retract ij.2
    simp only [NatTrans.comp_app, NatTrans.id_app] at h k
    rw [tensorHom_comp_tensorHom, h, k, id_tensorHom_id]
    rfl

lemma cofibrant_externalChains : Cofibrant (external standardChains standardChains) :=
  cofibrant_of_retract (externalRetract retractW retractW)
    (((standard false).tensor _).cofibrant (freeGenerators_standard.tensor freeGenerators_standard))

end

end OAI.CategoryTheory.DG.SimplicialTotal
