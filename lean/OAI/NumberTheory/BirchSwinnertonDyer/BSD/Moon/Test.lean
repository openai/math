module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Locus
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Serre
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Patch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Gen
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Fiber

/-!
Noetherianity by testing on geometric pieces.

Special case of interest: split a quasi-finite map into finitely
many sections over a finite-type probe; a family jointly generating
along this map implies noetherianity, given universal noetherianity
of the source. Similarly with jointly separating maps.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory TopologicalSpace

set_option autoImplicit false

namespace BSD.Moon

open Land Plate

variable {X Y Z : Land}

namespace Box.Noeth

variable {A : Box X}

private theorem of_chain_loc
    (h : ∀ F : ℕ → A.asGraded.Sub, Monotone F → ∀ x : X.Pt,
      ∃ (s : Set X.Pt) (n : ℕ), Patch s ∧ x ∈ s ∧ ∀ y ∈ s, ∀ m, F m y ≤ F n y) :
    Noeth A := by
  apply of_chain
  intro F mono
  obtain ⟨n,k⟩ := Patch.bound (fun n y => ∀ m, F m y ≤ F n y)
    (Monotone.directed_le fun _ _ e y t m => (t m).trans (mono e y)) (h F mono)
  exact ⟨n,fun m e => le_antisymm (mono e) (fun y => k y m)⟩

/-- Noetherianity is local for jointly surjective families of
finite type. -/
theorem of_probe
    (h : ∀ x : X.Pt, ∃ (Y : Land) (f : Y ⟶ X), Ft f ∧ x ∈ Set.range f ∧ Noeth (pull f A)) :
    Noeth A := by
  apply of_chain_loc
  intro F mono x
  obtain ⟨Y,f,hf,xm,k⟩ := h x
  obtain ⟨n,k⟩ := k.asGraded.holds (fun n => (F n).pull f)
    (Monotone.directed_le fun _ _ e _ => mono e _)
  refine ⟨_,n,Patch.range hf,xm,?_⟩
  rintro _ ⟨_,rfl⟩ m
  exact k m _

/-- Generic test on closed integral subschemes. -/
theorem of_test
    (h : ∀ ⦃Y⦄ (f : Y ⟶ X), Cl f → AlgebraicGeometry.IsIntegral Y.scm →
      ∃ (Z : Land) (g : Z ⟶ Y), Et g ∧ Nonempty Z.Pt ∧ Noeth (pull (g ≫ f) A)) :
    Noeth A := by
  apply of_probe
  intro x
  obtain ⟨Y,f,y,hy,hf,k,rfl⟩ := x.envelope
  obtain ⟨Z,g,hg,⟨z⟩,n⟩ := h f hf hy
  obtain ⟨U,e⟩ := hg.locus
  have m : (g z).top ∈ U := Set.ext_iff.mp e _ |>.mp ⟨_,rfl⟩
  obtain ⟨_,rfl⟩ := (Set.ext_iff.mp e y).mpr (k.mem_open U m)
  exact ⟨_,_,hg.ft.comp hf.ft,⟨_,rfl⟩,n⟩

private theorem const_aux {M : Type} [AddCommGroup M] [Module.Finite ℤ M]
    (S : ℕ → X.Pt → Submodule ℤ M) (mono : Monotone S)
    (U : ℕ → M → X.scm.Opens) (mem : ∀ n t y, y.top ∈ U n t ↔ t ∈ S n y)
    (x : X.Pt) : ∃ (s : Set X.Pt) (n : ℕ), Patch s ∧ x ∈ s ∧ ∀ y ∈ s, ∀ m, S m y ≤ S n y := by
  obtain ⟨n,-,k⟩ := exists_maximalFor_of_wellFoundedGT (fun _ => True)
    (fun n => S n x) ⟨0,trivial⟩
  have max (m) : S m x ≤ S n x :=
    le_trans (show S m x ≤ S (n ⊔ m) x from mono le_sup_right x)
      (k trivial (mono le_sup_left x))
  -- And values at x persist on a neighborhood, by finite generation.
  obtain ⟨g,r⟩ := IsNoetherian.noetherian (S n x)
  let V : X.scm.Opens := ⟨⋂ i : g, (U n i : Set X.scm), isOpen_iInter_of_finite fun i => (U n i).isOpen⟩
  let W : X.scm.Opens := ⟨(closure {x.top})ᶜ, isClosed_closure.isOpen_compl⟩
  refine ⟨_,n,(Patch.opens V).inter (Patch.opens W).compl, ⟨?_, fun h => h (subset_closure rfl)⟩,?_⟩
  · apply Set.mem_iInter.mpr
    intro i
    exact (mem n i x).mpr (r ▸ Submodule.subset_span i.2)
  · rintro y ⟨hv,hw⟩ m
    have e : S n x ≤ S n y := by
      rw [← r, Submodule.span_le]
      exact fun i hi => (mem n i y).mp (Set.mem_iInter.mp hv ⟨i,hi⟩)
    have s : x.top ⤳ y.top := specializes_iff_mem_closure.mpr (not_not.mp hw)
    refine le_trans ?_ ((max m).trans e)
    exact fun t h => (mem m t x).mp (s.mem_open (U m t).isOpen ((mem m t y).mpr h))

variable (X) in
/-- Constant finite-generated boxes are noetherian. -/
protected theorem const (M : DG) [Module.Finite ℤ M] (b : M.BddBelow) :
    Noeth (const X M b) := by
  apply of_chain_loc
  intro F mono x
  -- Additive subgroups at x are noetherian.
  let S (n : ℕ) (y : X.Pt) : Submodule ℤ M := AddSubgroup.toIntSubmodule
    (F n y).toAddSubgroup
  have hh (m : ℕ) (t : M) : ∃ U : X.scm.Opens, ∀ y, y.top ∈ U ↔ t ∈ S m y := by
    have e := (F m).locus (f := 𝟙 X) (s := fun _ => t) (Box.const.gl b (𝟙 X) t)
    exact ⟨_,e⟩
  choose U mem using hh
  exact const_aux S (fun _ _ h y => mono h y) U mem x

variable (X) in
protected theorem constant (T : Type) [AddCommGroup T] [Module.Finite ℤ T] :
    Noeth (constant X T) :=
  have : Module.Finite ℤ (DG.single T) := inferInstanceAs (Module.Finite ℤ T)
  Noeth.const X (DG.single T) _

end Box.Noeth

variable {f : Y ⟶ X}

/-- Given finitely many points over z, lift to simultaneous sections
over a pointed finite-type test, by taking fiber products. -/
theorem Ft.simultaneous (hf : Ft f) (g : Z ⟶ X) (z : Z.Pt)
    (S : Finset Y.Pt) (h : ∀ y ∈ S, f y = g z) :
    ∃ (W : Land) (j : W ⟶ Z) (w : W.Pt), Ft j ∧ (FinMap f → FinMap j) ∧ j w = z ∧
      ∀ y ∈ S, ∃ k : W ⟶ Y, k ≫ f = j ≫ g ∧ k w = y := by
  classical
  induction S using Finset.induction with
  | empty => exact ⟨_,𝟙 _,z,.id _,(fun _ => .id _),rfl,by simp⟩
  | insert a S _ ih =>
    obtain ⟨W,j,w,hj,tj,rfl,r⟩ := ih (fun y hy => h y (Finset.mem_insert_of_mem hy))
    obtain ⟨P,b,c,hp⟩ := hf.pb (j ≫ g)
    obtain ⟨p,rfl,rfl⟩ := hp.exists_pt a w (h a (Finset.mem_insert_self ..))
    refine ⟨_,_,p,(hf.bc hp).comp hj,(fun t => (t.bc hp).comp (tj t)),rfl,fun y hy => ?_⟩
    rcases Finset.mem_insert.mp hy with rfl|h
    · exact ⟨_,hp.w,rfl⟩
    · obtain ⟨k,e,rfl⟩ := r y h
      exact ⟨c ≫ k,congrArg (c ≫ ·) e,rfl⟩

private theorem missing (hf : Ft f) (g : Z ⟶ X)
    {I : Type} [Finite I] (k : I → (Z ⟶ Y)) (e : ∀ i, k i ≫ f = g) :
    Patch {z : Z.Pt | ∀ y, f y = g z → ∃ i, k i z = y} := by
  obtain ⟨P,a,b,hp⟩ := hf.pb g
  choose l la lb using fun i => hp.exists_lift (k i) (𝟙 _) (e i)
  have t (i) : Ft (l i) :=
    Ft.of_comp (c := b) (by rw [lb]; exact .id _)
  suffices {z | ∀ y, f y = g z → ∃ i, k i z = y} =
      (b '' (⋃ i, Set.range (l i))ᶜ)ᶜ by
    rw [this]
    exact ((Patch.iUnion (fun i => .range (t i))).compl.image (hf.bc hp)).compl
  ext z
  constructor
  · rintro h ⟨p,m,rfl⟩
    obtain ⟨i,e⟩ := h (a p) (hp.apply _)
    refine m (Set.mem_iUnion.mpr ⟨i,b p,hp.pt_ext ?_ ?_⟩)
    · rwa [← comp_apply, la]
    · rw [← comp_apply, lb, id_apply]
  · intro h y ey
    obtain ⟨p,rfl,rfl⟩ := hp.exists_pt y z ey
    obtain ⟨i,z,rfl⟩ := Set.mem_iUnion.mp
      (not_not.mp (fun m => h ⟨_,m,rfl⟩) : p ∈ ⋃ i, Set.range (l i))
    exact ⟨i, by rw [← comp_apply (l i) b,lb,id_apply, ← comp_apply (l i) a,la]⟩

/-- Enumerate all lifts, uniformly over a pointed finite-type test,
if the geometric fiber at the given point is finite. -/
theorem Ft.enumerate (hf : Ft f) (g : Z ⟶ X) (z : Z.Pt)
    (h : {y | f y = g z}.Finite) :
    ∃ (W : Land) (j : W ⟶ Z), Ft j ∧ z ∈ Set.range j ∧
      ∃ (I : Type) (_ : Finite I) (k : I → (W ⟶ Y)),
        (∀ i, k i ≫ f = j ≫ g) ∧
        ∀ w y, f y = g (j w) → ∃ i, k i w = y := by
  obtain ⟨W,j,w,hj,-,rfl,r⟩ := hf.simultaneous g z h.toFinset (fun y hy => h.mem_toFinset.mp hy)
  choose k e a using fun i : h.toFinset => r i i.2
  obtain ⟨_,b,p,hb,rfl,l⟩ := (missing hf _ k e).refine (x := w)
    (fun _ hy => ⟨_,a ⟨_,h.mem_toFinset.mpr hy⟩⟩)
  exact ⟨_,_,hb.ft.comp hj,⟨p,rfl⟩,_,inferInstance,fun i => b ≫ k i,
    fun i => congrArg (b ≫ ·) (e i),fun w => l ⟨w,rfl⟩⟩

namespace Box

variable {A : Box Y} {B : Box X}

private theorem horz (u : A.raw (pull f B)) (k : Z ⟶ Y) {g : Z ⟶ X}
    (w : k ≫ f = g) :
    ∃ v : (pull k A).raw (pull g B), ∀ z (e : f (k z) = g z) t,
      B.castStalk e (u (k z) t) = v z t := by
  subst g
  exact ⟨rp k u, fun _ _ _ => rfl⟩

private theorem horz' (u : (pull f B).raw A) (k : Z ⟶ Y) {g : Z ⟶ X}
    (w : k ≫ f = g) :
    ∃ v : (pull g B).raw (pull k A), ∀ z (e : f (k z) = g z) t,
      u (k z) (B.castStalk e.symm t) = v z t := by
  subst g
  exact ⟨rp k u, fun _ _ _ => rfl⟩

/-- Finite-fiber generation criterion, universally over X. -/
theorem Noeth.by_fiber_gen (hf : Ft f) (q : LQF f)
    (u : A.raw (pull f B))
    (n : ∀ ⦃W⦄ (k : W ⟶ Y), Noeth (pull k A))
    (gen : ∀ x (S : AddSubgroup (B.stalk x)),
      (∀ y (e : f y = x) t, B.castStalk e (u y t) ∈ S) → ∀ t, t ∈ S)
    (g : Z ⟶ X) : Noeth (pull g B) := by
  apply of_probe
  intro z
  obtain ⟨W,j,hj,m,I,_,k,e,l⟩ := hf.enumerate g z (hf.qf_iff.mp q _)
  refine ⟨W,j,hj,m,?_⟩
  choose v ev using fun i => horz u (k i) (e i)
  apply of_joint_gen v (fun i => n (k i))
  intro w S h
  refine gen _ S (fun y ey t => ?_)
  obtain ⟨i,rfl⟩ := l w y ey
  rw [ev i w ey]
  exact h i t

theorem Noeth.by_fiber_sep (hf : Ft f) (q : LQF f)
    (u : (pull f B).raw A)
    (n : ∀ ⦃W⦄ (k : W ⟶ Y), Noeth (pull k A))
    (sep : ∀ x (t : B.stalk x), (∀ y (e : f y = x), u y (B.castStalk e.symm t) = 0) → t = 0)
    (g : Z ⟶ X) : Noeth (pull g B) := by
  apply of_probe
  intro z
  obtain ⟨W,j,hj,m,I,_,k,e,l⟩ := hf.enumerate g z (hf.qf_iff.mp q _)
  refine ⟨W,j,hj,m,?_⟩
  choose v ev using fun i => horz' u (k i) (e i)
  apply of_joint_sep v (fun i => n (k i))
  intro w t h
  refine sep _ t (fun y ey => ?_)
  obtain ⟨i,rfl⟩ := l w y ey
  rw [ev i w ey]
  exact h i

end Box
end BSD.Moon

end OAI.NumberTheory.BirchSwinnertonDyer
