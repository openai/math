module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.MatrixKernel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.Splice
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.Reindex

/-!
# Finite kernel characterization and existence of the modification
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.SharedCat _root_.CategoryTheory CategoryTheory CategoryTheory.Limits Function
open scoped BSD.SharedCat.Cut

namespace BSD.P3.Patch

universe u v w z
open Space
variable {C : Type} [Preorder C]
variable {T : Type} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {I : Type}

open BSD.P2
variable {P : Type*} [Category* P] [Preadditive P] {N : Net I T}
variable {F G H : T ⥤ C ⥤ Obj P}
variable {u : Skylight N F} {v : Skylight N G} {w : Skylight N H}
variable {s : Type} [Fintype s] [DecidableEq s]
variable {B : Grid I N.P s}
variable {k l : I → ℕ} {M : I → Matrix s s N.P.A}
variable [Finite I]

section
variable {A : Obj P} {X : s → Obj P} {t : Type} [Finite t] {Y : t → Obj P}
variable {f : ∀ i, A ⟶ X i} {R : ∀ j i, X i ⟶ Y j}

omit [DecidableEq s] in
theorem MatrixKernel.of_eval
    (h : ∀ r, MatrixKernel (fun i => (Obj.eval r).map (f i))
      (fun j i => (Obj.eval r).map (R j i))) :
    MatrixKernel f R := by
  refine of_maps Obj.eval ?_ ?_ h
  · intro a b g g' w; ext r : 3; exact w r
  · intro a b g w
    have := (mono_iff_eval g).mpr (fun _ => inferInstance)
    have := (epi_iff_eval g).mpr (fun _ => inferInstance)
    exact isIso_of_mono_of_epi _

end

omit [Finite I] in
/-- A choice of integral witnesses for clearing the inverse grid. -/
def Grid.Probe {Q : Period} (B : Grid I Q s) (l : I → ℕ) (M : I → Matrix s s Q.A) : Prop :=
  ∀ i, (M i).map Q.incl = (Q.incl Q.z ^ l i) • ((B i)⁻¹).val

omit [Finite I] in
theorem Grid.probe {Q : Period} (B : Grid I Q s) : ∃ l M, B.Probe l M := by
  obtain ⟨l,hl⟩ := Grid.clear B⁻¹
  exact ⟨l, fun i => (hl i).integral, fun i => (hl i).map_integral⟩

/-- Constraint map for the splice kernel: project to level n, then act by x. -/
def Skylight.require (u : Skylight N F) (i) (n : ℕ) (x : N.P.A) : F ⟶ QSlot F [n • N.c i] :=
  QSlot.π F [n • N.c i] ≫ towerLevel n (u.op i x)

/-- Matrix of constraints for the splice kernel: the row (i,a) is the a-th row
of the i-th matrix, interpreted as constraints at level kᵢ+lᵢ on the i-th window. -/
def Skylight.constraints (u : Skylight N F) (k l : I → ℕ) (M : I → Matrix s s N.P.A)
    (j : I × s) (b : s) : F ⟶ QSlot F [(k j.1 + l j.1) • N.c j.1] :=
  u.require j.1 _ (M j.1 j.2 b)

section
variable (u) (hk : B.Clears k) (hm : B.Probe l M) (r : Obj P ⥤ AddCommGrpCat.{z})
variable [PreservesFiniteLimits r] [PreservesFiniteColimits r] [r.Additive]
include hm

omit [Finite I] in
theorem pass_constraints (x : (test F r).arr s) :
    (∀ i, (u.test r).Pass hk i x) ↔
      ∀ j, ∑ b, testNat (u.constraints k l M j b) r (proj b x) = 0 := by
  rw [Prod.forall]
  refine forall_congr' fun i => ?_
  rw [Win.pass_iff _ _ _ (hm i)]
  let y := action (((u.test r).w i).atN (k i + l i)) (M i)
    (((test F r).π [(k i + l i) • N.c i]).arr s x)
  change y = 0 ↔ _
  have e (a) : testSlot F r [(k i + l i) • N.c i] (proj a y) =
      ∑ b, testNat (u.constraints k l M (i,a) b) r (proj b x) := by
    simp [y, proj_action, Skylight.test_w, testWAct_atN, testSlot_end, testSlot_π,
      Skylight.constraints, Skylight.require, testNat_comp]
  refine ⟨fun h a => by rw [← e, h, map_zero, map_zero], fun h =>
    pi_ext fun a => (bijective_testSlot ..).1 ?_⟩
  rw [e, h, map_zero, map_zero]

variable (f : s → Sat G F (N.cost k))
include hk

theorem patch_iff_constraints :
    IsPatch (u.test r) B k (testCol f r) ↔
      ∀ d c, MatrixKernel (fun b => r.map (((f b).app d _ le_rfl).app c))
        (fun j b => r.map (((u.constraints k l M j b).app (d + N.cost k)).app c)) := by
  constructor
  · intro p d c
    refine .of_elem ?_ ?_ ?_
    · intro x y h
      refine testWrite_injective G r d c (p.injective (pi_ext fun b => ?_))
      rw [proj_testCol, proj_testCol, testMap_write _ _ rfl, testMap_write _ _ rfl, h]
    · intro x j
      have w := (pass_constraints u hk hm r _).mp (fun i => p.pass i (testWrite G r d c x)) j
      simpa [testRead_map _ _ (show d + (N.cost k).val = _ from rfl)] using
        congrArg (testRead _ r (d + N.cost k) c) w
    · intro x h
      let y : (test F r).arr s := piMk _ fun b => testWrite F r (d + N.cost k) c (x b)
      have hy : y ∈ Set.range (testCol f r) :=
        (p.range _).mpr ((pass_constraints u hk hm r _).mpr (by
          simp [y, ← map_sum, h]))
      obtain ⟨z,hz⟩ := hy
      refine ⟨testRead G r d c z, fun b => ?_⟩
      rw [← testRead_map (f b) z rfl c, ← proj_testCol, hz]
      exact testRead_write ..
  · intro h
    refine ⟨hk, degree_testCol .., ?_, ?_⟩
    · intro x y e
      refine test_ext fun d c => (h d c).ext_elem fun b => ?_
      rw [← testRead_map (f b) x rfl, ← testRead_map (f b) y rfl, ← proj_testCol, e]
      rfl
    · intro x
      rw [pass_constraints u hk hm]
      constructor
      · rintro ⟨x,rfl⟩ j
        refine test_ext_add (N.cost k).val fun d c => ?_
        simpa [testRead_map _ _ (show d + (N.cost k).val = _ from rfl)] using
          (h d c).zero_elem (testRead G r d c x) j
      · intro w
        choose y hy using fun d c => (h d c).lift_elem
          (fun b => testRead F r (d + N.cost k) c (proj b x))
          (fun j => by simpa using congrArg (testRead _ r (d + N.cost k) c) (w j))
        refine ⟨testPack G r y, pi_ext fun b => test_ext_add (N.cost k).val fun d c => ?_⟩
        rw [proj_testCol, testRead_map _ _ rfl, testRead_pack]
        exact hy d c b

theorem patch_constraints
    (h : ∀ d, MatrixKernel (fun b => (f b).app d _ le_rfl)
      (fun j b => (u.constraints k l M j b).app (d + N.cost k))) :
    IsPatch (u.test r) B k (testCol f r) :=
  (patch_iff_constraints u hk hm r f).mpr fun d c => ((h d).app c).map r

omit hk in
theorem constraints_of_patch
    (h : ∀ t, IsPatch (u.eval t) B k (testCol f (Obj.eval t)))
    {d e} (he : d + (N.cost k).val = e) :
    MatrixKernel (fun b => (f b).app d e he.le)
      (fun j b => (u.constraints k l M j b).app e) := by
  subst e
  exact .of_app fun c => .of_eval fun t =>
    (patch_iff_constraints u (h t).clears hm (Obj.eval t) f).mp (h t) d c

end

/-- Assemble the literal finite kernel in the sheaf category. -/
theorem exists_patch (u : Skylight N F) (hk : B.Clears k) :
    ∃ (G : T ⥤ C ⥤ Obj P) (f : s → Sat G F (N.cost k)),
      ∀ t, IsPatch (u.eval t) B k (testCol f (Obj.eval t)) := by
  obtain ⟨l,M,hm⟩ := B.probe
  obtain ⟨G,g,hg⟩ := MatrixKernel.exists_matrixKernel (fun j b =>
    Functor.whiskerLeft (Sat.translate (N.cost k).val) (u.constraints k l M j b))
  refine ⟨G, fun b => Sat.ofAsNat (g b), fun t =>
    patch_constraints u hk hm _ _ (fun d => ?_)⟩
  change MatrixKernel (fun b => (Sat.ofAsNat (g b)).asNat.app d) _
  simp only [Sat.asNat_ofAsNat]
  exact hg.app d

namespace Splice

variable (η : Splice u v B)

/-- At any twist, the étale column is precisely the kernel of the finite
matrix of window constraints. -/
theorem kernel (hk : B.Clears k) (hm : B.Probe l M)
    {d e} (he : d + (N.cost k).val = e) :
    MatrixKernel (fun b => (η.out k hk b).app d e he.le)
      (fun j b => (u.constraints k l M j b).app e) :=
  constraints_of_patch u hm _ (η.patch k hk) he

theorem test_patch (hk : B.Clears k) (r : Obj P ⥤ AddCommGrpCat)
    [PreservesFiniteLimits r] [PreservesFiniteColimits r] [r.Additive] :
    IsPatch (u.test r) B k (η.testOut k hk r) := by
  obtain ⟨l,M,hm⟩ := B.probe
  exact patch_constraints u hk hm r _ (fun _ => η.kernel hk hm rfl)

end Splice
end BSD.P3.Patch

namespace BSD.P3.Patch

open BSD.P2 Space
variable {C : Type} [Preorder C]
variable {T : Type} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {I : Type}
variable {U : Type} [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
variable (τ : TMap T U)

section

variable {D : Type*} [Category* D] [Abelian D]
variable (F : U ⥤ D) (a : Cut T)

/-- Reindexing iso for a level slot. -/
def levelReindex (n : ℕ) :
    QSlot (τ.functor ⋙ F) [n • a] ≅ τ.functor ⋙ QSlot F [n • τ.cut a] :=
  QSlot.reindex F [n • a] τ ≪≫ eqToIso (by simp)

@[reassoc] theorem π_levelReindex (n) :
    QSlot.π _ _ ≫ (levelReindex τ F a n).hom =
      Functor.whiskerLeft τ.functor (QSlot.π F _) := by
  rw [levelReindex, Iso.trans_hom, QSlot.π_reindex_hom_assoc]
  suffices ∀ ps, ∀ h : ps = [n • τ.cut a],
      τ.functor.whiskerLeft (QSlot.π F ps) ≫ eqToHom (by rw [h]) =
        τ.functor.whiskerLeft (QSlot.π F [n • τ.cut a]) from this _ (by simp)
  rintro _ rfl; simp

@[reassoc] theorem levelReindex_pull (f : TowerEnd F [τ.cut a]) (n) :
    TowerEnd.atLevel n (TowerEnd.pull τ F [a] f) ≫ (levelReindex τ F a n).hom =
      (levelReindex τ F a n).hom ≫ Functor.whiskerLeft τ.functor (TowerEnd.atLevel n f) := by
  rw [levelReindex, Iso.trans_hom, Category.assoc]
  erw [TowerEnd.pull_hom_assoc τ (qs := [n • a]) f (TowerEnd.liveLevel τ F [a] n)]
  congr 1
  suffices ∀ ps hp, ∀ h : ps = QSlot.level [τ.cut a] n,
      τ.functor.whiskerLeft (TowerEnd.slot ps hp f) ≫ eqToHom (by rw [h]) =
        eqToHom (by rw [h]) ≫ τ.functor.whiskerLeft (TowerEnd.atLevel n f) from
    this _ _ (QSlot.map_level τ [a] n)
  rintro _ _ rfl; simp [TowerEnd.atLevel]

end

variable {P : Type*} [Category* P] [Preadditive P] (N : Net I T)
variable {s : Type} [Fintype s] [DecidableEq s]
variable {F G : U ⥤ C ⥤ Obj P} {u : Skylight (N.push τ) F} {v : Skylight (N.push τ) G}

theorem Skylight.require_pull (u : Skylight (N.push τ) F) (i n x) :
    (pull τ N u).require i n x ≫ (levelReindex τ F (N.c i) n).hom =
      Functor.whiskerLeft τ.functor (u.require i n x) := by
  rw [require, require, Category.assoc, op_pull]
  exact (congrArg (fun g => QSlot.π _ [n • N.c i] ≫ g)
    (levelReindex_pull τ F (N.c i) (u.op i x) n)).trans (π_levelReindex_assoc τ F (N.c i) n _)

theorem Skylight.require_pull_app (u : Skylight (N.push τ) F) (i n x d) :
    ((pull τ N u).require i n x).app d ≫ (levelReindex τ F (N.c i) n).hom.app d =
      (u.require i n x).app (τ d) :=
  congrArg (fun f => f.app d) (u.require_pull τ N i n x)

variable [Finite I] {B : Grid I N.P s}

theorem Splice.patchAffine (η : Splice u v B) (k) (hk : B.Clears k) (r) :
    IsPatch ((Skylight.pull τ N u).eval r) B k
      (testCol (fun a => (η.out k hk a).reindex (e := (N.cost k).val) τ.functor
        (fun x => (N.add_cost τ k x).ge)) (Obj.eval r)) := by
  obtain ⟨l,M,hm⟩ := B.probe
  apply patch_constraints _ hk hm
  intro d
  exact (η.kernel hk hm (N.add_cost τ k d).symm).of_iso
    (fun j => (levelReindex τ F (N.c j.1) _).app _) (fun _ _ => u.require_pull_app τ N ..)

end BSD.P3.Patch

end OAI.NumberTheory.BirchSwinnertonDyer
