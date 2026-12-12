import OAI.Geometry.Skein.Lee.GluingColorings

/-!
Relabeling, juxtaposition and contraction act on matrices indexed by tangle colorings. Separating
open strands from closed loops gives bounds on the filtration of nonzero entries.
-/

namespace OAI.Geometry.Skein.Lee.Complexes.Matching

open Function Fintype Equiv ColoringSystem
open scoped Matrix BigOperators
open Classical VerticalComposition Sum Finset
noncomputable section
variable {A B : Type} {M N : Matching A B}

private abbrev diagonalProjection (a : A⊕ (M.Interior ⊕ M.Interior)) : A⊕ M.Interior :=
  Sum.elim inl (inr∘ Sum.elim _root_.id _root_.id) a

private lemma surjective_diagonalProjection : Surjective (diagonalProjection (A:=A) (M:=M)) := by rintro (x|x); exacts [⟨inl x,rfl⟩,⟨inr (inl x),rfl⟩]

variable (t : A≃ B) (v : M.strands = sumCongr t (Equiv.refl _))
include v
private def diagonalCoordinates : (pairSystem M M).Coordinates (A⊕ (M.Interior⊕ M.Interior)) := by
  let f (X) (p : (A⊕ (M.Interior⊕ M.Interior))→ X) : CompatiblePair M M X :=
    ⟨middleColoring t v (p∘inl) (p∘inr∘inl), middleColoring t v (p∘inl) (p∘inr∘inr), rfl, rfl⟩
  refine ⟨fun T => Equiv.ofBijective (f T) ⟨fun a b e => ?_, ?_⟩, fun f s => rfl⟩
  · apply funext; intro i; rcases i with a|(c|c)
    exact congrFun (congrArg (Coloring.L ∘ CompatiblePair.source) e) a
    exact congrFun (congrArg (Coloring.inside ∘ CompatiblePair.source) e) c
    exact congrFun (congrArg (Coloring.inside ∘ CompatiblePair.target) e) c
  rintro ⟨i, j, e, h⟩
  obtain ⟨⟨p, s⟩, rfl⟩ := (splitColoringEquiv t v).surjective i
  obtain ⟨⟨q, s'⟩, rfl⟩ := (splitColoringEquiv t v).surjective j
  change p = q at e; subst q; exact ⟨Sum.elim p (Sum.elim s s'), rfl⟩

private lemma eq_iff_left_inside {U} {j k : Coloring M U} :
    j = k ↔ j.L = k.L ∧ j.inside = k.inside :=
  (splitColoringEquiv t v).symm.injective.eq_iff.symm.trans ⟨Prod.mk.inj,
      fun ⟨a, b⟩ => congrArg₂ Prod.mk a b⟩

variable [Fintype A] [Finite B]
variable [DecidableEq M.State]

omit [Fintype A] [Finite B] [DecidableEq M.State] in
private lemma mem_range_diagonal (b : Colors (A⊕ (M.Interior⊕ M.Interior))) :
    b ∈ Set.range (induceColoring (diagonalProjection (M := M)) (fun _ => Equiv.refl _)) ↔
    ((diagonalCoordinates t v).equiv Bool b).target =
      ((diagonalCoordinates t v).equiv Bool b).source := by
  rw [eq_iff_left_inside t v]
  change _ ↔ b∘Sum.inl = b∘Sum.inl ∧ b∘inr∘inr = b∘inr∘inl
  rw [and_iff_right rfl]
  constructor
  · rintro ⟨x, rfl⟩; rfl
  intro i; refine ⟨Sum.elim (b∘inl) (b∘inr∘inl), funext ?_⟩; rintro (x|(k|k)); exacts [rfl,rfl,(congrFun i k).symm]

omit [Finite B] in
private lemma squareId : (diagonalCoordinates t v).pull (normalizedEntry (1 : StateMatrix M M)) =
    ((2 : ℂ)^(Fintype.card A+Fintype.card M.Interior))⁻¹ • canonicalAmplitude
      (diagonalProjection (M := M)) (fun _ => Equiv.refl _) := by
  ext b
  by_cases e : b ∈ Set.range (induceColoring (diagonalProjection (M := M)) (fun _ => Equiv.refl _))
  · have h := (mem_range_diagonal t v b).mp e
    obtain ⟨x, rfl⟩ := e
    simp only [Coordinates.pull, normalizedEntry, Matrix.one_apply, ite_eq_left h, Pi.smul_apply,
        smul_eq_mul, canonicalAmplitude_apply surjective_diagonalProjection, Fintype.prod_sum_type]
    let f := x∘inl; let g := x∘inr; change 1/boundaryFactor f = _ *((boundaryFactor f*(boundaryFactor g*boundaryFactor g))*((∏ i, sign (f i))*(∏ i, sign (g i))))

    have hi (K : Type) [Fintype K] (f:Colors K) : boundaryFactor f*boundaryFactor f*(∏ i,sign (f i))=2^Fintype.card K := by unfold boundaryFactor; rw [← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]; simp only [leeRoot_sq,mul_assoc,sign_sq,mul_one]; simp
    field_simp
    simpa [pow_two, pow_add, mul_left_comm, mul_assoc, mul_comm] using congrArg₂ (·*·) (hi _ f).symm
      (hi _ g).symm
  simp only [Coordinates.pull, normalizedEntry, Matrix.one_apply,
      ite_eq_right (mt (mem_range_diagonal t v b).mpr e), zero_div, Pi.smul_apply,
      canonicalAmplitude_supported b e, smul_zero]

omit [Finite B] in
private lemma identity_supported : (1 : StateMatrix M M) ∈ filteredMaps M M 0 := by
  classical
  apply mem_filteredMaps_iff.mpr; constructor
  · intro a b m; rw [Matrix.one_apply]; exact ite_eq_right (fun (g : b = a) => m (g.symm ▸ SameEnds.refl a))
  rw [knownFiltration (diagonalCoordinates t v)]; apply ((diagonalCoordinates t v).filtration_eq_pullback).mpr; rw [squareId]
  apply Submodule.smul_mem
  convert canonicalAmplitude_mem_filtration (A := A⊕ (M.Interior⊕ M.Interior)) (surjective_diagonalProjection (M := M)) (b := fun _ => Equiv.refl _) using 1; congr 1; simp; ring

omit v in
lemma identity_filtered : (1 : StateMatrix M M) ∈ filteredMaps M M 0 := by
  classical obtain ⟨P, ⟨e, v⟩, ⟨x⟩⟩ := exists_split M
  convert x.pullback_filtered x (identity_supported e v) using 1
  ext i j; let e : M.State ≃ P.State := x.val; change _ = (1 : StateMatrix P P) (e i) (e j); simp [Matrix.one_apply, e.injective.eq_iff]

end

end OAI.Geometry.Skein.Lee.Complexes.Matching

namespace OAI.Geometry.Skein.Lee.Complexes.Matching

open ColoringSystem Equiv Function Sum Fintype Classical
open scoped BigOperators Matrix
noncomputable section
variable {A B A' B' : Type}

structure BoundaryReindex (M : Matching A B) (N : Matching A' B') (a : A ≃ A') (b : B≃B') where
  key : M.coloringSystem.NaturalEquiv N.coloringSystem
  left_eq {U} (s : M.Coloring U) (i) : (key.equiv U s).L (a i) = s.L i
  right_eq {U} (s : M.Coloring U) (i) : (key.equiv U s).R (b i) = s.R i

namespace BoundaryReindex
variable {M D : Matching A B} {N F : Matching A' B'} {a : A ≃ A'} {b : B≃ B'}
  (f : BoundaryReindex M N a b) (g : BoundaryReindex D F a b)

abbrev colorEquiv (U : Type) := (f.key.equiv U : M.Coloring U ≃ N.Coloring U)

def symm : BoundaryReindex N M a.symm b.symm := {
  key := f.key.symm
  left_eq := by intro U s i; obtain ⟨r,rfl⟩ := (f.key.equiv U).surjective s; obtain ⟨i,rfl⟩ := a.surjective i; change ((f.colorEquiv U).symm ((f.colorEquiv U) r)).L (a.symm (a i)) = _; rw [symm_apply_apply,a.symm_apply_apply];exact (f.left_eq r i).symm
  right_eq := by intro U s i; obtain ⟨r,rfl⟩ := (f.key.equiv U).surjective s; obtain ⟨i,rfl⟩ := b.surjective i; change ((f.colorEquiv U).symm ((f.colorEquiv U) r)).R (b.symm (b i)) = _; rw [symm_apply_apply,b.symm_apply_apply];exact (f.right_eq r i).symm }

lemma sameEnds_iff {U} {x : M.Coloring U} {y} (h : SameEnds x y) :
    SameEnds (f.colorEquiv _ x) (g.colorEquiv _ y) where
  left := a.surjective.injective_comp_right <| funext fun i=> (f.left_eq _ i).trans ((congrFun h.1 i).trans (g.left_eq _ i).symm)
  right := b.surjective.injective_comp_right <| funext fun i=> (f.right_eq _ i).trans ((congrFun h.2 i).trans (g.right_eq _ i).symm)

def pairEquiv : NaturalEquiv (pairSystem M D) (pairSystem N F) :=
 let P {A B C D M D' N F U} {a : A≃ C} {b : B≃D} (f : BoundaryReindex M N a b)
     (g : BoundaryReindex D' F a b) (w : CompatiblePair M D' U) :
     CompatiblePair N F U :=
   ⟨f.key.equiv _ w.source, g.key.equiv _ w.target, (f.sameEnds_iff g ⟨w.left_eq, w.right_eq⟩).1,
       (f.sameEnds_iff g ⟨w.left_eq, w.right_eq⟩).2⟩
 ⟨fun _ => ⟨P f g, P f.symm g.symm, fun x => CompatiblePair.ext_of_eq
       ((f.key.equiv _).symm_apply_apply x.source) ((g.key.equiv _).symm_apply_apply x.target),
       fun x => CompatiblePair.ext_of_eq ((f.key.equiv _).apply_symm_apply x.source)
       ((g.key.equiv _).apply_symm_apply x.target)⟩,
   fun k d => CompatiblePair.ext_of_eq (f.key.natural k d.source) (g.key.natural k d.target)⟩

def pullback (x : StateMatrix N F) : StateMatrix M D :=
  Matrix.of fun b a => x (g.key.equiv _ b) (f.key.equiv _ a)

lemma pullback_supported {x} (h : x ∈ supportedMaps N F) :
    BoundaryReindex.pullback f g x ∈ supportedMaps M D :=
  fun a b t => h _ _ fun i => t (show SameEnds _ _ from
   (g.key.equiv _).symm_apply_apply b ▸ (f.key.equiv _).symm_apply_apply a ▸ show SameEnds ((f.key.equiv _).symm ((f.key.equiv _) a)) ((g.key.equiv _).symm ((g.key.equiv _) b)) from f.symm.sameEnds_iff g.symm i)

variable [Fintype A] [Fintype A'] [Finite B] [Finite B']

omit [Finite B] [Finite B'] in
private lemma boundaryFactor_reindex (d : M.State) : boundaryFactor ((f.colorEquiv Bool d).L)=boundaryFactor d.L := Eq.symm <| Eq.trans
 (show boundaryFactor d.L = ∏ i, leeRoot ((f.colorEquiv Bool d).L (a i)) from Finset.prod_congr rfl
     fun _ _ => congrArg leeRoot (f.left_eq d _).symm)
 (a.prod_comp fun i => leeRoot ((f.colorEquiv Bool d).L i))

omit [Finite B'] in
lemma pullback_filtered {x : StateMatrix N F} {q} (h : x ∈ filteredMaps N F q) :
    BoundaryReindex.pullback f g x ∈ filteredMaps M D q := by
  rw [mem_filteredMaps_iff] at h ⊢; refine ⟨pullback_supported f g h.1, ?_⟩
  rw [Fintype.card_congr a, show normalizedEntry (BoundaryReindex.pullback f g x) =
      normalizedEntry x ∘ (f.pairEquiv g).equiv Bool from funext fun d => (show _/boundaryFactor
        d.source.L = x (g.colorEquiv _ d.target) (f.colorEquiv _ d.source) / boundaryFactor
        (f.colorEquiv Bool d.source).L from congrArg (_/·)
        (f.boundaryFactor_reindex d.source).symm)]
  exact (mem_filtration_iff (f.pairEquiv g) _ (orbitCoordinates M D)).mp h.2

end BoundaryReindex
variable (M : Matching A B) (a : A ≃ A') (b : B≃B')

def rename : Matching A' B' :=
  ⟨M.Interior, (sumCongr a.symm (Equiv.refl _)).trans (M.strands.trans (sumCongr b (Equiv.refl _)))⟩

lemma rename_apply (i) :
    (M.rename a b).strands (sumCongr a (Equiv.refl M.Interior) i) =
      sumCongr b (Equiv.refl M.Interior) (M.strands i) := by
  let e := sumCongr a (Equiv.refl M.Interior)
  change sumCongr b (Equiv.refl M.Interior) (M.strands (e.symm (e i))) = _
  rw [e.symm_apply_apply]

private lemma reindex_sumElim {X Y Z C : Type} (s : X→ C) (k : Y→C) (a : X≃Z) (i) :
    Sum.elim (s∘ a.symm) k (sumCongr a (Equiv.refl Y) i) = Sum.elim s k i := by
  cases i<;> simp

def renameColoring {U} (s : M.Coloring U) : (rename M a b).Coloring U where
  L := s.L ∘ a.symm
  R := s.R ∘ b.symm
  inside := s.inside
  agrees i := by
    obtain ⟨i, rfl⟩ := (sumCongr a (Equiv.refl M.Interior)).surjective i
    rw [rename_apply]; exact (reindex_sumElim ..).trans ((s.agrees _).trans (reindex_sumElim ..).symm)

def unrenameColoring {U} (s : (rename M a b).Coloring U) : M.Coloring U where
  L := s.L ∘ a
  R := s.R ∘ b
  inside := s.inside
  agrees i := by
    have e (u : A⊕ M.Interior) : Sum.elim (s.L ∘ a) s.inside u = Sum.elim s.L s.inside (sumCongr a (Equiv.refl M.Interior) u) := by cases u<;>rfl
    have j (u : B⊕ M.Interior) : Sum.elim (s.R ∘ b) s.inside u = Sum.elim s.R s.inside (sumCongr b (Equiv.refl M.Interior) u) := by cases u<;>rfl
    exact (e _).trans ((s.agrees _).trans ((congrArg _ (M.rename_apply a b i)).trans (j _).symm))

def renameEquiv : M.BoundaryReindex (rename M a b) a b :=
  { key := ⟨fun _ => ⟨renameColoring M a b, unrenameColoring M a b,
      fun s => Coloring.ext_of_eq (fun i => congrArg s.L (a.symm_apply_apply i))
        (fun i => congrArg s.R (b.symm_apply_apply i)) (fun _ => rfl),
      fun s => Coloring.ext_of_eq (fun i => congrArg s.L (a.apply_symm_apply i)) (fun i => congrArg s.R (b.apply_symm_apply i)) (fun _ => rfl) ⟩,
          fun _ _ => rfl⟩
    left_eq := fun _ s => congrArg _ (a.symm_apply_apply s)
    right_eq := fun _ s => congrArg _ (b.symm_apply_apply s)}

end

end OAI.Geometry.Skein.Lee.Complexes.Matching

namespace OAI.Geometry.Skein.Lee.Complexes.Matching

open Function ColoringSystem OrbitColoring Equiv Fintype Classical
open scoped Matrix BigOperators
open Sum
noncomputable section
variable {A B C D : Type}

def bypass (A B C D : Type) : (A⊕ B) ⊕ (C⊕ D) ≃ (A⊕ C) ⊕ (B⊕ D) := Equiv.sumSumSumComm A B C D

variable (M K F : Matching A B) (N L G : Matching C D)

def union : Matching (A⊕ C) (B⊕ D) :=
  ⟨M.Interior ⊕ N.Interior, (bypass _ _ _ _ |>.trans (sumCongr M.strands N.strands)).trans
      (bypass _ _ _ _)⟩

abbrev mapX (x : A⊕ M.Interior) : (A⊕C)⊕ (union M N).Interior := x.map inl inl

abbrev mapY (x : C⊕ N.Interior) : (A⊕C)⊕ (union M N).Interior := x.map inr inr

lemma bypassx {A B C D : Type} (x : A⊕ C) : bypass A C B D (inl x) = x.map inl inl := by
  cases x<;>rfl

lemma bypassy {A B C D : Type} (x : B ⊕ D) : bypass A C B D (inr x) = x.map inr inr := by
  cases x<;>rfl

lemma strands_union_left (x) :
    (M.union N).strands (mapX M N x) = Sum.map inl inl (M.strands x) := by
  unfold union mapX; rw (transparency := .default) [← bypassx (B := C) x]; change bypass _ _ _ _ ((sumCongr M.strands N.strands) ((bypass _ _ _ _).symm (bypass _ _ _ _ (inl x)))) = _; rw [Equiv.symm_apply_apply, sumCongr_apply, map_inl, bypassx]

lemma strands_union_right (x) :
    (M.union N).strands (mapY M N x) = Sum.map inr inr (N.strands x) := by
  unfold union mapY; rw (transparency := .default) [← bypassy (A := A) x]; change bypass _ _ _ _ ((sumCongr M.strands N.strands) ((bypass _ _ _ _).symm (bypass _ _ _ _ (inr x)))) = _; rw [Equiv.symm_apply_apply, sumCongr_apply, map_inr, bypassy]

private lemma union_cases (x : (A⊕ C)⊕(union M N).Interior) :
    (∃ y, x = mapX M N y) ∨ ∃ y, x = mapY M N y := by
  obtain ⟨i|i,rfl⟩ := (bypass A M.Interior C N.Interior).surjective x
  exact Or.inl ⟨_, bypassx i⟩
  exact Or.inr ⟨_, bypassy i⟩

def fromM {U} (g : Coloring (union M N) U) : M.Coloring U where
  L := g.L ∘ inl
  R := g.R ∘ inl
  inside := g.inside ∘ (inl : (M.Interior→ M.Interior⊕ N.Interior))
  agrees i := by
    have h := g.agrees (mapX M N i); rw [strands_union_left] at h
    refine (show _ = Sum.elim g.L g.inside (mapX M N i) from ?_).trans (h.trans ?_)
    · cases i<;> rfl
    cases M.strands i <;> rfl

def fromN {U} (g : Coloring (union M N) U) : N.Coloring U where
  L := g.L ∘ inr
  R := g.R ∘ inr
  inside := g.inside ∘ (inr : N.Interior→M.Interior⊕N.Interior)
  agrees i := by
    have h := g.agrees (mapY M N i); rw [strands_union_right] at h
    refine (show _ = Sum.elim g.L g.inside (mapY M N i) from ?_).trans (h.trans ?_)
    · cases i<;> rfl
    cases N.strands i <;> rfl

def unionColoring {U} (x : Coloring M U) (y : Coloring N U) : (union M N).Coloring U where
  L := Sum.elim x.L y.L
  R := Sum.elim x.R y.R
  inside := Sum.elim x.inside y.inside
  agrees i := by
    rcases union_cases M N i with ⟨j,rfl⟩|⟨j,rfl⟩
    · rw [strands_union_left]; convert x.agrees j using 1; · cases j<;>rfl
      cases M.strands j<;>rfl
    rw [strands_union_right]; convert y.agrees j using 1; · cases j<;>rfl
    cases N.strands j<;>rfl

def unionEquiv (U) : (Coloring M U×Coloring N U) ≃ Coloring (union M N) U where
 toFun x := unionColoring M N x.1 x.2
 invFun x := (fromM M N x, fromN M N x)
 left_inv x := rfl
 right_inv x := Coloring.ext_of_eq (by rintro (_|_)<;>rfl) (by rintro (_|_)<;>rfl) (show ∀ j : M.Interior⊕ N.Interior,_ from by rintro (_|_)<;>rfl)

variable {M K N L F G}

lemma compatible_iff {U} {a : Coloring M U × Coloring N U} {b : Coloring K U × Coloring L U} :
    SameEnds (unionEquiv M N _ a) (unionEquiv K L _ b) ↔ SameEnds a.1 b.1 ∧ SameEnds a.2 b.2 := by
  constructor
  · intro ⟨i, j⟩; exact ⟨⟨funext (fun k => congrFun i (inl k)), funext (fun k => congrFun j (inl k))⟩, ⟨funext (fun k => congrFun i (inr k)), funext (fun k => congrFun j (inr k))⟩⟩
  intro ⟨⟨e, k⟩, ⟨i, r⟩⟩; exact ⟨congrArg₂ Sum.elim e i, congrArg₂ Sum.elim k r⟩

def unionPairEquiv :
    NaturalEquiv (prod (pairSystem M K) (pairSystem N L)) (pairSystem (union M N) (union K L)) := by
  let f {U} (a : CompatiblePair M K U× CompatiblePair N L U) :
      CompatiblePair (union M N) (union K L) U := {
    source := (unionEquiv M N U) (a.1.source, a.2.source)
    target := (unionEquiv K L U) (a.1.target, a.2.target)
    left_eq := (compatible_iff.mpr ⟨⟨a.1.left_eq, a.1.right_eq⟩, ⟨a.2.left_eq, a.2.right_eq⟩⟩).1
    right_eq := (compatible_iff.mpr ⟨⟨a.1.left_eq, a.1.right_eq⟩, ⟨a.2.left_eq, a.2.right_eq⟩⟩).2 }
  refine ⟨fun _ => Equiv.ofBijective f ⟨fun a b e => ?_, ?_⟩, ?_⟩
  · have i := (unionEquiv M N _).injective (congrArg CompatiblePair.source e)
    have k := (unionEquiv K L _).injective (congrArg CompatiblePair.target e)
    exact Prod.ext (CompatiblePair.ext_of_eq (Prod.mk.inj i).1 (Prod.mk.inj k).1)
      (CompatiblePair.ext_of_eq (Prod.mk.inj i).2 (Prod.mk.inj k).2)
  · rintro ⟨a, b, h, r⟩; obtain ⟨⟨p, q⟩, rfl⟩ := (unionEquiv M N _).surjective a; obtain ⟨⟨u, v⟩, rfl⟩ := (unionEquiv K L _).surjective b; obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := compatible_iff.mp ⟨h, r⟩; exact ⟨(⟨p, u, a, b⟩, ⟨q, v, c, d⟩), rfl⟩
  intro U V h x; apply CompatiblePair.ext_of_eq
  all_goals apply Coloring.ext_of_eq (by rintro (u|u)<;>rfl) (by rintro (v|v)<;>rfl); change ∀ x : (_⊕_),_; rintro (u|u)<;>rfl

open scoped BigOperators

def tensorMatrix (f : StateMatrix M K) (g : StateMatrix N L) :
    StateMatrix (union M N) (union K L) :=
  Matrix.of fun x y =>
 let r := (unionEquiv K L _).symm x; let s := (unionEquiv M N _).symm y; f r.1 s.1 * g r.2 s.2

@[simp] lemma tensor_get (f : StateMatrix M K) (g : StateMatrix N L) (u v) :
    tensorMatrix f g ((unionEquiv K L _) u) ((unionEquiv M N _) v) = f u.1 v.1*g u.2 v.2 := by
  simp [tensorMatrix]

lemma tensor_support {f : StateMatrix M K} {g : StateMatrix N L} (w : f ∈ supportedMaps M K)
    (v : g ∈ supportedMaps N L) :
    tensorMatrix f g ∈ supportedMaps (M.union N) (K.union L) := by
  intro i j m; obtain ⟨a, rfl⟩ := (unionEquiv M N _).surjective i; obtain ⟨b, rfl⟩ := (unionEquiv K L _).surjective j; rw [tensor_get]
  exact mul_eq_zero.mpr ((not_and_or.mp (mt compatible_iff.mpr m)).imp (w _ _) (v _ _))

variable [Fintype A][Fintype C][Finite B][Finite D]

lemma tensor_filtered {f : StateMatrix M K} {g : StateMatrix N L} {q p} (i : f ∈ filteredMaps M K q)
    (v : g ∈ filteredMaps N L p) :
    tensorMatrix f g ∈ filteredMaps (union M N) (union K L) (q+p) := by
  rw [mem_filteredMaps_iff] at *; refine ⟨tensor_support i.1 v.1, ?_⟩
  apply (ColoringSystem.mem_filtration_iff unionPairEquiv _ (ColoringSystem.prodCoordinates
        (Matching.orbitCoordinates M K) (Matching.orbitCoordinates N L))).mpr
  have j :
      Matching.normalizedEntry (tensorMatrix f g) ∘ unionPairEquiv.equiv Bool =
        (fun c : (prod (pairSystem M K) (pairSystem N L)).Colorings Bool => Matching.normalizedEntry
          f c.1*Matching.normalizedEntry g c.2) := by
    ext c
    change tensorMatrix f g ((unionEquiv K L _) _) ((unionEquiv M N _) _) / boundaryFactor _ = _*_
    rw [tensor_get]; have l : boundaryFactor (unionColoring M N c.1.source c.2.source).L = boundaryFactor c.1.source.L*boundaryFactor c.2.source.L := Fintype.prod_sum_type (fun i => leeRoot ((unionColoring M N c.1.source c.2.source).L i))
    exact (congrArg (_/·) l).trans (div_mul_div_comm ..).symm
  rw (transparency := .default) [card_sum, Nat.cast_add, show q+p-(↑(@card A _) +↑(@card C _)) =
      q-card A+(p-card C) by ring, j]
  exact ColoringSystem.tensor_filtered (Matching.orbitCoordinates M K)
    (Matching.orbitCoordinates N L) (knownFiltration (Matching.orbitCoordinates M K) _ ▸ i.2)
    (knownFiltration (Matching.orbitCoordinates N L) _ ▸ v.2)

lemma tensor_comp (f : StateMatrix M K) (g : StateMatrix N L) (i : StateMatrix K F)
    (j : StateMatrix L G) :
    tensorMatrix i j * tensorMatrix f g = tensorMatrix (i*f) (j*g) := by
  ext a b; obtain ⟨a, rfl⟩ := (unionEquiv F G _).surjective a; obtain ⟨b, rfl⟩ := (unionEquiv M N _).surjective b
  rw [Matrix.mul_apply, ← (unionEquiv K L Bool).sum_comp, Fintype.sum_prod_type, tensor_get,
      Matrix.mul_apply, Matrix.mul_apply, Finset.sum_mul]
  apply Finset.sum_congr rfl; intro x _; rw [Finset.mul_sum]; simp only [tensor_get]; exact Finset.sum_congr rfl fun y _ => mul_mul_mul_comm ..

end

end OAI.Geometry.Skein.Lee.Complexes.Matching

namespace OAI.Geometry.Skein.Lee.Complexes.Matching

open OrbitColoring ColoringSystem Classical Function Equiv Sum
open scoped BigOperators Matrix
noncomputable section
variable {A B W : Type} (M N : Matching (A⊕ W) (B⊕ W)) [Fintype W]

def traceMatching : Matching A B where
  Interior := W⊕ M.Interior
  finiteInterior := inferInstanceAs (Fintype (W⊕ M.Interior))
  strands := ((sumAssoc _ _ _).symm.trans M.strands).trans (sumAssoc _ _ _)

lemma strands_trace (x) :
    M.traceMatching.strands ((sumAssoc _ _ M.Interior) x) = sumAssoc _ _ _ (M.strands x) := by
  unfold traceMatching; simp

private lemma assoc_sumElim {U X Y Z : Type} (x : X→U) (y : Y⊕ Z→U) (i) :
    Sum.elim x y (sumAssoc X Y Z i) = Sum.elim (Sum.elim x (y ∘ inl)) (y ∘ inr) i := by
  rcases i with (a|b)|c<;> rfl

def untraceColoring {U} (s : M.traceMatching.Coloring U) : M.Coloring U where
  L := Sum.elim s.L (s.inside ∘ (inl : W→W⊕ M.Interior))
  R := Sum.elim s.R (s.inside ∘ (inl : W→W⊕ M.Interior))
  inside := s.inside ∘ (inr : M.Interior → W ⊕ M.Interior)
  agrees i := by
    have h := s.agrees ((sumAssoc _ _ M.Interior) i); rw [strands_trace] at h
    exact (assoc_sumElim s.L (show W⊕ M.Interior→_ from s.inside) i).symm.trans
      (h.trans (assoc_sumElim s.R (show W⊕ M.Interior→_ from s.inside) _))

def CanTrace {U} (s : M.Coloring U) := s.L∘inr = s.R∘inr

def traceColoring {U} (s : M.Coloring U) (u : M.CanTrace s) : M.traceMatching.Coloring U where
  L := s.L∘inl
  R := s.R∘inl
  inside := Sum.elim (s.L∘inr) s.inside
  agrees i := by
    obtain ⟨i, rfl⟩ := (sumAssoc A W M.Interior).surjective i
    rw [strands_trace]; apply Eq.trans _ ((s.agrees i).trans _)
    · rcases i with (a|b)|c<;>rfl
    rcases v : M.strands i with (a|b)|c <;> first|rfl|exact congrFun (Eq.symm u) b

lemma canTrace_untrace {U} (s : M.traceMatching.Coloring U) :
    M.CanTrace (M.untraceColoring s) := rfl

lemma untrace_trace {U} (s : M.Coloring U) (u : M.CanTrace s) : M.untraceColoring (M.traceColoring s u)=s := Coloring.ext_of_eq (by rintro (a|a)<;> rfl) (by rintro (a|a); exacts [rfl,congrFun (show _=_ from u) a]) (fun _=>rfl)

lemma trace_untrace {U} (s : M.traceMatching.Coloring U) : M.traceColoring (M.untraceColoring s) (M.canTrace_untrace s)=s := Coloring.ext_of_eq (fun _=>rfl) (fun _=>rfl) (show ∀ i:W ⊕ M.Interior,_ from by rintro (a|a)<;>rfl)

lemma injective_untrace {U} : Injective (M.untraceColoring (U := U)) := by
  intro b c u; rw [← M.trace_untrace b, ← M.trace_untrace c]; congr

private abbrev originalEndpoints := Endpoints M N

private abbrev tracedEndpoints := Endpoints M.traceMatching N.traceMatching

private def reassociate : originalEndpoints M N≃ tracedEndpoints M N :=
  sumCongr (sumAssoc A W M.Interior) (sumAssoc B W N.Interior)

private def swapTracePoints (a : originalEndpoints M N) := match a with
  | .inl (.inl (.inr u)) => targetPoint M N (inr u)
  | .inr (.inl (.inr u)) => sourcePoint M N (inr u)
  | other => other

private def tracedPermutation : Perm (originalEndpoints M N) :=
  permCongr ((reassociate M N).symm) (Matching.closurePermutation M.traceMatching N.traceMatching)

private lemma tracedPermutation_apply (x) :
    tracedPermutation M N x = swapTracePoints M N (Matching.closurePermutation M N x) := by
  rcases x with x|x
  · change (reassociate M N).symm (Matching.closurePermutation M.traceMatching N.traceMatching (inl ((sumAssoc A W M.Interior) x)))=_; erw [closurePermutation_left,strands_trace,closurePermutation_left]; rcases M.strands x with (a|a)|a <;> rfl
  obtain ⟨x, rfl⟩ := N.strands.surjective x
  change (reassociate M N).symm (Matching.closurePermutation M.traceMatching N.traceMatching (inr ((sumAssoc B W N.Interior) (N.strands x))))=_; erw [closurePermutation_right,← strands_trace N, Equiv.symm_apply_apply,closurePermutation_right,Equiv.symm_apply_apply]; rcases x with (a|a)|a <;> rfl

abbrev leftTracePoint (x : W) := sourcePoint M N (inr x)

abbrev rightTracePoint (x : W) := targetPoint M N (inr x)

lemma disjointTraceSwaps :
    DisjointSwaps (closurePermutation M N) (tracedPermutation M N) Finset.univ (leftTracePoint M N)
      (rightTracePoint M N) where
  move w _ := by rw [tracedPermutation_apply,apply_symm_apply];rfl
  return_ w _ := by rw [tracedPermutation_apply,apply_symm_apply];rfl
  stay x z := by rw [tracedPermutation_apply,apply_symm_apply]; rcases x with ((a|w)|t)|((b|w)|t) <;> first|rfl|exact False.elim ((z w (by simp)).1 rfl)|exact False.elim ((z w (by simp)).2 rfl)

omit [Fintype W] in
lemma injective_tracePoints : Injective (Sum.elim (leftTracePoint M N) (rightTracePoint M N)) := by
  rintro (a|a) (b|b) t <;> simp [leftTracePoint,rightTracePoint,sourcePoint,targetPoint] at t <;> rw [t]

private def traceCoordinates :
    NaturalEquiv (M.traceMatching.pairSystem N.traceMatching) (system (tracedPermutation M N)) :=
  NaturalEquiv.trans (orbitEquiv M.traceMatching N.traceMatching) {
    equiv X := {
      toFun t := ⟨t.val ∘ reassociate M N, fun i => by
        change t.val ((reassociate M N) ((reassociate M N).symm
              (closurePermutation M.traceMatching N.traceMatching (reassociate M N i)))) = _
        rw [apply_symm_apply]; exact t.prop _⟩
      invFun t := ⟨t.val ∘ (reassociate M N).symm, fun i => by
        obtain ⟨i, rfl⟩ := (reassociate M N).surjective i; exact (t.prop i).trans ((congrArg t.val ((reassociate M N).symm_apply_apply _)).symm)⟩
      left_inv _ := Subtype.ext (funext fun i => congrArg _ ((reassociate M N).apply_symm_apply i))
      right_inv _ := Subtype.ext (funext fun i => congrArg _ ((reassociate M N).symm_apply_apply i)) }
    natural _ _ := rfl }

variable {M N}

def traceMatrix (f : StateMatrix M N) : StateMatrix M.traceMatching N.traceMatching :=
  Matrix.of (fun x y => f (N.untraceColoring x) (M.untraceColoring y))

lemma traceMatrix_supported {f : StateMatrix M N} (u : f ∈ supportedMaps M N) :
    traceMatrix f ∈ supportedMaps M.traceMatching N.traceMatching :=
  fun _i _j m => u _ _ fun p => m ⟨funext (fun i => congrFun p.1 (inl i)),
      funext (fun i => congrFun p.2 (inl i))⟩

variable [Fintype A] [Finite B]

omit [Finite B] in
private lemma multiSaddle_trace {f : StateMatrix M N} (h : f ∈ supportedMaps M N) :
    MultiSaddleMap (closurePermutation M N) (tracedPermutation M N) Finset.univ (leftTracePoint M N)
      (rightTracePoint M N)
    (normalizedEntry f ∘ ((orbitEquiv M N).equiv Bool).symm) (normalizedEntry (traceMatrix f) ∘
        ((traceCoordinates M N).equiv Bool).symm) where
  miss b t := by
    obtain ⟨i, rfl⟩ := ((traceCoordinates M N).equiv _).surjective b
    erw [comp_apply, Equiv.symm_apply_apply]; unfold normalizedEntry
    refine div_eq_zero_iff.mpr (Or.inl ?_)
    apply h
    rintro m; obtain ⟨w, _, v⟩ := t; exact v (congrFun m.1 (inr w))
  same i j u e := by
    obtain ⟨a, rfl⟩ := ((traceCoordinates M N).equiv _).surjective j; obtain ⟨j, rfl⟩ := ((orbitEquiv M N).equiv _).surjective i
    erw [comp_apply, comp_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    have h (w) :
        a.source.inside (Sum.inl w : W⊕ M.Interior) = a.target.inside (Sum.inl w : W⊕ N.Interior) :=
      u w (by simp)
    have v (x : tracedEndpoints M N) : j.colors ((reassociate M N).symm x) = a.colors x := by
      obtain ⟨x, rfl⟩ := (reassociate M N).surjective x; rw [Equiv.symm_apply_apply]; exact congrFun e x
    have l : j.source.L = (M.untraceColoring a.source).L := funext <| by rintro (b|b); exacts [v (sourcePoint _ _ b),v (leftInterior _ _ (show M.traceMatching.Interior from inl b))]
    have p : j.target.R= (N.untraceColoring a.target).R := funext <| by rintro (b|b); exacts [v (targetPoint _ _ b),v (rightInterior _ _ (show N.traceMatching.Interior from inl b))]
    have L : j.source=M.untraceColoring a.source := Coloring.ext_of_eq (congrFun l) (fun b : B ⊕ W => by rw [j.right_eq,p]; rcases b with b|b; exacts [(congrFun a.right_eq b).symm,(h b).symm]) (fun b=>v (leftInterior _ _ (show M.traceMatching.Interior from inr b)))
    have R : j.target=N.untraceColoring a.target := Coloring.ext_of_eq (fun b : A⊕ W=> by rw [← j.left_eq,l]; rcases b with b|b; exacts [congrFun a.left_eq b,h b]) (congrFun p) (fun b=> v (rightInterior _ _ (show N.traceMatching.Interior from inr b)))
    unfold normalizedEntry; rw [L, R]
    have t :
        boundaryFactor (M.untraceColoring a.source).L = boundaryFactor a.source.L*boundaryFactor
          (a.source.inside ∘ (inl : W→ W⊕ M.Interior)) :=
      Fintype.prod_sum_type (fun i => leeRoot ((M.untraceColoring a.source).L i))
    rw [t]; change f _ _ / _ = boundaryFactor (a.source.inside ∘(inl : W→ W⊕ M.Interior))*_; field_simp

lemma traceMatrix_filtered {f : StateMatrix M N} {q} (h : f ∈ filteredMaps M N q) :
    traceMatrix f ∈ filteredMaps M.traceMatching N.traceMatching q := by
  obtain ⟨a, b⟩ := mem_filteredMaps_iff.mp h
  apply mem_filteredMaps_iff.mpr; refine ⟨traceMatrix_supported a, ?_⟩
  have i :=
    mosaic_filtered (injective_tracePoints M N) (disjointTraceSwaps M N) (multiSaddle_trace a)
      ((ColoringSystem.mem_filtration_iff (orbitEquiv M N).symm _ (OrbitColoring.orbitCoordinates
            (closurePermutation M N))).mp b)
  rw [Fintype.card_sum, Nat.cast_add, Finset.card_univ,
      show q-((Fintype.card A : ℤ)+Fintype.card W)+Fintype.card W =
      q-Fintype.card A from by omega] at i
  exact (ColoringSystem.mem_filtration_iff (traceCoordinates M N).symm _
      (OrbitColoring.orbitCoordinates (tracedPermutation M N))).mpr i

lemma traceMatrix_mul {F : Matching (A⊕ W) (B⊕ W)} {f : StateMatrix M N} {g : StateMatrix N F}
    (u : f ∈ supportedMaps M N) :
    traceMatrix (g*f) = traceMatrix g * traceMatrix f := by
  ext x y
  simp only [Matrix.mul_apply, traceMatrix, Matrix.of_apply]
  change (∑i : N.State, _ ) = _
  rw [← Finset.sum_subset (Finset.subset_univ (s := Finset.univ.image
          (N.untraceColoring (U := Bool))))]
  · exact Finset.sum_image (g:=N.untraceColoring) (fun _ _ _ _ t=>N.injective_untrace t) -- Value orientation check.
  intro i _ g; refine mul_eq_zero_of_right _ (u _ _ (fun ⟨p, r⟩ => g (Finset.mem_image.mpr ?_)))
  have m : N.CanTrace i := by unfold CanTrace; rw [←p,←r];rfl
  exact ⟨N.traceColoring i m, by simp, N.untrace_trace i m⟩
end

end OAI.Geometry.Skein.Lee.Complexes.Matching

/-! Description by open strands and free circles. -/

namespace OAI.Geometry.Skein.Lee.Complexes

open Matching Function ColoringSystem Equiv Fintype Classical
open scoped Matrix BigOperators
noncomputable section
namespace Matching
variable {A B V U K : Type}

abbrev through (e : A≃B) : Matching A B := throughWithLoops (V := Empty) e

structure Components (M : Matching A B) (s : A≃B) (V : Type) where
 coloringEquiv : ∀ (U : Type), ((A→U)×(V→U)) ≃ Coloring M U
 left_extend {W : Type} (f : A→W) (g : V→W) : (coloringEquiv _ (f, g)).L = f
 right_eq {U : Type} (p : Coloring M U) : p.R = p.L ∘ s.symm
 natural {X Y : Type} (f : X→ Y) (i : A→X) (j : V→ X) : (coloringEquiv X (i, j)).recolor f = coloringEquiv Y (f∘i, f∘j)

namespace Components
variable {M N : Matching A B} {s : A≃ B} (w : Components M s V) (v : Components N s K)

abbrev loop (p : Coloring M U) := ((w.coloringEquiv U).symm p).2

@[simp] lemma loop_at (x : Colors A) (y : Colors V) : w.loop (w.coloringEquiv _ (x, y)) = y :=
  congrArg Prod.snd ((w.coloringEquiv _).symm_apply_apply _)

lemma extend_restrict (p : Coloring M U) : w.coloringEquiv _ (p.L, w.loop p) = p := by
  obtain ⟨⟨f, g⟩, rfl⟩ := (w.coloringEquiv _).surjective p
  rw [w.left_extend (W := U), loop, (w.coloringEquiv U).symm_apply_apply]

lemma coloring_ext {p q : Coloring M U} (i : p.L = q.L) (g : w.loop p = w.loop q) : p = q := by
  calc p=w.coloringEquiv _ (p.L,w.loop p) := (w.extend_restrict p).symm
       _=w.coloringEquiv _ (q.L,w.loop q) := by rw [i,g]
       _ = q := w.extend_restrict _

include w v in
lemma aligned {p : Coloring M U} {q : Coloring N U} : SameEnds p q ↔ p.L = q.L := by
  rw [SameEnds, w.right_eq, v.right_eq]; exact ⟨And.left, fun x => ⟨x, congrArg (· ∘ ⇑s.symm) x⟩⟩

include w in
lemma across (p : Coloring M U) (a) : p.L a = p.R (s a) := by rw [w.right_eq]; simp

def copy {M N : Matching A B} {s : A≃B} {V} (f : ColoringEquiv M N) (w : Components M s V) :
    Components N s V where
 coloringEquiv U := (w.coloringEquiv U).trans f.val
 left_extend a b := (f.align _).1.symm.trans (w.left_extend a b)
 right_eq p:= by obtain ⟨p,rfl⟩:=f.val.surjective p; rw (transparency := .default) [← (f.align p).1, ← (f.align p).2,w.right_eq]
 natural g a b := (f.key.natural g _).symm.trans (congrArg f.val (w.natural g a b))

def throughComponents (s : A≃B) (V : Type)[Fintype V] :
    Components (throughWithLoops s (V := V)) s V := by
  let P := throughWithLoops s (V := V)
  change Components P s V
  refine {
    coloringEquiv := fun U => @VerticalComposition.splitColoringEquiv _ _ P s rfl U
    left_extend f g := rfl
    natural f i j := rfl
    right_eq p := ?_ }
  rw [← VerticalComposition.middle_compatible (N := P) s rfl p, comp_assoc]; simp

def ofLoopEquiv (k : V≃K) : ColoringEquiv M N := by
  let f (U : Type) : Coloring M U ≃ Coloring N U :=
    (w.coloringEquiv U).symm.trans ((Equiv.prodCongr (Equiv.refl _)
          (Equiv.arrowCongr k (Equiv.refl _))).trans (v.coloringEquiv U))
  have e {Y : Type} (p:A→ Y) (q:V→Y) : f Y (w.coloringEquiv _ (p,q))=v.coloringEquiv _ (p,q∘k.symm) := by simp [f]; rfl
  refine ⟨⟨f, ?_⟩, ?_⟩
  · intro _ _ g x
    obtain ⟨⟨a, b⟩, rfl⟩ := (w.coloringEquiv _).surjective x
    change f _ ((w.coloringEquiv _ _).recolor g) = (f _ _).recolor g
    rw [w.natural, e, e, v.natural];rfl
  intro V x
  obtain ⟨⟨a, b⟩, rfl⟩ := (w.coloringEquiv _).surjective x
  change SameEnds _ (f _ _)
  rw [w.aligned v, e, w.left_extend, v.left_extend]

lemma exists_components (M : Matching A B) :
    ∃ (V : Type), Finite V ∧ ∃ s, Nonempty (Components M s V) := by
  obtain ⟨P, ⟨s, v⟩, ⟨p⟩⟩ := exists_split M
  have t : P=throughWithLoops s (V:=P.Interior) := by change (⟨P.Interior,P.strands⟩: Matching A B)=⟨_,_⟩; rw [v]
  exact ⟨_, (inferInstance : Finite P.Interior), s,
      ⟨copy p.symm (Eq.mp (congrArg (fun M => Components M s P.Interior) t.symm)
          (throughComponents s P.Interior))⟩⟩

end Components

variable {M N : Matching A B} {s : A≃ B}

abbrev ThroughMatching (M : Matching A B) (s : A≃B) := Components M s Empty

namespace ThroughMatching
variable (p : ThroughMatching M s)

abbrev extend (f : A→U) := p.coloringEquiv U (f, Empty.elim)

@[simp] lemma left_extend (f : A→U) : (p.extend f).L = f :=
  Components.left_extend p f _

include p in
lemma unique {x y : Coloring M U} (e : x.L = y.L) : x = y :=
  p.coloring_ext e (funext fun z => nomatch z)

end ThroughMatching
end Matching
end

end OAI.Geometry.Skein.Lee.Complexes

namespace OAI.Geometry.Skein.Lee

open Complexes Complexes.Matching Function ColoringSystem Fintype Equiv Classical
open scoped BigOperators Matrix
noncomputable section
variable {A B : Type} [Fintype A]
open Finset

abbrev undotted (A : Type) : Colors A := fun _ => false

lemma degree_undotted : degree (undotted A) = -(Fintype.card A : ℤ) := by
  simp [degree, undotted, dotDegree]

lemma min_lt_degree (p : Colors A) (u : p ≠ undotted A) : -(Fintype.card A : ℤ) < degree p := by
  obtain ⟨i, u⟩ := Function.ne_iff.mp u
  rw [← degree_undotted]; apply sum_lt_sum
  · intro z _; change -(1 : ℤ) ≤ dotDegree (p z);cases p z <;>decide
  refine ⟨i, mem_univ i,?_⟩; change -(1:ℤ)< dotDegree (p i); have a : p i=true:= by cases h : p i; exact False.elim (u h); rfl
  simp [a, dotDegree]

lemma span_minimum {x} (i : x ∈ Lee.filtration A (- ↑(Fintype.card A))) :
    ∃ c : ℂ, x = c • monomial (undotted A) := by
  classical
  rw [show x = _ from (monomial_expansion x).symm, Finset.sum_eq_single (undotted A)]
  · exact ⟨_, rfl⟩
  · intro b _ t; rw [filtration_iff.mp i _ (min_lt_degree _ t), zero_smul]
  simp

lemma eq_zero_below_min {x q} (i : x ∈ Lee.filtration A q) (v : q < -(Fintype.card A : ℤ)) :
    x = 0 := by
  rw [← monomial_expansion x]; apply Finset.sum_eq_zero; intro y _
  by_cases t : y = undotted A; · rw [t, filtration_iff.mp i _ ((degree_undotted (A := A)).symm ▸ v), zero_smul]
  rw [filtration_iff.mp i _ (lt_trans v (min_lt_degree y t)), zero_smul]

namespace Complexes.Matching
variable {M N : Matching A B} {V : Type}[Fintype V] (P : (M.pairSystem N).Coordinates V)

abbrev minimalDegree (A V : Type)[Fintype A][Fintype V] : ℤ := (Fintype.card A : ℤ)-Fintype.card V
-- Lift raw generator.

def minimalMap : StateMatrix M N :=
  M.extendByZero N (fun x => boundaryFactor x.source.L*monomial (undotted V)
      ((P.equiv Bool).symm x))

lemma normalize_minimalMap : P.pull (normalizedEntry (minimalMap P)) = monomial (undotted V) :=
  funext fun p => by
    change minimalMap P _ _ / boundaryFactor _ = _
    rw [minimalMap, extendByZero_apply (by constructor; exact (P.equiv _ p).left_eq; exact (P.equiv _ p).right_eq)]
    rw (transparency := .default) [(P.equiv Bool).symm_apply_apply]; field_simp

lemma minimalMap_filtered : minimalMap P ∈ Matching.filteredMaps M N (minimalDegree A V) :=
  mem_filteredMaps_iff.mpr ⟨supported_extendByZero _, by
 rw (transparency := .default) [knownFiltration P, P.filtration_eq_pullback, normalize_minimalMap]; apply monomial_mem_filtration;rw (transparency := .default) [degree_undotted]; simp [minimalDegree]⟩

lemma minimalMap_entry_ne_zero (d : M.CompatiblePair N Bool) :
    minimalMap P d.target d.source ≠ 0 := by
  rw [minimalMap, extendByZero_apply ⟨d.left_eq, d.right_eq⟩]; exact mul_ne_zero (boundaryFactor_ne_zero _) (monomial_ne_zero (undotted V) _)

lemma minimalMap_ne_zero : minimalMap P ≠ 0 :=
  fun e => minimalMap_entry_ne_zero P (P.equiv Bool (undotted V)) (e ▸ rfl)

omit [Fintype V] in
private lemma matrix_ext {f g : StateMatrix M N} (e : f ∈ Matching.supportedMaps M N)
    (j : g ∈ supportedMaps M N) (t : P.pull (normalizedEntry f) = P.pull (normalizedEntry g)) :
    f = g := by
  ext i y
  by_cases h : SameEnds y i
  · let d : M.CompatiblePair N Bool := ⟨y, i, h.1, h.2⟩
    have t := congrFun t ((P.equiv Bool).symm d); unfold Coordinates.pull at t; erw [Equiv.apply_symm_apply] at t
    exact (div_left_inj' (boundaryFactor_ne_zero d.source.L)).mp t
  exact (e y i h).trans (j y i h).symm

omit [Fintype V] in
private lemma pull_smul (c : ℂ) (f : StateMatrix M N) :
    P.pull (normalizedEntry (c•f)) = c•P.pull (normalizedEntry f) := by
  ext x;simp [Coordinates.pull, normalizedEntry];ring

lemma proportional_minimalMap {f : StateMatrix M N} (e : f ∈ Matching.filteredMaps M N
      (minimalDegree A V)) :
    ∃ c : ℂ, f = c • minimalMap P := by
  obtain ⟨a, b⟩ := mem_filteredMaps_iff.mp e; rw (transparency := .default) [knownFiltration P, P.filtration_eq_pullback, show minimalDegree A V- Fintype.card A = -(Fintype.card V : ℤ) by unfold minimalDegree; omega] at b
  obtain ⟨x, b⟩ := span_minimum b; exact ⟨x, matrix_ext P a (Submodule.smul_mem _ x (mem_filteredMaps_iff.mp (minimalMap_filtered P)).1) (by rw [pull_smul, normalize_minimalMap, b])⟩

include P in
lemma eq_zero_below_minimum {q} {f : StateMatrix M N} (i : q < minimalDegree A V)
    (e : f ∈ filteredMaps M N q) :
    f = 0 := by
  rw (transparency := .default) [mem_filteredMaps_iff, knownFiltration P, P.filtration_eq_pullback] at e; apply matrix_ext P e.1 (Submodule.zero_mem _); rw (transparency := .default) [eq_zero_below_min e.2 (by unfold minimalDegree at i; omega)]; ext x; simp [Coordinates.pull, normalizedEntry]

include P in
lemma entry_ne_zero_of_minimal {f : StateMatrix M N} (i : f ∈ filteredMaps M N (minimalDegree A V))
    (e : f ≠ 0) (a : M.State) (b : N.State) (v : SameEnds a b) :
    f b a ≠ 0 := by
  obtain ⟨c, rfl⟩ := proportional_minimalMap P i
  exact mul_ne_zero (by intro i; rw [i, zero_smul] at e; contradiction) (minimalMap_entry_ne_zero P ⟨a, b, v.1, v.2⟩)

end Complexes.Matching
end

end OAI.Geometry.Skein.Lee

namespace OAI.Geometry.Skein.Lee.Complexes.Matching

open Function ColoringSystem Equiv Fintype Classical Matching
open scoped Matrix BigOperators
noncomputable section
variable {A B U V K : Type} {M N : Matching A B}
open Sum
namespace Components
variable {t : A≃B} (w : Components M t V) (p : Components N t K)

def pairCoordinates : (M.pairSystem N).Coordinates (A⊕(V⊕K)) := by
  let f (U) (x : (A⊕(V⊕K))→U) : M.CompatiblePair N U := {
    source := w.coloringEquiv _ (x∘inl, x∘inr∘inl)
    target := p.coloringEquiv _ (x∘inl, x∘inr∘inr)
    left_eq := (w.left_extend ..).trans (p.left_extend ..).symm
    right_eq := (w.aligned p).mpr ((w.left_extend ..).trans (p.left_extend ..).symm) |>.2 }
  refine ⟨fun T => Equiv.ofBijective (f T) ⟨?_, ?_⟩, fun h x => CompatiblePair.ext_of_eq ?_ ?_⟩
  · intro x y e
    have a := (w.coloringEquiv _).injective (congrArg CompatiblePair.source e); have b := (p.coloringEquiv _).injective (congrArg CompatiblePair.target e)
    apply funext; intro i; rcases i with i|(i|i); exacts [congrFun (Prod.mk.inj a).1 i,congrFun (Prod.mk.inj a).2 i,congrFun (Prod.mk.inj b).2 i]
  · intro x; refine ⟨Sum.elim x.source.L (Sum.elim (w.loop x.source) (p.loop x.target)), CompatiblePair.ext_of_eq (w.extend_restrict x.source) ?_⟩
    change p.coloringEquiv _ (x.source.L, p.loop x.target) = _; rw [x.left_eq, p.extend_restrict]
  all_goals first| exact (w.natural h (x ∘ inl) (x ∘ inr ∘ inl)).symm | exact (p.natural h (x ∘ inl) (x ∘ inr ∘ inr)).symm

end Components

variable [Fintype A]

structure CircleCoordinates (M N : Matching A B) (q : ℤ) where
  Circles : Type
  [finiteCircles : Fintype Circles]
  coordinates : (M.pairSystem N).Coordinates Circles
  degree_eq : q = minimalDegree A Circles
attribute [instance] CircleCoordinates.finiteCircles
namespace CircleCoordinates
variable {q : ℤ} (p : CircleCoordinates M N q)

include p in
lemma entry_ne_zero {f : M.StateMatrix N} (i : f ∈ filteredMaps M N q) (e : f ≠ 0) (a b)
    (d : SameEnds a b) :
    f b a ≠ 0 :=
  entry_ne_zero_of_minimal p.coordinates (p.degree_eq ▸ i) e a b d

def reverse (v : CircleCoordinates M N q) : CircleCoordinates N M q := by
  let k : NaturalEquiv (pairSystem M N) (pairSystem N M) := {
    equiv := fun _ => let f (a : CompatiblePair M N _) := (⟨a.target, a.source, a.left_eq.symm, a.right_eq.symm⟩ : CompatiblePair N M _)
                 let g (a : CompatiblePair N M _) :=
                   (⟨a.target, a.source, a.left_eq.symm, a.right_eq.symm⟩ : CompatiblePair M N _)
                 ⟨f, g, fun _ => rfl, fun _ => rfl⟩
    natural := fun _ _ => rfl }
  exact ⟨v.Circles, v.coordinates.trans k, v.degree_eq⟩

def diagonalCoordinates {s : A≃B} [Fintype V] [Fintype K] (w : Components M s V)
    (p : Components N s K) (u : q = -(Fintype.card V : ℤ) -Fintype.card K) :
    CircleCoordinates M N q :=
  ⟨_, w.pairCoordinates p, by rw [u];simp [minimalDegree];ring⟩

end CircleCoordinates
end

end OAI.Geometry.Skein.Lee.Complexes.Matching
