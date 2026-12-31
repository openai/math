module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Diag.Wave
public import OAI.NumberTheory.Langlands.AG.ChowHomotopy
public import OAI.NumberTheory.Langlands.AG.QC.Sec.Nonvanishing

/-!
# A power map in local coordinates has a good Wave
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Diag

open Langlands

open _root_.CategoryTheory Langlands.AG Space

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [ZeroCast k p] [PerfectRing k p]
  {X : Space k} {A B : CommAlgCat.{0} k} {ι : Type}

/-- Cubicle coordinates. -/
def cubicle (ι : Type) : Space k where
  obj A := ι → A
  map φ z i := φ (z i)
  map_id _ := rfl
  map_comp _ _ _ := rfl

abbrev Bay (ι : Type) := perfection p (cubicle k ι)
abbrev tide := perfection p (QC.unit (pt k)).total

def coord (y : Bay p k ι A) : ι → A :=
  (perfection.proj p _).app y

def time (y : tide p k A) : A :=
  ((perfection.proj p _).app y).2

lemma coord_nat (φ : A ⟶ B) (y : Bay p k ι A) (i) :
    coord p k ((Bay p k ι).map φ y) i = φ (coord p k y i) := rfl

lemma time_nat (φ : A ⟶ B) (y : tide p k A) :
    time p k ((tide p k).map φ y) = φ (time p k y) := rfl

local instance perfectPt : IsPerfect p (pt k) :=
  ⟨fun _ => ⟨fun _ _ _ => rfl, fun _ => ⟨(), rfl⟩⟩⟩

local instance perfectProd {Y : Space k} [IsPerfect p X] [IsPerfect p Y] :
    IsPerfect p (X ×ₛ Y) :=
  (prod.isPullback ..).isPerfect _

def origin (ι : Type) : pt k ⟶ Bay p k ι :=
  perfection.homLift p {
    app _ := fun _ => 0
    naturality φ _ := funext fun _ => (map_zero φ.hom).symm
  }

lemma coord_origin (i : ι) (x : pt k A) :
    coord p k ((origin p k ι).app x) i = 0 := rfl

lemma bay_ext [IsPerfect p X] {f g : X ⟶ Bay p k ι}
    (h : ∀ ⦃R⦄ (x : X R) (i), coord p k (f.app x) i = coord p k (g.app x) i) :
    f = g :=
  perfection.hom_ext p (Space.hom_ext fun _ x => funext (h x))

def mark (n : ℕ) : pt k ⟶ tide p k :=
  perfection.homLift p {
    app {R} x := ⟨x,(n : R)⟩
    naturality φ _ := congrArg (Sigma.mk ()) (map_natCast φ.hom n).symm
  }

lemma time_mark (n : ℕ) (x : pt k A) : time p k ((mark p k n).app x) = n := rfl

lemma pull_mark [ChowBM k] [Biv (Space k)] [Orientation k] [ChowModelAPI k]
    [AffineHomotopyAPI k] (n m : ℕ) : AG.A.pull (mark p k n) = AG.A.pull (mark p k m) := by
  let L := QC.Line.one (pt k)
  have h := (AffineHomotopyAPI.total_homotopy L.isLine).bhomotopy
  let : Good L.sheaf.total := h.rep (.id_horiz _)
  have e : PerfectEquiv p (perfection.proj p L.sheaf.total) :=
    fun _ _ => perfection.proj_bijective p
  have ht : BHomotopy (toPt (tide p k)) :=
    ((e.homotopy_rep (bequiv_of_model e).proper.rep).bhomotopy).comp h
  apply AlgHom.ext
  intro r
  obtain ⟨s,hs⟩ := (ht.bijective (.id _) (.id_vert _)).surjective r
  rw [← show AG.A.pull _ s = r from hs, ← AG.A.pull_comp, ← AG.A.pull_comp]
  rfl

variable (s : ι → ι)

def breaker : tide p k ×ₛ Bay p k ι ⟶ Bay p k ι :=
  perfection.homLift p {
    app x := fun i => time p k x.1 * coord p k x.2 (s i) ^ p
    naturality φ x := funext fun i => by
      change φ.hom _ * (φ.hom _) ^ p = φ.hom (_ * _ ^ p)
      rw [map_mul, map_pow]; rfl
  }

lemma coord_breaker (x : (tide p k ×ₛ Bay p k ι) A) (i) :
    coord p k ((breaker p k s).app x) i = time p k x.1 * coord p k x.2 (s i) ^ p := rfl

def surge := prod.lift (toPt _ ≫ mark p k 1) (𝟙 _) ≫ breaker p k s

lemma coord_surge (x : Bay p k ι A) (i) :
    coord p k ((surge p k s).app x) i = coord p k x (s i) ^ p := by
  change ((1:ℕ):A) * _ = _
  rw [Nat.cast_one, one_mul]; rfl

lemma calm : prod.lift (toPt _ ≫ mark p k 0) (𝟙 _) ≫ breaker p k s =
    toPt _ ≫ origin p k ι := by
  apply bay_ext
  intro R x i
  change ((0:ℕ):R) * _ = 0
  rw [Nat.cast_zero, zero_mul]

lemma breaker_origin : prod.lift (𝟙 _) (toPt _ ≫ origin p k ι) ≫ breaker p k s =
    toPt _ ≫ origin p k ι := by
  apply bay_ext
  intro R x i
  change _ * (0:R)^p = 0
  rw [zero_pow (Fact.out : p.Prime).ne_zero, mul_zero]

variable [DecidableEq ι] [Fintype ι]
open scoped Matrix

private abbrev pool (ι : Type) := tide p k ×ₛ Bay p k ι

private def poolMx (x : pool p k ι A) : Matrix ι ι A :=
  1 - Matrix.of fun i j => if s i = j then time p k x.1 * coord p k x.2 j ^ (p-1) else 0

private def buoy : (QC.unit (pool p k ι)).Sec where
  eval x := (poolMx p k s x).det
  naturality {R S x y} φ e := by
    subst y
    change φ.hom.toRingHom (poolMx p k s x).det = (poolMx p k s ((pool p k ι).map φ x)).det
    unfold poolMx
    rw [RingHom.map_det, map_sub, map_one]
    apply congrArg Matrix.det
    congr 1
    ext i j
    change φ.hom (if _ then _ else _) = (if _ then _ else _)
    split
    · rw [map_mul, map_pow]; rfl
    · exact map_zero _

private abbrev atZero (ι : Type) : tide p k ⟶ pool p k ι :=
  prod.lift (𝟙 _) (toPt _ ≫ origin p k ι)

private lemma lit (x : tide p k A) :
    (buoy p k s).away.mem ((atZero p k ι).app x) := by
  apply ((buoy p k s).away_mem_iff (QC.unit_isLine _).isBundle _).mpr
  refine ⟨LinearMap.id, ?_⟩
  change (poolMx p k s ((atZero p k ι).app x)).det = 1
  have e : poolMx p k s ((atZero p k ι).app x) = 1 := by
    unfold poolMx
    apply sub_eq_self.mpr
    have nz : p-1 ≠ 0 := by have := (Fact.out : p.Prime).two_le; omega
    ext i j
    change (if s i = j then _ * (0:A)^(p-1) else 0) = 0
    simp [zero_pow nz]
  rw [e, Matrix.det_one]

private lemma splashes (x : pool p k ι A) (u : (buoy p k s).away.mem x)
    (h : (breaker p k s).app x = x.2) : coord p k x.2 = 0 := by
  have hd : IsUnit (poolMx p k s x) := by
    obtain ⟨f, hf⟩ := ((buoy p k s).away_mem_iff (QC.unit_isLine _).isBundle _).mp u
    change A →ₗ[A] A at f
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_exists_inv]
    exact ⟨f 1, by rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]; exact hf⟩
  apply Matrix.mulVec_injective_of_isUnit hd
  rw [Matrix.mulVec_zero, poolMx, Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero]
  nth_rw 1 [← h]
  have hp : 1 ≤ p := (Fact.out : p.Prime).pos
  funext i
  rw [coord_breaker, Matrix.mulVec, dotProduct]
  simp [mul_assoc, ← pow_succ, hp]

private lemma clears {V : Space k} [IsPerfect p V]
    (i : V ⟶ (buoy p k s).away.space)
    (e : i ≫ (buoy p k s).away.ι ≫ breaker p k s = i ≫ (buoy p k s).away.ι ≫ prod.snd) :
    i ≫ (buoy p k s).away.ι ≫ prod.snd = toPt _ ≫ origin p k ι := by
  apply bay_ext
  intro R x r
  exact congrFun (splashes p k s _ (i.app x).2 (congrArg (·.app x) e)) r

lemma wave_exists [IsPerfect p X] (j : Bay p k ι ⟶ X) (o : OpenImm j)
    (g : X ⟶ X) (hj : j ≫ g = surge p k s ≫ j) :
    ∃ w : Wave (tide p k) (origin p k ι ≫ j),
      w.Tuned (mark p k 0) (toPt _ ≫ origin p k ι ≫ j) ∧
      w.Tuned (mark p k 1) g := by
  let D := (buoy p k s).away
  have u : OpenImm D.ι := openImm_onSet ((buoy p k s).isOpen_nonvanishing
    (QC.unit_isLine _).isBundle)
  let z := D.lift (atZero p k ι) (lit p k s)
  let inProd : pool p k ι ⟶ tide p k ×ₛ X := prod.lift prod.fst (prod.snd ≫ j)
  have op : OpenImm inProd := o.base (show IsPullback prod.snd inProd j prod.snd from
    .of_bot (prod.isPullback ..).flip rfl (prod.isPullback ..).flip)
  let inc := D.ι ≫ inProd
  let osc := D.ι ≫ breaker p k s ≫ j
  let graph := prod.lift osc (inc ≫ prod.snd)

  have sq : IsPullback (toPt _ ≫ origin p k ι ≫ j) z (diagonal X) graph := by
    let : Mono z := ⟨fun r t e => congrArg (· ≫ inc ≫ prod.fst) e⟩
    let P := pb (diagonal X) graph
    let a : P ⟶ X := pb.fst ..
    let i : P ⟶ D.space := pb.snd ..
    have := u.isPerfect p
    have : IsPerfect p P := (pb.isPullback ..).isPerfect p
    have ea : i ≫ osc = a := congrArg (· ≫ prod.fst) (pb.condition (diagonal X) graph).symm
    have eb : i ≫ inc ≫ prod.snd = a :=
      congrArg (· ≫ prod.snd) (pb.condition (diagonal X) graph).symm
    have := o.mono
    have h := clears p k s i ((cancel_mono j).mp (ea.trans eb.symm))
    have iz : (i ≫ inc ≫ prod.fst) ≫ z = i :=
      (cancel_mono D.ι).mp (prod.hom_ext rfl h.symm)
    refine .mk' ?_ (fun _ _ _ _ e => (cancel_mono z).mp e) ?_
    · apply prod.hom_ext
      · exact congrArg (· ≫ j) (breaker_origin p k s).symm
      · rfl
    · intro V b v bv
      obtain ⟨l,bv₁,bv₂⟩ := (pb.isPullback ..).exists_lift b v bv
      refine ⟨l ≫ i ≫ inc ≫ prod.fst, ?_, by rw [Category.assoc, iz]; exact bv₂⟩
      exact congrArg (l ≫ ·) ((congrArg (· ≫ j) h.symm).trans eb) |>.trans bv₁

  let w : Wave (tide p k) (origin p k ι ≫ j) := ⟨_,inc,u.comp op,osc,z,rfl,sq⟩
  have tune (n) (g' : X ⟶ X)
      (h : (prod.lift (toPt _ ≫ mark p k n) (𝟙 _) ≫ breaker p k s) ≫ j = j ≫ g') :
      w.Tuned (mark p k n) g' := by
    intro V v t
    let a := v ≫ D.ι ≫ prod.snd
    have e : v ≫ D.ι = a ≫ prod.lift (toPt _ ≫ mark p k n) (𝟙 _) :=
      prod.hom_ext t rfl
    exact (congrArg (· ≫ breaker p k s ≫ j) e).trans (congrArg (a ≫ ·) h)
  exact ⟨w, tune _ _ (by rw [calm]; rfl), tune _ _ hj.symm⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Diag
