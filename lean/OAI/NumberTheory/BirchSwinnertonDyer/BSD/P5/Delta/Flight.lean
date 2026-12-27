module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Gauge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Column
public import Mathlib.LinearAlgebra.Matrix.Rank
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.FiniteRank
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Flight.Takeoff
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Rank
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Frac.Extend

/-!
# Flight gauge

The action of a tower element on the test, via its entrywise reductions
after clearing, gives a gauge. Thus tower needles are also bases there. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Log P2 P3.Vol P4

variable {R : Realization} {s : Setting} {p : Nat.Primes}
variable {X Y : Wallet R.W} {ι : Type} [Fintype ι] [DecidableEq ι]

open SharedCat Filter

variable {E : Type*} [Category* E] [Abelian E] [Length E]
variable {q : Flight} {H : Wallet R.W ⥤ E}

namespace Visa

abbrev Atom (H : Wallet R.W ⥤ E) := Arrival H (Raw.unit R.A)
abbrev pulse (R : Realization) (p : Nat.Primes) (n : ℕ) :=
  (press R p n).obj (Raw.unit R.A)

lemma pulse_proj (R : Realization) (p : Nat.Primes) (n : ℕ) :
    ((pulse R p n).proj : Matrix Unit Unit _) = 1 := by
  change (1 : Matrix Unit Unit R.A).map (R.reduce _) = _
  simp

/-- Reading an integral tower element on a chip. -/
def point (a : R.Fi p) (n : ℕ) : pulse R p n ⟶ pulse R p n :=
  Raw.hom (Matrix.of fun _ _ => R.redF p n a)
    (by rw [pulse_proj]; exact Matrix.mul_one _)
    (by rw [pulse_proj]; exact Matrix.one_mul _)

lemma point_entry (a : R.Fi p) (n : ℕ) :
    (point a n).matrix () () = R.redF p n a := rfl

lemma point_ext {n : ℕ} {f g : pulse R p n ⟶ pulse R p n}
    (h : f.matrix () () = g.matrix () ()) : f = g :=
  Proj.Hom.ext_matrix (Matrix.ext fun _ _ => h)

variable (v : Visa p q H)

def intAct : Scalars (R.Fi p) (Atom H) where
  toFun a := v.lift (fun i => point a (q.n i))
  zero' := by
    rw [v.zero]
    exact v.congr (.of_forall fun i => point_ext (map_zero (R.redF p _)))
  one' := by
    rw [v.identity]
    refine v.congr (.of_forall fun i => point_ext ?_)
    rw [point_entry, map_one, Proj.Hom.matrix_id, pulse_proj]
    exact (Matrix.one_apply_eq _).symm
  add' a b := by
    rw [v.plus]; exact v.congr (.of_forall fun i => point_ext (map_add (R.redF p _) a b))
  mul' a b := by
    rw [v.comp]
    refine v.congr (.of_forall fun i => point_ext ?_)
    change R.redF p (q.n i) (a * b) = ∑ _ : Unit,
      R.redF p (q.n i) a * R.redF p (q.n i) b
    simp

lemma exists_towerAct :
    ∃ σ : R.F p →+* End (Atom H), ∀ a : R.Fi p, σ a = v.intAct.ringHom a :=
  Frac.exists_extension (R.fi p).subtype Subtype.val_injective _ fun x => by
    obtain ⟨d, hd, a, h⟩ := (R.fi_isSpan p).clr x
    exact ⟨d, a, v.divide _ _ hd.ne', h⟩

def towerAct : Scalars (R.F p) (Atom H) :=
  Scalars.ofRingHom v.exists_towerAct.choose

lemma towerAct_point (a : R.Fi p) :
    v.towerAct a = v.lift (fun i => point a (q.n i)) :=
  v.exists_towerAct.choose_spec _

lemma towerAct_afi (x : R.A) :
    v.towerAct (R.afi p x) = H.map ((Wallet.add _).map (Raw.scalar _ x)) := by
  rw [towerAct_point, v.const]
  exact v.congr (.of_forall fun _ => point_ext (R.redF_afi ..))

lemma point_cast (z : ℤ_[p]) (n : ℕ) :
    point (R.scalarF p z) n = z.appr n • 𝟙 _ := by
  have h (d : ℕ) : (d • 𝟙 (pulse R p n)).matrix () () = d := by
    induction d with
    | zero => rw [zero_nsmul, Nat.cast_zero]; rfl
    | succ d ih =>
      rw [succ_nsmul, Proj.Hom.matrix_add, Matrix.add_apply, ih,
        Proj.Hom.matrix_id, pulse_proj, Nat.cast_succ, Matrix.one_apply_eq]
  apply point_ext
  have w : (PadicInt.toZModPow n z).val = z.appr n :=
    ZMod.val_natCast_of_lt (z.appr_lt n)
  rw [h, point_entry, R.redF_scalarF, w]

lemma towerAct_algebraMap (z : ℚ_[p]) :
    v.towerAct (algebraMap _ _ z) = v.coeff (Raw.unit R.A) z := by
  have e : v.towerAct.ringHom.comp (algebraMap ℚ_[p] _) = v.fieldAt (Raw.unit R.A) := by
    apply Frac.extPadic
    intro x
    apply End.coeHom_injective
    change v.towerAct (R.scalarF p x) = _
    rw [towerAct_point, v.residue]
    exact v.congr (.of_forall fun _ => point_cast ..)
  exact congrArg (fun r => (r z).coeHom) e

lemma towerAct_scalar {S : Raw R.A} (e : Raw.unit R.A ⟶ S) (z : ℚ_[p]) :
    v.towerAct (algebraMap _ _ z) ≫ H.map ((Wallet.add _).map e) =
      H.map ((Wallet.add _).map e) ≫ v.coeff S z := by
  rw [v.towerAct_algebraMap]
  exact v.center _ _

/-- Faithfulness follows from test detection of coherent families. -/
lemma towerAct_injective : Function.Injective v.towerAct := by
  apply (injective_iff_map_eq_zero v.towerAct.additive).mpr
  intro x hx
  obtain ⟨d, hd, a, h⟩ := (R.fi_isSpan p).clr x
  have r : v.lift (fun i => point a (q.n i)) = 0 := by
    rw [← towerAct_point]
    change v.towerAct.additive ((R.fi p).subtype a) = _
    rw [← h, map_nsmul, hx, smul_zero]
  have t : ∀ n, point a n = 0 := v.distinct (point a)
    (fun l => Matrix.ext fun _ _ => (R.red_redF p l a).symm) r
  have : a = 0 := R.redF_ext p fun n => by
    rw [map_zero, ← point_entry, t]; rfl
  rw [this, map_zero] at h
  exact (smul_eq_zero.mp (show (d : ℚ) • x = 0 by rwa [Nat.cast_smul_eq_nsmul])).resolve_left
    (by positivity)

/-- Test gauge. -/
def gauge [H.Additive] (X : Wallet R.W) : Gauge p X H (Atom H) where
  act := v.towerAct
  inc i := H.map ((Wallet.add _).map (Raw.coordIncl X.back i))
  proj i := H.map ((Wallet.add _).map (Raw.coordProj X.back i))
  total := (Raw.ofFunctor (Wallet.add _ ⋙ H) X.back).total
  entry f i j := by
    obtain ⟨n, hn, a, ha⟩ := Wallet.clears f
    apply v.cancel hn.ne'
    have w : n • v.towerAct (Wallet.tower p f i j) =
        v.towerAct (Wallet.tower p (n • f) i j) :=
      (map_nsmul (AddMonoidHom.mk' (fun b : X ⟶ X => v.towerAct (Wallet.tower p b i j))
        (by intros; rw [Wallet.tower_add, Matrix.add_apply, v.towerAct.add])) _ _).symm
    rw [w, ← Preadditive.comp_nsmul, ← Preadditive.nsmul_comp, ← H.map_nsmul, ← ha]
    refine Eq.trans ?_ (v.towerAct_afi (a.matrix i j)).symm
    have h := (Raw.ofFunctor (Wallet.add _ ⋙ H) X.back).incl_map_proj
      (Raw.ofFunctor (Wallet.add _ ⋙ H) X.back) a j i
    rw [Raw.ofFunctor_map] at h
    exact h

lemma gauge_proj [H.Additive] (X : Wallet R.W) (i) :
    (v.gauge X).proj i = H.map ((Wallet.add _).map (Raw.coordProj X.back i)) := rfl

variable [H.Additive]

lemma reads_of_cols {S : Raw R.A}
    {V : Type*} [AddCommGroup V] [Module ℚ_[p] V] [FiniteDimensional ℚ_[p] V]
    (e : Raw.unit R.A ⟶ S) (c : Post V (v.coeff S) (H.obj X))
    (b : Module.Basis ι ℚ_[p] V) (n : Needle p X ι)
    (hn : ∀ i, ((v.gauge X).parts n).ι i = H.map ((Wallet.add _).map e) ≫ c.col (b i))
    (t : Module.End ℚ_[p] V) (f : X ⟶ X) (hf : ∀ x, c.col x ≫ H.map f = c.col (t x)) :
    n.Reads f (LinearMap.toMatrix b b t) := by
  let u := H.map ((Wallet.add _).map e)
  let act (z : ℚ_[p]) := v.towerAct (algebraMap _ _ z)
  let D := (v.gauge X).parts n
  refine (v.gauge X).read_of n v.towerAct_injective _ _ fun i j => ?_
  rw [hn]
  change (u ≫ c.col (b j)) ≫ H.map f ≫ D.π i = act _
  rw [Category.assoc, ← Category.assoc (c.col _), hf, ← b.sum_repr (t _), c.sum,
    Preadditive.sum_comp, Preadditive.comp_sum]
  have aux (a : ℚ_[p]) (k : ι) :
      u ≫ c.col (a • b k) ≫ D.π i = act a ≫ D.ι k ≫ D.π i := by
    rw [c.smul, Category.assoc, ← Category.assoc, ← v.towerAct_scalar, Category.assoc,
      ← Category.assoc u, ← hn]
  simp_rw [aux]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _), D.ι_π, Category.comp_id,
    LinearMap.toMatrix_apply]
  intro j _ h; rw [D.ι_π_ne h, Limits.comp_zero]

end Visa

/-!Rank of a scalar matrix, applying post algebra. -/

namespace Array

open Limits Preadditive

variable {K : Type*} [Field K] {C : Type*} [Category* C] [Preadditive C]
variable {S T : C} (d : Parts (fun _ : ι => S) T) (c : Scalars K S)

def col (x : ι → K) : S ⟶ T := d.lift (fun i => c (x i))
def row (f : (ι → K) →ₗ[K] K) : T ⟶ S :=
  d.desc fun i => c (f (Pi.single i 1))

omit [Fintype ι] [DecidableEq ι] in
lemma col_proj (x : ι → K) (i) : col d c x ≫ d.π i = c (x i) :=
  d.lift_π _ _

omit [Fintype ι] in
lemma single_col (j) : col d c (Pi.single j 1) = d.ι j := by
  refine d.π_ext fun i => ?_
  rw [col_proj]
  obtain rfl|h := eq_or_ne i j
  · simp
  · rw [Pi.single_eq_of_ne h, c.zero, d.ι_π_ne h.symm]

omit [DecidableEq ι] in
lemma col_sum (x : ι → K) :
    col d c x = ∑ i, c (x i) ≫ d.ι i := by
  rw [← Category.comp_id (col d c x), ← d.total (s := Finset.univ) (by simp)]
  simp only [comp_sum, ← Category.assoc, col_proj]

lemma col_row (x : ι → K) (f : (ι → K) →ₗ[K] K) :
    col d c x ≫ row d c f = c (f x) := by
  simp only [col_sum, row, sum_comp, Category.assoc, d.ι_desc, ← c.mul]
  refine (map_sum c.additive _ _).symm.trans (congrArg c ?_)
  conv_rhs => rw [← (Pi.basisFun K ι).sum_repr x, map_sum]
  exact Finset.sum_congr rfl fun i _ => by simp [mul_comm]

def post : Post (ι → K) c T where
  col := col d c
  add x y := d.π_ext (fun i => by rw [col_proj, add_comp, col_proj, col_proj]; exact c.add ..)
  smul a x := d.π_ext (fun i => by
    rw [col_proj, Category.assoc, col_proj, ← c.mul, mul_comm]
    rfl)
  displays b := by
    refine ⟨fun i => row d c (b.coord i), ?_, d.ι_ext fun j => ?_⟩
    · intro i j
      rw [col_row]
      by_cases h : i = j <;> simp [h]
    · rw [Category.comp_id, ← single_col d c]
      refine d.π_ext fun i => ?_
      simp only [comp_sum, ← Category.assoc, col_row, sum_comp]
      simp only [Category.assoc, col_proj, ← c.mul]
      refine (map_sum c.additive _ _).symm.trans (congrArg c ?_)
      conv_rhs => rw [← b.sum_repr (Pi.single j 1), Finset.sum_apply]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

end Array

variable {K : Type*} [Field K]

lemma rank_parts {S T : E} (d : Parts (fun _ : ι => S) T) (c : Scalars K S)
    (f : T ⟶ T) (a : Matrix ι ι K)
    (h : ∀ i j, d.ι j ≫ f ≫ d.π i = c (a i j)) :
    rk f = a.rank * len S := by
  let u := Array.post d c
  have t : f = u.move u a.toLin' := by
    refine d.ι_ext fun j => d.π_ext fun i => ?_
    rw [Category.assoc, h, ← Array.single_col d c j]
    change _ = (u.col _ ≫ _) ≫ _
    rw [Post.col_move]
    change _ = Array.col d c _ ≫ _
    rw [Array.col_proj]
    simp [Matrix.toLin'_apply]
  rw [t, Post.rk_move]
  rfl

lemma Visa.len_Atom (v : Visa p q H) : len (Visa.Atom H) = 1 := by
  let U := (Wallet.add _).obj (Raw.unit R.A)
  let e : (Wallet.see _).obj U ≅ R.W := (Lat.rawFrame R.W.actA (Raw.unit R.A)).unitIso
  change len (H.obj U) = _
  rw [← rk_id, ← H.map_id, v.rank, CategoryTheory.Functor.map_id, Lat.rank_id]
  exact (Ban.dim_iso ((Lat.archFunctor _).mapIso e)).trans R.W_dim

/-- Rank comparison for a reading. -/
theorem Needle.rank (n : Needle p X ι) (f : X ⟶ X)
    (a : Matrix ι ι ℚ_[p]) (h : n.Reads f a) :
    ((Wallet.see _).map f).rank = a.rank := by
  let t : Flight := ⟨ℕ, atTop, inferInstance, id, tendsto_id⟩
  obtain ⟨C, _, _, _, G, _, _, ⟨v⟩⟩ := Flight.takeoff p R t
  let g := v.gauge X
  rw [← v.rank, rank_parts (g.parts n) (v.towerAct.restrict (algebraMap ℚ_[p] _))
    (G.map f) a (g.read n f a h), v.len_Atom, mul_one]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta
