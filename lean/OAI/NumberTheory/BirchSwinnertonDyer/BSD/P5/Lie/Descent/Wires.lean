module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Chart
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Pi

/-!

# The reference wires

With the dimension-one lattice W:
* `Q` vectors (copies of W on the rational site), containing lattice `D`
* `A` vectors on W at a finite place, `B` on W at the real place

The displayed index types are finite but not always carrying decidable equality
or specified enumerations. Products are explicit, so sections can be treated
as ordinary vectors; arrows from the operator rings act as matrices, and
the action squares express that arithmetic matrices act compatibly at all places.


-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Descent

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory Probe RAb P3.Vol P2 SharedCat
open scoped ENNReal

variable (r : Realization) (p : Nat.Primes) (i : Type)

abbrev D := r.W.disc.vec i
abbrev Q := r.W.generic.vec i
abbrev A := (r.W.adic p).vec i
abbrev B [Finite i] := r.W.arch.vec i

def into : D r i ⟶ Q r i := vecMap i (Frac.ι none r.W.disc)
def ad : Q r i ⟶ A r p i := vecMap i (r.W.toAdic p)
def ar [Finite i] : Q r i ⟶ (B r i).obj := vecMap i r.W.toArch

instance : Mono (into r i) := by unfold into; infer_instance
instance : Mono (ad r p i) := by unfold ad; infer_instance
instance [Finite i] : Mono (ar r i) := by unfold ar; infer_instance

def spin : r.AQ →+* End r.W.generic :=
  ((Lat.genericFunctor _).mapEndRingHom _).comp r.W.actAQ

theorem spin_ad (m : r.AQ) :
    (spin r m).coeHom ≫ r.W.toAdic p =
      r.W.toAdic p ≫ (r.fc p (r.af p m)).coeHom := by
  rw [r.fc_af]
  exact Lat.toAdic_naturality ..

theorem spin_ar (m : r.AQ) :
    (spin r m).coeHom ≫ r.W.toArch =
      r.W.toArch ≫ (r.W.archAQ m).coeHom.hom :=
  Lat.toArch_naturality _

variable {i} {r} {p} {j k : Type}

def vfin [Finite j] : Matrix i j (r.F p) →+ (A r p j ⟶ A r p i) :=
  vecMat.toAddMonoidHom.comp (r.fc p).toAddMonoidHom.mapMatrix

def rat [Finite j] : Matrix i j r.AQ →+ (Q r j ⟶ Q r i) :=
  vecMat.toAddMonoidHom.comp (spin r).toAddMonoidHom.mapMatrix

lemma vfin_eq [Finite j] (m : Matrix i j (r.F p)) :
    vfin m = vecMat (m.map (r.fc p)) := rfl

lemma vfin_apply [Fintype j] (m : Matrix i j (r.F p))
    {U} (x : A r p j U) (a) :
    vfin m x a = ∑ b, (r.fc p (m a b)).coeHom (x b) :=
  vecMat_apply ..

lemma vfin_ext [Finite j] (m : Matrix i j (r.F p)) (a b) :
    basis _ b ≫ vfin m ≫ coord _ a = (r.fc p (m a b)).coeHom :=
  vecMat_ext _ _ _

@[simp] lemma vfin_one [Finite i] [DecidableEq i] :
    vfin (1 : Matrix i i (r.F p)) = 𝟙 _ := by
  rw [vfin_eq,Matrix.map_one _ (map_zero _) (map_one _),vecMat_one]

lemma vfin_mul [Fintype j] [Finite k] (m : Matrix i j (r.F p)) (n : Matrix j k (r.F p)) :
    vfin (m * n) = vfin n ≫ vfin m := by
  rw [vfin_eq,Matrix.map_mul,vecMat_mul]
  rfl

lemma rat_eq [Finite j] (m : Matrix i j r.AQ) :
    rat m = vecMat (m.map (spin r)) := rfl

lemma rat_apply [Fintype j] (m : Matrix i j r.AQ)
    {U} (x : Q r j U) (a) :
    rat m x a = ∑ b, (spin r (m a b)).coeHom (x b) :=
  vecMat_apply ..

lemma rat_ext [Finite j] (m : Matrix i j r.AQ) (a b) :
    basis _ b ≫ rat m ≫ coord _ a = (spin r (m a b)).coeHom :=
  vecMat_ext _ _ _

@[simp] lemma rat_one [Finite i] [DecidableEq i] :
    rat (1 : Matrix i i r.AQ) = 𝟙 _ := by
  rw [rat_eq,Matrix.map_one _ (map_zero _) (map_one _),vecMat_one]

lemma rat_mul [Fintype j] [Finite k] (m : Matrix i j r.AQ) (n : Matrix j k r.AQ) :
    rat (m * n) = rat n ≫ rat m := by
  rw [rat_eq,Matrix.map_mul,vecMat_mul]
  rfl

variable [Finite j] {U : r.sat.C}

lemma vfin_injective :
    Function.Injective (fun m : Matrix i j (r.F p) => vfin m) := by
  intro m n h
  ext a b
  exact r.fc_injective p (congrArg (fun m => m a b) (vecMat.injective h))

lemma rat_ad (p : Nat.Primes) (m : Matrix i j r.AQ) :
    rat m ≫ ad r p i = ad r p j ≫ vfin (m.map (r.af p)) :=
  vecMat_vecMap _ (fun _ _ => spin_ad ..)

lemma ad_rat (p : Nat.Primes) (m : Matrix i j r.AQ) (x : Q r j U) :
    ad r p i (rat m x) = vfin (m.map (r.af p)) (ad r p j x) :=
  congr_apply (rat_ad ..) x

section
variable [Finite i]

lemma rat_ar (m : Matrix i j r.AQ) :
    rat m ≫ ar r i = ar r j ≫ (Ban.vecMat (m.map r.W.archAQ)).hom := by
  rw [Ban.vecMat_hom]
  exact vecMat_vecMap _ (fun _ _ => spin_ar ..)

lemma ar_rat (m : Matrix i j r.AQ) (x : Q r j U) :
    ar r i (rat m x) = (Ban.vecMat (m.map r.W.archAQ)).hom (ar r j x) :=
  congr_apply (rat_ar ..) x

end

/-! ## Lattice -/

def box (r : Realization) (i : Type) := Part.image ⊤ (into r i)

lemma box_group : (box r i).IsGroup :=
  Part.IsGroup.top.image _

lemma box_iff (x : Q r i U) : box r i x ↔ ∃ v, into r i v = x := by
  simp [box, Part.image_apply_of_mono]

lemma box_into (v : D r i U) : box r i (into r i v) := (box_iff _).mpr ⟨_,rfl⟩

lemma rat_box {m : Matrix i j r.AQ} (h : ∀ a b, m a b ∈ r.W.iAQ)
    {x : Q r j U} (hx : box r j x) : box r i (rat m x) := by
  obtain ⟨v,rfl⟩ := (box_iff _).mp hx
  let s : Matrix i j (End r.W.disc) := Matrix.of fun a b =>
    End.coeEnd ((r.W.actAQ (m a b)).coeHom.disc ((r.W.mem_iAQ_act).mp (h a b)))
  have sq : vecMat s ≫ into r i = into r j ≫ rat m := by
    refine vecMat_vecMap _ (fun a b => ?_)
    change _ = _ ≫ (r.W.actAQ (m a b)).coeHom.generic
    rw [Lat.generic_integral _ (r.W.mem_iAQ_act.mp (h a b)), Frac.ι_map]
    rfl
  exact (box_iff _).mpr ⟨_, congr_apply sq v⟩

lemma ar_into [Finite i] : into r i ≫ ar r i = vecMap i r.W.incl :=
  congrArg (vecMap i) r.W.ι_toArch

lemma loc_box [Finite i] (x : Q r i U) :
    Loc (fun a => ∃ n : ℕ, 0 < n ∧ box r i (n • (Q r i).res a x)) := by
  let := Fintype.ofFinite i
  have t := Loc.all (fun b => Frac.loc_block _ _ (x b))
  apply t.mono
  intro V a ha
  choose n v e using ha
  let N := ∏ b, Frac.block none 0 (n b)
  refine ⟨N, Finset.prod_pos (fun b _ => by simp [Nat.factorial_pos]), (box_iff _).mpr ?_⟩
  have aux (b : i) : ∃ u, Frac.ι none r.W.disc u = N • r.W.generic.res a (x b) := by
    obtain ⟨k,hk⟩ : Frac.block none 0 (n b) ∣ N := Finset.dvd_prod_of_mem _ (Finset.mem_univ b)
    exact ⟨k • v b, by rw [hk,PreAb.Hom.app_nsmul,e,mul_comm,mul_smul]⟩
  choose u hu using aux
  exact ⟨u, funext hu⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Descent
