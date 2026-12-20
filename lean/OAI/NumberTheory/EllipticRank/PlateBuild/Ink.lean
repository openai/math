module
public import OAI.NumberTheory.EllipticRank.Engine.Market
public import OAI.NumberTheory.EllipticRank.PlateBuild.Cast

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.PlateBuild
open OAI.NumberTheory.RankCircuits NSA Growth Engine HX Little
set_option synthInstance.maxSize 4096

open Scale
attribute [local implicit_reducible] font

variable {D G : Scale} {kx : Sig G} {C : HX G kx} {h : D ≤ G} {X : C.Obj}
variable (p : Plate h X)

variable {k : Tag letters} {a : Target letters}
variable {I J K : NSA.Obj.{0}}

/-- Integer entry. -/
@[internal] def dot (v : Coef k (tgt I)) (i : I) : ℤˢ := ★(v i)

lemma coef_ext {v w : Coef k (tgt I)} (e : ∀ i, dot v i = dot w i) : v = w := by
  standardize with e; exact funext e

@[simp] lemma dot_zero (i : I) : dot (k := k) 0 i = 0 := by standardize; rfl

@[simp] lemma dot_add (v w : Coef k (tgt I)) (i) :
    dot (v+w) i = dot v i + dot w i := by standardize; rfl

@[simp] lemma dot_neg (v : Coef k (tgt I)) (i) :
    dot (-v) i = -dot v i := by standardize; rfl

@[simp] lemma dot_sub (v w : Coef k (tgt I)) (i) :
    dot (v-w) i = dot v i - dot w i := by standardize; rfl

@[internal] def striking (v : Coef k a) (x : ℤˢ) := ★(∃ i, v i = x)

lemma strikes (v : Coef k (tgt I)) (x) : striking v x ↔ ∃ i, dot v i = x := by standardize; rfl

/-- All entries moderate. -/
def Small (D : Scale) (v : Coef k a) := ∀ x, striking v x → x ∈ D.intRing

lemma small_dot {v : Coef k (tgt I)} : Small D v ↔ ∀ i, dot v i ∈ D.intRing := by
  simp [Small,strikes]

def jars (D : Scale) (k : Tag letters) (a : Target letters) :
    AddSubgroup (Coef k a) where
  carrier := {v | Small D v}
  zero_mem' := by
    obtain ⟨I,rfl⟩ := tgt_surj a
    exact small_dot.mpr (by simp)
  add_mem' := by
    obtain ⟨I,rfl⟩ := tgt_surj a
    intro v w h g
    exact small_dot.mpr fun i => by rw [dot_add]; exact add_mem (small_dot.mp h i) (small_dot.mp g i)
  neg_mem' := by
    obtain ⟨I,rfl⟩ := tgt_surj a
    intro v h
    exact small_dot.mpr fun i => by rw [dot_neg]; exact neg_mem (small_dot.mp h i)

open scoped Classical

lemma small_sum [D.Small I] (S : HFinset I) (v : I ⟶ᵢ coefs k a)
    (hv : ∀ i, Small D (v i)) : Small D (Coef.sum S v) := by
  obtain ⟨J,rfl⟩ := tgt_surj a
  apply small_dot.mpr; intro j
  change D.Mod _
  have := D.small_hFinite I
  have e : (dot (Coef.sum S v) j : ℝˢ) =
      hsum (fun i => if i ∈ S then (dot (v i) j : ℝˢ) else 0) := by
    standardize
    simp
    rw [Finset.sum_apply,Int.cast_sum]
    refine Eq.trans ?_ (Finset.sum_subset (s₁ := S) ?_ ?_)
    · exact Finset.sum_congr rfl fun i h => (ite_eq_left h).symm
    · let := Fintype.ofFinite I
      exact Finset.subset_univ _
    · exact fun i _ h => ite_eq_right h
  rw [e]; refine heval_mod _ (by legal) (fun i _ => ?_)
  split; exact small_dot.mp (hv i) j
  trop

/-- Valid sensors and moderate coefficients. -/
def budget : Budget D letters where
  source _ := True
  sense := Valid p
  pool := jars D
  closed := small_sum

def mv {I J : Type} (A : I → J → ℤ) : (J → ℤ) →+ (I → ℤ) :=
  if h : Finite J then
    letI := h; letI := Fintype.ofFinite J
    { toFun := fun v i => ∑ j, A i j * v j
      map_zero' := by ext; simp
      map_add' := by intros; ext; simp [mul_add,Finset.sum_add_distrib] }
  else 0

@[internal] def mapRaw (A : I ⟶ᵢ J ⟶ᵢ ℤˢ) : WireMap (tgt J) (tgt I) :=
  ★(fun _ => mv A)

/-- Act on coefficients by a Little matrix (postcompose the output). -/
def route [D.Small I] [D.Small J] (A : D.MatZ I J) := mapRaw A.raw

@[legal] lemma legal_route : Legal (@route D) := by unfold route; legal

lemma mv_real [HFinite J] (A : I ⟶ᵢ J ⟶ᵢ ℤˢ) (v : Coef k (tgt J)) (i) :
    (dot ((mapRaw A).mapCoef v) i : ℝˢ) =
      hsum (fun j => (A i j : ℝˢ) * (dot v j : ℝˢ)) := by
  standardize
  change (mv A v i : ℝ) = _
  rw [mv,dite_eq_left (inferInstance : Finite J)]
  simp

lemma route_safe [D.Small I] [D.Small J] (A : D.MatZ I J)
    (v : Coef k (tgt J)) (hv : Small D v) : Small D ((route A).mapCoef v) := by
  apply small_dot.mpr
  intro i; change D.Mod _
  have := D.small_hFinite J
  rw [route,mv_real]
  refine heval_mod _ (by legal) fun j _ => Mod.mul ?_ (small_dot.mp hv j)
  rw [A.raw_apply]; exact (A i j).prop

lemma raw_comp [D.Small I] [D.Small J] [D.Small K] [HFinite J]
    (A : D.MatZ I J) (B : D.MatZ J K) (i k) :
    ((A.comp B).raw i k : ℝˢ) =
      hsum (fun j => (A.raw i j : ℝˢ) * (B.raw j k : ℝˢ)) := by
  simp_rw [MatZ.raw_apply]
  rw [MatZ.comp_entry]
  change Integer.real _ = _
  rw [Integer.real_sum]
  simp only [Integer.real_mul]; rfl

lemma route_comp [D.Small I] [D.Small J] [D.Small K]
    (A : D.MatZ I J) (B : D.MatZ J K) (v : Coef k (tgt K)) :
    (route (A.comp B)).mapCoef v = (route A).mapCoef ((route B).mapCoef v) := by
  have := D.small_hFinite J; have := D.small_hFinite K
  apply coef_ext; intro i
  suffices (dot ((route (A.comp B)).mapCoef v) i : ℝˢ) =
      (dot ((route A).mapCoef ((route B).mapCoef v)) i : ℝˢ) by exact_mod_cast this

  simp_rw [route,mv_real,raw_comp]
  generalize A.raw = f; generalize B.raw = g
  standardize
  simp [Finset.sum_mul,Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]

lemma route_add [D.Small I] [D.Small J] (A B : D.MatZ I J) (v : Coef k (tgt J)) :
    (route (A+B)).mapCoef v = (route A).mapCoef v + (route B).mapCoef v := by
  have := D.small_hFinite J
  apply coef_ext; intro i
  rw [dot_add]
  suffices (dot ((route (A+B)).mapCoef v) i : ℝˢ) =
      dot ((route A).mapCoef v) i + (dot ((route B).mapCoef v) i : ℝˢ) by exact_mod_cast this
  have e (j) : (A+B).raw i j = A.raw i j + B.raw i j := by simp [MatZ.raw_apply]
  simp_rw [route,mv_real,e]
  generalize A.raw = f; generalize B.raw = g
  standardize
  simp [add_mul,Finset.sum_add_distrib]

lemma route_pick [D.Small I] [D.Small J] (f : I → J) (hf : Legal f)
    (v : Coef k (tgt J)) (i) :
    dot ((route (MatZ.pick D f hf)).mapCoef v) i = dot v (f i) := by
  have := D.small_hFinite J
  suffices (dot ((route (MatZ.pick D f hf)).mapCoef v) i : ℝˢ) =
      (dot v (f i) : ℝˢ) by exact_mod_cast this
  simp_rw [route,mv_real,MatZ.raw_apply,MatZ.pick_entry,apply_ite]
  generalize f i = j
  standardize
  simp

/-- Layout with that action. -/
def pipes : Layout (budget p) (Little.sig D) where
  port := port
  eye := eye
  sense_eye := valid_eye p
  route := route
  safe_route f _ v := route_safe f v
  legal_port := legal_port
  legal_eye := legal_eye
  legal_route := by
    change Legal (fun A B : Wire D => fun f : Arr A B => route f)
    legal
  route_id v := coef_ext fun i => route_pick (fun i => i) (by legal) v i
  route_comp A B _ v := route_comp A B v
  route_add A B _ v := route_add A B v
  route_faithful := by
    intro J _ W h k v e
    apply coef_ext; intro j
    rw [dot_zero]
    obtain ⟨i,i',rfl⟩ := slot_cases W h j
    have z : (route (Little.eval W i)).mapCoef v = 0 := e i
    rw [Little.eval_eq_pick h] at z
    have z1 := congrArg (fun x => dot x i') z
    simp only [route_pick,dot_zero] at z1
    exact z1

end OAI.NumberTheory.EllipticRank.PlateBuild
