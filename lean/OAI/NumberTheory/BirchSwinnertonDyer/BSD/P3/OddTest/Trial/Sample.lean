module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.OddTest.Trial.Rigging
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Rebound.Lattice


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.OddTest.Trial

open _root_.CategoryTheory CategoryTheory Limits Rebound SharedCat Filter
open scoped ENNReal

open P4 Wide

variable {C : Context} (T : Trial C) (N : Type)

/-- Sample a finite number of arcs. Vertex end depths `stop`,
depths for testing equations `depth`, keep readings of pieces
through `keep` (deep enough both to detect and to test). -/
structure Sample where
  road : N → T.E
  good : ∀ j, (road j).Good
  stop : T.I → ℝ
  depth : N → ℝ
  root (j) : depth j ≤ stop (road j).rt
  leaf (j) : depth j ≤ (T.toll (road j)).edge (stop (road j).lf)
  keep : N → ℝ
  enough (j) : depth j ≤ keep j
  reaches (j) : T.detect (road j) ≤ keep j

namespace Sample

variable {T N} (S : T.Sample N) (j : N)

abbrev rt := T.root (S.road j)
abbrev lf := T.leaf (S.road j) (S.good j)

lemma head_root : T.head (S.road j) ≤ C.R.b :=
  (neg_nonpos.mpr (T.budget _).arch_nonneg).trans C.R.b_pos.le

lemma head_leaf : T.head (S.road j) ≤ (T.toll (S.road j)).edge C.R.b :=
  (neg_nonpos.mpr (T.budget _).arch_nonneg).trans
    (neg_nonneg.mpr (Spoke.shiftFee_nonpos _ _ (neg_nonpos.mpr C.R.b_pos.le)))

abbrev vertex (i) := (Betti.band C (T.seat i)).B C.R.b (S.stop i)

abbrev band := Betti.band C (T.stage (S.road j))
abbrev target (k : ℝ) := (S.band j).B (T.head (S.road j)) k

abbrev right : S.vertex (S.road j).rt ⟶ S.target j (S.depth j) :=
  (S.rt j).signed.app
    ((T.root_fits _).le (S.head_root j)) ((T.root_fits _).le (S.root j))

abbrev left : S.vertex (S.road j).lf ⟶ S.target j (S.depth j) :=
  (S.lf j).signed.app
    ((T.leaf_fits _ (S.good j)).allows (S.head_leaf j)) ((T.leaf_fits _ (S.good j)).allows (S.leaf j))

abbrev variableAt : T.I ⊕ N → Log.Raw C.R.A
  | .inl i => S.vertex i
  | .inr k => S.target k (S.keep k)

variable [Fintype N]

abbrev vars := ∏ᶜ S.variableAt

def parts : Parts S.variableAt S.vars := by classical exact .product .finite
abbrev vert (i) : S.vars ⟶ S.vertex i := S.parts.π (.inl i)
abbrev roadVal : S.vars ⟶ S.target j (S.keep j) := S.parts.π (.inr j)

def equation : S.vars ⟶ S.target j (S.depth j) :=
  S.roadVal j ≫ (S.band j).tr le_rfl (S.enough j) -
    (S.vert _ ≫ S.right j - S.vert _ ≫ S.left j)

abbrev forecast := Betti.predict (T.budget (S.road j)).fit (S.keep j)

/-- The solution object K at all prime powers, by scalar equations.
See `factors_iff` for its meaning as test solutions. -/
def solutions : Family S.vars :=
  Finset.univ.inf fun k =>
    pull (S.roadVal k) (S.forecast k).formula ⊓ ker (S.equation k)

/-- In particular `PP.length_formula`: length = common leading
coefficient times log m plus bounded error. -/
theorem solutions_pp : PP S.solutions :=
  pp_inf (fun k => ((S.forecast k).pp.pull _).inf (pp_ker _)) _

theorem solutions_loyal (p) : Loyal p S.solutions := by
  refine loyal_inf (fun k => (Loyal.pull ?_ _).inf (loyal_ker _ _)) _
  refine loyal_of_range (T.record (S.road k) (S.keep k)) ?_ (fun _ => by rw [(S.forecast k).sound])
  intro n
  rw [read_record]
  exact T.read_mono _ p n (S.reaches k)

abbrev length (p) (n) := esize (S.solutions p n)

/-- Transfer any strict upper bound on length/log m at p itself,
to high powers of any other prime. -/
theorem transfer {p} {B : ℝ} (h : S.length p 1 < ENNReal.ofReal (B * Real.log p.val))
    (q : Nat.Primes) :
    ∀ᶠ n : ℕ in atTop, S.length q n < ENNReal.ofReal (B * Real.log (q.val ^ n : ℕ)) :=
  (S.solutions_loyal p).shift S.solutions_pp h q

variable (p : Nat.Primes) (n : ℕ)

abbrev V := (C.R.eye p n).obj S.vars
abbrev coord := S.parts.map (C.R.eye p n)
abbrev Vtx (i) := (T.seat_band p n i).B C.R.b (S.stop i)
abbrev Slot (k) := (T.stage_band (S.road j) p n).B (T.head (S.road j)) k

abbrev v (i) : S.V p n ⟶ S.Vtx p n i := (C.R.eye p n).map (S.vert i)
abbrev w : S.V p n ⟶ S.Slot j p n (S.keep j) := (C.R.eye p n).map (S.roadVal j)

abbrev R := ((S.rt j).arrow p n).app
    (((T.root_fits _).push _ _ _).le (S.head_root j))
    (((T.root_fits _).push _ _ _).le (S.root j))

abbrev L := ((S.lf j).arrow p n).app
    (((T.leaf_fits _ (S.good j)).push _ _ _).allows (S.head_leaf j))
    (((T.leaf_fits _ (S.good j)).push _ _ _).allows (S.leaf j))

omit [Fintype N] in
lemma right_eq : (C.R.eye p n).map (S.right j) = S.R j p n := by
  apply Eq.symm
  exact Band.Hom.push_app _ _ _ _
    ((T.root_fits _).le (S.head_root j)) ((T.root_fits _).le (S.root j))

omit [Fintype N] in
lemma left_eq : (C.R.eye p n).map (S.left j) = S.L j p n := by
  apply Eq.symm
  exact Band.Hom.push_app _ _ _ _
    ((T.leaf_fits _ (S.good j)).allows (S.head_leaf j)) ((T.leaf_fits _ (S.good j)).allows (S.leaf j))

variable {p n} {U : C.R.sat.RAb}

abbrev project (x : U ⟶ S.V p n) (i) := x ≫ S.v p n i
abbrev value (x : U ⟶ S.V p n) := x ≫ S.w j p n

abbrev diff (x : ∀ i, U ⟶ S.Vtx p n i) : U ⟶ S.Slot j p n (S.depth j) :=
  x _ ≫ S.R j p n - x _ ≫ S.L j p n

lemma faces (x : U ⟶ S.V p n) :
    x ≫ (C.R.eye p n).map (S.equation j) =
      S.value j x ≫ (T.stage_band _ p n).tr le_rfl (S.enough j) - S.diff j (S.project x) := by
  simp only [equation, Functor.map_sub,Functor.map_comp, right_eq, left_eq,
    Preadditive.comp_sub, ← Category.assoc]
  rfl

omit [Fintype N] in
lemma forecast_image :
    (S.forecast j).formula p n = imageSubobject (T.read (S.road j) p n (S.keep j)) := by
  rw [(S.forecast j).sound]
  exact congrArg (fun f => imageSubobject f) (T.read_record _ _ _ _)

lemma face_zero (x : U ⟶ S.V p n) :
    x ≫ (C.R.eye p n).map (S.equation j) = 0 ↔
      S.value j x ≫ (T.stage_band _ p n).tr le_rfl (S.enough j) = S.diff j (S.project x) := by
  rw [faces]
  exact sub_eq_zero

/-- Solution variables described by vertex variables and pieces
satisfying the tests through requested depths. The piece here
is unique, since read through `keep` is mono. -/
theorem factors_iff (x : U ⟶ S.V p n) :
    (S.solutions p n).Factors x ↔
    ∀ k, ∃ a : U ⟶ T.JE (S.road k) p n,
      a ≫ T.read _ p n (S.keep k) = S.value k x ∧
      a ≫ T.read _ p n (S.depth k) = S.diff k (S.project x) := by
  simp only [solutions, Finset.inf_apply, ← Subobject.image_le_iff, Finset.le_inf_iff,
    Finset.mem_univ, forall_true_left, Pi.inf_apply, le_inf_iff]
  refine forall_congr' (fun k => ?_)
  have := T.read_mono _ p n (S.reaches k)
  rw [Rebound.ker, Subobject.image_le_kernel_iff, face_zero,
    pull,
    ← Subobject.push_le_iff_le_pull, ← Subobject.image_comp, forecast_image]
  change imageSubobject (S.value k x) ≤ imageSubobject (T.read (S.road k) p n _) ∧ _ ↔ _
  rw [imageSubobject_mono (T.read (S.road k) p n (S.keep k)), Subobject.image_le_iff, Subobject.mk_factors_iff]
  change (∃ a, a ≫ T.read (S.road k) p n (S.keep k) = S.value k x) ∧ _ ↔ _
  constructor
  · rintro ⟨⟨a,r⟩,d⟩
    exact ⟨a,r,by rw [← d, ← r, Category.assoc, read_tr]⟩
  · rintro ⟨a,r,d⟩
    exact ⟨⟨a,r⟩,by rw [← d, ← r, Category.assoc, read_tr]⟩

lemma ext {x y : U ⟶ S.V p n}
    (h : S.project x = S.project y) (k : ∀ j, S.value j x = S.value j y) : x = y :=
  (S.coord p n).π_ext (fun | .inl i => congrFun h i | .inr j => k j)

lemma build (x : ∀ i, U ⟶ S.Vtx p n i) (z : ∀ k, U ⟶ S.Slot k p n (S.keep k)) :
    ∃ y : U ⟶ S.V p n, S.project y = x ∧ ∀ k, S.value k y = z k :=
  ⟨(S.coord p n).lift (fun | .inl i => x i | .inr k => z k),
    funext (fun i => (S.coord p n).lift_π _ (.inl i)),
    fun k => (S.coord p n).lift_π _ (.inr k)⟩

abbrev K (p n) := (S.solutions p n : C.R.sat.RAb)
abbrev val (p n) := S.project (S.solutions p n).arrow

lemma project_comp (f : U ⟶ S.K p n) :
    S.project (f ≫ (S.solutions p n).arrow) = fun i => f ≫ S.val p n i :=
  funext fun _ => Category.assoc ..

lemma factors_comp (f : U ⟶ S.K p n) :
    (S.solutions p n).Factors (f ≫ (S.solutions p n).arrow) :=
  (Subobject.factors_iff ..).mpr ⟨_,rfl⟩

lemma vertex_iff (x : ∀ i, U ⟶ S.Vtx p n i) :
    (∀ k, ∃ a, a ≫ T.read (S.road k) p n (S.depth k) = S.diff k x) ↔
      ∃ f : U ⟶ S.K p n, ∀ i, f ≫ S.val p n i = x i := by
  constructor
  · intro h
    choose a d using h
    obtain ⟨y,rfl,ky⟩ := S.build x (fun k => a k ≫ T.read _ p n (S.keep k))
    have v := (S.factors_iff y).mpr (fun k => ⟨_,(ky k).symm,d k⟩)
    obtain ⟨f,rfl⟩ := (Subobject.factors_iff ..).mp v
    exact ⟨_,congrFun (S.project_comp f).symm⟩
  · rintro ⟨f,h⟩ k
    obtain ⟨a,_,d⟩ := (S.factors_iff _).mp (S.factors_comp f) k
    exact ⟨a,by rw [d,S.project_comp, funext h]⟩

lemma unique (h : ∀ k, T.detect (S.road k) ≤ S.depth k)
    (f g : U ⟶ S.K p n) (e : ∀ i, f ≫ S.val p n i = g ≫ S.val p n i) : f = g := by
  have q : S.project (f ≫ (S.solutions p n).arrow) =
      S.project (g ≫ (S.solutions p n).arrow) := by rw [project_comp,project_comp]; exact funext e
  rw [← cancel_mono (S.solutions p n).arrow]
  refine S.ext q fun k => ?_
  obtain ⟨a,b,r⟩ := (S.factors_iff _).mp (S.factors_comp f) k
  obtain ⟨a',b',r'⟩ := (S.factors_iff _).mp (S.factors_comp g) k
  have := T.read_mono _ p n (h k)
  have l : a = a' := by rw [← cancel_mono (T.read _ p n (S.depth k)), r,r',q]
  rw [← b, ← b', l]

end Sample

namespace Round

variable {T} (R : T.Round) (p : Nat.Primes) (n : ℕ)

/-- Finite stages on a fixed list. -/
abbrev sample (s : ℕ) : T.Sample R.Index where
  road j := j
  good j := R.good _ j.property
  stop _ := R.stop s
  depth j := R.script.range j s
  root j := R.script.range_le j s
  leaf j := R.script.range_edge j s
  keep j := R.script.range j s
  enough _ := le_rfl
  reaches j := R.script.reaches j s

def check (s : ℕ) : (R.test p n).Check s where
  pt := (R.sample s).K p n
  val := (R.sample s).val p n
  unique := (R.sample s).unique (R.sample s).reaches
  good := (R.sample s).vertex_iff

lemma mass (sharp : (R.test p n).Sharp) :
    (R.test p n).mass = ⨅ s, (R.sample s).length p n := by
  classical
  let P : Parts (R.sample 0).vertex _ := Parts.product .finite
  exact Rig.mass_eq (P.map (C.R.eye p n)) (finite_eye _ _ _) sharp (R.check p n)

/-- Transfer via some fixed stage. -/
theorem transfer {p} (sharp : (R.test p 1).Sharp)
    {B : ℝ} (h : (R.test p 1).mass < ENNReal.ofReal (B * Real.log p.val))
    (q : Nat.Primes) :
    ∀ᶠ n in atTop, (R.test q n).Sharp →
      (R.test q n).mass < ENNReal.ofReal (B * Real.log (q.val ^ n : ℕ)) := by
  rw [mass _ _ _ sharp, iInf_lt_iff] at h
  obtain ⟨s, hs⟩ := h
  filter_upwards [(R.sample s).transfer hs q] with n hn sharp'
  rw [mass _ _ _ sharp', iInf_lt_iff]
  exact ⟨s,hn⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.OddTest.Trial.Round
