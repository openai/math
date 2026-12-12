import OAI.Geometry.ExoticSphere.Annulus.BarDegreeBounds

/-!
Contract the degenerate bar words by inserting a unit. Describe the words that attain the lower
degree bound after normalization.
-/

/-! ## Duplicating the first unit -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Annulus.ParallelCores.PlanarLines
open Function OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

variable {X : Cochain}

lemma degree_add (p q : ℤ) : degree p + degree q = degree (p+q) := Prod.ext (add_zero _) rfl

lemma DiscreteChain.induct (h : DiscreteChain X) (r : X → Prop)
    (zero : r 0) (add : ∀ x y, r x → r y → r (x+y))
    (spot : ∀ q x, NonzeroInDegree X q x → r x) (x) : r x := by
  induction x using X.cx.toGrading.induction with
  | A => exact add _ _ ‹_› ‹_›
  | H d x gx =>
    by_cases nx : x = 0
    · rwa [nx]
    obtain ⟨_, q⟩ := d
    obtain rfl := h gx nx
    exact spot q x ⟨gx, nx⟩

lemma DiscreteChain.diff (h : DiscreteChain X) (x) : X.d x = 0 := by
  refine h.induct (fun x => X.d x = 0) (map_zero _) (by intros; simp [*]) ?_ x
  intro q x g
  by_contra n
  exact (by decide : (0 : ℤ)+1 ≠ 0) (h (X.cx.d_mem g.1) n)

def DiscreteChain.proj (h : DiscreteChain X) (q : ℤ) : Hom X X where
  map := X.cx.proj (degree q)
  preservesDegree := by
    intro d x gx
    by_cases e : degree q = d
    · subst d; rwa [X.cx.mem_component.mp gx]
    rw [X.cx.proj_eq_zero_of_ne e gx]
    exact Submodule.zero_mem _
  comm x := by change X.cx.proj _ (X.d x) = X.d _; rw [h.diff,h.diff,map_zero]

def blank (X Y : Cochain) : Hom X Y where
  map := 0
  preservesDegree _ _ _ := Submodule.zero_mem _
  comm _ := (map_zero _).symm

variable {M : BarData} {S : M.Obj → Prop}

namespace BarBounds
variable (p : BarBounds M S) {a b c : M.Obj} {q : ℤ}

def projectZero : Hom (M.D.homComplex a b) (M.D.homComplex a b) := DiscreteChain.proj (p.cyl a b) 0

def projectPositiveLetter : Hom (M.D.homComplex a b) (M.D.homComplex a b) :=
  (M.D.homComplex a b).id.sub p.projectZero

/-- Positive letters used in normalized words, including zero. -/
def PositiveDegree {a b} (x : M.D.homComplex a b) : Prop :=
  ∃ q, x ∈ (M.D.homComplex a b).G (degree q) ∧ 1 ≤ q

lemma Z_pos {x : M.D.homComplex a b} (h : PositiveDegree x) : p.projectZero x = 0 := by
  obtain ⟨q, g, u⟩ := h
  apply (M.D.homComplex a b).cx.proj_eq_zero_of_ne _ g
  intro e; have : 0 = q := congrArg Prod.snd e; omega

lemma plus_pos {x : M.D.homComplex a b} (h : PositiveDegree x) : p.projectPositiveLetter x = x := by
  change x - p.projectZero x = x
  rw [p.Z_pos h, sub_zero]

lemma Z_id (a) : p.projectZero (p.id a) = p.id a :=
  (M.D.homComplex a a).cx.mem_component.mp (p.graded a)

lemma plus_id (a) : p.projectPositiveLetter (p.id a) = 0 := by
  change p.id a - p.projectZero (p.id a) = 0
  rw [p.Z_id, sub_self]

lemma PositiveDegree.comp {x : M.D.homComplex b c} {y : M.D.homComplex a b}
    (hx : PositiveDegree x) (hy : PositiveDegree y) : PositiveDegree ((M.D.comp a b c).e x y) := by
  obtain ⟨q, g, u⟩ := hx
  obtain ⟨r, k, v⟩ := hy
  exact ⟨q+r, degree_add q r ▸ (M.D.comp a b c).deg g k, by omega⟩

lemma casesT {n} (r : M.L.T (n+1) b → Prop)
    (zero : r 0) (add : ∀ x y, r x → r y → r (x+y))
    (pos : ∀ a x k, PositiveDegree x → r ((M.L.cons n a b).e x k))
    (unit : ∀ k, r ((M.L.cons n b b).e (p.id b) k))
    (k) : r k := by
  induction k using M.L.cons_induction with
  | _zero => exact zero
  | _add => exact add _ _ ‹_› ‹_›
  | _cons a x k =>
    induction x using DiscreteChain.induct (p.cyl a b) with
    | zero => simpa
    | add => rw [map_add,LinearMap.add_apply]; exact add _ _ ‹_› ‹_›
    | spot q x g =>
      have qp := p.lowerBoundC a b g
      by_cases qp' : 1 ≤ q
      · exact pos a x k ⟨q, g.1, qp'⟩
      obtain rfl : q = 0 := by omega
      have e := p.diag ⟨_, g⟩
      subst a
      have h : NonzeroInDegree _ 0 (p.id b) := by
        refine ⟨p.graded _, fun z => g.2 ?_⟩
        simpa [z] using (p.before x).symm
      obtain ⟨t, rfl⟩ := p.scalar b h g.1
      rw [map_smul, LinearMap.smul_apply, ← map_smul]
      apply unit

def projectPositive : ∀ n b, Hom (M.L.T n b) (M.L.T n b)
  | 0, b => (M.L.C b).id
  | n+1, b => M.L.cases fun a => ((M.L.cons n a b).arg₁ p.projectPositiveLetter).arg₂ (projectPositive n a)

def prependUnit (n b) : Hom (M.L.T n b) (M.L.T (n+1) b) where
  map := (M.L.cons n b b).e (p.id b)
  preservesDegree d _ g := zero_add d ▸ (M.L.cons n b b).deg (p.graded _) g
  comm x := by
    let g : p.id b ∈ (M.D.homComplex b b).G 0 := p.graded _
    change _ = (M.L.T _ _).d _
    rw [(M.L.cons n b b).diff g, DiscreteChain.diff (p.cyl b b) (p.id b), sign_zero]
    simp

def contractHomotopy : ∀ n b, Hom (M.L.T n b) (M.L.T (n+1) b)
  | 0, _ => blank _ _
  | n+1, b => M.L.cases fun a =>
    let c := M.L.cons (n+1) a b
    ((c.arg₁ p.projectZero).arg₂ (p.prependUnit n a)).sub
      ((c.arg₁ p.projectPositiveLetter).arg₂ (contractHomotopy n a))

variable {n : ℕ}

lemma P_cons (n a b x k) : p.projectPositive (n+1) b ((M.L.cons n a b).e x k) =
    (M.L.cons n a b).e (p.projectPositiveLetter x) (p.projectPositive n a k) := by rw [projectPositive,LeftModule.cases_cons]; rfl

lemma K_cons (n a b x k) : p.contractHomotopy (n+1) b ((M.L.cons n a b).e x k) =
    (M.L.cons (n+1) a b).e (p.projectZero x) ((M.L.cons n a a).e (p.id a) k) -
      (M.L.cons (n+1) a b).e (p.projectPositiveLetter x) (p.contractHomotopy n a k) := by rw [contractHomotopy,LeftModule.cases_cons]; rfl

lemma K_pos {x : M.D.homComplex a b} (gx : PositiveDegree x) (k) :
    p.contractHomotopy (n+1) b ((M.L.cons n a b).e x k) =
    -(M.L.cons (n+1) a b).e x (p.contractHomotopy n a k) := by
  simp [K_cons, p.Z_pos gx, p.plus_pos gx]

lemma K_unit (n b k) :
    p.contractHomotopy (n+1) b ((M.L.cons n b b).e (p.id b) k) =
    (M.L.cons (n+1) b b).e (p.id b) ((M.L.cons n b b).e (p.id b) k) := by
  simp [K_cons, p.Z_id, p.plus_id]

lemma K_zero (b k) : p.contractHomotopy 0 b k = 0 := rfl

lemma P_zero (b k) : p.projectPositive 0 b k = k := rfl

lemma Tact_id (n b k) : (M.L.TailAction n b b).e (p.id b) k = k := by
  cases n with
  | zero => exact p.acts k
  | succ =>
    induction k using M.L.cons_induction with
    | _zero => simp
    | _add => simp [*]
    | _cons => rw [LeftModule.act_cons,p.after]

private def homotopyBoundary (n b) : M.L.T (n+1) b →ₗ[ℂ] M.L.T (n+1) b :=
  ((M.L.τ (n+1) b).comp (p.contractHomotopy (n+1) b)).map +
    ((p.contractHomotopy n b).comp (M.L.τ n b)).map

private lemma V_eq (n b k) : p.homotopyBoundary n b k =
    M.L.τ (n+1) b (p.contractHomotopy (n+1) b k) + p.contractHomotopy n b (M.L.τ n b k) := rfl

private lemma V_unit (n b k) :
    p.homotopyBoundary n b ((M.L.cons n b b).e (p.id b) k) = p.contractHomotopy n b k := by
  rw [p.V_eq, p.K_unit, LeftModule.τ_cons, p.Tact_id]
  cases n with
  | zero => rw [LeftModule.τ_zero,p.Tact_id,sub_self]; exact zero_add _
  | succ =>
    rw [LeftModule.τ_cons, p.Tact_id, CochainMap.map_sub, p.K_unit, map_sub]
    abel

private lemma V_step {x : M.D.homComplex a b} (gx : PositiveDegree x) (n k) :
    p.homotopyBoundary (n+1) b ((M.L.cons (n+1) a b).e x k) =
    (M.L.cons (n+1) a b).e x (p.homotopyBoundary n a k) +
      p.contractHomotopy (n+1) b ((M.L.TailAction (n+1) a b).e x k) -
      (M.L.TailAction (n+2) a b).e x (p.contractHomotopy (n+1) a k) := by
  rw [p.V_eq, p.V_eq, p.K_pos gx, CochainMap.map_neg, LeftModule.τ_cons,
    LeftModule.τ_cons, CochainMap.map_sub, p.K_pos gx, map_add]
  abel

private lemma V_pos {x : M.D.homComplex a b} (gx : PositiveDegree x) (k) :
    p.homotopyBoundary n b ((M.L.cons n a b).e x k) =
    (M.L.cons n a b).e x (p.projectPositive n a k - k) := by
  induction n generalizing a b with
  | zero =>
    rw [p.V_eq, p.K_pos gx, p.K_zero, p.K_zero, p.P_zero]
    simp
  | succ n ih =>
    induction k using p.casesT with
    | zero => simp
    | add _ _ i j =>
      rw [map_add, map_add, i, j, ← map_add, CochainMap.map_add]
      congr 1; abel
    | pos c y k gy =>
      rw [p.V_step gx, LeftModule.act_cons, p.K_pos (gx.comp gy), p.K_pos gy,
        map_neg, LeftModule.act_cons, ih gy, p.P_cons, p.plus_pos gy, map_sub]
      abel
    | unit =>
      rw [p.V_step gx, p.V_unit, LeftModule.act_cons, p.before, p.K_pos gx,
        p.K_unit, LeftModule.act_cons, p.before, p.P_cons, p.plus_id]
      simp

def project (n) : Hom (M.layer n) (M.layer n) :=
  M.cases fun b => (M.pairLayer n b).arg₂ (p.projectPositive n b)

def raise (n) : Hom (M.layer n) (M.layer (n+1)) :=
  M.cases fun b => (M.pairLayer (n+1) b).arg₂ (p.contractHomotopy n b)

lemma project_box (n b z k) :
    p.project n ((M.pairLayer n b).e z k) = (M.pairLayer n b).e z (p.projectPositive n b k) := by
  rw [project, BarData.cases_pairLayer]; rfl

lemma raise_box (n b z k) :
    p.raise n ((M.pairLayer n b).e z k) = (M.pairLayer (n+1) b).e z (p.contractHomotopy n b k) := by
  rw [raise, BarData.cases_pairLayer]; rfl

lemma project_zero (x) : p.project 0 x = x := by
  induction x using M.layer_induction with
  | _zero => simp
  | _add => simp [*]
  | _box => rw [project_box,P_zero]

lemma contraction (n x) :
    M.faceSum (n+1) (p.raise (n+1) x) + p.raise n (M.faceSum n x) =
      x - p.project (n+1) x := by
  induction x using M.layer_induction with
  | _zero => simp
  | _add _ _ i j =>
    simp only [CochainMap.map_add]
    rw [add_add_add_comm, i, j]; abel
  | _box b z k =>
    suffices (M.first (n+1) b).e z (p.contractHomotopy (n+1) b k) +
        p.raise n ((M.first n b).e z k) =
        (M.pairLayer (n+1) b).e z (p.homotopyBoundary n b k + k - p.projectPositive (n+1) b k) by
      rw [← eq_sub_iff_add_eq] at this
      rw [raise_box, project_box, M.face_pairLayer, M.face_pairLayer, CochainMap.map_sub, raise_box,
          this, p.V_eq]
      simp only [map_sub, map_add]
      abel
    induction k using p.casesT with
    | zero => simp
    | add _ _ i j =>
      simp only [CochainMap.map_add, map_add, map_sub]
      rw [add_add_add_comm, i, j]
      simp only [map_add, map_sub]; abel
    | pos a x k gx =>
      rw [p.K_pos gx, map_neg, M.first_cons, M.first_cons, raise_box, p.V_pos gx,
        p.P_cons, p.plus_pos gx, map_sub]
      simp only [map_sub, map_add]
      abel
    | unit =>
      rw [p.K_unit, M.first_cons, M.first_cons, p.ends, p.V_unit, p.P_cons, p.plus_id, raise_box]
      simp [add_comm]

end BarBounds

variable {n : ℕ} {a b : M.Obj}

def minimalWordT {S : M.Obj → Prop} (n) (hb : S b) : Submodule ℂ (M.L.T n b) :=
  LinearMap.range ((incl M S).T n ⟨b, hb⟩).map

def minimalWord (M : BarData) (S : M.Obj → Prop) (n) : Submodule ℂ (M.layer n) :=
  LinearMap.range ((incl M S).layer n).map

lemma minimalWordT_start (hb : S b) (x) : x ∈ minimalWordT 0 hb := ⟨x, rfl⟩

lemma minimalWordT_cons {ha : S a} (hb : S b) (x) {k} (h : k ∈ minimalWordT n ha) :
    (M.L.cons n a b).e x k ∈ minimalWordT (n+1) hb := by
  obtain ⟨k, rfl⟩ := h
  exact ⟨_, (incl M S).T_cons n ⟨a, ha⟩ ⟨b, hb⟩ x k⟩

lemma minimalWord_box {hb : S b} (z) {k} (h : k ∈ minimalWordT n hb) :
    (M.pairLayer n b).e z k ∈ minimalWord M S n := by
  obtain ⟨k, rfl⟩ := h
  exact ⟨_, (incl M S).layer_box n ⟨b, hb⟩ z k⟩

lemma minimalWord_down {x} (h : x ∈ minimalWord M S (n+1)) : M.faceSum n x ∈ minimalWord M S n := by
  obtain ⟨x, rfl⟩ := h
  exact ⟨_, (incl M S).layer_face n x⟩

namespace BarBounds
variable (p : BarBounds M S)

private lemma minimalWordK (b : (sub M S).Obj) (k) :
    p.contractHomotopy n b.val ((incl M S).T n b k) ∈ minimalWordT (n+1) b.property := by
  induction n generalizing b with
  | zero =>
    rw [K_zero]
    exact Submodule.zero_mem _
  | succ n ih =>
    induction k using (sub M S).L.cons_induction with
    | _zero =>
      rw [CochainMap.map_zero, CochainMap.map_zero]
      exact Submodule.zero_mem _
    | _add =>
      rw [CochainMap.map_add, CochainMap.map_add]
      exact Submodule.add_mem _ ‹_› ‹_›
    | _cons a x k =>
      rw [BarMap.T_cons]
      erw [p.K_cons]
      have g : _ ∈ minimalWordT n a.property := ⟨k, rfl⟩
      exact Submodule.sub_mem _
        (minimalWordT_cons _ _ (minimalWordT_cons a.property _ g))
        (minimalWordT_cons _ _ (ih a k))

lemma minimalWord_raise {x} (h : x ∈ minimalWord M S n) : p.raise n x ∈ minimalWord M S (n+1) := by
  obtain ⟨x, rfl⟩ := h
  change p.raise n ((incl M S).layer n x) ∈ _
  induction x using (sub M S).layer_induction with
  | _zero => simp
  | _add =>
    rw [CochainMap.map_add, CochainMap.map_add]
    exact Submodule.add_mem _ ‹_› ‹_›
  | _box b z k =>
    rw [BarMap.layer_box, p.raise_box]
    exact minimalWord_box _ (p.minimalWordK b k)

end BarBounds
end Annulus.ParallelCores.PlanarLines

end

end OAI.Geometry.ExoticSphere

/-! ## The line in each word -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Annulus.ParallelCores.PlanarLines
open Function OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

variable {ι : Type} {X : Cochain} {q : ℤ}

section TensorSums
variable {A B : ι → Cochain} (a : ∀ i, DiscreteChain (A i)) (b : ∀ i, DiscreteChain (B i))

include a b in
lemma tensorSum_homogeneous_induction (d) (r : tensorSum A B → Prop)
    (zero : r 0) (add : ∀ x y, r x → r y → r (x+y))
    (wrap : ∀ i p x q y, NonzeroInDegree _ p x → NonzeroInDegree _ q y → d = degree (p+q) →
      r ((TensorSum.wrap A B i).e x y))
    (t : tensorSum A B) (gt : t ∈ (tensorSum A B).G d) : r t := by
  rw [← (tensorSum A B).cx.mem_component.mp gt]
  clear gt
  induction t using TensorSum.induction with
  | zero => rwa [map_zero]
  | add => rw [map_add]; exact add _ _ ‹_› ‹_›
  | step i x y =>
    induction x using DiscreteChain.induct (a i) with
    | zero => simpa
    | add => rw [map_add,LinearMap.add_apply,map_add]; exact add _ _ ‹_› ‹_›
    | spot p x gx =>
      induction y using DiscreteChain.induct (b i) with
      | zero => simpa
      | add => rw [map_add,map_add]; exact add _ _ ‹_› ‹_›
      | spot q y gy =>
        have g := (TensorSum.wrap A B i).deg gx.1 gy.1
        rw [degree_add] at g
        by_cases e : d = degree (p+q)
        · subst d
          rw [(tensorSum A B).cx.mem_component.mp g]
          exact wrap _ _ _ _ _ gx gy rfl
        rwa [(tensorSum A B).cx.proj_eq_zero_of_ne e g]

include a b in
lemma discreteChain_tensorSum : DiscreteChain (tensorSum A B) := by
  intro d t gt nz
  by_contra h
  exact nz (tensorSum_homogeneous_induction a b d (· = 0) rfl (by simp)
    (fun _ _ _ _ _ _ _ e => (h (by rw [e])).elim) t gt)

/-- At the minimum q any nonzero projected term lies in the span of the vectors u. -/
def Minimum (f : Hom X X) (p : ℤ) (u : ι → X) : Prop :=
  ∀ q x, x ∈ X.G (degree q) → f x ≠ 0 →
    p ≤ q ∧ (p = q → f x ∈ Submodule.span ℂ (Set.range u))

open scoped Classical in
/-- One chosen term of a requested q, zero if none available. -/
def chosenGenerator (X : Cochain) (p : ℤ) : X :=
  if h : HasDegree X p then h.choose else 0

lemma chosenGenerator_mem (X p) : chosenGenerator X p ∈ X.G (degree p) := by
  unfold chosenGenerator
  split
  · exact (‹HasDegree X p›.choose_spec).1
  exact Submodule.zero_mem _

lemma DimensionAtMostOne.span {p} (n : DimensionAtMostOne X p)
    (x : X) (gx : x ∈ X.G (degree p)) : ∃ t : ℂ, x = t • chosenGenerator X p := by
  by_cases hx : x = 0
  · exact ⟨0, by simp [hx]⟩
  have h : HasDegree X p := ⟨x, gx, hx⟩
  rw [chosenGenerator, dite_eq_left h]
  exact n h.choose_spec gx

include a b in
lemma minimum_tensorSum {J K : Type}
    (f : ∀ i, Hom (A i) (A i)) (g : ∀ i, Hom (B i) (B i))
    (t : Hom (tensorSum A B) (tensorSum A B)) (p q : ℤ)
    (v : ∀ i, J → B i) (w : K → tensorSum A B)
    (fst : ∀ i h x, NonzeroInDegree _ h x → f i x ≠ 0 → p ≤ h)
    (thin : ∀ i, DimensionAtMostOne (A i) p)
    (snd : ∀ i, Minimum (g i) q (v i))
    (wins : ∀ i j, (TensorSum.wrap A B i).e (chosenGenerator _ p) (v i j) ∈ Set.range w)
    (eqn : ∀ i x y, t ((TensorSum.wrap A B i).e x y) =
      (TensorSum.wrap A B i).e (f i x) (g i y)) :
    Minimum t (p+q) w := by
  intro s z hz
  refine tensorSum_homogeneous_induction a b _ (fun z => t z ≠ 0 → p+q ≤ s ∧
    (p+q = s → t z ∈ Submodule.span ℂ (Set.range w))) (by simp) ?_ ?_ z hz
  · intro x y i j
    rw [t.map_add]
    by_cases n : t x = 0
    · rwa [n, zero_add]
    by_cases m : t y = 0
    · rwa [m, add_zero]
    exact fun _ => ⟨(i n).1, fun e => Submodule.add_mem _ ((i n).2 e) ((j m).2 e)⟩
  · intro i h x k y hx hy e
    obtain rfl : s = h+k := congrArg Prod.snd e
    rw [eqn]
    intro nz
    have one := fst i h x hx (fun n => nz (by simp [n]))
    obtain ⟨two, H⟩ := snd i k y hy.1 (fun n => nz (by simp [n]))
    refine ⟨add_le_add one two, fun e => ?_⟩
    obtain rfl : p = h := by omega
    obtain ⟨r, l⟩ := DimensionAtMostOne.span (thin i) (f i x) ((f i).preservesDegree hx.1)
    rw [l, map_smul, LinearMap.smul_apply]
    refine Submodule.smul_mem _ _ ?_
    have a' : Submodule.span ℂ (Set.range (v i)) ≤ Submodule.comap
        ((TensorSum.wrap A B i).e (chosenGenerator _ p)) (Submodule.span ℂ (Set.range w)) :=
      Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact Submodule.subset_span (wins i j))
    exact a' (H (by omega))

end TensorSums

variable {M : BarData} {S : M.Obj → Prop}

lemma DiscreteBar.tails (h : DiscreteBar M) (n b) : DiscreteChain (M.L.T n b) := by
  induction n generalizing b with
  | zero => exact h.lhs b
  | succ _ ih => exact discreteChain_tensorSum (fun _ => h.cyl _ b) ih

lemma DiscreteBar.layers (h : DiscreteBar M) (n) : DiscreteChain (M.layer n) :=
  discreteChain_tensorSum h.rhs (h.tails n)

namespace BarBounds
variable (p : BarBounds M S) {n : ℕ}

def tip : ∀ {n} (b), (Fin n → M.Obj) → M.L.T n b
  | 0, b, _ => chosenGenerator (M.L.C b) p.l
  | n+1, b, w =>
    (M.L.cons n (w 0) b).e (chosenGenerator _ 1) (tip (w 0) (w ∘ Fin.succ))

def word (w : Fin (n+1) → M.Obj) : M.layer n :=
  (M.pairLayer n (w 0)).e (chosenGenerator _ p.r) (p.tip (w 0) (w ∘ Fin.succ))

lemma plus_lowerBound {a b} (q x) (g : NonzeroInDegree (M.D.homComplex a b) q x)
    (n : p.projectPositiveLetter x ≠ 0) :
    1 ≤ q := by
  have e := p.lowerBoundC _ _ g
  by_contra h
  obtain rfl : q = 0 := by omega
  have gz : p.projectZero x = x := (M.D.homComplex a b).cx.mem_component.mp g.1
  exact n (sub_eq_zero.mpr gz.symm)

theorem minTip (n b) : Minimum (p.projectPositive n b) (n+p.l) (p.tip b) := by
  induction n generalizing b with
  | zero =>
    rw [Nat.cast_zero, zero_add]
    intro q x gx
    rw [P_zero]
    intro nz
    refine ⟨p.lowerBoundL _ ⟨gx, nz⟩, ?_⟩
    rintro rfl
    obtain ⟨r, g⟩ := DimensionAtMostOne.span (p.thinL _) x gx
    change x = r • p.tip b (Fin.elim0) at g
    rw [g]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self _))
  | succ n ih =>
    rw [Nat.cast_succ, add_comm (n : ℤ), add_assoc]
    refine minimum_tensorSum (fun a => p.cyl a b) (p.tails n)
      (fun _ => p.projectPositiveLetter) (p.projectPositive n) (p.projectPositive (n+1) b) _ _ p.tip _
      (fun _ => p.plus_lowerBound) (fun _ => p.thinC _ _) ih ?_
      (fun a => p.P_cons n a b)
    intro a w
    refine ⟨Fin.cons a w, ?_⟩
    rw [tip]
    simp only [show (Fin.cons a w) ∘ Fin.succ = w by ext; simp]
    rfl

theorem minLayer (n) : Minimum (p.project n) (p.r + (n+p.l)) p.word := by
  refine minimum_tensorSum p.rhs (p.tails n) (fun a => (M.R.C a).id)
    (p.projectPositive n) (p.project n) _ _ p.tip _
    (fun _ _ _ g _ => p.lowerBoundR _ g) p.thinR (p.minTip n) ?_
    (p.project_box n)
  intro a w
  refine ⟨Fin.cons a w, ?_⟩
  rw [word]
  simp only [show (Fin.cons a w) ∘ Fin.succ = w by ext; simp]
  rfl

lemma word_ne (w : Fin (n+1) → M.Obj) (h : p.word w ≠ 0) :
    NonzeroInDegree _ p.r (chosenGenerator (M.R.C (w 0)) p.r) ∧ p.tip (w 0) (w ∘ Fin.succ) ≠ 0 := by
  rw [word] at h
  exact ⟨⟨chosenGenerator_mem .., fun z => h (by simp [z])⟩, fun z => h (by simp [z])⟩

lemma tip_ne (b) (w : Fin (n+1) → M.Obj) (h : p.tip b w ≠ 0) :
    NonzeroInDegree _ 1 (chosenGenerator (M.D.homComplex (w 0) b) 1) ∧ p.tip (w 0) (w ∘ Fin.succ) ≠
      0 := by
  rw [tip] at h
  exact ⟨⟨chosenGenerator_mem .., fun z => h (by simp [z])⟩, fun z => h (by simp [z])⟩

lemma tip_has (w : Fin (n+1) → M.Obj) (h : p.tip (w 0) (w ∘ Fin.succ) ≠ 0) :
    HasDegree (M.L.C (w (Fin.last n))) p.l ∧
    ∀ i : Fin n, HasDegree (M.D.homComplex (w i.succ) (w i.castSucc)) 1 := by
  induction n with
  | zero => exact ⟨⟨_,chosenGenerator_mem ..,h⟩,fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨t, h'⟩ := p.tip_ne _ _ h
    obtain ⟨l, u⟩ := ih _ h'
    refine ⟨l, Fin.cases ?_ ?_⟩
    · exact ⟨_, t⟩
    · exact u

lemma tip_minimalWord (b) (w : Fin n → M.Obj) (hb : S b) (g : ∀ i, S (w i)) :
    p.tip b w ∈ minimalWordT n hb := by
  induction n generalizing b with
  | zero => exact minimalWordT_start hb _
  | succ _ ih =>
    exact minimalWordT_cons hb _ (ih _ _ (g 0) (fun i => g i.succ))

lemma word_minimalWord (w : Fin (n+1) → M.Obj) (g : ∀ i, S (w i)) :
    p.word w ∈ minimalWord M S n :=
  minimalWord_box _ (p.tip_minimalWord _ _ (g 0) (fun i => g i.succ))

end BarBounds
end Annulus.ParallelCores.PlanarLines

end

end OAI.Geometry.ExoticSphere
