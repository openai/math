import Mathlib.Algebra.FiveLemma
import Mathlib.Tactic.Abel

/-!
Homology of a chain complex indexed by the natural numbers is computed as cycles modulo boundaries.
Short exact sequences induce connecting maps and long exact sequences on homology.
-/

/-! ## Chain complexes computing integral or rational homology -/

namespace OAI.AlgebraicTopology

noncomputable section

open Function LinearMap
universe u v w w' w''
variable (k : Type u) [CommRing k]

structure NatChainComplex where
  M : ℕ → Type v
  [addCommGroup : ∀ n, AddCommGroup (M n)]
  [moduleInst : ∀ n, Module k (M n)]
  d : ∀ {n}, M (n+1) →ₗ[k] M n
  d_d : ∀ {n} (x : M (n+2)), d (d x) = 0

attribute [instance] NatChainComplex.addCommGroup NatChainComplex.moduleInst
namespace NatChainComplex
variable {k}
variable {A : NatChainComplex.{u, v} k} {B : NatChainComplex.{u, w} k}
  {C : NatChainComplex.{u, w'} k}
variable {i j n : ℕ}

def Z (A : NatChainComplex k) (n) : Submodule k (A.M n) := match n with
  | 0 => ⊤
  | _+1 => ker A.d

abbrev IsCycle (A : NatChainComplex k) {n} (x : A.M n) := x ∈ A.Z n

abbrev IsBoundary (A : NatChainComplex k) {n} (x : A.M n) : Prop := x ∈ LinearMap.range A.d

variable {x y : A.M n}
namespace IsCycle

lemma degree_zero (x : A.M 0) : A.IsCycle x := Submodule.mem_top

lemma iff_d_eq_zero (x : A.M (n+1)) : A.IsCycle x ↔ A.d x = 0 := mem_ker

lemma d (x : A.M (n+1)) : A.IsCycle (A.d x) := by cases n with
  | zero => exact degree_zero _
  | succ n => exact A.d_d x

lemma sub (h : A.IsCycle x) (w : A.IsCycle y) : A.IsCycle (x-y) := (A.Z n).sub_mem h w

lemma add (h : A.IsCycle x) (w : A.IsCycle y) : A.IsCycle (x+y) := (A.Z n).add_mem h w

lemma smul (h : A.IsCycle x) (r : k) : A.IsCycle (r•x) := (A.Z n).smul_mem r h

lemma zero : A.IsCycle (0 : A.M n) := (A.Z n).zero_mem

end IsCycle
namespace IsBoundary

lemma d (x : A.M (n+1)) : A.IsBoundary (A.d x) := ⟨x, rfl⟩

lemma sub (h : A.IsBoundary x) (w : A.IsBoundary y) : A.IsBoundary (x-y) :=
  (LinearMap.range A.d).sub_mem h w

lemma add (h : A.IsBoundary x) (w : A.IsBoundary y) : A.IsBoundary (x+y) :=
  (LinearMap.range A.d).add_mem h w

lemma zero : A.IsBoundary (0 : A.M n) := (LinearMap.range A.d).zero_mem

lemma iff_exists_preimage (x : A.M n) : A.IsBoundary x ↔ ∃ w, A.d w = x := mem_range

lemma isCycle (e : A.IsBoundary x) : A.IsCycle x := by obtain ⟨_, rfl⟩ := e; exact IsCycle.d _

end IsBoundary

def boundary (A : NatChainComplex k) (n) := (LinearMap.range A.d).comap (A.Z n).subtype

abbrev H (A : NatChainComplex k) (n : ℕ) := A.Z n ⧸ A.boundary n

abbrev cl (x : A.M n) (hx : A.IsCycle x) : A.H n := (A.boundary n).mkQ ⟨x, hx⟩

theorem eq_cl (x : A.H n) : ∃ (z : _) (h : A.IsCycle z), x = cl z h :=
  Submodule.Quotient.induction_on _ x fun y => ⟨y, y.2, rfl⟩

theorem cl_eq (hx : A.IsCycle x) (hy : A.IsCycle y) : cl x hx = cl y hy ↔ A.IsBoundary (x-y) :=
  Submodule.Quotient.eq _

theorem cl_zero (hx : A.IsCycle x) : cl x hx = 0 ↔ A.IsBoundary x := Submodule.Quotient.mk_eq_zero _

lemma cl_sub (hx : A.IsCycle x) (hy : A.IsCycle y) : cl (x-y) (hx.sub hy) = cl x hx-cl y hy :=
  map_sub (A.boundary n).mkQ (⟨x, hx⟩ : A.Z n) ⟨y, hy⟩

lemma cl_add (hx : A.IsCycle x) (hy : A.IsCycle y) : cl (x+y) (hx.add hy) = cl x hx+cl y hy :=
  map_add (A.boundary n).mkQ (⟨x, hx⟩ : A.Z n) ⟨y, hy⟩

lemma cl_smul (r : k) (hx : A.IsCycle x) : cl (r•x) (hx.smul r) = r • cl x hx :=
  map_smul (A.boundary n).mkQ r (⟨x, hx⟩ : A.Z n)

def ExactAt (A : NatChainComplex k) (n : ℕ) : Prop := ∀ x : A.M n, A.IsCycle x → A.IsBoundary x

lemma exactAt_iff_eq_zero : ExactAt A n ↔ ∀ x : A.H n, x = 0 := by
  constructor
  · intro h x; obtain ⟨x, hx, rfl⟩ := eq_cl x; exact (cl_zero _).mpr (h x hx)
  exact fun h x hx => (cl_zero hx).mp (h (cl x hx))

lemma exactAt_iff_subsingleton : ExactAt A n ↔ Subsingleton (A.H n) :=
  exactAt_iff_eq_zero.trans ⟨fun h => ⟨fun x y => (h x).trans (h y).symm⟩, fun h _ => h.elim ..⟩

structure Hom (A : NatChainComplex.{u, v} k) (B : NatChainComplex.{u, w} k) where
  f : ∀ {n}, A.M n →ₗ[k] B.M n
  comm : ∀ {n} (x : A.M (n+1)), B.d (f x) = f (A.d x)

namespace Hom
variable (L L' : A.Hom B) (T : B.Hom C)

@[ext] lemma ext (h : ∀ n (x : A.M n), L.f x = L'.f x) : L = L' := by
  cases L; cases L'; congr; funext n; exact LinearMap.ext (h n)

def trans : Hom A C :=
  ⟨T.f ∘ₗ L.f, fun x => (T.comm _).trans (congrArg (fun y => T.f y) (L.comm x))⟩

def id (A : NatChainComplex.{u, v} k) : Hom A A := ⟨LinearMap.id, fun _ => rfl⟩

def zero : Hom A B := ⟨0, fun _ => B.d.map_zero⟩

def add : Hom A B := ⟨L.f+L'.f, fun x => by simp only [add_apply, map_add, L.comm, L'.comm]⟩

def sub : Hom A B := ⟨L.f-L'.f, fun x => by simp only [sub_apply, map_sub, L.comm, L'.comm]⟩

theorem map_cycle (hx : A.IsCycle x) : B.IsCycle (L.f x) := by
  cases n with
  | zero => exact IsCycle.degree_zero _
  | succ n => exact (IsCycle.iff_d_eq_zero _).mpr (by rw [L.comm, (IsCycle.iff_d_eq_zero _).mp hx,map_zero])

theorem map_boundary (hx : A.IsBoundary x) : B.IsBoundary (L.f x) := by
  obtain ⟨x, rfl⟩ := hx; rw [←L.comm]; exact IsBoundary.d _

def homologyMap (n) : A.H n →ₗ[k] B.H n :=
  (A.boundary n).mapQ (B.boundary n) ((L.f.comp (A.Z n).subtype).codRestrict _ fun x => L.map_cycle
      x.2)
    fun x h => L.map_boundary (show A.IsBoundary x.val from h)

theorem homologyMap_cl (hx : A.IsCycle x) :
    L.homologyMap n (cl x hx) = cl (L.f x) (L.map_cycle hx) := rfl

lemma homologyMap_comp : (L.trans T).homologyMap n = (T.homologyMap n).comp (L.homologyMap n) := by
  apply LinearMap.ext; intro x; obtain ⟨x, hx, rfl⟩ := eq_cl x; rfl

lemma homologyMap_id : (id A).homologyMap n = LinearMap.id := by
  apply LinearMap.ext; intro x; obtain ⟨x, hx, rfl⟩ := eq_cl x; rfl

lemma homologyMap_zero : (zero : A.Hom B).homologyMap n = 0 := by
  apply LinearMap.ext; intro x; obtain ⟨x, hx, rfl⟩ := eq_cl x; exact (cl_zero _).mpr IsBoundary.zero

lemma homologyMap_add : (L.add L').homologyMap n = L.homologyMap n+L'.homologyMap n := by
  apply LinearMap.ext; intro x; obtain ⟨x, hx, rfl⟩ := eq_cl x; exact cl_add (L.map_cycle hx) (L'.map_cycle hx)

lemma homologyMap_sub : (L.sub L').homologyMap n = L.homologyMap n-L'.homologyMap n := by
  apply LinearMap.ext; intro x; obtain ⟨x, hx, rfl⟩ := eq_cl x; exact cl_sub (L.map_cycle hx) (L'.map_cycle hx)

theorem injective_iff :
    Injective (L.homologyMap n) ↔ ∀ x : A.M n, A.IsCycle x → B.IsBoundary (L.f x) →
      A.IsBoundary x := by
  constructor
  · intro h x e w
    exact (cl_zero e).mp (h ((show L.homologyMap n (cl x e) =
            0 from (cl_zero (L.map_cycle e)).mpr w).trans
      (L.homologyMap n).map_zero.symm))
  intro h x y e
  obtain ⟨x, hx, rfl⟩ := eq_cl x; obtain ⟨y, hy, rfl⟩ := eq_cl y
  apply (cl_eq ..).mpr (h _ (hx.sub hy) ?_)
  rw [map_sub]; exact (cl_eq ..).mp (show cl _ (L.map_cycle hx) = cl _ (L.map_cycle hy) from e)

theorem surjective_iff :
    Surjective (L.homologyMap n) ↔ ∀ x : B.M n, B.IsCycle x → ∃ y, A.IsCycle y ∧
      B.IsBoundary (L.f y-x) := by
  constructor
  · intro h x e; obtain ⟨y, hy⟩ := h (cl x e); obtain ⟨z, hz, rfl⟩ := eq_cl y; exact ⟨z, hz, (cl_eq ..).mp (show cl _ (L.map_cycle hz) = cl _ e from hy)⟩
  intro h x; obtain ⟨z, hz, rfl⟩ := eq_cl x; obtain ⟨y, hy, e⟩ := h z hz
  exact ⟨cl y hy, (cl_eq (L.map_cycle hy) hz).mpr e⟩

abbrev QuasiIso (L : A.Hom B) := ∀ n, Bijective (L.homologyMap n)

def equiv (h : Bijective (L.homologyMap n)) : A.H n ≃ₗ[k] B.H n := LinearEquiv.ofBijective _ h

lemma QuasiIso.comp {L : A.Hom B} {T : B.Hom C} (h : L.QuasiIso) (w : T.QuasiIso) :
    (L.trans T).QuasiIso := by
  intro n; rw [homologyMap_comp]; exact (w n).comp (h n)

theorem quasiIso_of_bijective (h : ∀ n, Bijective (@L.f n)) : L.QuasiIso := by
  intro n; refine ⟨(L.injective_iff).2 fun x _ H => ?_, L.surjective_iff.mpr fun x hx => ?_⟩
  · obtain ⟨y, r⟩ := H; obtain ⟨z, rfl⟩ := (h _).surjective y
    exact ⟨z, (h _).1 (by rw [← L.comm, r])⟩
  obtain ⟨y, rfl⟩ := (h _).2 x
  refine ⟨y, ?_, by rw [sub_self]; exact IsBoundary.zero⟩
  cases n with
  | zero => exact IsCycle.degree_zero _
  | succ n => exact (IsCycle.iff_d_eq_zero y).mpr ((h _).1 (by rw [map_zero,← L.comm, (IsCycle.iff_d_eq_zero _).mp hx]))

lemma exactAt_iff (h : Bijective (L.homologyMap n)) : ExactAt A n ↔ ExactAt B n := by
  rw [exactAt_iff_subsingleton, exactAt_iff_subsingleton]; constructor
  · intro; exact h.2.subsingleton
  intro; exact h.1.subsingleton

end Hom

end NatChainComplex

end

end OAI.AlgebraicTopology

namespace OAI.AlgebraicTopology.NatChainComplex

noncomputable section

open Function LinearMap
universe u v₁ v₂ v₃ w₁ w₂ w₃
variable {k : Type u} [CommRing k]
variable {A : NatChainComplex.{u, v₁} k} {B : NatChainComplex.{u, v₂} k}
  {C : NatChainComplex.{u, v₃} k}
variable {n : ℕ} {f : A.Hom B} {g : B.Hom C}

structure ShortExact (f : A.Hom B) (g : B.Hom C) : Prop where
  inj : ∀ n, Injective (@f.f n)
  surj : ∀ n, Surjective (@g.f n)
  exactAtMiddle : ∀ n, Function.Exact (@f.f n) (@g.f n)

namespace ShortExact
variable (S : ShortExact f g)
variable {x x' : A.M n} {y y' : B.M (n+1)} {z z' : C.M (n+1)}
include S
local notation:3 x" ⇶ "y => Function.Exact x y
lemma comp_eq_zero : f.trans g = .zero :=
  Hom.ext _ _ fun m => (S.exactAtMiddle m).apply_apply_eq_zero

lemma reflects_cycle (h : B.IsCycle (f.f x)) : A.IsCycle x := by
  cases n with
  | zero => exact IsCycle.degree_zero _
  | succ n =>
    replace h : B.d (f.f x) = 0 := h; apply (IsCycle.iff_d_eq_zero x).2; apply S.inj _; rw [← f.comm, h, map_zero]

private lemma exists_connecting_cycle (e : C.IsCycle z) :
    ∃ (x : _) (_ : A.IsCycle (n := n) x) (y : B.M (n+1)), g.f y = z ∧ B.d y = f.f x := by
  obtain ⟨y, rfl⟩ := S.surj (n+1) z
  obtain ⟨x, hx⟩ :=
    (S.exactAtMiddle n (B.d y)).mp (by rw [← g.comm, (IsCycle.iff_d_eq_zero _).mp e])
  exact ⟨x, S.reflects_cycle (by rw [hx]; exact IsCycle.d _), y, rfl, hx.symm⟩

private def connectingClass (z : C.M (n+1)) (e : C.IsCycle z) : A.H n :=
  cl (S.exists_connecting_cycle e).choose ((S.exists_connecting_cycle e).choose_spec.choose)

private lemma connectingClass_well_defined (a : g.f y = z) (a' : g.f y' = z') (b : B.d y = f.f x)
    (b' : B.d y' = f.f x')
    (w : C.IsBoundary (z-z')) : A.IsBoundary (x-x') := by
  obtain ⟨d, hd⟩ := w
  obtain ⟨d, rfl⟩ := S.surj _ d
  obtain ⟨s, hs⟩ :=
    (S.exactAtMiddle _ (y-y'-B.d d)).mp (by rw [map_sub, map_sub, ← g.comm, hd, a, a', sub_self])
  exact ⟨s, (S.inj n) (by rw [← f.comm, hs, map_sub, B.d_d, sub_zero, map_sub, b, b', map_sub])⟩

private lemma connectingClass_eq (a : g.f y = z) (b : B.d y = f.f x) (e : C.IsCycle z)
    (E : A.IsCycle x) :
    S.connectingClass z e = cl x E := by
  obtain ⟨l, hl, W⟩ := (S.exists_connecting_cycle e).choose_spec.choose_spec
  exact (cl_eq ..).mpr (S.connectingClass_well_defined hl a W b (by rw [sub_self]; exact IsBoundary.zero))

private def connectingOnCycles : C.Z (n+1) →ₗ[k] A.H n where
  toFun z := S.connectingClass z z.2
  map_add' := by
    rintro ⟨z, hz⟩ ⟨q, hq⟩; obtain ⟨x, e, y, ey, b⟩ := S.exists_connecting_cycle (n := n) hz; obtain ⟨r, E, u, eu, B⟩ := S.exists_connecting_cycle (n := n) hq
    refine (S.connectingClass_eq (x := x+r) (y := y+u) ?_ ?_ _ (e.add E)).trans ?_
    · rw [map_add, eu, ey]; rfl
    · rw [map_add, b, B, map_add]
    exact (cl_add e E).trans (congrArg₂ (·+·) (S.connectingClass_eq ey b hz e).symm
        (S.connectingClass_eq eu B hq E).symm)
  map_smul' := by
    rintro a ⟨z, hz⟩; obtain ⟨x, e, y, ey, b⟩ := S.exists_connecting_cycle (n := n) hz
    change S.connectingClass (_ : C.M (n+1)) _ = a•_
    refine (S.connectingClass_eq (x := a•x) (y := a•y) ?_ ?_ _ (e.smul a)).trans ?_
    · rw [map_smul, ey]; rfl
    · rw [map_smul, b, map_smul]
    exact (cl_smul a e).trans (congrArg (a•·) (S.connectingClass_eq ey b hz e).symm)

def δ (n : ℕ) : C.H (n+1) →ₗ[k] A.H n :=
  (C.boundary _).liftQ S.connectingOnCycles (by
    rintro ⟨z, hz⟩ (e : C.IsBoundary z); change S.connectingClass z hz = 0
    obtain ⟨t, rfl⟩ := e; obtain ⟨l, rfl⟩ := S.surj _ t
    exact (S.connectingClass_eq (x := 0) (y := B.d l) (g.comm _).symm ((B.d_d _).trans (map_zero _).symm) _ IsCycle.zero).trans ((cl_zero ..).mpr IsBoundary.zero))

theorem δ_cl (e : C.IsCycle z) (E : A.IsCycle x) (a : g.f y = z) (b : B.d y = f.f x) :
    S.δ n (cl z e) = cl x E :=
  S.connectingClass_eq a b e E

theorem exact_middle : f.homologyMap n ⇶ g.homologyMap n := by
  apply exact_of_comp_of_mem_range
  · rw [← Hom.homologyMap_comp, S.comp_eq_zero, Hom.homologyMap_zero]
  intro x h; obtain ⟨z, e, rfl⟩ := eq_cl x
  obtain ⟨t, W⟩ := (cl_zero ..).mp (show cl _ (g.map_cycle e) = 0 from h)
  obtain ⟨t, rfl⟩ := S.surj _ t
  obtain ⟨x, hx⟩ := (S.exactAtMiddle _ (z-B.d t)).mp (by rw [map_sub, ← g.comm, W, sub_self])
  have hx' : A.IsCycle x := S.reflects_cycle (by rw [hx]; exact e.sub (IsCycle.d _))
  refine ⟨cl x hx', (cl_eq (f.map_cycle hx') e).mpr ?_⟩; rw [hx]; exact ⟨-t, by rw [map_neg]; abel⟩

theorem exact_right : g.homologyMap (n+1) ⇶ S.δ n := by
  apply exact_of_comp_of_mem_range
  · apply LinearMap.ext; intro x; obtain ⟨z, e, rfl⟩ := eq_cl x
    exact (S.δ_cl (g.map_cycle e) IsCycle.zero rfl (((IsCycle.iff_d_eq_zero _).mp e).trans
          f.f.map_zero.symm)).trans ((cl_zero ..).mpr IsBoundary.zero)
  intro x h; obtain ⟨z, e, rfl⟩ := eq_cl x; obtain ⟨x, E, y, W, I⟩ := S.exists_connecting_cycle e
  obtain ⟨x, rfl⟩ := (cl_zero E).mp ((S.δ_cl e E W I).symm.trans h)
  have V : B.IsCycle (y-f.f x) := (IsCycle.iff_d_eq_zero _).2 (by rw [map_sub, f.comm, I, sub_self])
  have M : g.f (y-f.f x)=z := by rw [map_sub,W,(S.exactAtMiddle _).apply_apply_eq_zero,sub_zero]
  refine ⟨cl _ V, (cl_eq (g.map_cycle V) e).mpr ?_⟩; rw [M, sub_self]; exact IsBoundary.zero

theorem exact_left : S.δ n ⇶ f.homologyMap n := by
  apply exact_of_comp_of_mem_range
  · apply LinearMap.ext; intro x; obtain ⟨z, e, rfl⟩ := eq_cl x; obtain ⟨x, E, y, W, I⟩ := S.exists_connecting_cycle e
    change f.homologyMap n (S.δ n (cl z e)) = 0
    rw [S.δ_cl e E W I]; exact (cl_zero ..).mpr (show B.IsBoundary (f.f x) from ⟨y, I⟩)
  intro x h; obtain ⟨x, e, rfl⟩ := eq_cl x
  obtain ⟨t, H⟩ := (cl_zero ..).mp (show cl _ (f.map_cycle e) = 0 from h)
  have W : C.IsCycle (g.f t) :=
    (IsCycle.iff_d_eq_zero _).mpr (by rw [g.comm, H, (S.exactAtMiddle _).apply_apply_eq_zero])
  exact ⟨cl _ W, S.δ_cl W e rfl H⟩

theorem surjective_zero : Surjective (g.homologyMap 0) := g.surjective_iff.mpr fun z _ => by
  obtain ⟨y, rfl⟩ := S.surj 0 z; exact ⟨y, IsCycle.degree_zero _, by rw [sub_self]; exact IsBoundary.zero⟩

theorem δ_bijective_of_acyclic (e : ∀ n, ExactAt B n) : Bijective (S.δ n) := by
  refine ⟨(injective_iff_eq_zero_of_exact S.exact_right).mpr (LinearMap.ext ?_),
    (surjective_iff_eq_zero_of_exact S.exact_left).mpr (LinearMap.ext ?_)⟩
  · intro x; rw [exactAt_iff_eq_zero.mp (e _) x, map_zero]; rfl
  intro x; exact exactAt_iff_eq_zero.mp (e _) _

variable {D : NatChainComplex.{u, w₁} k} {E : NatChainComplex.{u, w₂} k}
  {F : NatChainComplex.{u, w₃} k}
 {f' : D.Hom E} {g' : E.Hom F} (L : ShortExact f' g')
 {p : A.Hom D} {q : B.Hom E} {r : C.Hom F}
 (a : p.trans f' = f.trans q) (b : q.trans g' = g.trans r)
include L a b

theorem δ_natural : (L.δ n) ∘ₗ (r.homologyMap (n+1)) = (p.homologyMap n) ∘ₗ (S.δ n) := by
  apply LinearMap.ext; intro x; obtain ⟨x, hx, rfl⟩ := eq_cl x; obtain ⟨z, E, y, W, I⟩ := S.exists_connecting_cycle hx
  change L.δ n (r.homologyMap (n+1) (cl x _)) = p.homologyMap n (S.δ n (cl x _))
  rw [S.δ_cl hx E W I]
  apply L.δ_cl (r.map_cycle hx) (p.map_cycle E) (y := q.f y)
  · exact (show g'.f (q.f y) = r.f (g.f y) from congrArg (fun (R : B.Hom F) => R.f y) b).trans
      (congrArg _ W)
  rw [q.comm, I]; exact congrArg (fun (R : A.Hom _) => R.f z) a.symm

theorem quasiIso_right (P : p.QuasiIso) (Q : q.QuasiIso) : r.QuasiIso := by
  have J (n) : (f'.homologyMap n) ∘ₗ (p.homologyMap n) = (q.homologyMap n) ∘ₗ (f.homologyMap n) := by rw [← Hom.homologyMap_comp,← Hom.homologyMap_comp, a]
  have K (n) : (g'.homologyMap n) ∘ₗ (q.homologyMap n) = (r.homologyMap n) ∘ₗ (g.homologyMap n) := by rw [← Hom.homologyMap_comp,← Hom.homologyMap_comp,b]
  rintro (_|n); exacts [bijective_of_surjective_of_bijective_of_right_exact _ _ _ _ _ _ _
    (J _) (K _) S.exact_middle L.exact_middle (P _).2 (Q _) S.surjective_zero L.surjective_zero,
    bijective_of_surjective_of_bijective_of_bijective_of_injective _ _ _ _ _ _ _ _ _ _ _ _ _
      (J (n+1)) (K _) (S.δ_natural L a b) (J _) S.exact_middle S.exact_right S.exact_left L.exact_middle L.exact_right L.exact_left
      (P _).2 (Q _) (P _) (Q _).1]

end ShortExact

end

end OAI.AlgebraicTopology.NatChainComplex

/-! ## Subcomplexes, relative groups -/

namespace OAI.AlgebraicTopology.NatChainComplex

noncomputable section

open Function LinearMap
universe u v w w'
variable {k : Type u} [CommRing k]
variable {A : NatChainComplex.{u, v} k} {B : NatChainComplex.{u, w} k}
  {C : NatChainComplex.{u, w'} k}
variable {n : ℕ}

structure Subcomplex (A : NatChainComplex.{u, v} k) where
  S : ∀ {n}, Submodule k (A.M n)
  d_mem : ∀ {n} {x : A.M (n+1)}, x ∈ S → A.d x ∈ S

namespace Subcomplex
variable (T L : A.Subcomplex) (U : B.Subcomplex) (V : C.Subcomplex)
variable {x y : A.M n}

abbrev IsSubcomplexOf (T U : Subcomplex A) := ∀ n, @T.S n ≤ U.S

abbrev MapsInto (T : A.Subcomplex) (U : B.Subcomplex) (f : A.Hom B) := ∀ n, @T.S n ≤ U.S.comap f.f

theorem MapsInto.comp {f : A.Hom B} {g : B.Hom C} {T U V} (p : MapsInto T U f)
    (q : MapsInto U V g) :
    MapsInto T V (f.trans g) :=
  fun n x hx => q _ (show f.f x ∈ U.S from p n hx)

def obj : NatChainComplex.{u, v} k where
  M n := @T.S n
  d := (A.d ∘ₗ T.S.subtype).codRestrict _ fun x => T.d_mem x.2
  d_d x := Subtype.ext (A.d_d x.1)

def inc : T.obj.Hom A := ⟨T.S.subtype, fun _ => rfl⟩

abbrev term (x : A.M n) (e : x ∈ T.S) : T.obj.M n := ⟨x, e⟩

theorem isCycle_iff (h : x ∈ T.S) : T.obj.IsCycle (T.term x h) ↔ A.IsCycle x :=
  ⟨fun e => T.inc.map_cycle e, fun e => by cases n with
    | zero => exact IsCycle.degree_zero _
    | succ n => exact (IsCycle.iff_d_eq_zero _).mpr (Subtype.ext ((IsCycle.iff_d_eq_zero _).mp e))⟩

def rel : NatChainComplex.{u, v} k where
  M n := A.M n ⧸ T.S
  d := T.S.mapQ T.S A.d fun _ hx => T.d_mem hx
  d_d := fun {_} x => Submodule.Quotient.induction_on _ x fun y => show T.S.mkQ (A.d (A.d y)) = T.S.mkQ 0 from
    congrArg _ (A.d_d y)

def proj : A.Hom T.rel := ⟨T.S.mkQ, fun _ => rfl⟩

theorem shortExact : ShortExact T.inc T.proj :=
  ⟨fun _ => Subtype.val_injective, fun _ => Submodule.mkQ_surjective _, fun n => exact_subtype_mkQ
      (@T.S n)⟩

theorem proj_eq_zero : T.proj.f x = 0 ↔ x ∈ T.S := Submodule.Quotient.mk_eq_zero _

theorem proj_eq : T.proj.f x = T.proj.f y ↔ x-y ∈ T.S := Submodule.Quotient.eq _

theorem repr (x : T.rel.M n) : ∃ w, T.proj.f w = x := T.shortExact.surj n x

variable {T U V L} {f : A.Hom B} {g : B.Hom C}
variable (h : MapsInto T U f)

def restrictMap : Hom T.obj U.obj :=
  ⟨(f.f ∘ₗ T.S.subtype).codRestrict _ fun x => h _ x.2, fun x => Subtype.ext (f.comm x.val)⟩

def quotientMap : Hom T.rel U.rel :=
  ⟨T.S.mapQ U.S f.f (h _), fun x => by obtain ⟨y, rfl⟩ := T.repr x; exact congrArg (fun x => U.proj.f x) (f.comm y)⟩

lemma proj_quotientMap : T.proj.trans (quotientMap h) = f.trans U.proj := Hom.ext _ _ fun _ _ => rfl

abbrev inclusionOfLE (p : IsSubcomplexOf T L) : Hom T.obj L.obj :=
  restrictMap (T := T) (U := L) (f := .id A) p

abbrev quotientOfLE (p : IsSubcomplexOf T L) : Hom T.rel L.rel :=
  quotientMap (T := T) (U := L) (f := .id A) p

lemma inclusionOfLE_inc {p : IsSubcomplexOf T L} : (inclusionOfLE p).trans L.inc = T.inc :=
  Hom.ext _ _ fun _ _ => rfl

-- Representation of relative classes.
abbrev IsRelCycle (T : Subcomplex A) (x : A.M n) := T.rel.IsCycle (T.proj.f x)

abbrev IsRelBoundary (T : Subcomplex A) (x : A.M n) := T.rel.IsBoundary (T.proj.f x)

variable (T)

theorem isRelCycle_iff (x : A.M (n+1)) : T.IsRelCycle x ↔ A.d x ∈ T.S := by
  rw [IsRelCycle, IsCycle.iff_d_eq_zero, T.proj.comm, T.proj_eq_zero]

theorem isRelBoundary_iff (x : A.M n) : T.IsRelBoundary x ↔ ∃ y, A.d y-x ∈ T.S := by
  constructor
  · intro hx; obtain ⟨y, r⟩ := hx; obtain ⟨z, rfl⟩ := T.repr y; exact ⟨z, T.proj_eq.mp ((T.proj.comm _).symm.trans r)⟩
  rintro ⟨y, h⟩; exact ⟨T.proj.f y, (T.proj.comm _).trans (T.proj_eq.mpr h)⟩

variable {T}

lemma IsRelCycle.of_cycle (hx : A.IsCycle x) : T.IsRelCycle x := T.proj.map_cycle hx

lemma IsRelCycle.of_mem (hx : x ∈ T.S) : T.IsRelCycle x := by
  rw [IsRelCycle, T.proj_eq_zero.mpr hx]; exact IsCycle.zero

lemma IsRelCycle.mono (e : T.IsRelCycle x) (p : IsSubcomplexOf T L) : L.IsRelCycle x :=
  (quotientOfLE p).map_cycle e

lemma IsRelBoundary.mono (e : T.IsRelBoundary x) (p : IsSubcomplexOf T L) : L.IsRelBoundary x :=
  (quotientOfLE p).map_boundary e

lemma IsRelCycle.sub (hx : T.IsRelCycle x) (hy : T.IsRelCycle y) : T.IsRelCycle (x-y) := by
  rw [IsRelCycle, map_sub]; exact IsCycle.sub hx hy

lemma IsRelBoundary.of_boundary (hx : A.IsBoundary x) : T.IsRelBoundary x := T.proj.map_boundary hx

lemma IsRelBoundary.of_mem (hx : x ∈ T.S) : T.IsRelBoundary x := by
  rw [IsRelBoundary, T.proj_eq_zero.mpr hx]; exact IsBoundary.zero

lemma IsRelBoundary.add (hx : T.IsRelBoundary x) (hy : T.IsRelBoundary y) :
    T.IsRelBoundary (x+y) := by
  rw [IsRelBoundary, map_add]; exact IsBoundary.add hx hy

abbrev relClass (x : A.M n) (hx : T.IsRelCycle x) : T.rel.H n := cl (T.proj.f x) hx

lemma relClass_eq (hx : T.IsRelCycle x) (hy : T.IsRelCycle y) :
    relClass x hx = relClass y hy ↔ T.IsRelBoundary (x-y) := by
  rw [relClass, relClass, cl_eq, ← map_sub]

lemma relClass_eq_zero (hx : T.IsRelCycle x) : relClass x hx = 0 ↔ T.IsRelBoundary x := cl_zero hx

lemma exists_relClass (x : T.rel.H n) : ∃ (z : A.M n) (hz : T.IsRelCycle z), relClass z hz = x := by
  obtain ⟨z, hz, rfl⟩ := eq_cl x; obtain ⟨x, rfl⟩ := T.repr z; exact ⟨x, hz, rfl⟩

lemma exactAt_rel_iff : T.rel.ExactAt n ↔ ∀ x : A.M n, T.IsRelCycle x → T.IsRelBoundary x := by
  refine ⟨fun h x => h (T.proj.f x), fun h x e => ?_⟩
  obtain ⟨z, rfl⟩ := T.repr x; exact h z e

variable (T L)

def plus : Subcomplex A :=
  ⟨T.S⊔L.S, fun h => by
    obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp h; rw [map_add]; exact Submodule.mem_sup.mpr ⟨_, T.d_mem hx, _, L.d_mem hy, rfl⟩⟩

def inter : Subcomplex A := ⟨T.S⊓L.S, fun ⟨hx, hy⟩ => ⟨T.d_mem hx, L.d_mem hy⟩⟩

lemma mem_plus : x ∈ (T.plus L).S ↔ ∃ a ∈ T.S, ∃ b ∈ L.S, a+b = x := Submodule.mem_sup

lemma le_plus_left : IsSubcomplexOf T (T.plus L) := fun _ => le_sup_left

lemma le_plus_right : IsSubcomplexOf L (T.plus L) := fun _ => le_sup_right

lemma inter_le_left : IsSubcomplexOf (T.inter L) T := fun _ => inf_le_left

lemma inter_le_right : IsSubcomplexOf (T.inter L) L := fun _ => inf_le_right

@[ext] theorem ext (p : ∀ n, @T.S n = L.S) : T = L := by
  cases T; cases L; congr; funext n; exact p n

end Subcomplex

end

end OAI.AlgebraicTopology.NatChainComplex

/-! ## Small-chain inclusion condition -/

namespace OAI.AlgebraicTopology.NatChainComplex.Subcomplex

noncomputable section

open Function LinearMap
universe u v
variable {k : Type u} [CommRing k] {C : NatChainComplex.{u, v} k} {T U : C.Subcomplex}

structure AcyclicQuotient (T U : C.Subcomplex) : Prop where
 le : IsSubcomplexOf T U
 exists_preimage_mod : ∀ {n} {x : C.M n}, x ∈ U.S → T.IsRelCycle x → ∃ y ∈ U.S, x-C.d y ∈ T.S

lemma AcyclicQuotient.quasiIso_inclusion (w : AcyclicQuotient T U) :
    (inclusionOfLE w.le).QuasiIso := by
 intro n; refine ⟨(inclusionOfLE _).injective_iff.mpr ?_, (inclusionOfLE _).surjective_iff.mpr ?_⟩
 · intro x _ h; obtain ⟨y, hy⟩ := h
   have e : C.d y.val = x.val := congrArg (fun u => U.inc.f u) hy
   obtain ⟨z, hz, u⟩ := w.exists_preimage_mod y.2 ((T.isRelCycle_iff y.val).2 (show C.d y.val ∈ T.S from e.symm ▸ x.2)); exact ⟨T.term _ u, Subtype.ext (show C.d (y.val-C.d z) = x.val by rw [map_sub, C.d_d, sub_zero, e])⟩
 intro x hx; have a : C.IsCycle (U.inc.f x) := U.inc.map_cycle hx
 obtain ⟨y, hy, b⟩ := w.exists_preimage_mod (show U.inc.f x ∈ U.S from x.2) (IsRelCycle.of_cycle a)
 refine ⟨T.term _ b, (T.isCycle_iff b).2 (a.sub (IsCycle.d _)), ⟨-U.term y hy, ?_⟩⟩
 apply Subtype.ext; change C.d (-y) = x.val-C.d y-x.val; rw [map_neg]; abel

end

end OAI.AlgebraicTopology.NatChainComplex.Subcomplex

namespace OAI.AlgebraicTopology.NatChainComplex

noncomputable section

open Function LinearMap Subcomplex
universe u v w w'
variable {k : Type u} [CommRing k]
variable (A : NatChainComplex.{u, v} k) (B : NatChainComplex.{u, w} k)
  {C : NatChainComplex.{u, w'} k}
variable {n : ℕ}

def biprod : NatChainComplex.{u, max v w} k := { M := fun n => A.M n × B.M n, d := LinearMap.prodMap A.d B.d, d_d := fun x => Prod.ext (A.d_d x.1) (B.d_d x.2) }

namespace biprod

def i₁ : A.Hom (A.biprod B) := ⟨inl k _ _, fun _ => Prod.ext rfl (map_zero B.d)⟩

def i₂ : B.Hom (A.biprod B) := ⟨inr k _ _, fun _ => Prod.ext (map_zero A.d) rfl⟩

def π₁ : (A.biprod B).Hom A := ⟨fst k _ _, fun _ => rfl⟩

def π₂ : (A.biprod B).Hom B := ⟨snd k _ _, fun _ => rfl⟩

variable {A B}

def mk (f : Hom C A) (g : Hom C B) : Hom C (A.biprod B) :=
  ⟨f.f.prod g.f, fun x => Prod.ext (f.comm x) (g.comm x)⟩

def elim (f : A.Hom C) (g : B.Hom C) : Hom (A.biprod B) C :=
  ((π₁ _ _).trans f).add ((π₂ _ _).trans g)
-- Biproduct identities imply same on homology.
variable (A B)

lemma sum_comp_eq_id :
    ((π₁ A B).trans (i₁ A B)).add ((π₂ A B).trans (i₂ A B))=.id (A.biprod B) := by
  apply Hom.ext; intro m x; exact Prod.ext (add_zero x.1) (zero_add x.2)

lemma inl_fst : (i₁ A B).trans (π₁ A B)=.id A := Hom.ext _ _ fun _ _ => rfl

lemma inr_snd : (i₂ A B).trans (π₂ A B)=.id B := Hom.ext _ _ fun _ _ => rfl

lemma inl_snd : (i₁ A B).trans (π₂ A B) = .zero := Hom.ext _ _ fun _ _ => rfl

lemma inr_fst : (i₂ A B).trans (π₁ A B) = .zero := Hom.ext _ _ fun _ _ => rfl

def homologyEquiv (n) : (A.biprod B).H n ≃ₗ[k] A.H n × B.H n :=
 LinearEquiv.ofLinearMap (((π₁ A B).homologyMap n).prod ((π₂ A B).homologyMap n))
   (((i₁ A B).homologyMap n).coprod ((i₂ A B).homologyMap n)) (by
   apply LinearMap.ext; rintro ⟨x, y⟩; apply Prod.ext
   · change (π₁ A B).homologyMap n ((i₁ A B).homologyMap n x+(i₂ A B).homologyMap n y) = x
     rw [map_add, ←LinearMap.comp_apply, ←LinearMap.comp_apply, ←Hom.homologyMap_comp, ←Hom.homologyMap_comp, inl_fst, inr_fst, Hom.homologyMap_zero, Hom.homologyMap_id]; exact add_zero _
   change (π₂ A B).homologyMap n ((i₁ A B).homologyMap n x+(i₂ A B).homologyMap n y) = y
   rw [map_add, ←LinearMap.comp_apply, ←LinearMap.comp_apply, ←Hom.homologyMap_comp, ←Hom.homologyMap_comp, inl_snd, inr_snd, Hom.homologyMap_zero, Hom.homologyMap_id]; exact zero_add _)
 (LinearMap.ext fun x => DFunLike.congr_fun (x := x) (show (i₁ A B).homologyMap n ∘ₗ (π₁ A B).homologyMap n + (i₂ A B).homologyMap n ∘ₗ (π₂ A B).homologyMap n = LinearMap.id from by
   rw [← Hom.homologyMap_comp, ← Hom.homologyMap_comp, ← Hom.homologyMap_add, sum_comp_eq_id, Hom.homologyMap_id]))

end biprod
namespace Subcomplex
variable {A B} (T L : Subcomplex A)

def diagonal : Hom (T.inter L).obj (T.obj.biprod L.obj) :=
  biprod.mk (inclusionOfLE (T.inter_le_left L)) (inclusionOfLE (T.inter_le_right L))

def difference : Hom (T.obj.biprod L.obj) (T.plus L).obj :=
  biprod.elim (inclusionOfLE (T.le_plus_left L)) (Hom.zero.sub (inclusionOfLE (T.le_plus_right L)))

lemma difference_apply (x : (T.obj.biprod L.obj).M n) : (T.plus L).inc.f ((T.difference L).f x) =
    T.inc.f ((biprod.π₁ _ _).f x)-L.inc.f ((biprod.π₂ _ _).f x) := by change (x.1).1+(0-x.2.1) = x.1.1 -x.2.1; abel

lemma shortExact_sum : ShortExact (T.diagonal L) (T.difference L) := by
  refine ⟨fun n x y h => Subtype.ext ?_, fun n y => ?_, fun n x => ?_⟩
  · exact congrArg (fun x : (T.obj.biprod L.obj).M _ => x.1.1) h
  · obtain ⟨x, hx, z, hz, e⟩ := (T.mem_plus L).1 y.2
    refine ⟨(⟨x, hx⟩, ⟨-z, L.S.neg_mem hz⟩), Subtype.ext ?_⟩
    refine (T.difference_apply L _).trans ?_; change x - -z = y.1; rwa [sub_neg_eq_add]
  constructor
  · intro h
    have W : x.1.1 = x.2.1 :=
      sub_eq_zero.mp ((T.difference_apply L _).symm.trans (by rw [h, map_zero]))
    have a : x.1.1 ∈ L.S := W.symm ▸ x.2.2
    exact ⟨(T.inter L).term x.1.1 ⟨x.1.2, a⟩, Prod.ext rfl (Subtype.ext W)⟩
  rintro ⟨y, rfl⟩; apply (T.plus L).shortExact.inj n; rw [difference_apply, map_zero]; exact sub_self y.1

end Subcomplex

end

end OAI.AlgebraicTopology.NatChainComplex

/-!
## Chain homotopies

Both standard homology effect & control relative subcomplexes.
-/

namespace OAI.AlgebraicTopology.NatChainComplex

noncomputable section

open Function LinearMap Subcomplex
universe u v w w'
variable {k : Type u} [CommRing k]
variable {A : NatChainComplex.{u, v} k} {B : NatChainComplex.{u, w} k}
  {C : NatChainComplex.{u, w'} k}
variable {n : ℕ} {f g h : Hom A B}

structure Homotopy (f g : Hom A B) where
  l : ∀ {n}, A.M n →ₗ[k] B.M (n+1)
  comm_zero : ∀ x : A.M 0, f.f x-g.f x = B.d (l x)
  comm_succ : ∀ {n} (x : A.M (n+1)), f.f x-g.f x = B.d (l x)+l (A.d x)

namespace Homotopy
variable (O : Homotopy f g) (P : C.Hom A)

def trans (K : Homotopy g h) : Homotopy f h :=
  ⟨O.l+K.l, fun x => by rw [← sub_add_sub_cancel (f.f x) (g.f x),O.comm_zero,K.comm_zero,add_apply,map_add], fun x => by
   rw [← sub_add_sub_cancel (f.f x) (g.f x), O.comm_succ, K.comm_succ, add_apply, add_apply, map_add]; abel⟩

def pre : Homotopy (P.trans f) (P.trans g) :=
  ⟨O.l ∘ₗ P.f, fun x => O.comm_zero (P.f x), fun x => (O.comm_succ (P.f x)).trans
      (congrArg₂ (·+·) rfl (congrArg (fun y => O.l y) (P.comm x)))⟩

include O in
theorem homologyMap_eq : f.homologyMap n = g.homologyMap n := by
  apply LinearMap.ext; intro x; obtain ⟨x, hx, rfl⟩ := eq_cl x
  rw [f.homologyMap_cl, g.homologyMap_cl, cl_eq]; refine ⟨O.l x, ?_⟩
  cases n with
  | zero => rw [O.comm_zero]
  | succ n => rw [O.comm_succ,(IsCycle.iff_d_eq_zero _).mp hx,map_zero,add_zero]

abbrev Preserves (T : A.Subcomplex) (U : B.Subcomplex) := ∀ n, @T.S n ≤ U.S.comap O.l

end Homotopy

end

end OAI.AlgebraicTopology.NatChainComplex
