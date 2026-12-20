module
public import OAI.NumberTheory.EllipticRank.Low.Fast

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
set_option synthInstance.maxSize 4096

variable {G : Scale} {K : Sig G} {C : HX G K}

structure Drawer (q : Compiler C) {P : Probe} (d : P → ℝˢ) (A : P → K.Wire) where
  T : Obj.{3}
  ne : Nonempty T
  zone : ∀ p, T → C.Zone (A p)
  fast {I : Obj.{3}} (g : I → P) (k : I → T) :
    IsInternal g → IsInternal k → q.Fast (fun i => d (g i)) (fun i => zone (g i) (k i))
  cover {I : Obj.{3}} (g : I → P) (Z : ∀ i, C.Zone (A (g i))) :
    IsInternal g → q.Fast (fun i => d (g i)) Z →
    ∃ k : I → T, IsInternal k ∧ ∀ i, zone (g i) (k i) = Z i

section
variable {P I : Obj} {D : P → Obj} (h : IsInternal D)

theorem open_section {g : I → P} (hg : IsInternal g) {t : I → ISections D}
    (ht : IsInternal t) :
    Boxed (fun i => h.sec (t i) (g i)) := by
  obtain ⟨_,rfl⟩ := h
  obtain ⟨_,rfl⟩ := hg; obtain ⟨_,rfl⟩ := ht
  unfold Boxed; is_internal

theorem fill_section (base : ISections D) {g : I → P} (hg : IsInternal g)
    {x : ∀ i, D (g i)} (hx : Boxed x) :
    ∃ t : I ⟶ᵢ ISections D, ∀ i, h.sec (t i) (g i) = x i := by
  obtain ⟨_,rfl⟩ := h
  obtain ⟨g,rfl⟩ := hg; obtain ⟨x,_,rfl⟩ := hx.sections
  revert base
  standardize
  classical
  intro base
  exact ⟨fun i => Function.update base (g i) (x i),fun i => Function.update_self ..⟩

end

theorem Cold.drawer (q : Cold C) {P : Probe} {d : P → ℝˢ} {A : P → K.Wire}
    (hd : Legal d) (hA : Legal A) (ok : ∀ p, 0 ≤ d p ∧ d p ≼ q.A) :
    Nonempty (Drawer q.toCompiler d A) := by
  obtain ⟨c⟩ := q.catalog hd.internal hA ok
  obtain ⟨_,b,_⟩ := c.cover (fun p => p) _ (by is_internal)
    ((q.bot hA).relax (fun p => (ok p).1))
  exact ⟨{
    T := ISections c.code
    ne := ⟨b.code⟩
    zone := fun p t => c.zone p (c.intern.sec t p)
    fast := fun g _ hg ht => c.fast g _ hg (open_section _ hg ht)
    cover := fun g Z hg hZ => by
      obtain ⟨x,hx,e⟩ := c.cover g Z hg hZ
      obtain ⟨t,w⟩ := fill_section c.intern b.code hg hx
      exact ⟨t,isInternal_arr _,fun i => by rw [w]; exact e i⟩
    }⟩

structure PairDrawer (q : Compiler C) {P : Probe} {J : Obj.{0}}
    (d : J → ℝˢ) (A : P → K.Wire) where
  T : Obj.{3}
  ne : Nonempty T
  zone : ∀ p, J → T → C.Zone (A p)
  fast {I : Obj.{3}} (g : I → P) (j : I → J) (k : I → T) :
    IsInternal g → IsInternal j → IsInternal k →
    q.Fast (fun i => d (j i)) (fun i => zone (g i) (j i) (k i))
  cover {I : Obj.{3}} (g : I → P) (j : I → J) :
    IsInternal g → IsInternal j → ∀ Z : ∀ i, C.Zone (A (g i)),
    q.Fast (fun i => d (j i)) Z →
    ∃ k : I → T, IsInternal k ∧ ∀ i, zone (g i) (j i) (k i) = Z i

theorem pair_in {I P J : Obj} (R : (I → P) → (I → J) → Prop)
    {g : I → P} {j : I → J} (hg : IsInternal g) (hj : IsInternal j)
    (h : ∀ f : I ⟶ᵢ (P ×ᵢ J), R (fun i => ifst (f i)) (fun i => isnd (f i))) :
    R g j := by
  obtain ⟨g,rfl⟩ := hg; obtain ⟨j,rfl⟩ := hj
  obtain ⟨f,e⟩ : IsInternal (fun i => ipair (g i) (j i)) := by is_internal
  specialize h f
  rw [← e] at h
  simpa only [ifst_ipair,isnd_ipair] using h

theorem Cold.pairDrawer (q : Cold C) {P : Probe} {J : Obj.{0}} [Testable J]
    {d : J → ℝˢ} {A : P → K.Wire}
    (hd : Legal d) (hA : Legal A) (ok : ∀ j, 0 ≤ d j ∧ d j ≼ q.A) :
    Nonempty (PairDrawer q.toCompiler d A) := by
  obtain ⟨c⟩ := q.drawer (P := ⟨P ×ᵢ J,inferInstance⟩)
    (d := fun x => d (isnd x)) (A := fun x => A (ifst x))
    (by legal) (by legal) (fun _ => ok _)
  let X (p : P) := c.T → C.Zone (A p)
  let z : ∀ p, J → X p := fun p j =>
    cast (congrArg X (ifst_ipair p j)) (c.zone (ipair p j))
  have e (v : P ×ᵢ J) : z (ifst v) (isnd v) = c.zone v := by
    apply eq_of_heq
    unfold z
    refine (cast_heq _ _).trans ?_
    rw [ipair_eta]
  refine ⟨⟨_,c.ne,z,?_,?_⟩⟩
  · intro I g j k hg hj hk
    refine pair_in (fun g j => q.Fast (fun i => d (j i)) (fun i => z (g i) (j i) (k i)))
      hg hj (fun f => ?_)
    simp only [e]; exact c.fast f k (isInternal_arr _) hk

  · intro I g j hg hj
    refine pair_in (fun g j => ∀ U : ∀ i, C.Zone (A (g i)), q.Fast (fun i => d (j i)) U →
      ∃ k, IsInternal k ∧ ∀ i, z (g i) (j i) (k i) = U i) hg hj (fun f U => ?_)
    simp only [e]
    exact c.cover f U (isInternal_arr _)
