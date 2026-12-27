module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.ComplexSheaf
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.MetricSoft
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.StageUnity

/-!
# Soft sheaves on a manifold

A sheaf with an action by the de Rham complex (or with suitable
smooth cutoff operations) is soft. In particular the de Rham
complex itself and the Hodge filtration steps.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

open Topology Filter Set

variable {X : Type} [TopologicalSpace X] {A : Sheaf X}

namespace Stage

variable (M : Stage X)

include M in
lemma paracompactSpace : ParacompactSpace X := by
  have := M.t2
  have := M.secondCountable
  have := M.locallyCompactSpace
  infer_instance

lemma soft_of_cutoff (h : ∀ f, M.Smooth (Room ℂ) f →
    ∃ T : ∀ x, A.stalk x → A.stalk x,
      (∀ x s, A.Good x s → A.Good x (fun y => T y (s y))) ∧
      (∀ x, f =ᶠ[𝓝 x] 0 → ∀ a, T x a = 0) ∧
      (∀ x, f =ᶠ[𝓝 x] 1 → ∀ a, T x a = a)) :
    A.Soft := by
  have := M.t2
  have := M.paracompactSpace
  intro U c s
  obtain ⟨V,o,i,t,rfl⟩ := s.extend_closed c
  obtain ⟨r,sm,_,sub,one⟩ := M.cutoff c (fun _ hx => o.mem_nhds (i hx))
  let f := fun x => (r x : ℂ)
  obtain ⟨T,g,z,u⟩ := h f (sm.clm Complex.ofRealCLM)
  let a x := T x (t.pad x)
  have good x : A.Good x a := by
    by_cases hx : x ∈ V
    · exact g _ _ (t.pad_good o hx)
    · apply (A.good_zero x).congr
      filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds (mt (sub (a := x)) hx)]
        with y hy
      refine (z y ?_ _).symm
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy] with b hb
      simp [f,hb]
  have e (x : U) : a x = A.resOn i t x := by
    have l : f =ᶠ[𝓝 x.val] 1 := by
      filter_upwards [one _ x.2] with y hy
      simp [f,hy]
    exact (u _ l _).trans (t.pad_of_mem (i x.2))
  obtain ⟨v,p⟩ := (A.resOn i t).exists_of_good (subset_univ _) (fun x _ => good x) e
  obtain ⟨w,rfl⟩ := A.res_univ_bijective.2 v
  exact ⟨w,p⟩

lemma soft_of_deRham_action
    (p : ∀ x, M.deRham.stalk x → A.stalk x → A.stalk x)
    (g : ∀ x s t, M.deRham.Good x s → A.Good x t →
      A.Good x (fun y => p y (s y) (t y)))
    (z : ∀ x a, p x 0 a = 0)
    (u : ∀ x a, p x (M.germ x 1) a = a) : A.Soft := by
  apply M.soft_of_cutoff
  intro f h
  refine ⟨fun x => p x (M.germ x (M.fn f)),
    fun x t ht => g x _ t (h x).good_fn.germ ht, ?_, ?_⟩
  · intro x e a
    dsimp only
    have a0 : M.germ x (M.fn f) = 0 := (M.germ_eq_zero (h x).good_fn).mpr
      (map_zero M.fn ▸ M.agree_fn.mpr e)
    rw [a0,z]
  · intro x e a
    dsimp only
    rw [(M.agree_fn.mpr e).germ,map_one,u]

lemma soft_of_pair (p : M.deRham.Pair A A) (u : ∀ x a, p x (M.germ x 1) a = a) : A.Soft :=
  M.soft_of_deRham_action (fun x b a => p x b a)
    (fun _ _ _ => p.good)
    (fun x a => by rw [map_zero]; rfl)
    u

lemma deRham_soft : M.deRham.Soft :=
  M.soft_of_pair M.deRhamCup M.deRhamCup_one_left

lemma soft_sub_of_pair (p : M.deRham.Pair A A) (u : ∀ x a, p x (M.germ x 1) a = a)
    (S : A.Sub) (k : ∀ x b a, a ∈ S x → p x b a ∈ S x) : S.sheaf.Soft :=
  M.soft_of_deRham_action
    (fun x b a => ⟨p x b a.val, k _ _ _ a.2⟩)
    (fun _ _ t h l => p.good (t := fun y => (t y).val) h l)
    (fun x a => Subtype.ext (show p x 0 _ = _ from by rw [map_zero]; rfl))
    (fun _ _ => Subtype.ext (u _ _))

end Stage

lemma Scene.F_soft (C : Scene X) (p) : (C.F p).sheaf.Soft :=
  C.soft_sub_of_pair C.deRhamCup C.deRhamCup_one_left (C.F p)
    fun x b _ => C.F_cup' p x b

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
