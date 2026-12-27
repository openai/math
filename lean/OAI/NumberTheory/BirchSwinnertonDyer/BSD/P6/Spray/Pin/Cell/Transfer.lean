module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Integral

/-!
# Integration over finite fibers
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Pin


namespace Cell

open BSD.Plate Function Filter Topology

variable {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
  {M : Stage A} {N : Stage B} {f : A → B} {y : B}


abbrev FinFiber (f : A → B) (y : B) := {x // f x = y}

structure Gate (M : Stage A) (N : Stage B) (f : A → B) where
  S : Set B
  finite {y : B} : y ∈ S → Finite (FinFiber f y)
  bij {y : B} : y ∈ S → ∀ x : FinFiber f y, Bijective (M.DTo N f x.val y)

namespace Gate

variable (G : Gate M N f)

def lin (h : y ∈ G.S) (x : FinFiber f y) : M.Tx x.val ≃ₗ[ℝ] N.Tx y :=
  .ofBijective _ (G.bij h x)


abbrev back (h : y ∈ G.S) (x : FinFiber f y) :=
  Blade.pull (G.lin h x).symm.toLinearMap

lemma back_pull (h : y ∈ G.S) (x : FinFiber f y) (a) :
    G.back h x (M.pull N f a x.val) = a y := by
  rw [back, M.pull_DTo N x.property, Blade.pull_pull,
    show M.DTo N f x.val y = (G.lin h x).toLinearMap from rfl]
  simp

open Classical in
def push (a : M.Form) : N.Form := fun y =>
  if h : y ∈ G.S then ∑ᶠ x, G.back h x (a x.val) else 0

lemma push_zero : G.push 0 = 0 := by funext y; simp [push]

lemma push_add (a b : M.Form) : G.push (a + b) = G.push a + G.push b := by
  funext y
  simp only [push, Pi.add_apply, map_add]
  split
  · rename_i h
    have := G.finite h
    exact finsum_add_distrib (Set.toFinite _) (Set.toFinite _)
  · simp

lemma mul_pull (a : M.Form) (b : N.Form) : G.push (a * M.pull N f b) = G.push a * b := by
  funext y
  simp only [push, Pi.mul_apply, map_mul, G.back_pull]
  split
  · rename_i h
    have := G.finite h
    let := Fintype.ofFinite (FinFiber f y)
    rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Finset.sum_mul]
  · rw [zero_mul]

lemma push_eq_of_sums {a : M.Form} {b : N.Form} (h : y ∈ G.S)
    (ha : M.Deg 1 a) (hb : N.Deg 1 b)
    (hs : ∀ t (v : ∀ x : FinFiber f y, M.Tx x.val),
      (∀ x, M.DTo N f x.val y (v x) = t) →
      ∑ᶠ x, Blade.read (a x.val) (v x) = Blade.read (b y) t) :
    G.push a y = b y := by
  have := G.finite h
  let := Fintype.ofFinite (FinFiber f y)
  rw [push, _root_.dite_eq_left h, finsum_eq_sum_of_fintype]
  have step x : G.back h x (a x.val) = Blade.of (Blade.read (G.back h x (a x.val))) := by
    rw [← Blade.part_one_read, back, ← Blade.pull_part, (ha.apply _).eq]
  rw [← (hb.apply y).eq, Blade.part_one_read, Finset.sum_congr rfl (fun i _ => step i), ← map_sum]
  congr 1
  apply LinearMap.ext
  intro t
  simp only [LinearMap.sum_apply, back, Blade.read_pull, LinearMap.comp_apply]
  rw [← finsum_eq_sum_of_fintype]
  exact hs t _ (fun x => (G.lin h x).apply_symm_apply _)

open TopologicalSpace

lemma push_window (U : Opens A)
    (w : (M.cut U).Window N (fun x => f x))
    (hw : ∀ x : U, f x ∈ G.S)
    {a : M.Form} (ha : M.supp a ⊆ U) :
    G.push a = w.push (fun x => a x) := by
  let c := w.push (fun x => a x)
  change G.push a = c
  have z (x) (hx : x ∉ U) : a x = 0 := M.eq_zero_of_notMem_supp (fun h => hx (ha h))
  funext y
  by_cases hy : ∃ x : U, f x = y
  · obtain ⟨x, rfl⟩ := hy
    let p : FinFiber f (f x) := ⟨x, rfl⟩
    rw [push, _root_.dite_eq_left (hw x), finsum_eq_single _ p]
    · have h : M.pull N f c p.val = a p.val := by
        rw [show p.val = x.val from rfl]
        have g := w.pull_push (fun x => a x)
        rw [M.pull_fromCut] at g
        exact congrFun g x
      rw [← h, G.back_pull]
    · intro q hq
      have hn : q.val ∉ U := fun h => hq (Subtype.ext (congrArg (fun x : U => x.val)
        (show (⟨q.val, h⟩ : U) = x from w.inj q.property)))
      rw [z _ hn, map_zero]
  · rw [show c y = 0 from w.push_zero hy _, push]
    split
    · have zn (p : FinFiber f y) : a p.val = 0 := z _ (fun h => hy ⟨⟨_, h⟩, p.property⟩)
      simp [zn]
    · rfl

lemma integral_push (o : M.Orientation) (p : N.Orientation)
    {a : M.Form} (ha : M.Test a)
    (h : ∀ x ∈ M.supp a, o.PreservesAt p f x ∧ G.S ∈ 𝓝 (f x)) :
    p.integral (G.push a) = o.integral a := by
  refine Stage.localize_test ha (fun a => p.integral (G.push a) = o.integral a)
    (by rw [G.push_zero, map_zero, map_zero])
    (fun _ _ _ _ h j => by rw [G.push_add, map_add, map_add, h, j]) ?_
  intro x hx
  obtain ⟨hf, hs⟩ := h x hx
  obtain ⟨g, hg⟩ := hf.localIso
  obtain ⟨u, hu, op, hx⟩ := mem_nhds_iff.mp
    ((hf.eventually.and hg.left).and (hg.continuousAt.eventually (show ∀ᶠ y in 𝓝 (f x), y ∈ G.S from hs)))
  let U : Opens A := ⟨u, op⟩
  have inv (z : U) : g (f z) = z := (hu z.property).1.2
  have pr : (o.cut U).Preserves p (fun x => f x) :=
    fun z => (o.preserves_cut U z).trans (hu z.property).1.1
  have w : (M.cut U).Window N (fun x => f x) :=
    ⟨fun z z' e => Subtype.ext ((inv z).symm.trans ((congrArg g e).trans (inv z'))),
      fun z => (pr z).localIso⟩
  refine ⟨_, op.mem_nhds hx, fun c t r => ?_⟩
  rw [G.push_window U w (fun z => (hu z.property).2) r]
  exact ((o.cut U).integral_push p w pr (t.cut U r)).trans (o.integral_cut U t r)

end Gate
end Cell
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Pin
