module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.SlabBasics

/-!
# Mass bounds in size and other budgets

* `Surf`, `Sea`: L² size on a set, respectively whole slab.
* `Fathom`: bound for (weighted) L² with arbitrary right hand side.
* Deterministic-to-ultra transport.
* `toll` syntax to use these in automatic bookkeeping.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube

set_option autoImplicit false

@[expose] public section

noncomputable section
open Size.Extensions
open scoped Toll.Tactic FilterAll Ultra.Grow

open MeasureTheory Filter Topology
open Ultra CEFE
open scoped ContDiff FastInstances FastInstances.Normed Fleet

variable [Setup]
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-! ## Mass over any budget -/

structure Fathom (K : Budget) (s : Zone) (Λ A : Hy ℝ) (f : HF E) : Prop where
  fine : Ev (Fine f)
  bound : localMass s Λ f ≲[K] A

variable {K : Budget} {A B Λ Γ : Hy ℝ} {s t : Zone} {v v' p : ℝ}
  {f g : HF E} {u : HF F}

namespace Fathom

lemma «to» (hf : Fathom K s Λ A f) (h : A ≲[K] B) : Fathom K s Λ B f :=
  ⟨hf.fine, hf.bound.trans h⟩

lemma budget {L : Budget} (hf : Fathom K s Λ A f) (h : K ≤ L) :
    Fathom L s Λ A f := ⟨hf.fine, hf.bound.mono h⟩

lemma base : Fathom .base s Λ A f ↔ Ev (Fine f) ∧ localMass s Λ f ≲ A :=
  ⟨fun h => ⟨h.fine, Budget.bound_base.mp h.bound⟩,
   fun h => ⟨h.1, Budget.bound_base.mpr h.2⟩⟩

lemma of_le (hf : Ev (Fine f)) (hle : Ev (localMass s Λ f ≤ A)) :
    Fathom K s Λ A f :=
  ⟨hf, .of_le (.of_forall localMass.nonneg) hle⟩

lemma shrink (hf : Fathom K s Λ A f) (ht : Ev (t ⊆ s)) :
    Fathom K t Λ A f :=
  (of_le hf.fine (filter_all _ => localMass.shrink (¡hf.fine).cont ¡ht)).to hf.bound

lemma anywhere (hf : Fathom K slab Λ A f) : Fathom K s Λ A f :=
  (of_le hf.fine (filter_all _ => localMass.le_mass (¡hf.fine).cont)).to hf.bound

lemma weight (hf : Fathom K s Λ A f) (h : Ev (Λ ≤ Γ)) :
    Fathom K s Γ A f :=
  (of_le hf.fine (filter_all _ => localMass.anti (¡hf.fine).cont ¡h)).to hf.bound

lemma union (hf : Fathom K s Λ A f) (ht : Fathom K t Λ A f) :
    Fathom K (s ∪ t) Λ A f :=
  (of_le hf.fine (filter_all _ => localMass.union (¡hf.fine).cont)).to
    (hf.bound.add ht.bound)

lemma mono (hu : Fathom K s Λ A u) (hf : Ev (Fine f))
    (h : Ev (∀ x ∈ s, ‖f x‖ ≤ ‖u x‖)) :
    Fathom K s Λ A f :=
  (of_le hf (filter_all _ => localMass.mono (¡hf).cont (¡hu.fine).cont ¡h)).to hu.bound

lemma eqOn (hf : Fathom K s Λ A f) (hg : Ev (Fine g)) (he : Ev (Set.EqOn f g s)) :
    Fathom K s Λ A g :=
  hf.mono hg (filter_all _ => fun _ hx => by rw [(¡he) hx])

lemma congr (hf : Fathom K s Λ A f) (he : Ev (f = g)) : Fathom K s Λ A g :=
  hf.eqOn (filter_all _ => ¡he ▸ ¡hf.fine) (filter_all _ => fun _ _ => by rw [¡he])

lemma zero : Fathom K s Λ A (E := E) 0 :=
  (of_le (.of_forall Fine.zero) (.of_forall localMass.zero.le)).to .zero

lemma add (hf : Fathom K s Λ A f) (hg : Fathom K s Λ A g) :
    Fathom K s Λ A (f+g) :=
  (of_le (filter_all _ => (¡hf.fine).add ¡hg.fine)
    (filter_all _ => localMass.add (¡hf.fine).cont (¡hg.fine).cont)).to
      (hf.bound.add hg.bound)

lemma pair (hf : Fathom K s Λ A f) (hu : Fathom K s Λ A u) :
    Fathom K s Λ A (fun x => (f x, u x)) :=
  (of_le (filter_all _ => (¡hf.fine).pair ¡hu.fine)
    (filter_all _ => localMass.pair (¡hf.fine).cont (¡hu.fine).cont)).to
      (hf.bound.add hu.bound)

lemma lin (L : E →L[ℝ] F) (hf : Fathom K s Λ A f) :
    Fathom K s Λ A (fun x => L (f x)) :=
  (of_le (filter_all _ => (¡hf.fine).lin L)
    (filter_all _ => localMass.lin L (¡hf.fine).cont)).to (by vgrow [hf.bound])

lemma neg (hf : Fathom K s Λ A f) : Fathom K s Λ A (-f) :=
  hf.lin (-ContinuousLinearMap.id ..)

lemma sub (hf : Fathom K s Λ A f) (hg : Fathom K s Λ A g) :
    Fathom K s Λ A (f-g) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

lemma gather : Gather (Fathom K s Λ A (E := E)) :=
  ⟨zero, add, congr⟩

omit [NormedSpace ℝ E] [Setup] in
lemma val_bound (h : ∀ x : Hy (V 4), Ev (x ∈ s) → ‖f x‖ ≲[K] A) :
    ∃ c : Hy ℝ, (c ≲[K] A) ∧ Ev (0 ≤ c) ∧ Ev (∀ x ∈ s, ‖f x‖ ≤ c) := by
  obtain ⟨c,hb,hp,hc⟩ := K.uniform (· ∈ s) (fun x => ‖f x‖) (fun _ => A) h
  exact ⟨c*|A|, by vgrow [K.bound_one.mpr hb],
    filter_all _ => mul_nonneg (¡hp).le (abs_nonneg _),
    filter_all _ => fun _ hx => (le_abs_self _).trans ((¡hc) _ hx)⟩

lemma bilin (L : E →L[ℝ] F →L[ℝ] G)
    (hf : Ev (Fine f))
    (hb : ∀ x : Hy (V 4), Ev (x ∈ s) → ‖f x‖ ≲[K] A)
    (hu : Fathom K s Λ B u) :
    Fathom K s Λ (A*B) (fun x => L (f x) (u x)) := by
  obtain ⟨c,hc,hp,h⟩ := val_bound hb
  exact (of_le (filter_all _ => (¡hf).bilin L ¡hu.fine)
    (filter_all _ => localMass.bilin L (¡hf).cont (¡hu.fine).cont ¡hp ¡h)).to
    (by vgrow [hc, hu.bound])

lemma of_val (hs : Ev Span) (hf : Ev (Fine f)) (hΛ : Ev (0 ≤ Λ))
    (hb : ∀ x : Hy (V 4), Ev (x ∈ s) → ‖f x‖ ≲[K] A) :
    Fathom K s Λ A f := by
  obtain ⟨c,hc,hp,h⟩ := val_bound hb
  exact (of_le hf (filter_all _ => localMass.of_le ¡hs (¡hf).cont ¡hΛ ¡hp ¡h)).to hc

end Fathom
variable {ι : Type}

omit [Setup] in
lemma bsum (I : Finset ι) {x : Hy (ι → ℝ)}
    (h : ∀ i ∈ I, x i ≲[K] A) :
    ∑ i ∈ I, x i ≲[K] A := by
  classical
  induction I using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .zero
  | @insert i I hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun _ hi => h _ (Finset.mem_insert_of_mem hi))

namespace Fathom

lemma sum (I : Finset ι) {f : Hy (ι → Fld E)} (h : ∀ i ∈ I, Fathom K s Λ A (f i)) :
    Fathom K s Λ A (∑ i ∈ I, f i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | @insert i I hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun _ hi => h _ (Finset.mem_insert_of_mem hi))

lemma hsum {I : Hy (Finset ι)} {f : Hy (ι → Fld E)}
    (hI : Nat.cast I.card ≲[K] A)
    (h : ∀ i : Hy ι, Ev (i ∈ I) → Fathom K s Λ B (f i)) :
    Fathom K s Λ (A * B) (∑ i ∈ I, f i) := by
  have hf : Ev (∀ i ∈ I, Fine (f i)) :=
    ev_forall.mpr fun i => ev_imp.mpr fun hi => (h i hi).fine
  have hb := bound_hsum (f := fun i => localMass s Λ (f i)) (m := B) hI
    (fun i hi => by vgrow [(h i hi).bound])
  refine (of_le (filter_all _ => Fine.sum ¡hf) ?_).to hb
  filter_upwards [hf] with _ hf
  rw [Finset.sum_fn]
  exact (localMass.sum I fun _ hi => (hf _ hi).cont).trans (le_abs_self _)

lemma pi [Fintype ι] {f : Hy (ι → Fld E)} (h : ∀ i, Fathom K s Λ A (f i)) :
    Fathom K s Λ A (fun x i => f i x) := by
  have hf : Ev (∀ i, Fine (f i)) := eventually_all.mpr fun i => (h i).fine
  exact (of_le (filter_all _ => Fine.pi ¡hf)
    (filter_all _ => localMass.pi fun i => ((¡hf) i).cont)).to (bsum _ fun i _ => (h i).bound)

lemma map [FiniteDimensional ℝ E] {L : E → F} (h : IsLinearMap ℝ L) (hf : Fathom K s Λ A f) :
    Fathom K s Λ A (fun x => L (f x)) := hf.lin h.tubeCL

end Fathom

def Ply.fathom (K : Budget) (s : Zone) (Λ A : Hy ℝ) : Ply where
  fits := Fathom K s Λ A
  gather := Fathom.gather
  map hg hf := hf.map hg

/-! ## Surf -/

lemma Surf.fathom (hf : Surf s v f) : Fathom loss s 0 (w^v) f :=
  ⟨hf.fine, Size.real.mp hf.est⟩

lemma Fathom.surf (hf : Fathom loss s 0 (w^v) f) : Surf s v f :=
  ⟨hf.fine, Size.real.mpr hf.bound⟩

namespace Surf

lemma bound (hf : Surf s v f) : localMass s 0 f ≲[loss] w^v := hf.fathom.bound

lemma mono (hf : Surf s v f) (h : v' ≤ v) : Surf s v' f :=
  ⟨hf.fine, hf.est.mono h⟩

lemma test (hf : Surf s v f) (h : v' < v) : Ev (localMass s 0 f ≤ w^v') :=
  filter_all _ => (le_abs_self _).trans ¡(hf.est.test h)

lemma ofLe (hf : Ev (Fine f)) (h : Ev (localMass s 0 f ≤ w^v)) :
    Surf s v f :=
  (Fathom.of_le hf h).surf

lemma ofLt (h : ∀ c < v, Surf s c f) : Surf s v f :=
  ⟨(h _ (sub_one_lt v)).fine, size_of_lt fun c hc => (h c hc).est⟩

lemma shrink (hf : Surf s v f) (ht : Ev (t ⊆ s)) : Surf t v f :=
  (hf.fathom.shrink ht).surf

lemma anywhere (hf : Sea v f) : Surf s v f := hf.fathom.anywhere.surf

lemma union (hs : Surf s v f) (ht : Surf t v f) : Surf (s ∪ t) v f :=
  (hs.fathom.union ht.fathom).surf

lemma smaller (hu : Surf s v u) (hf : Ev (Fine f))
    (h : Ev (∀ x ∈ s, ‖f x‖ ≤ ‖u x‖)) :
    Surf s v f := (hu.fathom.mono hf h).surf

lemma eqOn (hf : Surf s v f) (hg : Ev (Fine g)) (e : Ev (s.EqOn f g)) :
    Surf s v g := (hf.fathom.eqOn hg e).surf

lemma congr (hf : Surf s v f) (he : Ev (f = g)) :
    Surf s v g := (hf.fathom.congr he).surf

lemma zero : Surf s v (E := E) 0 := Fathom.zero.surf

lemma add (hf : Surf s v f) (hg : Surf s v g) : Surf s v (f+g) :=
  (hf.fathom.add hg.fathom).surf

lemma neg (hf : Surf s v f) : Surf s v (-f) := hf.fathom.neg.surf

lemma sub (hf : Surf s v f) (hg : Surf s v g) : Surf s v (f-g) :=
  (hf.fathom.sub hg.fathom).surf

lemma gather : Gather (Surf s v (E := E)) := ⟨zero, add, congr⟩

lemma pair (hf : Surf s v f) (hu : Surf s v u) : Surf s v (fun x => (f x, u x)) :=
  (hf.fathom.pair hu.fathom).surf

lemma lin (L : E →L[ℝ] F) (hf : Surf s v f) : Surf s v (fun x => L (f x)) :=
  (hf.fathom.lin L).surf

lemma map [FiniteDimensional ℝ E] {L : E → F} (h : IsLinearMap ℝ L)
    (hf : Surf s v f) : Surf s v (fun x => L (f x)) :=
  hf.lin h.tubeCL

lemma bilin (L : E →L[ℝ] F →L[ℝ] G) (hf : Peak s v f) (hu : Surf s v' u) :
    Surf s (v+v') (fun x => L (f x) (u x)) := by
  apply Fathom.surf
  simp only [wp_add]
  exact hu.fathom.bilin L hf.fine fun _ hx => hf.val hx

lemma bi [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {L : E → F → G} (h : IsBilinearMap ℝ L) (hf : Peak s v f) (hu : Surf s v' u) :
    Surf s (v+v') (fun x => L (f x) (u x)) :=
  hu.bilin h.toContinuousBilinearMap hf

lemma sum (I : Finset ι) {f : Hy (ι → Fld E)} (h : ∀ i ∈ I, Surf s v (f i)) :
    Surf s v (∑ i ∈ I, f i) :=
  (Fathom.sum I (fun i hi => (h i hi).fathom)).surf

lemma hsum {I : Hy (Finset ι)} {f : Hy (ι → Fld E)}
    (hI : Size 0 (Nat.cast (R := ℝ) I.card))
    (h : ∀ i : Hy ι, Ev (i ∈ I) → Surf s v (f i)) :
    Surf s v (∑ i ∈ I, f i) := by
  apply Fathom.surf
  simpa only [Real.rpow_zero, one_mul] using
    Fathom.hsum (Size.real.mp hI) (fun i hi => (h i hi).fathom)

lemma pi [Fintype ι] {f : Hy (ι → Fld E)} (h : ∀ i, Surf s v (f i)) :
    Surf s v (fun x i => f i x) := (Fathom.pi fun i => (h i).fathom).surf

end Surf

omit [NormedSpace ℝ E] in
lemma localMass.inter_slab [UIdx] (s : Set (V 4)) (Λ : ℝ) (f : Fld E) :
    localMass (s ∩ slab) Λ f = localMass s Λ f := by
  have hm : MeasurableSet slab := measurableSet_Icc.preimage (measurable_pi_apply 0)
  rw [localMass, localMass, ← Measure.restrict_restrict' hm, restrict_slab]

lemma Surf.of_inter (hf : Surf (s ∩ slab) v f) : Surf s v f :=
  ⟨hf.fine, by simpa only [localMass.inter_slab] using hf.est⟩

lemma Peak.surf_of_span (hf : Peak s v f) (hs : Ev Span) : Surf s v f :=
  (Fathom.of_val hs hf.fine (.of_forall le_rfl) (fun _ hx => hf.val hx)).surf

lemma Peak.surf [Ready] (hf : Peak s v f) : Surf s v f :=
  hf.surf_of_span span

def Ply.surf (s : Zone) (v : ℝ) : Ply where
  fits := Surf s v
  gather := Surf.gather
  map h hf := hf.map h

/-! ## Toll -/

open Toll
variable [FiniteDimensional ℝ E]

def surfs (s : Zone) : Basket Site where
  test v f := Surf s v (fun x => f (inferInstance,x))
  mono h hf := hf.mono h
  zero _ := Surf.zero
  add hf hg := Surf.add hf hg
  map h hf := Surf.map h hf

@[toll_rule]
theorem surfRule :
    SyntaxFor (Surf (E := E) s) (surfs s) (fiber E)
      (fun f d => @f d.1 d.2) :=
  fun _ _ => Iff.rfl

@[toll_rule]
theorem seaRule :
    SyntaxFor (Sea (E := E)) (surfs slab) (fiber E)
      (fun f d => @f d.1 d.2) :=
  fun _ _ => Iff.rfl

namespace surfs

@[toll_rule]
theorem sea : Weaker (surfs slab) (surfs s) :=
  fun hf => Surf.anywhere hf

@[toll_rule]
theorem peak [Ready] : Weaker (summit s) (surfs s) :=
  fun hf => Peak.surf hf

@[toll_rule]
theorem peakAnywhere [Ready] : Weaker (summit slab) (surfs s) :=
  fun hf => (Peak.surf hf).anywhere

@[toll_rule]
theorem peakTimes : Times (summit s) (surfs s) (surfs s) :=
  fun h hf hu => Surf.bi h hf hu

@[toll_rule]
theorem peakSea : Times (summit s) (surfs slab) (surfs s) :=
  fun h hf hu => Surf.bi h hf (Surf.anywhere hu)

@[toll_rule]
theorem peakSlab : Times (summit slab) (surfs s) (surfs s) :=
  fun h hf hu => Surf.of_inter (Surf.bi h
    (Peak.shrink hf (.of_forall fun h => h.2))
    (Surf.shrink hu (.of_forall fun h => h.1)))

@[toll_rule]
theorem spot [Ready] : Weaker (sleek s p) (surfs s) :=
  fun hf => Peak.surf (Spot.peak hf)

@[toll_rule]
theorem spotAnywhere [Ready] : Weaker (sleek slab p) (surfs s) :=
  fun hf => (Peak.surf (Spot.peak hf)).anywhere

@[toll_rule]
theorem spotTimes : Times (sleek s p) (surfs s) (surfs s) :=
  fun h hf hu => Surf.bi h (Spot.peak hf) hu

@[toll_rule]
theorem spotSea : Times (sleek s p) (surfs slab) (surfs s) :=
  fun h hf hu => Surf.bi h (Spot.peak hf) (Surf.anywhere hu)

@[toll_rule]
theorem spotSlab : Times (sleek slab p) (surfs s) (surfs s) :=
  fun h hf hu => Surf.of_inter (Surf.bi h
    (Peak.shrink (Spot.peak hf) (.of_forall fun h => h.2))
    (Surf.shrink hu (.of_forall fun h => h.1)))

end surfs

@[toll_rule]
theorem fathomRule :
    SyntaxFor (FreeRate (Fathom K s Λ A)) (Ply.fathom K s Λ A).basket (fiber E)
      (fun f d => @f d.1 d.2) :=
  fun _ _ => Iff.rfl

variable [UIdx]

def quietBasket : Basket (V 4) where
  test _ := Quiet
  mono _ hx := hx
  zero _ := Quiet.zero
  add := Quiet.add
  map := Quiet.map

@[toll_rule]
theorem quietRule :
    SyntaxFor (FreeRate Quiet) quietBasket (fiber E) id :=
  fun _ _ => Iff.rfl

@[toll_rule]
theorem quietFine : Weaker quietBasket fineBasket :=
  fun hf => Quiet.toFine hf

@[toll_rule]
theorem fineQuietTimes : Times fineBasket quietBasket quietBasket :=
  fun h hf hu => Quiet.bilin h.toContinuousBilinearMap hf hu

@[toll_rule]
theorem quietTimes : Times quietBasket quietBasket quietBasket :=
  fun h hf hu => Quiet.bilin h.toContinuousBilinearMap (Quiet.toFine hf) hu

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube
