module

public import OAI.NumberTheory.Langlands.Digit.OrdinaryModel

/-!
# Ordinary digit lattice operations
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.Digit


open Filter Set
open scoped Topology

variable {s : Scale} {p : ℕ} [Fact p.Prime]
variable {D : ℕ → Type} [∀ i, AddCommGroup (D i)]
variable {a b c d t : ℝ} {U V : OShell p D}

open Function

variable {E F : ℕ → Type} [∀ i, AddCommGroup (E i)] [∀ i, AddCommGroup (F i)]

namespace OShell

abbrev project (f : ∀ i, D i →+ E i) (U : OShell p D) : OShell p E :=
  fun i => Digit.project (f i) (U i)

abbrev restrict (f : ∀ i, E i →+ D i) (U : OShell p D) : OShell p E :=
  fun i => Digit.restrict (f i) (U i)

abbrev twist (e : ∀ i, ℝ → DA p (E i) ≃ₗ[AinfC p] DA p (D i)) (U : OShell p D) : OShell p E :=
  fun i => Digit.twist (e i) (U i)

end OShell

namespace Scale

section

variable {f : ∀ i, D i →+ E i}

lemma project_delta : (s.delta t U).project f = s.delta t (U.project f) :=
  funext fun _ => Digit.project_delta ..

variable [API]
variable [∀ i, Finite (D i)] [∀ i, PPower p (D i)]
variable [∀ i, Finite (E i)] [∀ i, PPower p (E i)]

lemma Between.project (h : s.Between a b U) (hf : ∀ᶠ i in s.l, Surjective (f i)) :
    s.Between a b (U.project f) := by
  filter_upwards [h, hf] with i hi hfi
  exact ⟨hi.1.project hfi, hi.2.project hfi⟩

lemma Valid.project (h : s.Valid U) (hf : ∀ᶠ i in s.l, Surjective (f i)) :
    s.Valid (U.project f) := by
  obtain ⟨_, _, h⟩ := h
  exact (h.project hf).valid

lemma Model.project (h : s.Model U) (hf : ∀ᶠ i in s.l, Surjective (f i)) :
    s.Model (U.project f) :=
  ⟨h.valid.project hf, (h.fg.and hf).mono fun _ hi => hi.1.project hi.2⟩

lemma gap_project [s.Rate D] [s.Rate E] (hU : s.Valid U) (hV : s.Valid V)
    (hf : ∀ᶠ i in s.l, Surjective (f i)) :
    (s.geom p E).gap (U.project f) (V.project f) ≤ (s.geom p D).gap U V := by
  apply le_of_tendsto_of_tendsto (tendsto_gap (hU.project hf) (hV.project hf)) (tendsto_gap hU hV)
  filter_upwards [hU.eventually, hV.eventually, hf, s.pos_den] with i hu hv hfi hp
  exact div_le_div_of_nonneg_right (gapOn_project hu hv hfi) hp.le

end

section

variable {f : ∀ i, E i →+ D i}

lemma restrict_delta : (s.delta t U).restrict f = s.delta t (U.restrict f) :=
  funext fun _ => Digit.restrict_delta ..

variable [API]
variable [∀ i, Finite (D i)] [∀ i, PPower p (D i)]
variable [∀ i, Finite (E i)] [∀ i, PPower p (E i)]

lemma Between.restrict (h : s.Between a b U) (hf : ∀ᶠ i in s.l, Injective (f i)) :
    s.Between a b (U.restrict f) := by
  filter_upwards [h, hf] with i hi hfi
  exact ⟨hi.1.restrict hfi, hi.2.restrict hfi⟩

lemma Valid.restrict (h : s.Valid U) (hf : ∀ᶠ i in s.l, Injective (f i)) :
    s.Valid (U.restrict f) := by
  obtain ⟨_, _, h⟩ := h
  exact (h.restrict hf).valid

lemma Model.restrict (h : s.Model U) (hf : ∀ᶠ i in s.l, Injective (f i)) :
    s.Model (U.restrict f) :=
  ⟨h.valid.restrict hf, (h.fg.and hf).mono fun _ hi => hi.1.restrict hi.2⟩

lemma gap_restrict [s.Rate D] [s.Rate E] (hU : s.Valid U) (hV : s.Valid V)
    (hf : ∀ᶠ i in s.l, Injective (f i)) :
    (s.geom p E).gap (U.restrict f) (V.restrict f) ≤ (s.geom p D).gap U V := by
  apply le_of_tendsto_of_tendsto (tendsto_gap (hU.restrict hf) (hV.restrict hf)) (tendsto_gap hU hV)
  filter_upwards [hU.eventually, hV.eventually, hf, s.pos_den] with i hu hv hfi hp
  exact div_le_div_of_nonneg_right (gapOn_restrict hu hv hfi) hp.le

end

section

variable {e : ∀ i, ℝ → DA p (E i) ≃ₗ[AinfC p] DA p (D i)}

lemma twist_delta : (s.delta t U).twist e = s.delta t (U.twist e) :=
  funext fun _ => Digit.twist_delta ..

variable [API]
variable [∀ i, Finite (D i)] [∀ i, PPower p (D i)]
variable [∀ i, Finite (E i)] [∀ i, PPower p (E i)]

lemma Between.twist (h : s.Between a b U) (he : ∀ᶠ i in s.l, StepOn (e i) (slit p)) :
    s.Between a b (U.twist e) := by
  filter_upwards [h, he] with i hi hei
  exact ⟨hi.1.twist hei, hi.2.twist _⟩

lemma Valid.twist (h : s.Valid U) (he : ∀ᶠ i in s.l, StepOn (e i) (slit p)) :
    s.Valid (U.twist e) := by
  obtain ⟨_, _, h⟩ := h
  exact (h.twist he).valid

variable [s.Rate D] [s.Rate E]

lemma gap_twist (hU : s.Valid U) (hV : s.Valid V)
    (he : ∀ᶠ i in s.l, StepOn (e i) (slit p)) :
    (s.geom p E).gap (U.twist e) (V.twist e) = (s.geom p D).gap U V := by
  apply tendsto_nhds_unique_of_eventuallyEq (tendsto_gap (hU.twist he) (hV.twist he))
    (tendsto_gap hU hV)
  filter_upwards [hU.eventually, hV.eventually] with i hu hv
  exact congrArg (· / _) (gapOn_twist _ hu hv)

lemma cost_twist (hU : s.Valid U) (he : ∀ᶠ i in s.l, StepOn (e i) (slit p)) :
    (s.geom p E).cost (U.twist e) = (s.geom p D).cost U := by
  apply tendsto_nhds_unique_of_eventuallyEq (tendsto_cost (hU.twist he)) (tendsto_cost hU)
  filter_upwards [hU.eventually] with i hu
  exact congrArg (· / _) (Digit.cost_twist _ hu)

end

variable [API]
variable [∀ i, Finite (D i)] [∀ i, PPower p (D i)] [s.Rate D]
variable [∀ i, Finite (E i)] [∀ i, PPower p (E i)] [s.Rate E]
variable [∀ i, Finite (F i)] [∀ i, PPower p (F i)] [s.Rate F]

lemma gap_equiv (hU : s.Valid U) (hV : s.Valid V)
    {f : ∀ i, D i →+ E i} (hf : ∀ᶠ i in s.l, Bijective (f i)) :
    (s.geom p E).gap (U.project f) (V.project f) = (s.geom p D).gap U V := by
  have hs := hf.mono fun _ hi => hi.surjective
  apply tendsto_nhds_unique_of_eventuallyEq (tendsto_gap (hU.project hs) (hV.project hs))
    (tendsto_gap hU hV)
  filter_upwards [hU.eventually, hV.eventually, hf] with i hu hv hfi
  exact congrArg (· / _) (gapOn_equiv (AddEquiv.ofBijective _ hfi) hu hv)

variable {f : ∀ i, E i →+ D i} {g : ∀ i, D i →+ F i}

lemma gap_exact (hU : s.Valid U) (hV : s.Valid V)
    (hf : ∀ᶠ i in s.l, Injective (f i)) (hex : ∀ᶠ i in s.l, Exact (f i) (g i))
    (hg : ∀ᶠ i in s.l, Surjective (g i)) :
    (s.geom p D).gap U V =
      (s.geom p E).gap ((U ⊔ V).restrict f) (V.restrict f) +
      (s.geom p F).gap (U.project g) (V.project g) := by
  apply tendsto_nhds_unique_of_eventuallyEq (tendsto_gap hU hV)
    ((tendsto_gap ((hU.sup hV).restrict hf) (hV.restrict hf)).add
      (tendsto_gap (hU.project hg) (hV.project hg)))
  filter_upwards [hU.eventually, hV.eventually, hf, hex, hg] with i hu hv hfi he hgi
  rw [← add_div]
  exact congrArg (· / _) (gapOn_exact hfi he hgi hu hv)

lemma cost_exact (hU : s.Valid U)
    (hf : ∀ᶠ i in s.l, Injective (f i)) (hex : ∀ᶠ i in s.l, Exact (f i) (g i))
    (hg : ∀ᶠ i in s.l, Surjective (g i)) :
    (s.geom p D).cost U =
      (s.geom p E).cost (U.restrict f) + (s.geom p F).cost (U.project g) := by
  apply tendsto_nhds_unique_of_eventuallyEq (tendsto_cost hU)
    ((tendsto_cost (hU.restrict hf)).add (tendsto_cost (hU.project hg)))
  filter_upwards [hU.eventually, hf, hex, hg] with i hu hfi he hgi
  rw [← add_div]
  exact congrArg (· / _) (Digit.cost_exact hfi he hgi hu)

end Scale
end OAI.NumberTheory.Langlands.Digit

namespace OAI.NumberTheory.Langlands.Digit

/-! ### Products -/

open Filter Set
open scoped Topology

variable {s : Scale} {p : ℕ} [Fact p.Prime]
variable {D : ℕ → Type} [∀ i, AddCommGroup (D i)]
variable {a b c d t : ℝ} {U U' : OShell p D}

variable {E : ℕ → Type} [∀ i, AddCommGroup (E i)]

local notation "DE" => (fun i => D i × E i)

variable {V V' : OShell p E} {W : OShell p (fun i => D i × E i)}

namespace OShell

abbrev direct (U : OShell p D) (V : OShell p E) : OShell p DE :=
  fun i => Digit.direct (U i) (V i)

abbrev left (W : OShell p DE) : OShell p D :=
  fun i => Digit.left (W i)

abbrev right (W : OShell p DE) : OShell p E :=
  fun i => Digit.right (W i)

lemma direct_delta : (s.delta t U).direct (s.delta t V) = s.delta t (U.direct V) :=
  funext fun _ => Digit.direct_delta ..

lemma direct_left : (U.direct V).left = U :=
  funext fun _ => Digit.direct_left _ _

lemma direct_right : (U.direct V).right = V :=
  funext fun _ => Digit.direct_right _ _

end OShell

namespace Scale

abbrev heated (s : Scale) (t : ℝ) (W : OShell p DE) : OShell p DE :=
  W.left.direct (s.delta t W.right)

lemma heated_le (h : s.Between a b W) (ht : b - a ≤ t) :
    ∀ᶠ i in s.l, ∀ u ∈ slit p, s.heated t W i u ≤ W i u := by
  filter_upwards [h] with i hi
  exact Digit.heated_le hi.2 (by rw [← mul_sub]; gcongr)

variable [API]
variable [∀ i, Finite (D i)] [∀ i, PPower p (D i)]
variable [∀ i, Finite (E i)] [∀ i, PPower p (E i)]

lemma Between.direct (h : s.Between a b U) (k : s.Between a b V) :
    s.Between a b (U.direct V) := by
  filter_upwards [h, k] with i hi ki
  exact ⟨hi.1.direct ki.1, hi.2.direct ki.2⟩

lemma Valid.direct (h : s.Valid U) (k : s.Valid V) : s.Valid (U.direct V) := by
  obtain ⟨_, _, _, h, k⟩ := h.pair k
  exact (h.direct k).valid

lemma Model.direct (h : s.Model U) (k : s.Model V) : s.Model (U.direct V) :=
  ⟨h.valid.direct k.valid, (h.fg.and k.fg).mono fun _ hi => hi.1.direct hi.2⟩

lemma Between.left (h : s.Between a b W) : s.Between a b W.left :=
  h.restrict (Eventually.of_forall fun _ => inl_injective)

lemma Between.right (h : s.Between a b W) : s.Between a b W.right :=
  h.project (Eventually.of_forall fun _ => snd_surjective)

lemma Valid.left (h : s.Valid W) : s.Valid W.left :=
  h.restrict (Eventually.of_forall fun _ => inl_injective)

lemma Valid.right (h : s.Valid W) : s.Valid W.right :=
  h.project (Eventually.of_forall fun _ => snd_surjective)

lemma Model.left (h : s.Model W) : s.Model W.left :=
  h.restrict (Eventually.of_forall fun _ => inl_injective)

lemma Model.right (h : s.Model W) : s.Model W.right :=
  h.project (Eventually.of_forall fun _ => snd_surjective)

lemma Valid.heated (h : s.Valid W) (t : ℝ) : s.Valid (s.heated t W) :=
  h.left.direct (h.right.delta t)

variable [s.Rate D] [s.Rate E]

lemma cost_grade (h : s.Valid W) :
    (s.geom p DE).cost W = (s.geom p D).cost W.left + (s.geom p E).cost W.right :=
  cost_exact h (Eventually.of_forall fun _ => inl_injective)
    (Eventually.of_forall fun _ => exact_inl_snd) (Eventually.of_forall fun _ => snd_surjective)

lemma cost_direct (h : s.Valid U) (k : s.Valid V) :
    (s.geom p DE).cost (U.direct V) = (s.geom p D).cost U + (s.geom p E).cost V := by
  rw [cost_grade (h.direct k), OShell.direct_left, OShell.direct_right]

lemma gap_direct (h : s.Valid U) (k : s.Valid V) (h' : s.Valid U') (k' : s.Valid V') :
    (s.geom p DE).gap (U.direct V) (U'.direct V') =
      (s.geom p D).gap U U' + (s.geom p E).gap V V' := by
  apply tendsto_nhds_unique_of_eventuallyEq (tendsto_gap (h.direct k) (h'.direct k'))
    ((tendsto_gap h h').add (tendsto_gap k k'))
  filter_upwards [h.eventually, k.eventually, h'.eventually, k'.eventually]
    with i hi ki hi' ki'
  rw [← add_div]
  exact congrArg (· / _) (Digit.gapOn_direct hi ki hi' ki')

lemma dSq_direct (h : s.Valid U) (k : s.Valid V) (h' : s.Valid U') (k' : s.Valid V') :
    (s.geom p DE).dSq (U.direct V) (U'.direct V') =
      (s.geom p D).dSq U U' + (s.geom p E).dSq V V' := by
  apply tendsto_nhds_unique_of_eventuallyEq (tendsto_dSq (h.direct k) (h'.direct k'))
    ((tendsto_dSq h h').add (tendsto_dSq k k'))
  filter_upwards [h.eventually, k.eventually, h'.eventually, k'.eventually]
    with i hi ki hi' ki'
  rw [← add_div]
  exact congrArg (· / _) (Digit.dSq_direct hi ki hi' ki')

lemma dSq_heated_of_le (h : s.Valid W)
    (hle : ∀ᶠ i in s.l, ∀ u ∈ slit p, s.heated t W i u ≤ W i u) :
    (s.geom p DE).dSq W (s.heated t W) = t^2 * s.rate E := by
  apply tendsto_nhds_unique_of_eventuallyEq (tendsto_dSq h (h.heated t))
    ((s.tendsto_rate E).const_mul _)
  filter_upwards [h.eventually, hle, s.pos_n, s.pos] with i hi hli hn hp
  have he : (physical p _).dSq (W i) (s.heated t W i) =
      (s.n i * t)^2 * (physical p (E i)).mass := Digit.dSq_heated_of_le hi hli
  rw [he, mass_physical]
  unfold den3 ratio
  field_simp

lemma dSq_heated (h : s.Between a b W) (ht : b - a ≤ t) :
    (s.geom p DE).dSq W (s.heated t W) = t^2 * s.rate E :=
  dSq_heated_of_le h.valid (Scale.heated_le h ht)

lemma gap_project_shear (h : s.Valid U) (k : s.Valid U')
    {σ : ∀ i, D i × D i →+ D i × D i}
    (hσ : ∀ᶠ i in s.l, ∀ x y, σ i (x,y) = (x,y+x)) :
    (s.geom p _).gap ((U.direct U').project σ) (U.direct U') = (s.geom p D).gap U U' := by
  have hs : ∀ᶠ i in s.l, Function.Surjective (σ i) := by
    filter_upwards [hσ] with i hi
    rintro ⟨x, y⟩
    exact ⟨(x, y - x), by rw [hi, sub_add_cancel]⟩
  apply tendsto_nhds_unique_of_eventuallyEq (tendsto_gap ((h.direct k).project hs) (h.direct k))
    (tendsto_gap h k)
  filter_upwards [h.eventually, k.eventually, hσ] with i hi ki hσi
  exact congrArg (· / _) (gapOn_project_shear hi ki hσi)

end Scale
end OAI.NumberTheory.Langlands.Digit

namespace OAI.NumberTheory.Langlands.Digit

/-! ### Finite products -/

open Filter Set
open scoped Topology

variable {s : Scale} {p : ℕ} [Fact p.Prime]
variable {ι : Type} [DecidableEq ι] {D : ι → ℕ → Type} [∀ j i, AddCommGroup (D j i)]
variable {a b t : ℝ} {U V : ∀ j, OShell p (D j)}

namespace OShell

abbrev directPi (U : ∀ j, OShell p (D j)) : OShell p (fun i => ∀ j, D j i) :=
  fun i => Digit.directPi (fun j => U j i)

lemma directPi_delta [Finite ι] :
    directPi (fun j => s.delta t (U j)) = s.delta t (directPi U) :=
  funext fun i => Digit.directPi_delta (U := fun j => U j i) _

lemma directPi_single (j : ι) :
    (directPi U).restrict (fun i => AddMonoidHom.single (fun k => D k i) j) = U j :=
  funext fun i => Digit.directPi_single (U := fun k => U k i) j

lemma directPi_eval (j : ι) :
    (directPi U).project (fun i => Pi.evalAddMonoidHom (fun k => D k i) j) = U j :=
  funext fun i => Digit.directPi_eval (U := fun k => U k i) j

end OShell

namespace Scale

variable [API] [∀ j i, Finite (D j i)] [∀ j i, PPower p (D j i)]

lemma Between.directPi [Finite ι] (h : ∀ j, s.Between a b (U j)) :
    s.Between a b (OShell.directPi U) := by
  unfold Between at *
  filter_upwards [eventually_all.mpr h] with i hi
  exact ⟨IsShellOn.directPi (fun j => (hi j).1), BetweenOn.directPi (fun j => (hi j).2)⟩

lemma Valid.directPi [Finite ι] (h : ∀ j, s.Valid (U j)) :
    s.Valid (OShell.directPi U) := by
  choose a b hb using h
  obtain ⟨c, hc⟩ := (finite_range a).bddBelow
  obtain ⟨d, hd⟩ := (finite_range b).bddAbove
  exact (Between.directPi fun j => (hb j).mono
    (hc (mem_range_self j)) (hd (mem_range_self j))).valid

variable [Fintype ι] [∀ j, s.Rate (D j)]

lemma cost_directPi (h : ∀ j, s.Valid (U j)) :
    (s.geom p (fun i => ∀ j, D j i)).cost (OShell.directPi U) = ∑ j, (s.geom p (D j)).cost (U j) := by
  apply tendsto_nhds_unique_of_eventuallyEq (tendsto_cost (Valid.directPi h))
    (tendsto_finsetSum _ (fun j _ => tendsto_cost (h j)))
  filter_upwards [eventually_all.mpr fun j => (h j).eventually] with i hi
  rw [← Finset.sum_div]
  exact congrArg (· / _) (Digit.cost_directPi hi)

lemma gap_directPi (h : ∀ j, s.Valid (U j)) (k : ∀ j, s.Valid (V j)) :
    (s.geom p (fun i => ∀ j, D j i)).gap (OShell.directPi U) (OShell.directPi V) =
      ∑ j, (s.geom p (D j)).gap (U j) (V j) := by
  apply tendsto_nhds_unique_of_eventuallyEq
    (tendsto_gap (Valid.directPi h) (Valid.directPi k))
    (tendsto_finsetSum _ (fun j _ => tendsto_gap (h j) (k j)))
  filter_upwards [eventually_all.mpr fun j => (h j).eventually,
    eventually_all.mpr fun j => (k j).eventually] with i hi ki
  rw [← Finset.sum_div]
  exact congrArg (· / _) (Digit.gapOn_directPi hi ki)

lemma dSq_directPi (h : ∀ j, s.Valid (U j)) (k : ∀ j, s.Valid (V j)) :
    (s.geom p (fun i => ∀ j, D j i)).dSq (OShell.directPi U) (OShell.directPi V) =
      ∑ j, (s.geom p (D j)).dSq (U j) (V j) := by
  apply tendsto_nhds_unique_of_eventuallyEq
    (tendsto_dSq (Valid.directPi h) (Valid.directPi k))
    (tendsto_finsetSum _ (fun j _ => tendsto_dSq (h j) (k j)))
  filter_upwards [eventually_all.mpr fun j => (h j).eventually,
    eventually_all.mpr fun j => (k j).eventually] with i hi ki
  rw [← Finset.sum_div]
  exact congrArg (· / _) (Digit.dSq_directPi hi ki)

end Scale
end OAI.NumberTheory.Langlands.Digit
