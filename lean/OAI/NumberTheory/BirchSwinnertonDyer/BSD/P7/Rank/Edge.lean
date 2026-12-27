module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.CoreDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.DetectionDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.ShiftDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Good
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.ArithBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Base
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Sections
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pole.Pins
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesWidth
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Arith.ShiftAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Coprm
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Weave
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Shift
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.TensorGeneric
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Functor


public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Filter Topology

namespace BSD.P7.Rank

open SharedCat P2 H

variable {A : Arith} [Shifts A] {F : Level}
  {X : A.C}

variable {d e : Depth A} {u v : ℝ}

/-- True for depths over finite sets of places. -/
@[expose] def Sparse (d : Depth A) : Prop :=
  ∀ᶠ p in cofinite, ∀ t, d.Coprm (A.shiftP p t)

lemma Sparse.zero : Sparse (0 : Depth A) := by simp [Sparse]

lemma Sparse.add (h : Sparse d) (k : Sparse e) : Sparse (d+e) := by
  filter_upwards [h, k] with _ hd he t using (hd t).add_left (he t)

lemma Sparse.sum {ι : Type*} {s : Finset ι} {f : ι → Depth A}
    (h : ∀ i ∈ s, Sparse (f i)) : Sparse (s.sum f) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact .zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    simp only [Finset.forall_mem_insert] at h
    exact h.1.add (ih h.2)

lemma Sparse.shiftAt (v : Place F) (s : ℝ) : Sparse (A.shiftAt F v s) := by
  have : Function.Injective (fun p : Nat.Primes ↦ Place.finite (ratPlace p)) :=
    fun _ _ e ↦ Place.finite.inj e
  filter_upwards [this.tendsto_cofinite.eventually (show ∀ᶠ x in cofinite, x ≠ (v.below ℚ) by simp)] with p ne t
  exact (A.shiftBase_coprm ne.symm s t).of_le_left (A.shiftAt_le_shiftBase ..)

@[expose] def Safe (u : ℝ) (d : Depth A) (p : ℝ × Pole) : Prop :=
  p.2.Drop u p.1 ∧ d.Coprm (A.depth p.2)

/-- Run any enlargement coprime to d, with width tending to infinity. -/
@[expose] def run (u : ℝ) (d : Depth A) : Filter (ℝ × Pole) :=
  comap Prod.fst atTop ⊓ 𝓟 {p | Safe u d p}

private lemma grows : Tendsto Prod.fst (run u d) atTop := map_le_iff_le_comap.mpr inf_le_left

private lemma safe : ∀ᶠ p in run u d, Safe u d p :=
  le_principal_iff.mp inf_le_right

private lemma narrow (h : d ≤ e) : run u e ≤ run u d :=
  inf_le_inf_left _ (principal_mono.mpr fun _ he ↦ ⟨he.1, he.2.of_le_left h⟩)

lemma run_radix (p : Nat.Primes) (h : ∀ t, d.Coprm (A.shiftP p t)) :
    Tendsto (fun v ↦ (v, (v-u) • Pole.atBase (.finite p))) atTop (run u d) := by
  rw [run, tendsto_inf, tendsto_comap_iff, tendsto_principal]
  refine ⟨tendsto_id, (eventually_ge_atTop u).mono fun v hv ↦ ⟨Pole.radix_drop p hv, ?_⟩⟩
  rw [A.depth_base _ (sub_nonneg.mpr hv)]
  exact h _

private lemma Sparse.nb (u : ℝ) (h : Sparse d) : (run u d).NeBot := by
  obtain ⟨p,hp⟩ := h.exists
  exact (run_radix p hp).neBot

variable (T : Tape A)

@[expose] def back (u : ℝ) (K : ∀ v, Cut (T.obj v ⊗ X)) (p : ℝ × Pole) : Cut (T.obj u ⊗ X) :=
  pullCut (T.incl u p.1 p.2 ▷ X) (K p.1)

/-- Enlarged solution data for horizontal lattice L.

* d annihilates X/L; this will certify transition there for Safe pins.
* Y gives the variables and f the observable. D is the solution lattice.
* R v are solutions before imposing the pin; K v are their projections.
-/
def Boat (d : Depth A) (K : ∀ v, Cut (T.obj v ⊗ X)) (L : Subobject X) : Prop :=
  Sparse d ∧ d.down X ≤ L ∧
  ∃ (Y : A.C), Neutral Y ∧ ∃ (f : Y ⟶ X) (D : Subobject Y) (R : ∀ v, Cut (T.obj v ⊗ Y)),
    D.push f = L ∧ (∀ v, T.Weave v D (R v)) ∧ ∀ v, pushCut (T.obj v ◁ f) (R v) = K v

/-- Ferry certificate for a kernel W upon pinning back. -/
def Ferry (W : Cut (T.obj u ⊗ X)) (L : Subobject X) : Prop :=
  ∃ d K, Boat T d K L ∧ Tendsto (back T u K) (run u d) (𝓝 W)

variable {T} [H.Good A] [T.Good]

section
variable [Neutral X] {W W' : Cut (T.obj u ⊗ X)} {L L' : Subobject X}

theorem Ferry.top : Ferry T (⊤ : Cut (T.obj u ⊗ X)) ⊤ := by
  refine ⟨0, fun _ ↦ ⊤, ⟨.zero, le_top, X, inferInstance, 𝟙 X, ⊤, fun _ ↦ ⊤, by simp,
    fun v ↦ ?_, by simp⟩, by unfold back; simp [tendsto_const_nhds]⟩
  let F : Level := Classical.ofNonempty
  have h := (T.core_top F).weave (rational_top X) v
  simpa [T.Γ_of_clear (clear_top X), cylR] using h

-- Combining solution data by fiber product.
private lemma fiber {C : Type*} [Category* C] [Abelian C] {X Y Z W : C}
    {t : W ⟶ X} {l : W ⟶ Y} {r : X ⟶ Z} {b : Y ⟶ Z}
    (pb : IsPullback t l r b) (D : Subobject X) (D' : Subobject Y) :
    (D.pull t ⊓ D'.pull l).push (l ≫ b) = D.push r ⊓ D'.push b := by
  rw [Subobject.push_comp, Subobject.push_inf_pull, Subobject.push_pull_of_isPullback pb,
    inf_comm, Subobject.push_inf_pull, inf_comm]

theorem Ferry.inf (h : Ferry T W L) (h' : Ferry T W' L') :
    Ferry T (W ⊓ W') (L ⊓ L') := by
  obtain ⟨d, K, ⟨s, ann, Y, _, f, D, R, rfl, h, k⟩, lim⟩ := h
  obtain ⟨d', K', ⟨s', ann', Y', _, f', D', R', rfl, h', k'⟩, lim'⟩ := h'
  have pb := IsPullback.of_hasPullback f f'
  have n := H.neutral_pullback f f'
  have l : d ≤ d+d' := by simp
  have l' : d' ≤ d+d' := by simp
  refine ⟨d+d', fun v ↦ K v ⊓ K' v, ⟨s.add s', le_inf ((Depth.down_mono l _).trans ann)
    ((Depth.down_mono l' _).trans ann'), pullback f f', n, _, _, _, fiber pb D D',
    fun v ↦ ((h v).pull _).inf ((h' v).pull _), fun v ↦ ?_⟩, ?_⟩
  · dsimp only
    rw [← k, ← k']
    unfold pushCut pullCut
    rw [whiskerLeft_comp, Functor.map_comp]
    exact fiber ((pb.map (tensorLeft (T.obj v))).map A.η) _ _
  · refine ((lim.mono_left (narrow l)).inf_nhds (lim'.mono_left (narrow l'))).congr (fun p ↦ ?_)
    rw [back, back, ← pullCut_inf]
    rfl

end

section
variable {Y : A.C}

private lemma projected [T.Detection] [Neutral Y] [Neutral X] (f : Y ⟶ X) {D : Subobject Y}
    {R : Cut (T.obj v ⊗ Y)} (h : T.Weave v D R) :
    H0 (D.push f : A.C) v - size (pushCut (_ ◁ f) R) ∈
      Set.Icc 0 (H1 ((D ⊓ kernelSubobject f : Subobject Y) : A.C) v) := by
  have k : T.Weave v (⊥ : Subobject X) ⊥ := by
    let F : Level := Classical.ofNonempty
    simpa [T.Γ_of_clear (clear_bot X), cylR] using (T.core_bot F).weave (rational_bot X) v
  have nul := (h.inf (k.pull f)).rank
  rw [Subobject.pull_bot] at nul
  rw [size_pushCut, h.rank, nul, H1]
  constructor
  · rw [sub_nonneg, sub_le_iff_le_add']
    refine H0_sub_le_of_le (fun U hu ↦ ?_)
    rw [subchi_push f]
    exact add_le_add (subchi_le_H0_sub (inf_le_inf_right _ hu) _)
      (subchi_le_H0_sub (Subobject.push_mono _ hu) _)
  · have k : H0 (D.push f : A.C) v ≤ H0 (D : A.C) v - subchi (D ⊓ kernelSubobject f) v := by
      refine H0_sub_le_of_le (fun U hu ↦ le_sub_iff_add_le'.mpr ?_)
      have g := subchi_push f (D ⊓ U.pull f) v
      rw [Subobject.push_inf_pull, inf_eq_right.mpr hu, inf_assoc,
        inf_eq_right.mpr (Subobject.kernel_le_pull f U)] at g
      rw [← g]
      exact subchi_le_H0_sub inf_le_left _
    unfold subchi at k; linarith only [k]

-- Same after imposing a condition on x. Kernel error unchanged.
private lemma projected_cap [T.Detection] [Neutral Y] [Neutral X] (f : Y ⟶ X) {D : Subobject Y}
    {R : Cut (T.obj v ⊗ Y)} (h : T.Weave v D R)
    {L : Subobject X} {S : Cut (T.obj v ⊗ X)} (k : T.Weave v L S) :
    H0 ((D.push f ⊓ L : Subobject X) : A.C) v - size (pushCut (_ ◁ f) R ⊓ S) ∈
      Set.Icc 0 (H1 ((D ⊓ kernelSubobject f : Subobject Y) : A.C) v) := by
  have e := projected f (h.inf (k.pull f))
  rw [Subobject.push_inf_pull, pushCut_inf_pullCut, inf_assoc D,
    inf_eq_right.mpr (Subobject.kernel_le_pull f L)] at e
  exact e

end

variable [T.Detection]

section
variable {a : ℝ} {K : ∀ v, Cut (T.obj v ⊗ T.obj a)} {L : Subobject (T.obj a)}

-- Impose pin at observable. Projected rank has error bounded by H¹ of
-- a fixed lattice at enlarged width; thus tends to the predicted value.
private lemma Boat.price (u : ℝ) (h : Boat T d K L) :
    (∀ p, Safe u d p → size (back T u K p) ≤ H0 (L : A.C) u) ∧
    Tendsto (size ∘ back T u K) (run u d) (𝓝 (H0 (L : A.C) u)) := by
  obtain ⟨-, ann, Y, _, f, D, R, rfl, h, k⟩ := h
  have wk p (hp : Safe u d p) :
      H0 (D.push f : A.C) u - size (back T u K p) ∈
        Set.Icc 0 (H1 ((D ⊓ kernelSubobject f : Subobject Y) : A.C) p.1) := by
    obtain ⟨dr, off⟩ := hp
    let e := A.depth p.2
    have shift : D.push f ⊓ e.down _ = e.onSub (D.push f) := by
      apply le_antisymm _ (le_inf (e.onSub_le _) (e.onSub_le_down _))
      apply (off.onSub_sup _).ge.trans
      refine sup_le ((d.onSub_mono inf_le_right).trans ?_) (e.onSub_mono inf_le_left)
      rw [← Depth.add_down, add_comm, Depth.add_down]
      exact e.onSub_mono ann
    have g := projected_cap f (h p.1) (T.weave_pin p.1 a dr.nonneg dr.isPin)
    rw [shift, e.H0_onSub, A.depth_cost dr.nonneg dr.isPin, dr.width_eq, sub_sub_cancel, k] at g
    have := T.mono_incl dr
    rw [back, ← size_pushCut_mono (T.incl u p.1 p.2 ▷ T.obj a), pushCut_pullCut,
      ← tensorCut_top_top (T.obj u) _, pushCut_whiskerRight, T.push_incl_top dr, inf_comm _ (K p.1)]
    exact g
  refine ⟨fun p hp ↦ sub_nonneg.mp (wk p hp).1, ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ?_ tendsto_const_nhds
    (safe.mono fun p hp ↦ sub_le_comm.mp (wk p hp).2)
    (safe.mono fun p hp ↦ sub_nonneg.mp (wk p hp).1)
  simpa using ((lim_H1 _).comp (grows (u := u) (d := d))).const_sub (H0 (D.push f : A.C) u)

/-- Joint rank calculation for any certified kernel. -/
theorem Ferry.rank {W : Cut (T.obj u ⊗ T.obj a)}
    (h : Ferry T W L) : size W = H0 (L : A.C) u := by
  obtain ⟨d, K, k, l⟩ := h
  have := k.1.nb u
  exact tendsto_nhds_unique ((continuous_size.tendsto _).comp l) (k.price u).2

private lemma Boat.land (u : ℝ) (h : Boat T d K L)
    (carry : ∀ {a' b P}, P.Drop a' b →
      K a' ≤ pullCut (T.incl a' b P ▷ T.obj a) (K b)) :
    ∃ W, K u ≤ W ∧ Ferry T W L ∧ Tendsto (back T u K) (run u d) (𝓝 W) := by
  have := h.1.nb u
  suffices c : Cauchy (map (back T u K) (run u d)) by
    obtain ⟨W,l⟩ := cauchy_iff_exists_le_nhds.mp c
    change Tendsto _ _ _ at l
    exact ⟨W, ge_of_tendsto l (safe.mono fun _ hp ↦ carry hp.1), ⟨_,_,h,l⟩, l⟩
  -- Any two enlargements feed into the common enlargement with pin given by the sum.
  let g := back T u K
  have inc p r (hp : Safe u d p) q (hq : Safe u d q)
      (ht : r.1 = p.1+q.1-u) (hs : r.2 = p.2+q.2) :
      Safe u d r ∧ g p ≤ g r := by
    have dr : q.2.Drop p.1 r.1 := ⟨hq.1.1, hq.1.2, by linarith [hq.1.eq]⟩
    dsimp only [Safe, g, back]
    rw [hs, A.depth_add hp.1.1 hp.1.2 dr.1 dr.2, ← T.incl_comp hp.1 dr,
      comp_whiskerRight, pullCut_comp]
    exact ⟨⟨hp.1.add dr, hp.2.add_right hq.2⟩, pullCut_mono _ (carry dr)⟩
  rw [Metric.cauchy_iff]
  refine ⟨by infer_instance, fun ε he ↦ ?_⟩
  obtain ⟨bd, k⟩ := h.price u
  refine ⟨g '' {p | Safe u d p ∧ H0 (L : A.C) u - ε/2 < size (g p)}, image_mem_map
    (safe.and (k.eventually (lt_mem_nhds (sub_lt_self _ (half_pos he))))), ?_⟩
  rintro _ ⟨p, ⟨hp, x⟩, rfl⟩ _ ⟨q, ⟨hq, y⟩, rfl⟩
  let r := (p.1+q.1-u, p.2+q.2)
  obtain ⟨hr, l⟩ := inc p r hp q hq rfl rfl
  obtain ⟨-, k'⟩ := inc q r hq p hp (by rw [add_comm q.1]) (add_comm ..)
  apply (dist_triangle _ (g r) _).trans_lt
  rw [dist_comm, dist_eq_size_sub l, dist_eq_size_sub k']
  linarith only [x,y,bd r hr]

end

-- Algebra of adding two variables, also used through additive functors.
private lemma push_sum {C : Type*} [Category* C] [Abelian C] {X Y : C}
    (i j : X ⟶ Y) (p q : Y ⟶ X)
    (ip : i ≫ p = 𝟙 X) (iq : i ≫ q = 0) (jp : j ≫ p = 0) (jq : j ≫ q = 𝟙 X)
    (S R : Subobject X) :
    (S.pull p ⊓ R.pull q).push (p + q) = S ⊔ R := by
  refine le_antisymm ((Subobject.push_add_le ..).trans (sup_le_sup
    (Subobject.push_le_iff_le_pull.mpr inf_le_left)
    (Subobject.push_le_iff_le_pull.mpr inf_le_right))) (sup_le ?_ ?_)
  · have h : S = (S.push i).push (p + q) := by
      rw [← Subobject.push_comp, Preadditive.comp_add, ip, iq, add_zero, Subobject.push_id]
    refine h.le.trans (Subobject.push_mono _ (le_inf ?_ ?_))
    all_goals rw [Subobject.push_le_iff_le_pull, ← Subobject.pull_comp]; simp [ip, iq]
  · have h : R = (R.push j).push (p + q) := by
      rw [← Subobject.push_comp, Preadditive.comp_add, jp, jq, zero_add, Subobject.push_id]
    refine h.le.trans (Subobject.push_mono _ (le_inf ?_ ?_))
    all_goals rw [Subobject.push_le_iff_le_pull, ← Subobject.pull_comp]; simp [jp, jq]

/-- One edge kernel, certified relative to a horizontal lattice sum. -/
theorem mk_edge {a : ℝ} {S R : Cut (T.obj a)} (s : T.Core F S) (r : T.Core F R)
    (sr : Rational S) (rr : Rational R) (u : ℝ) (sparse : Sparse d)
    (ann : d.down (T.obj a) ≤ sat S ⊔ sat R) :
    ∃ W, T.Γ u S ⊔ T.Γ u R ≤ W ∧ Ferry T W (sat S ⊔ sat R) ∧
      Tendsto (back T u (fun v ↦ T.Γ v S ⊔ T.Γ v R)) (run u d) (𝓝 W) := by
  refine Boat.land u ?_ (fun e ↦ sup_le
    ((s.pull_incl_Γ e.nonneg e.isPin e.eq).ge.trans (pullCut_mono _ le_sup_left))
    ((r.pull_incl_Γ e.nonneg e.isPin e.eq).ge.trans (pullCut_mono _ le_sup_right)))
  refine ⟨sparse, ann, T.obj a ⊞ T.obj a, inferInstance, biprod.fst+biprod.snd, _, _, ?_,
    fun v ↦ ((s.weave sr v).pull biprod.fst).inf ((r.weave rr v).pull biprod.snd), fun v ↦ ?_⟩
  · apply push_sum biprod.inl biprod.inr <;> simp
  · unfold pushCut pullCut
    rw [MonoidalPreadditive.whiskerLeft_add, Functor.map_add]
    apply push_sum (A.η.map (_ ◁ biprod.inl)) (A.η.map (_ ◁ biprod.inr))
    all_goals rw [← Functor.map_comp, ← whiskerLeft_comp]; simp

/-- Rank at a single edge, when its contact is annihilated at cost ≤ u. -/
theorem Ferry.single
    {a : ℝ} {W : Cut (T.obj u ⊗ T.obj a)} {L : Subobject (T.obj a)}
    (h : Ferry T W L) (d : Depth A)
    (ann : d.down (T.obj a) ≤ L)
    (cost : d.cost ≤ u) :
    size W = subdeg L + u * mass (T.obj a) := by
  have gen : liftCut L = ⊤ := top_unique (by
    rw [← d.liftCut_down (T.obj a)]
    exact liftCut_mono ann)
  have k := H1_sub_le_sub ann (by simp) u
  rw [d.H1_down (T.obj a), H1_neutral _ (sub_nonneg.mpr cost)] at k
  rw [h.rank, ← sub_zero (H0 _ _), ← le_antisymm k (H1_nonneg ..), H0_sub_H1, chi,
    ← size_liftCut, gen, size_cut_top]

end BSD.P7.Rank

end OAI.NumberTheory.BirchSwinnertonDyer
