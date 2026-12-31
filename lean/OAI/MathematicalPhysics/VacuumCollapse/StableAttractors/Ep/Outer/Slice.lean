module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Outer.Wing
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntEmbedding
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntLocal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchySlice
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntNorm
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRDomainAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRDomains
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Outer.Purse

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.HCones
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntJetBound
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobProductsIntMul
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcLeibniz

/-!
# Mixed norm budgets on slices

We develop the basic calculus of bounds for Z (spacetime derivatives in slice
Sobolev norms), including its algebra property from spatial products.

For powers and scales of smallness it is convenient to budget by **initial
segments** of absolute values up to subpower dominance. Besides bounds by
specific powers or other rates, this covers moderate and negligible bounds.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Outer

set_option autoImplicit false
noncomputable section
@[expose] public section
open scoped Accelerate FastAdditive SpaceMemo SpaceCache

open ER Set Filter Topology

/-! ## Test slices -/

/-- One spacelike slice with bounded geometry. -/
structure Leaf where
  t : ℋ ℝ
  D : ℋ (Set (X 3))
  compact : Ev (IsCompact D)
  geom : ∃ L : ℝ, Ev (HGeom D L)

namespace Leaf

def fixed (D : Set (X 3)) (hc : IsCompact D) (hl : LipDomain D) (t : ℋ ℝ) : Leaf where
  D := D
  t := t
  compact := Ev.all fun {_} => hc
  geom := by
    obtain ⟨_, h⟩ := hl.hGeom hc.isBounded
    exact ⟨_, Ev.all h⟩

end Leaf

/-- Testing on the main periodic cell. -/
def whole (t : ℋ ℝ) : Leaf :=
  .fixed cell (isCompact_closedBall ..) (lipDomain_closedBall _ Real.pi_pos) t

/-- Testing on work. -/
def Width.leaf [Epoch] [Desk] {s} (hs : Width s) (t : ℋ ℝ) : Leaf where
  t := t
  D := row s t
  compact := by
    obtain ⟨_, _, h⟩ := hs.props
    evt [h, hs.tube] with h ht
    exact Aug.compact_slice h.closed ht t
  geom := by
    obtain ⟨C, hC, h⟩ := hs.props
    refine ⟨max 1 C⁻¹⁻¹, ?_⟩
    evt [h, hs.tube] with h ht
    exact h.cones.hGeom_slice (inv_pos.mpr (zero_lt_one.trans_le hC)) ht t

namespace Leaf

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Spatial-only bound. -/
structure H (l : Leaf) (p : Purse) (n : ℕ) (f : ℋ (X 3 → E)) : Prop where
  reg : Ev (HOn n f l.D)
  cost : p.covers (hNorm n f l.D)

/-- Regularity along this slice. -/
def Reg (l : Leaf) (n : ℕ) (u : ℋ (Field E)) :=
  Ev (∀ y ∈ l.D, CAt n u (X.cons l.t y))

/-- Mixed norm bound at slice, tracing up to a limited number of time
derivatives. `k = ⊤` accesses the full norm. -/
structure Mixed (l : Leaf) (k : ℕ∞) (p : Purse) (n : ℕ) (u : ℋ (Field E)) : Prop where
  reg : l.Reg n u
  traces (j : ℕ) (hj : j ≤ n) (hk : j ≤ k) : l.H p (n-j) (tPart l.t j u)

/-- Bound for the full mixed norm. -/
abbrev Z (l : Leaf) (p : Purse) (n : ℕ) (u : ℋ (Field E)) := l.Mixed ⊤ p n u

variable {l : Leaf} {p q : Purse} {n m k : ℕ}

/-! ## Spatial toolkit -/

namespace H
variable {f g : ℋ (X 3 → E)}

lemma grow (hf : l.H p n f) (hp : p ≤ q) : l.H q n f :=
  ⟨hf.reg, hp hf.cost⟩

lemma lower (hf : l.H p n f) (hm : m ≤ n) : l.H p m f :=
  ⟨hf.reg.mono fun h => h.of_le hm,
    hf.cost.less (Ev.all ⟨hNorm_nonneg .., hNorm_of_le _ _ hm⟩)⟩

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]

lemma congr (hf : l.H p n f) (he : Ev (EqOn f g l.D)) : l.H p n g := by
  refine ⟨(hf.reg.and he).mono fun h => h.1.congr h.2, hf.cost.congr ?_⟩
  evt [hf.reg, he] with hr he
  apply hr.mem.norm_congr
  exact (MeasureTheory.ae_restrict_mem isOpen_interior.measurableSet).mono
    fun _ hx => he (interior_subset hx)

lemma add (hf : l.H p n f) (hg : l.H p n g) : l.H p n (f + g) :=
  ⟨(hf.reg.and hg.reg).mono fun h => h.1.add h.2,
    (hf.cost.add hg.cost).less <| (hf.reg.and hg.reg).mono fun h =>
      ⟨hNorm_nonneg .., h.1.mem.norm_add_le h.2.mem⟩⟩

lemma clm (hf : l.H p n f) (L : E →L[ℝ] F) : l.H p n (fun y => L (f y)) :=
  ⟨hf.reg.mono fun h => h.clm _, hf.cost.cost (C := ‖L‖) <|
    hf.reg.mono fun h => ⟨hNorm_nonneg .., h.mem.norm_clm L⟩⟩

lemma bil (hf : l.H p n f) {v : ℋ (X 3 → F)} (hv : l.H q m v)
    (B : E →L[ℝ] F →L[ℝ] G)
    (hn : k ≤ n) (hm : k ≤ m) (hk : k+2 ≤ n+m) :
    l.H (p*q) k (fun y => B (f y) (v y)) := by
  obtain ⟨L, hL⟩ := l.geom
  obtain ⟨N, C, _, b⟩ := hNorm_bilinear E F G 3 n m k hn hm (by omega)
  constructor
  · evt [hf.reg, hv.reg, hL] with rf rv h
    exact rf.bilinear rv h B hn hm (by omega)
  · refine ((hf.cost.const_mul (C*L^N*‖B‖)).mul hv.cost).less ?_
    evt [hf.reg, hv.reg, hL] with rf rv h
    exact ⟨hNorm_nonneg .., b B h rf.mem rv.mem⟩

lemma eval (hf : l.H p n f) (hn : 2 ≤ n) (y : ℋ (X 3)) (hy : Ev (y ∈ l.D)) :
    p.Pays (f y) := by
  obtain ⟨L, hL⟩ := l.geom
  refine hf.cost.cost (C := hExtCost E 3 n L) ?_
  evt [hf.reg, hL, hy] with rf h hy
  exact ⟨norm_nonneg _, rf.eval h (by omega) hy⟩

lemma pder (hf : l.H p (n+1) f) (hc : Ev (COn 1 f l.D)) (i : Fin 3) :
    l.H p n (pd i f) := by
  refine ⟨(hf.reg.and hc).mono fun h => h.1.pder h.2 _, hf.cost.less ?_⟩
  evt [hf.reg, hc] with rf h
  exact ⟨hNorm_nonneg .., rf.mem.norm_pd_le (fun _ hx => h _ (interior_subset hx)) i⟩

lemma succ (hf : l.H p 0 f) (hc : Ev (COn (n+1 : ℕ) f l.D))
    (hd : ∀ i, l.H p n (pd i f)) : l.H p (n+1) f := by
  have reg : Ev (HOn (n+1) f l.D) :=
    (hc.and l.compact).mono fun h => h.1.hOn h.2
  refine ⟨reg, (hf.cost.add (.sum .univ fun i _ => (hd i).cost)).less ?_⟩
  evt [reg, hc]
  refine ⟨hNorm_nonneg .., ?_⟩
  rw [hNorm_order_zero]
  exact reg.mem.norm_succ_le (fun _ hx => (hc _ (interior_subset hx)).lower (by simp))

open MeasureTheory

lemma bottom (hc : Ev (COn 0 f l.D))
    (hp : ∀ y : ℋ (X 3), Ev (y ∈ l.D) → p.Pays (f y)) : l.H p 0 f := by
  have reg : Ev (HOn 0 f l.D) :=
    (hc.and l.compact).mono fun h => h.1.hOn h.2
  refine ⟨reg, ?_⟩
  obtain ⟨L, hL⟩ := l.geom
  obtain ⟨r, hr, b⟩ := Purse.tally l.D (fun y => ‖f y‖) hp
  have b := b _ hp
  let S := Metric.closedBall (0 : X 3) L
  apply b.cost (C := √(volume.real S))
  evt [hr, hL, reg]
  refine ⟨hNorm_nonneg .., ?_⟩
  have hs : interior l.D ⊆ S := fun y hy => by
    simpa [S] using hL.small y (interior_subset hy)
  have hfin : volume S < ⊤ := (isCompact_closedBall ..).measure_lt_top
  have : IsFiniteMeasure (volIn l.D) :=
    ⟨by simpa using lt_of_le_of_lt (measure_mono hs) hfin⟩
  rw [hNorm_order_zero]
  refine (lpNorm_bound_two reg.mem.lp ((ae_restrict_mem
    isOpen_interior.measurableSet).mono fun y hy => hr.2 _ (interior_subset hy)) hr.1).trans ?_
  rw [measureReal_restrict_apply_univ]
  exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (measureReal_mono hs hfin.ne)) hr.1

end H

/-! ## Trace decomposition -/

section slice
variable {s : Set (X 3)} {t : ℝ} {u : Field E}

lemma trace_time (j : ℕ) : tPart t j (pd 0 u) = tPart t (j+1) u := by
  unfold tPart dTime
  rw [List.replicate_add, pds_append]
  rfl

lemma trace_spatial (hc : ∀ y ∈ s, CAt n u (X.cons t y))
    (j : ℕ) (hj : j < n) (i : Fin 3) :
    EqOn (pd i (tPart t j u)) (tPart t j (pd i.succ u)) s := by
  let w : List (Fin 4) := List.replicate j 0
  intro y hy
  have hl : 1 + (w.length : ℕ∞) ≤ n := by
    rw [add_comm]
    exact_mod_cast (by simpa [w] : w.length + 1 ≤ n)
  have h := hc y hy
  calc
    _ = pds ([i.succ] ++ w) u _ := Wave.pd_slice i (h.pds w hl).diff1
    _ = pds (w ++ [i.succ]) u _ :=
      pds_perm List.perm_append_comm (h.lower (by
        rw [List.length_append, ENat.natCast_add]; exact hl))
    _ = _ := by rw [pds_append]; rfl

end slice

variable {u v : ℋ (Field E)}

namespace Reg
lemma ev (hc : l.Reg n u) : Ev (∀ y ∈ l.D, CAt n u (X.cons l.t y)) := hc

lemma lower (hc : l.Reg n u) (hm : m ≤ n) : l.Reg m u :=
  hc.ev.mono fun h y hy => (h y hy).lower (by exact_mod_cast hm)

lemma pder (hc : l.Reg n u) (i : Fin 4) (hm : m < n) : l.Reg m (pd i u) :=
  hc.ev.mono fun h y hy => (h y hy).pd i (by exact_mod_cast hm)

lemma trace (hc : l.Reg n u) (j : ℕ) (hm : m+j ≤ n) :
    Ev (COn m (tPart l.t j u) l.D) :=
  hc.ev.mono fun h y hy => Wave.cAt_slice ((h y hy).pds (List.replicate j 0)
    (by rw [List.length_replicate]; exact_mod_cast hm))

end Reg

/-! ## Mixed-order toolkit -/

namespace Mixed

variable {i i' : ℕ∞}

lemma grow (h : l.Mixed i p n u) (hp : p ≤ q) : l.Mixed i q n u :=
  ⟨h.reg, fun j hj hi => (h.traces j hj hi).grow hp⟩

lemma at_level (h : l.Mixed i p n u) (j : ℕ) (hm : m+j ≤ n) (hi : j ≤ i) :
    l.H p m (tPart l.t j u) :=
  (h.traces j (by omega) hi).lower (by omega)

lemma clip (h : l.Mixed i p n u) (hi : i' ≤ i) : l.Mixed i' p n u :=
  ⟨h.reg, fun j hj hj' => h.traces j hj (hj'.trans hi)⟩

lemma trace (h : l.Z p n u) (j : ℕ) (hm : m+j ≤ n) : l.H p m (tPart l.t j u) :=
  h.at_level j hm le_top

lemma of_trace (hc : l.Reg n u)
    (ht : ∀ j ≤ n, l.H p (n-j) (tPart l.t j u)) : l.Z p n u :=
  ⟨hc, fun j hj _ => ht j hj⟩

lemma surface (h : l.Mixed i p n u) : l.H p n (u ∘ X.cons l.t) :=
  h.at_level 0 le_rfl (by simp)

lemma lower (h : l.Mixed i p n u) (hm : m ≤ n) : l.Mixed i p m u :=
  ⟨h.reg.lower hm, fun j _ => h.at_level j (by omega)⟩

lemma cost (h : l.Z p n u) : p.covers (zNorm n l.t l.D u) :=
  .sum _ fun j hj => (h.traces j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) le_top).cost

lemma of_cost [FiniteDimensional ℝ E] (hc : l.Reg n u)
    (h : p.covers (zNorm n l.t l.D u)) : l.Z p n u := by
  refine of_trace hc fun j hj =>
    ⟨((hc.trace j (by omega)).and l.compact).mono fun g => g.1.hOn g.2,
      h.less (Ev.all ⟨hNorm_nonneg .., ?_⟩)⟩
  exact Finset.single_le_sum (f := fun j => hNorm (n-j) (tPart l.t j u) l.D)
    (fun _ _ => hNorm_nonneg ..) (Finset.mem_range.mpr (by omega) : j ∈ Finset.range (n+1))

lemma time (h : l.Mixed i p n u) (hm : m < n) (hi : i'+1 ≤ i) :
    l.Mixed i' p m (pd 0 u) := by
  refine ⟨h.reg.pder _ hm, fun j hj hj' => ?_⟩
  simp only [trace_time]
  exact h.at_level _ (by omega) (by simpa using (add_le_add_left hj' 1).trans hi)

lemma via_time (hc : l.Reg n u)
    (h : l.H p n (u ∘ X.cons l.t))
    (hd : 0 < n → ∀ i' : ℕ∞, i'+1 ≤ i → l.Mixed i' p (n-1) (pd 0 u)) :
    l.Mixed i p n u := by
  refine ⟨hc, ?_⟩
  rintro (_ | j) hj hi
  · exact h
  · simp only [← trace_time]
    exact (hd (by omega) j (by simpa)).at_level j (by omega) le_rfl

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]

lemma spatial (h : l.Mixed i p n u) (k : Fin 3) (hm : m < n) :
    l.Mixed i p m (pd k.succ u) := by
  refine ⟨h.reg.pder _ hm, fun j hj hi => ?_⟩
  apply ((h.at_level j (m := m-j+1) (by omega) hi).pder
    (h.reg.trace j (m := 1) (by omega)) k).congr
  exact h.reg.ev.mono fun g => trace_spatial g _ (by omega) _

lemma partial_pd (h : l.Mixed i p n u) (k : Fin 4) (hm : m < n) (hi : i'+1 ≤ i) :
    l.Mixed i' p m (pd k u) := by
  refine Fin.cases (h.time hm hi) (fun j => ?_) k
  exact (h.spatial j hm).clip (le_self_add.trans hi)

lemma eval (h : l.Mixed i p n u) (hn : 2 ≤ n) (y : ℋ (X 3)) (hy : Ev (y ∈ l.D)) :
    p.Pays (u (X.cons l.t y)) := h.surface.eval hn y hy

lemma pder (h : l.Z p n u) (i : Fin 4) (hm : m < n) : l.Z p m (pd i u) :=
  h.partial_pd i hm le_top

lemma higher (h : l.Z p n u) (w : List (Fin 4)) (hm : m+w.length ≤ n) : l.Z p m (pds w u) := by
  induction w generalizing m with
  | nil => exact h.lower hm
  | cons i _ ih =>
    rw [List.length_cons] at hm
    exact (ih (m := m+1) (by omega)).pder i (by omega)

/-- Build a mixed norm estimate from separate estimates one level
down on the derivatives, plus L². -/
lemma build (hc : l.Reg n u) (hz : l.H p 0 (u ∘ X.cons l.t))
    (hd : ∀ i, 0 < n → l.Z p (n-1) (pd i u)) : l.Z p n u := by
  refine via_time hc ?_ (fun hn _ _ => (hd 0 hn).clip le_top)
  cases n with
  | zero => exact hz
  | succ n =>
    refine hz.succ (hc.trace 0 le_rfl) fun i => ?_
    apply (hd i.succ (by omega)).surface.congr
    exact hc.ev.mono fun g => (trace_spatial g 0 (by omega) i).symm

lemma of_pointwise (hc : l.Reg n u)
    (hp : ∀ w : List (Fin 4), w.length ≤ n →
      ∀ y : ℋ (X 3), Ev (y ∈ l.D) → p.Pays (pds w u (X.cons l.t y))) :
    l.Z p n u := by
  induction n using Nat.strong_induction_on generalizing u with
  | h n ih =>
    refine build hc (H.bottom (hc.trace 0 (m := 0) (by omega)) (hp [] (by simp))) ?_
    intro i hn
    refine ih _ (by omega) (hc.pder _ (by omega)) fun w hw => ?_
    simpa only [pds_append, pds_cons, pds_nil] using
      hp (w ++ [i]) (by rw [List.length_append, List.length_singleton]; omega)

lemma of_const {a : ℋ E} (ha : p.Pays a) : l.Z p n (fun _ => a) := by
  refine of_pointwise (Ev.all (fun _ _ => .const _)) fun w _ y _ => ?_
  by_cases h : w = []
  · subst w
    exact ha
  · exact Purse.Pays.zero.congr (Ev.all (pds_const_of_ne_nil w h _).symm)

lemma zero : l.Mixed i p n (0 : ℋ (Field E)) := (of_const .zero).clip le_top

/-! ## Algebra -/

lemma congr_jets (h : l.Mixed i p n u) (hc : l.Reg n v)
    (he : ∀ w : List (Fin 4), w.length ≤ n →
      Ev (∀ y ∈ l.D, pds w u (X.cons l.t y) = pds w v (X.cons l.t y))) :
    l.Mixed i p n v :=
  Mixed.mk hc fun j hj hi => (h.traces j hj hi).congr <|
    (he (List.replicate j 0) (by simpa)).mono fun g _ hy => g _ hy

lemma germ (h : l.Mixed i p n u)
    (he : Ev (∀ y ∈ l.D, u =ᶠ[𝓝 (X.cons l.t y)] v)) : l.Mixed i p n v :=
  h.congr_jets ((he.and h.reg.ev).mono fun g y hy =>
    (g.2 y hy).congr (g.1 y hy).symm) fun w _ =>
    he.mono fun g y hy => pds_congr w (g y hy)

lemma congr (h : l.Mixed i p n u) (he : Ev (u = v)) : l.Mixed i p n v :=
  h.germ (he.mono fun g _ _ => by rw [g])

lemma add (h : l.Mixed i p n u) (g : l.Mixed i p n v) : l.Mixed i p n (u+v) := by
  refine Mixed.mk ((h.reg.ev.and g.reg.ev).mono fun r y hy => (r.1 y hy).add (r.2 y hy))
    fun j hj hi => ((h.traces j hj hi).add (g.traces j hj hi)).congr ?_
  evt [h.reg.ev, g.reg.ev] with h g
  have hm : ↑(List.replicate j (0 : Fin 4)).length ≤ (n : ℕ∞) := by simpa
  exact fun y hy => (pds_add _ ((h y hy).lower hm) ((g y hy).lower hm)).symm

lemma clm (h : l.Mixed i p n u) (L : E →L[ℝ] F) : l.Mixed i p n (fun x => L (u x)) := by
  refine Mixed.mk (h.reg.ev.mono fun r y hy => (r y hy).clm _) fun j hj hi =>
    ((h.traces j hj hi).clm L).congr ?_
  evt [h.reg.ev] with h
  exact fun y hy => (pds_clm L (List.replicate j 0) ((h y hy).lower (by simpa))).symm

lemma neg (h : l.Mixed i p n u) : l.Mixed i p n (-u) := h.clm (-.id ℝ E)

lemma sub (h : l.Mixed i p n u) (g : l.Mixed i p n v) : l.Mixed i p n (u-v) := by
  simpa only [sub_eq_add_neg] using h.add g.neg

lemma sum {ι : Type} (s : Finset ι) {f : ℋ (ι → Field E)}
    (h : ∀ j ∈ s, l.Mixed i p n (f j)) : l.Mixed i p n (fun x => ∑ i ∈ s, f i x) := by
  simpa only [Finset.sum_apply] using
    Finset.sum_induction (fun j c => @f c j)
      (fun v => l.Mixed i p n (fun [c : Cur] x => v c x))
      (fun _ _ => add) zero h

lemma prod (h : l.Mixed i p n u) {v : ℋ (Field F)} (g : l.Mixed i p n v) :
    l.Mixed i p n (fun x => (u x, v x)) :=
  ((h.clm (.inl ℝ E F)).add (g.clm (.inr ℝ E F))).congr
    (Ev.all (funext fun _ => Prod.ext (add_zero _) (zero_add _)))

lemma pi {ι : Type} [Fintype ι] {f : ℋ (Field (ι → E))}
    (h : ∀ j, l.Mixed i p n (fun x => f x j)) : l.Mixed i p n f := by
  classical
  refine (sum .univ fun i _ => (h i).clm (.single ℝ (fun _ => E) i)).congr ?_
  exact Ev.all (funext fun _ => Finset.univ_sum_single _)

/-- The mixed norm has the Sobolev multiplication property (in
particular it is an algebra norm at order ≥ 2). Prove the trace
itself by spatial products; the time derivative is handled by
induction, so we may limit the time-order as well. -/
lemma bil (h : l.Mixed i p n u) {v : ℋ (Field F)} (g : l.Mixed i q m v)
    (B : E →L[ℝ] F →L[ℝ] G)
    (hn : k ≤ n) (hm : k ≤ m) (hk : k+2 ≤ n+m) :
    l.Mixed i (p*q) k (fun x => B (u x) (v x)) := by
  induction k using Nat.strong_induction_on generalizing i n m u v with
  | h k ih =>
    apply via_time
    · exact ((h.reg.lower hn).ev.and (g.reg.lower hm).ev).mono fun r y hy =>
        ((r.1 y hy).clm B).clm_apply (r.2 y hy)
    · exact h.surface.bil g.surface B hn hm hk
    intro hi r hr
    have hs : r ≤ i := le_self_add.trans hr
    have z₁ := ih (k-1) (by omega) (h.time (show n-1 < n by omega) hr)
      (g.clip hs) (by omega) (by omega) (by omega)
    have z₂ := ih (k-1) (by omega) (h.clip hs) (g.time (show m-1 < m by omega) hr)
      (by omega) (by omega) (by omega)
    apply (z₁.add z₂).germ
    evt [h.reg.ev, g.reg.ev] with hu hv
    intro y hy
    exact ((hu y hy).ev_nat.and (hv y hy).ev_nat).mono fun _ r =>
      (pd_bilinear B 0 (r.1.diff (by exact_mod_cast hi.trans_le hn))
        (r.2.diff (by exact_mod_cast hi.trans_le hm))).symm

lemma bilinear (h : l.Mixed i p n u) {v : ℋ (Field F)} (g : l.Mixed i q n v)
    (B : E →L[ℝ] F →L[ℝ] G) (hn : 2 ≤ n) :
    l.Mixed i (p*q) n (fun x => B (u x) (v x)) :=
  h.bil g B le_rfl le_rfl (by omega)

lemma act {v : ℋ (Field (E →L[ℝ] F))} (g : l.Mixed i p n v) (h : l.Mixed i q n u) (hn : 2 ≤ n) :
    l.Mixed i (p*q) n (fun x => v x (u x)) := g.bilinear h (.id ℝ _) hn

lemma scale (h : l.Mixed i p n u) (a : ℋ ℝ) : l.Mixed i (bid a*p) n (a • u) :=
  ((of_const (n := n+2) (Purse.real_pays.mpr Purse.bid_self)).clip le_top).bil h (.lsmul ℝ ℝ)
    (by omega) le_rfl (by omega)

/-! ## Wave terms and recovery -/

lemma low_jet (h : l.Mixed i p n u) (hm : m < n) (hi : i'+1 ≤ i) :
    l.Mixed i' p m (low u) :=
  ((h.lower hm.le).clip (le_self_add.trans hi)).prod
    (pi fun k => h.partial_pd k hm hi)

lemma high_jet (h : l.Mixed i p n u) (hm : m+2 ≤ n) (hi : i'+1 ≤ i) :
    l.Mixed i' p m (high u) :=
  pi fun j => pi fun k =>
    (h.partial_pd k (m := m+1) (by omega) hi).spatial j (by omega)

lemma top_action {a : ℋ (Field Wave.WP)} (ha : l.Mixed i' p n a) (h : l.Mixed i q m u)
    (hk : k ≤ n) (hm : k+2 ≤ m) (hn : 2 ≤ n) (hi : i'+1 ≤ i) :
    l.Mixed i' (p*q) k (principal a u) :=
  ha.bil (h.high_jet hm hi) (topL E) hk le_rfl (by omega)

variable {ι : Type} [Fintype ι]
variable {w : ℋ (Field (V ι))} {A : ℋ (Wave.LinearEq ι)}

lemma accel (ha : l.Mixed i' p n A) (h : l.Mixed i q m w)
    (hk : k ≤ n) (hm : k+2 ≤ m) (hn : 2 ≤ n) (hi : i'+1 ≤ i) :
    l.Mixed i' (p*q) k (accelField A w) := by
  simp only [accel_eq]
  exact ((ha.clm (.fst ..)).top_action h hk hm hn hi).add
    (ha.bil (h.low_jet (by omega) hi) (lowerL _) hk le_rfl (by omega))

/-- Recover all mixed derivatives from data traces and the wave equation.
Starting at time-orders zero and one, we can advance from the acceleration.
It's enough for the coefficients to be controlled in mixed order-`n`. -/
lemma recover (hn : 2 ≤ n)
    (ha : l.Z p n A) (hc : l.Reg n w)
    (hz : l.H q n (w ∘ X.cons l.t))
    (ho : l.H q (n-1) (pd 0 w ∘ X.cons l.t))
    (hf : l.Z q (n-2) (wave A w))
    (hp : p*q ≤ q) :
    l.Z q n w := by
  refine of_trace hc ?_
  intro j hj
  induction j using Nat.strong_induction_on with
  | h j ih =>
    match j with
    | 0 => exact hz
    | 1 => exact ho
    | j+2 =>
      have hw : l.Mixed (j+1) q n w :=
        ⟨hc, fun k hk hk' => ih k (Nat.lt_succ_iff.mpr (by exact_mod_cast hk')) hk⟩
      have he : l.Mixed j q (n-2) (accelField A w) :=
        ((ha.clip le_top).accel hw (by omega) (by omega) hn le_rfl).grow hp
      have ht := ((hf.clip le_top).add he).congr (Ev.all (sub_add_cancel ..))
      simp only [← trace_time]
      exact ht.at_level j (by omega) le_rfl

end Mixed

end Leaf

/-! ## Budgets on work

`Through` budgets a closed past prefix; `Overall` the whole cylinder.
Both use the same predicate `Budget`, varying the set of times
at which to test Z. This lets us do algebra and choose minimal bills
uniformly. See the `Budget` namespace for operations (including those
specific to `Through` or `Overall`).
-/

variable [Epoch]

lemma pre_mem {t : ℋ ℝ} {x : ℋ (X 4)} :
    Ev (x ∈ pre t) ↔ (span 20 t).has x := Ev.and_iff

variable [Desk]
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Slice bounds on W at the given times. -/
def Budget (D : ℋ (Set ℝ)) (p : Purse) (n : ℕ) (u : ℋ (Field E)) :=
  ∀ r : ℋ ℝ, Ev (r ∈ D) → (width20.leaf r).Z p n u

/-- Through time t. -/
abbrev Through (t : ℋ ℝ) (p : Purse) (n : ℕ) (u : ℋ (Field E)) :=
  Budget (Iic t) p n u

/-- All times. Equivalently, `Through` each time. -/
abbrev Overall (p : Purse) (n : ℕ) (u : ℋ (Field E)) :=
  Budget univ p n u

variable {D : ℋ (Set ℝ)}
variable {p q : Purse} {n m k : ℕ} {s r t : ℋ ℝ} {u v : ℋ (Field E)}

namespace Width

lemma dense (hs : Width s) : Ev (work s ⊆ closure (interior (work s))) := by
  obtain ⟨_, hC, h⟩ := hs.props
  evt [h]
  rw [(h.cones.lip (by positivity)).closure_interior]
  exact subset_closure

lemma leaf_reg (hs : Width s) (hc : Ev (COn n u (work s))) :
    (hs.leaf r).Reg n u :=
  hc.mono fun h _ hy => h _ hy

omit [Desk] in
lemma on_slice (hr : Ev (r ≤ t)) {y : ℋ (X 3)} (hy : Ev (y ∈ row s r)) :
    (span s t).has (X.cons r y) :=
  ⟨hy, by simpa using hr⟩

lemma leaf_low [FiniteDimensional ℝ E] (hs : Width s) {c : ℝ} (h : (span s t).Low n c u)
    (hr : Ev (r ≤ t)) : (hs.leaf r).Z (bid (K.val ^ c)) n u :=
  Leaf.Mixed.of_pointwise
    (Ev.forall_imp.mpr fun _ hy =>
      h.uc _ (on_slice hr hy) _ le_rfl)
    fun w hw _ hy => Purse.Pays.bid_iff.mpr
      ((h.jet w hw _ (on_slice hr hy)).congr_right (Ev.all (one_mul _)))

end Width

omit [Epoch] [Desk] in
lemma zNorm_nonneg (n : ℕ) (t : ℝ) (D : Set (X 3)) (u : Field E) : 0 ≤ zNorm n t D u :=
  Finset.sum_nonneg fun _ _ => hNorm_nonneg ..

namespace Budget
open Purse

lemma through (h : Overall p n u) (t : ℋ ℝ) : Through t p n u :=
  fun r _ => h r (Ev.all trivial)

lemma overall (h : ∀ t : ℋ ℝ, Through t p n u) : Overall p n u :=
  fun r _ => h r r (Ev.all (le_refl r))

lemma grow (h : Budget D p n u) (hp : p ≤ q) : Budget D q n u :=
  fun _ hr => (h _ hr).grow hp

lemma lower (h : Budget D p n u) (hm : m ≤ n) : Budget D p m u :=
  fun _ hr => (h _ hr).lower hm

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]

lemma germ (h : Budget D p n u) (he : Ev (∀ x ∈ work 20, u =ᶠ[𝓝 x] v)) :
    Budget D p n v :=
  fun _ hr => (h _ hr).germ <| he.mono fun h _ hy => h _ hy

lemma congr (h : Budget D p n u) (he : Ev (u = v)) : Budget D p n v :=
  fun _ hr => (h _ hr).congr he

/-- Agreement on all of W suffices to transfer any budget to a
sufficiently regular field. This uses only density of interior for W;
we avoid asking available budgets to reach any boundary from outside.
-/
lemma eqOn (h : Budget D p n u) (hc : Ev (COn n v (work 20))) (he : Ev (EqOn u v (work 20))) :
    Budget D p n v := by
  intro r hr
  refine (h r hr).congr_jets (width20.leaf_reg hc) fun w hw => ?_
  evt [(h r hr).reg.ev, hc, he, width20.dense] with hu hv he hd
  intro y hy
  have hw : (w.length : ℕ∞) ≤ n := by exact_mod_cast hw
  exact pds_eq_boundary (hd hy) he.eventuallyEq_nhdsWithin
    _ ((hu _ hy).lower hw) ((hv _ hy).lower hw)

lemma of_const {a : ℋ E} (ha : p.Pays a) : Budget D p n (fun _ => a) :=
  fun _ _ => .of_const ha

lemma zero : Budget D p n (0 : ℋ (Field E)) := of_const .zero

lemma const (e : E) : Budget D moderate n (fun _ => e) :=
  of_const ((Pays.const e).grow one_le_moderate)

lemma add (h : Budget D p n u) (g : Budget D p n v) : Budget D p n (u+v) :=
  fun _ hr => (h _ hr).add (g _ hr)

lemma neg (h : Budget D p n u) : Budget D p n (-u) :=
  fun _ hr => (h _ hr).neg

lemma sub (h : Budget D p n u) (g : Budget D p n v) : Budget D p n (u-v) :=
  fun _ hr => (h _ hr).sub (g _ hr)

lemma clm (h : Budget D p n u) (L : E →L[ℝ] F) : Budget D p n (fun x => L (u x)) :=
  fun _ hr => (h _ hr).clm L

lemma prod (h : Budget D p n u) {v : ℋ (Field F)} (g : Budget D p n v) :
    Budget D p n (fun x => (u x, v x)) :=
  fun _ hr => (h _ hr).prod (g _ hr)

lemma post (h : Budget D p n (u-v)) (L : E →L[ℝ] F) :
    Budget D p n (fun x => L (u x) - L (v x)) :=
  (h.clm L).congr (Ev.all (funext fun _ => map_sub L _ _))

lemma bilinear (h : Budget D p n u) {v : ℋ (Field F)} (g : Budget D q n v)
    (B : E →L[ℝ] F →L[ℝ] G) (hn : 2 ≤ n) : Budget D (p*q) n (fun x => B (u x) (v x)) :=
  fun _ hr => (h _ hr).bilinear (g _ hr) B hn

lemma act {v : ℋ (Field (E →L[ℝ] F))} (g : Budget D p n v)
    (h : Budget D q n u) (hn : 2 ≤ n) : Budget D (p*q) n (fun x => v x (u x)) :=
  fun _ hr => (g _ hr).act (h _ hr) hn

lemma smul {f : ℋ (Field ℝ)} (hf : Budget D p n f) (h : Budget D q n u) (hn : 2 ≤ n) :
    Budget D (p*q) n (fun x => f x • u x) :=
  hf.bilinear h (.lsmul ℝ ℝ) hn

lemma higher (h : Budget D p n u) (w : List (Fin 4)) (hm : m+w.length ≤ n) :
    Budget D p m (pds w u) := fun _ hr => (h _ hr).higher w hm

lemma low_jet (h : Budget D p n u) (hm : m < n) : Budget D p m (low u) :=
  fun _ hr => (h _ hr).low_jet hm le_top

lemma top_action {a : ℋ (Field Wave.WP)} (ha : Budget D p n a) (h : Budget D q m u)
    (hk : k ≤ n) (hm : k+2 ≤ m) (hn : 2 ≤ n) :
    Budget D (p*q) k (principal a u) :=
  fun _ hr => (ha _ hr).top_action (h _ hr) hk hm hn le_top

/-! ## Picking a minimal bill

For a family that fits somewhere within a limited budget, testing all
through-n energies, there is a single amount x such that fitting into any
budget is equivalent to x fitting. Helpful when scaling solutions.
-/

lemma family {I : Type} [Nonempty I] {u : ℋ (I → Field E)}
    (h : ∀ i : ℋ I, Budget D p n (u i)) :
    ∃ a : ℋ ℝ, ∀ q : Purse, (∀ i : ℋ I, Budget D q n (u i)) ↔ q.covers a := by
  obtain ⟨a, ha, hm⟩ := Purse.tally
    {j : I × ℝ | j.2 ∈ D}
    (fun j => zNorm n j.2 (row 20 j.2) (u j.1)) (fun j hj => (h j.1 _ hj).cost)
  refine ⟨a, fun q => ⟨fun g => hm _ (fun j hj => (g j.1 _ hj).cost), fun g i r hr => ?_⟩⟩
  refine .of_cost (h i r hr).reg (g.less ?_)
  evt [ha, hr]
  exact ⟨zNorm_nonneg .., ha.2 (i, r) hr⟩

lemma bill (h : Budget D p n u) :
    ∃ a : ℋ ℝ, ∀ q : Purse, Budget D q n u ↔ q.covers a := by
  obtain ⟨a, h⟩ := family (u := fun _ : Unit => u) fun _ => h
  exact ⟨a, fun q => ⟨fun g => (h q).mp fun _ => g, fun g => (h q).mpr g ()⟩⟩

lemma principal (h : Budget D p n u) :
    ∃ a : ℋ ℝ, p.covers a ∧ Budget D (bid a) n u := by
  obtain ⟨a, ha⟩ := h.bill
  exact ⟨_, (ha _).mp h, (ha _).mpr bid_self⟩

lemma scale (h : Budget D p n u) (a : ℋ ℝ) : Budget D (bid a*p) n (a • u) :=
  fun _ hr => (h _ hr).scale a

lemma unscale {a : ℋ ℝ} (h : Budget D p n (a⁻¹ • u)) (ha : Ev (a ≠ 0)) :
    Budget D (bid a*p) n u :=
  (h.scale a).congr <| ha.mono fun ha => smul_inv_smul₀ ha u

lemma normalize {a : ℋ ℝ} (h : Budget D (bid a) n u) (ha : Ev (a ≠ 0)) :
    Budget D moderate n (a⁻¹ • u) :=
  (h.scale _).grow ((bid_cancel ha).le.trans one_le_moderate)

/-- A rescaling principle for `p` stable under moderate factors.
Normalize by the largest energy (in cost) over the tested times;
see also `bill`. -/
lemma rescale (hp : moderate*p = p) (h : Budget D q n u)
    (step : ∀ b : ℋ ℝ, bid b * p ≤ negligible →
      Budget D moderate n (b • u) → Budget D negligible n (b • u)) :
    Budget D p n u := by
  obtain ⟨a, ha⟩ := h.bill
  apply (ha p).mpr
  by_contra hx
  have ne := ne_of_not_covers hx
  have he := step _ (gap hp hx) (((ha _).mpr bid_self).normalize ne)
  have hv := vanish <| (ha _).mp ((he.unscale ne).grow (mul_comm ..).le)
  exact hx (covers.zero.congr (hv.mono Eq.symm))

/-! ## Prefix pointwise estimates -/

omit [FiniteDimensional ℝ E] in
lemma cAt (h : Through t p n u) {x : ℋ (X 4)} (hx : (span 20 t).has x) :
    Ev (CAt n u x) := by
  have hc := (h _ hx.2).reg.ev
  evt [hx.1, hc] with hx hc
  rw [← X.cons_tail x]
  apply hc
  change X.cons (x 0) (X.tail x) ∈ work 20
  rwa [X.cons_tail]

lemma eval (h : Through t p n u) (hn : 2 ≤ n) {x : ℋ (X 4)} (hx : (span 20 t).has x) :
    p.Pays (u x) := by
  refine ((h _ hx.2).eval hn (X.tail x) ?_).congr (Ev.all (congrArg u (X.cons_tail x)))
  change Ev (X.cons (x 0) (X.tail x) ∈ work 20)
  simp only [X.cons_tail]
  exact hx.1

lemma eval_any (h : Overall p n u) (hn : 2 ≤ n) {x : ℋ (X 4)} (hx : Ev (x ∈ work 20)) :
    p.Pays (u x) :=
  (h.through _).eval hn ⟨hx, Ev.all le_rfl⟩

lemma of_pointwise (hc : Ev (COn n u (work 20)))
    (hp : ∀ w : List (Fin 4), w.length ≤ n →
      ∀ x : ℋ (X 4), (span 20 t).has x → p.Pays (pds w u x)) : Through t p n u :=
  fun _ hr => .of_pointwise (width20.leaf_reg hc) fun w hw _ hy => hp w hw _ (Width.on_slice hr hy)

lemma of_low {c : ℝ} (h : (span 20 t).Low n c u) :
    Through t (bid (K.val ^ c)) n u :=
  fun _ hr => width20.leaf_low h hr

lemma of_cap {x : ℝ} (h : (span 20 t).Cap x u) (n : ℕ) :
    Through t moderate n u := by
  obtain ⟨_, h⟩ := h
  exact (of_low (h n)).grow (Purse.bid_le.mpr ((K.pow_mag _).bd.modt))

lemma of_null (h : (span 20 t).Null u) (n : ℕ) :
    Through t negligible n u :=
  fun r hr => .of_cost (of_low (h n 0) r hr).reg fun c => .of_dom (of_low (h n c) r hr).cost

lemma of_bound {a : ℋ ℝ} (hc : Ev (COn n u (work 20)))
    (h : Ev (Bound n a (pre t) u)) :
    Through t (bid a) n u :=
  .of_pointwise hc fun w hw _ hx => Pays.bid_iff.mpr <| .of_le <|
    (h.and (pre_mem.mpr hx)).mono fun h => (h.1 w hw _ h.2).trans (le_abs_self _)

lemma symbol {b : ℋ ℝ} (h : Through t (bid b) n u) {x : ℋ (X 4)}
    (hx : (span 20 t).has x) (hm : m+2 ≤ n) :
    K.g.Sym m u x (fun _ => 1) b := by
  refine ⟨fun k hk => (h.lower ?_).cAt hx, fun w hw _ => ?_⟩
  · have := ENat.natCast_le_natCast.mp hk
    omega
  have := ENat.natCast_le_natCast.mp hw
  simpa using Pays.bid_iff.mp ((h.higher w (m := 2) (by omega)).eval le_rfl hx)

lemma low {c : ℝ} (h : Through t (bid (K.val ^ c)) n u) (hm : m+2 ≤ n) :
    (span 20 t).Low m c u := by
  intro x hx
  change K.g.Sym _ _ _ _ (1 * _)
  simpa only [one_mul] using h.symbol hx hm

lemma low_exists (h : Through t moderate n u) (hm : m+2 ≤ n) :
    ∃ c, (span 20 t).Low m c u := by
  obtain ⟨a, ⟨c, hc⟩, ha⟩ := h.principal
  exact ⟨_, (ha.grow (bid_mono hc.dom)).low hm⟩

lemma low_all (h : Through t negligible n u) (hm : m+2 ≤ n) (c : ℝ) :
    (span 20 t).Low m c u :=
  (h.grow (fun {_} hx => (hx c).dom)).low hm

end Budget

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Outer
