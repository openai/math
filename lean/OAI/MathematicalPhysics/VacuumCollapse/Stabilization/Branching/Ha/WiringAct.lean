module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Sensor
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Wire
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Duty
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsIterated
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha

open scoped Names

open_stabilization_methods

/-!
# Actuation

Ha2–4 (see conventions in `Basic`, `Eq`).

* Actuating by any signals (e.g. sample outputs or formal variations) gives
  regular profiles, losing one derivative from raw cable profiles for
  the occurrence of first derivatives in the equation. Support and timing
  as expected.
* Identify the linear delay operator built using any local responses (`Duty`),
  with the procedure "feed into sensors – actuate – multiply locally"; also
  its support, timing and regularity.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped Extensions.Matrix
open SmoothBranching

open Filter Set SmoothBranching.WJ Branching.EAlg SmoothBranching.EAlg SmoothBranching.Micro
open EAlg.Reduced (Param)
open scoped Topology ContDiff ENat Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

local notation "G" => Ten ℝ
local notation "X" => Vec ℝ

variable {E F : Type*} {k j : ℕ∞} {T : Set ℝ} {span pad t P : ℝ} {z : V 4} {n : ℤ}

/-! ## Profile operations -/

namespace Profile

variable [NormedAddCommGroup E] [NormedSpace ℝ E] {u v : Ground E}

theorem «class» {k : ℕ} (h : Profile k u) : u.Class k T :=
  fun _ _ _ => h.cd.contDiffAt

theorem add (h : Profile k u) (h' : Profile k v) : Profile k (u + v) :=
  ⟨h.cd.add h'.cd, fun t x i => congrArg₂ (· + ·) (h.per t x i) (h'.per t x i)⟩

theorem neg (h : Profile k u) : Profile k (-u) :=
  ⟨h.cd.neg, fun t x i => congrArg (-·) (h.per t x i)⟩

theorem sub (h : Profile k u) (h' : Profile k v) : Profile k (u - v) :=
  sub_eq_add_neg u v ▸ h.add h'.neg

theorem smul (h : Profile k u) (a : ℝ) : Profile k (a • u) :=
  ⟨contDiff_const.smul h.cd, fun t x i => congrArg (a • ·) (h.per t x i)⟩

theorem sum {ι : Type*} {s : Finset ι} {f : ι → Ground E} (h : ∀ i∈s, Profile k (f i)) :
    Profile k (∑ i ∈ s, f i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero h

variable [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem prodMk (h : Profile k u) {w : Ground F} (h' : Profile k w) :
    Profile k (fun t x => (u t x, w t x)) :=
  ⟨h.cd.prodMk h'.cd, fun t x i => congrArg₂ Prod.mk (h.per t x i) (h'.per t x i)⟩

theorem comp (h : Profile k u) {g : E → F} (hg : ContDiff ℝ k g) :
    Profile k (fun t x => g (u t x)) :=
  ⟨hg.comp h.cd, fun t x i => congrArg g (h.per t x i)⟩

theorem clm (h : Profile k u) (L : E →L[ℝ] F) :
    Profile k (fun t x => L (u t x)) :=
  h.comp L.contDiff

end Profile

section
variable [NormedAddCommGroup E] [NormedSpace ℝ E] {u v : Ground E} {a : ℝ} {b : V 3}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private theorem unc_translate (h : ∀ t x, u (t+a) (x+b) = v t x) :
    v.uncurry = fun z => u.uncurry (z + tx a b) := by
  funext z
  change v _ _ = u (z 0 + a) (sp z + sp (tx a b))
  rw [sp_tx, h]

private theorem tx_translate (t : ℝ) (x : V 3) :
    tx t x + tx a b = tx (t+a) (x+b) :=
  (map_add (txCLE 3) (t,x) (a,b)).symm

theorem j1_translate (h : ∀ t x, u (t+a) (x+b) = v t x) (t : ℝ) (x : V 3) :
    u.j1 (t+a) (x+b) = v.j1 t x := by
  unfold Ground.j1
  rw [h]
  congr 1
  funext i
  unfold grad pd
  rw [unc_translate h, fderiv_comp_add_right, tx_translate]

theorem j2_translate (h : ∀ t x, u (t+a) (x+b) = v t x) (t : ℝ) (x : V 3) :
    u.j2 (t+a) (x+b) = v.j2 t x := by
  unfold Ground.j2
  rw [j1_translate h]
  congr 1
  funext i j
  have e : pd j v.uncurry = fun z => pd j u.uncurry (z + tx a b) := by
    funext z
    unfold pd
    rw [unc_translate h, fderiv_comp_add_right]
  rw [hess, hess, e]
  change fderiv ℝ (pd j _) _ _ = fderiv ℝ (fun z => pd j u.uncurry (z + tx a b)) _ _
  rw [fderiv_comp_add_right, tx_translate]

theorem tper_j1 (h : ∀ t, TPer (u t)) (t : ℝ) : TPer (u.j1 t) := by
  intro x k
  simpa only [add_zero] using j1_translate (u := u) (v := u) (a := 0) (b := grid k)
    (fun _ _ => by rw [add_zero, h _ _ _]) t x

theorem j1_shift (u : Ground E) (a t : ℝ) :
    u.j1 (t+a) = Ground.j1 (fun r => u (r+a)) t := by
  funext x
  simpa only [add_zero] using j1_translate (u := u) (v := fun r => u (r+a))
    (a := a) (b := 0) (fun _ _ => by rw [add_zero]) t x

theorem periodic_j1 (h : Function.Periodic u P) : Function.Periodic u.j1 P := by
  intro t
  rw [j1_shift, show (fun r => u (r+P)) = u from funext h]

theorem Profile.j1 (h : Profile (k+1) u) : Profile k u.j1 where
  cd := by
    rw [Ground.uncurry_j1, contDiff_iff_contDiffAt]
    exact fun _ => j1_cd h.cd.contDiffAt le_rfl
  per := tper_j1 h.per

theorem tper_j2 (h : ∀ t, TPer (u t)) (t : ℝ) : TPer (u.j2 t) := by
  intro x k
  simpa only [add_zero] using j2_translate (u := u) (v := u) (a := 0) (b := grid k)
    (fun _ _ => by rw [add_zero, h _ _ _]) t x

theorem j2_shift (u : Ground E) (a t : ℝ) :
    u.j2 (t+a) = Ground.j2 (fun r => u (r+a)) t := by
  funext x
  simpa only [add_zero] using j2_translate (u := u) (v := fun r => u (r+a))
    (a := a) (b := 0) (fun _ _ => by rw [add_zero]) t x

theorem periodic_j2 (h : Function.Periodic u P) : Function.Periodic u.j2 P := by
  intro t
  rw [j2_shift, show (fun r => u (r+P)) = u from funext h]

theorem Profile.j2 (h : Profile (k+2) u) : Profile k u.j2 where
  cd := by
    rw [Ground.uncurry_j2, contDiff_iff_contDiffAt]
    exact fun _ => j2_cd h.cd.contDiffAt le_rfl
  per := tper_j2 h.per

/-! ## Supports and timing -/

theorem tsupport_j1 : tsupport u.j1.uncurry ⊆ tsupport u.uncurry := by
  rw [Ground.uncurry_j1]
  refine closure_minimal ?_ (isClosed_tsupport _)
  intro z hz
  by_contra hn
  apply hz
  rw [j1_congr (notMem_tsupport_iff_eventuallyEq.mp hn)]
  refine Prod.ext rfl (funext fun i => ?_)
  change pd i (0 : V 4 → E) z = 0
  rw [pd, fderiv_zero]
  rfl

theorem footprint_j1 : footprint u.j1 ⊆ footprint u :=
  inter_subset_inter_left _ tsupport_j1

theorem Late.j1 (hu : Late span pad u) (hs : 0 < span) (hp : 0 < pad) :
    Late span pad u.j1 := by
  intro t x hx
  rw [← Ground.uncurry_tx u.j1] at hx
  exact hu.tsupport hs hp (tsupport_j1 (subset_tsupport _ hx))

end

section
variable [Zero E] [Zero F] {u : Ground E} {v : Ground F}

/-- Transporting support properties by preservation of pointwise zeros. -/
theorem footprint_of_zero (h : ∀ t x, u t x = 0 → v t x = 0) :
    footprint v ⊆ footprint u :=
  inter_subset_inter_left _ (closure_mono fun _ hz hu => hz (h _ _ hu))

theorem footprint_prod {R : Set (V 4)} (hu : footprint u ⊆ R) (hv : footprint v ⊆ R) :
    footprint (fun t x => (u t x, v t x)) ⊆ R := by
  have h : tsupport (fun z => (u.uncurry z, v.uncurry z)) ⊆
      tsupport u.uncurry ∪ tsupport v.uncurry := by
    unfold tsupport
    rw [← closure_union]
    refine closure_mono ?_
    intro z hz
    by_cases hu : u.uncurry z = 0
    · exact .inr (fun hv => hz (Prod.ext hu hv))
    · exact .inl hu
  intro z hz
  rcases h hz.1 with h|h
  · exact hu ⟨h,hz.2⟩
  · exact hv ⟨h,hz.2⟩

theorem Late.of_zero (hu : Late span pad u) (h : ∀ t x, u t x = 0 → v t x = 0) :
    Late span pad v :=
  fun t x hn => hu t x fun hz => hn (h t x hz)

theorem Early.of_zero (hu : Early span pad u) (h : ∀ t x, u t x = 0 → v t x = 0) :
    Early span pad v :=
  fun t x hn => hu t x fun hz => hn (h t x hz)

end

section
variable [AddCommMonoid E] {u v : Ground E} {R : Set (V 4)}

theorem footprint_add (hu : footprint u ⊆ R) (hv : footprint v ⊆ R) :
    footprint (u+v) ⊆ R := by
  intro z hz
  rcases tsupport_add u.uncurry v.uncurry hz.1 with h | h
  · exact hu ⟨h,hz.2⟩
  · exact hv ⟨h,hz.2⟩

theorem Late.add (hu : Late span pad u) (hv : Late span pad v) :
    Late span pad (u+v) := by
  intro t x hn
  by_cases h : u t x = 0
  · rw [Pi.add_apply, Pi.add_apply, h, zero_add] at hn
    exact hv _ _ hn
  · exact hu _ _ h

variable {ι : Type*} {s : Finset ι} {f : ι → Ground E}

theorem footprint_sum (h : ∀ i∈s, footprint (f i) ⊆ R) :
    footprint (∑ i ∈ s, f i) ⊆ R :=
  Finset.sum_induction _ (fun v => footprint v ⊆ R) (fun _ _ => footprint_add)
    (by rw [footprint_zero]; exact empty_subset _) h

theorem Late.sum (h : ∀ i∈s, Late span pad (f i)) :
    Late span pad (∑ i ∈ s, f i) :=
  Finset.sum_induction _ _ (fun _ _ => Late.add) Late.zero h

end

/-! ## Single and multiple channels -/

def poke [SMul ℝ E] (span : ℝ) (u : Ground E) (m : ℤ → ℝ) : Ground E :=
  fun t => m (slabNo span t) • u t

theorem push_eq_sum [AddCommMonoid E] [SMul ℝ E] (span : ℝ) (count : ℕ)
    (v : ℕ → Ground E) (r : Slots ℝ) :
    push span count v r =
      ∑ i ∈ Finset.range count, poke span (v i) (fun n => r n i) := by
  funext t x
  simp only [Finset.sum_apply]
  rfl

section
variable [AddCommMonoid E] [SMulZeroClass ℝ E] {u : Ground E} {m : ℤ → ℝ}

theorem footprint_poke : footprint (poke span u m) ⊆ footprint u :=
  footprint_of_zero (fun _ _ hu => by rw [poke, Pi.smul_apply, hu, smul_zero])

theorem Late.poke (h : Late span pad u) : Late span pad (poke span u m) :=
  h.of_zero (fun _ _ hu => by rw [Ha.poke, Pi.smul_apply, hu, smul_zero])

theorem Late.poke_germ (h : Late span pad u) (hs : 0 < span) (hp : 0 < pad) :
    (Ha.poke span u m).uncurry =ᶠ[𝓝 z] (m (slabNo span (z 0)) • u).uncurry := by
  have hc := (continuous_apply (A := fun _ : Fin 4 => ℝ) 0).tendsto z
  by_cases lt : slabNo span (z 0) * span < z 0
  · filter_upwards [hc.eventually (eventually_slabNo hs lt)] with p he
    unfold Ground.uncurry Ha.poke
    rw [he]
    rfl
  · have ht := (sub_nonpos.mpr (le_of_not_gt lt)).trans (half_pos hs).le
    filter_upwards [hc.eventually (h.eventually_zero hs hp ht)] with p he
    unfold Ground.uncurry Ha.poke
    simp only [Pi.smul_apply, he, Pi.zero_apply, smul_zero]

variable {count : ℕ} {v : ℕ → Ground E} {r : Slots ℝ}

theorem footprint_push {R : Set (V 4)} (h : ∀ i, footprint (v i) ⊆ R) :
    footprint (push span count v r) ⊆ R := by
  rw [push_eq_sum]
  exact footprint_sum fun i _ => footprint_poke.trans (h i)

theorem Late.push (h : ∀ i, Late span pad (v i)) :
    Late span pad (push span count v r) := by
  rw [push_eq_sum]
  exact Late.sum fun i _ => (h i).poke

end

theorem Profile.poke [NormedAddCommGroup E] [NormedSpace ℝ E] {u : Ground E}
    (h : Profile k u) (hl : Late span pad u) (hs : 0 < span) (hp : 0 < pad)
    (m : ℤ → ℝ) :
    Profile k (poke span u m) where
  cd := contDiff_iff_contDiffAt.mpr fun _ =>
    (h.smul _).cd.contDiffAt.congr_of_eventuallyEq (hl.poke_germ hs hp)
  per t x i := congrArg (m (slabNo span t) • ·) (h.per t x i)

theorem Profile.push [NormedAddCommGroup E] [NormedSpace ℝ E] {v : ℕ → Ground E}
    (h : ∀ i, Profile k (v i)) (hl : ∀ i, Late span pad (v i)) (hs : 0 < span)
    (hp : 0 < pad) (count : ℕ) (r : Slots ℝ) :
    Profile k (push span count v r) := by
  rw [push_eq_sum]
  exact Profile.sum fun i _ => (h i).poke (hl i) hs hp _

theorem push_congr [AddCommMonoid E] [SMul ℝ E] {v : ℕ → Ground E} {count : ℕ}
    {t' : ℝ} {r r' : Slots ℝ} (hv : ∀ i, v i t = v i t')
    (hr : r (slabNo span t) = r' (slabNo span t')) :
    push span count v r t = push span count v r' t' := by
  funext x
  unfold push
  simp_rw [hv, hr]

section
variable [AddCommMonoid E] [Module ℝ E] (span : ℝ) (count : ℕ) (v : ℕ → Ground E)

theorem push_add (r r' : Slots ℝ) :
    push span count v (r+r') = push span count v r + push span count v r' := by
  funext t x
  simp only [push, Pi.add_apply, add_smul, Finset.sum_add_distrib]

theorem push_smul (a : ℝ) (r : Slots ℝ) :
    push span count v (a • r) = a • push span count v r := by
  funext t x
  simp only [push, Pi.smul_apply, smul_assoc, Finset.smul_sum]

end

theorem Profile.of_delay {I : Type*} [Fintype I] {d : Delay I}
    (hp : 0 < pad) (hs : 0 < d.span) (ht : d.Timed pad)
    (h : ∀ i, Profile k (d.sender i)) (u : Ground (I → ℝ)) :
    Profile k (d.act u) :=
  Profile.push h ht.sender hs hp _ _

/-! ## Concatenating channels -/

section
variable {x c a : ℕ → E} {r : E}

theorem weaveTwo_pair {y d : ℕ → F} (R : E → F → Prop)
    (hx : ∀ i, R (x i) (y i)) (hc : ∀ i, R (c i) (d i)) (m i : ℕ) :
    R (weaveTwo m x c i) (weaveTwo m y d i) := by
  unfold weaveTwo
  split
  · exact hx _
  · exact hc _

theorem weaveTwo_sum [AddCommMonoid E] (m n : ℕ) (x c : ℕ → E) :
    ∑ i ∈ Finset.range (m+n), weaveTwo m x c i =
    ∑ i ∈ Finset.range m, x i + ∑ i ∈ Finset.range n, c i := by
  rw [Finset.sum_range_add]
  congr 1
  · exact Finset.sum_congr rfl fun i hi => ite_eq_left (Finset.mem_range.mp hi)
  · simp [weaveTwo]

namespace Setup

variable (s : Setup)

theorem weave_pair {x' c' a' : ℕ → F} {r' : F} (R : E → F → Prop)
    (hx : ∀ i, R (x i) (x' i)) (hc : ∀ i, R (c i) (c' i))
    (ha : ∀ i, R (a i) (a' i)) (hr : R r r') (i : ℕ) :
    R (s.weave x c a r i) (s.weave x' c' a' r' i) :=
  weaveTwo_pair R hx (weaveTwo_pair R hc (weaveTwo_pair R ha (fun _ => hr) _) _) _ i

theorem weave_pred (R : E → Prop)
    (hx : ∀ i, R (x i)) (hc : ∀ i, R (c i)) (ha : ∀ i, R (a i)) (hr : R r) (i : ℕ) :
    R (s.weave x c a r i) := by
  unfold weave weaveTwo
  split
  · exact hx _
  split
  · exact hc _
  split
  · exact ha _
  · exact hr

theorem weave_map (x c a : ℕ → E) (r : E) (f : E → F) (i : ℕ) :
    f (s.weave x c a r i) = s.weave (fun j => f (x j)) (fun j => f (c j))
      (fun j => f (a j)) (f r) i :=
  s.weave_pair (fun z w => f z = w) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) rfl i

theorem weave_map₂ {H : Type*} (f : E → F → H)
    (x c a : ℕ → E) (r : E) (x' c' a' : ℕ → F) (r' : F) (i : ℕ) :
    f (s.weave x c a r i) (s.weave x' c' a' r' i) =
    s.weave (fun j => f (x j) (x' j)) (fun j => f (c j) (c' j))
      (fun j => f (a j) (a' j)) (f r r') i := by
  unfold weave weaveTwo
  split_ifs <;> rfl

def total : ℕ := s.nx + (s.nc + (s.na + 1))

theorem weave_sum [AddCommMonoid E] (x c a : ℕ → E) (r : E) :
    ∑ i ∈ Finset.range s.total, s.weave x c a r i =
    ∑ i ∈ Finset.range s.nx, x i +
      ∑ i ∈ Finset.range s.nc, c i +
      ∑ i ∈ Finset.range s.na, a i + r := by
  unfold weave total
  rw [weaveTwo_sum, weaveTwo_sum, weaveTwo_sum, Finset.sum_range_one, add_assoc, add_assoc]

def pack (m : Signals E) : Slots E :=
  fun n => s.weave (m.x n) (m.c n) (m.a n) (m.scale n)

theorem pack_add [Add E] (m m' : Signals E) : s.pack (m+m') = s.pack m + s.pack m' := by
  funext n i
  exact (s.weave_map₂ (·+·) (m.x n) (m.c n) (m.a n) (m.scale n)
    (m'.x n) (m'.c n) (m'.a n) (m'.scale n) i).symm

theorem pack_smul [SMul ℝ E] (r : ℝ) (m : Signals E) :
    s.pack (r • m) = r • s.pack m := by
  funext n i
  exact (s.weave_map (m.x n) (m.c n) (m.a n) (m.scale n) (r • ·) i).symm

theorem Keys.total {s s' : Setup} (h : s.Keys s') : s.total = s'.total := by
  unfold Setup.total
  rw [h.nx, h.nc, h.na]

theorem Keys.weave {s s' : Setup} (h : s.Keys s') :
    s.weave = s'.weave (E := E) := by
  unfold Setup.weave
  rw [h.nx, h.nc, h.na]

end Setup
end

/-- Signals for a single slab. -/
def Signals.at (m : Signals E) (n : ℤ) :=
  (m.x n, m.c n, m.a n, m.scale n)

theorem Signals.at_ext {m m' : Signals E} (h : ∀ n, m.at n = m'.at n) : m = m' :=
  Prod.ext (funext fun n => congrArg Prod.fst (h n))
    (Prod.ext (funext fun n => congrArg (fun y => y.2.1) (h n))
      (Prod.ext (funext fun n => congrArg (fun y => y.2.2.1) (h n))
        (funext fun n => congrArg (fun y => y.2.2.2) (h n))))

theorem Setup.pack_congr (s : Setup) {m m' : Signals E} {n n' : ℤ} (h : m.at n = m'.at n') :
    s.pack m n = s.pack m' n' :=
  congrArg (fun y : (_ → E) × (_ → E) × (_ → E) × E =>
    s.weave y.1 y.2.1 y.2.2.1 y.2.2.2) h

/-! ## Cable profiles -/

theorem Setup.Smooth.wires {s : Setup} (h : s.Smooth k) (i : ℕ) :
    Profile k (s.wires i) :=
  h.localS.prodMk ((h.recvX i).prodMk ((h.sendX i).prodMk
    ((h.recvC i).prodMk ((h.sendC i).prodMk ((h.recvA i).prodMk (h.sendA i))))))

theorem Paint.Smooth.wires {p : Paint} (h : p.Smooth k) :
    Profile k p.wires :=
  h.dell.prodMk (h.lam.prodMk (h.recv.prodMk h.send))

theorem Setup.Periodic.wires {s : Setup} (h : s.Periodic P) (i : ℕ) :
    Function.Periodic (s.wires i) P := by
  intro t
  unfold Setup.wires
  rw [h.localS, h.recvX, h.sendX, h.recvC, h.sendC, h.recvA, h.sendA]

theorem Scene.Periodic.wires {s : Scene} (h : s.Periodic P) :
    Function.Periodic s.paint.wires P := by
  intro t
  unfold Paint.wires
  rw [h.dell, h.lam, h.recv, h.send]

variable {s : Scene}

theorem Shape.of_le (h : Shape k s) (e : j ≤ k) : Shape j s :=
  ⟨h.smooth.of_le e, h.timed, h.span_pos⟩

theorem Setup.RightI.shape {s : Setup} (h : s.RightI k P) : Shape k s.shrink :=
  let ⟨_,hp,ht⟩ := h.timed
  ⟨h.smooth.shrink, ⟨_,hp,ht.shrink⟩, h.periodic.span_pos⟩

theorem Setup.RightE.shape {s : Setup} (h : s.RightE k P) (ξ : Slots ℝ) :
    Shape k (s.expand ξ) :=
  let ⟨_,hp,ht⟩ := h.timed
  ⟨h.smooth.expand, ⟨_,hp,ht.expand⟩, h.periodic.span_pos⟩

namespace Scene

def targetL : X →L[ℝ] PDE.Ein.Settings :=
  LinearMap.toContinuousLinearMap {
    toFun := PDE.Ein.target
    map_add' := by intros; simp [PDE.Ein.target]
    map_smul' := by intros; simp [PDE.Ein.target]
  }

def targetJet : Jet1 X →L[ℝ] Jet1 PDE.Ein.Settings :=
  LinearMap.toContinuousLinearMap {
    toFun := fun j => (targetL j.1, fun i => targetL (j.2 i))
    map_add' u v := Prod.ext (map_add targetL u.1 v.1)
      (funext fun i => map_add targetL (u.2 i) (v.2 i))
    map_smul' r u := Prod.ext (map_smul targetL r u.1)
      (funext fun i => map_smul targetL r (u.2 i))
  }

theorem XWire_eq (s : Scene) (i : ℕ) :
    s.XWire i = fun t x => (targetJet ((s.setup.sendX i).j1 t x), 0) := rfl

theorem Smooth.envBase (h : s.Smooth (k+1)) :
    Profile k s.envBase :=
  h.setup.localS.j1.prodMk (h.paint.dell.j1.prodMk ((Profile.const _).prodMk
    (h.paint.lam.of_le (by simp))))

theorem Periodic.envBase (h : s.Periodic P) : Function.Periodic s.envBase P := by
  intro t
  unfold Scene.envBase
  rw [periodic_j1 h.setup.localS, periodic_j1 h.dell, h.lam]

theorem Smooth.XWire (h : s.Smooth (k+1)) (i : ℕ) :
    Profile k (s.XWire i) :=
  ((h.setup.sendX i).j1.clm targetJet).prodMk (Profile.const _)

theorem Smooth.CWire (h : s.Smooth k) (i : ℕ) : Profile k (s.CWire i) :=
  (Profile.const _).prodMk ((Profile.const _).prodMk
    (((Profile.const _).prodMk (h.setup.sendC i).neg).prodMk (Profile.const _)))

theorem Smooth.AWire (h : s.Smooth k) (i : ℕ) : Profile k (s.AWire i) :=
  (Profile.const _).prodMk ((Profile.const _).prodMk
    (((h.setup.sendA i).prodMk (Profile.const _)).prodMk (Profile.const _)))

theorem Smooth.scaleWire (h : s.Smooth (k+1)) : Profile k s.scaleWire :=
  (Profile.const _).prodMk (h.paint.send.j1.prodMk (Profile.const _))

theorem Periodic.XWire (h : s.Periodic P) (i : ℕ) : Function.Periodic (s.XWire i) P := by
  intro t
  unfold Scene.XWire
  rw [periodic_j1 (h.setup.sendX i)]

private theorem XWire_zero (i : ℕ) (t : ℝ) (x : V 3) (h : (s.setup.sendX i).j1 t x = 0) :
    s.XWire i t x = 0 := by
  simp only [XWire_eq, h, map_zero]
  rfl

theorem footprint_XWire (i : ℕ) : footprint (s.XWire i) ⊆ footprint (s.setup.sendX i) :=
  (footprint_of_zero (XWire_zero i)).trans footprint_j1

theorem Timed.XWire (h : s.Timed pad) (hs : 0 < s.setup.span) (hp : 0 < pad) (i : ℕ) :
    Late s.setup.span pad (s.XWire i) :=
  ((h.setup.sendX i).j1 hs hp).of_zero (XWire_zero i)

theorem Periodic.CWire (h : s.Periodic P) (i : ℕ) : Function.Periodic (s.CWire i) P := by
  intro t
  unfold Scene.CWire
  rw [h.setup.sendC]

private theorem CWire_zero (i : ℕ) (t : ℝ) (x : V 3) (h : (s.setup.sendC i) t x = 0) :
    s.CWire i t x = 0 := by
  rw [CWire, h, neg_zero]
  rfl

theorem footprint_CWire (i : ℕ) : footprint (s.CWire i) ⊆ footprint (s.setup.sendC i) :=
  footprint_of_zero (CWire_zero i)

theorem Timed.CWire (h : s.Timed pad) (i : ℕ) :
    Late s.setup.span pad (s.CWire i) :=
  (h.setup.sendC i).of_zero (CWire_zero i)

theorem Periodic.AWire (h : s.Periodic P) (i : ℕ) : Function.Periodic (s.AWire i) P := by
  intro t
  unfold Scene.AWire
  rw [h.setup.sendA]

private theorem AWire_zero (i : ℕ) (t : ℝ) (x : V 3) (h : (s.setup.sendA i) t x = 0) :
    s.AWire i t x = 0 := by
  rw [AWire, h]
  rfl

theorem footprint_AWire (i : ℕ) : footprint (s.AWire i) ⊆ footprint (s.setup.sendA i) :=
  footprint_of_zero (AWire_zero i)

theorem Timed.AWire (h : s.Timed pad) (i : ℕ) :
    Late s.setup.span pad (s.AWire i) :=
  (h.setup.sendA i).of_zero (AWire_zero i)

theorem Periodic.scaleWire (h : s.Periodic P) : Function.Periodic s.scaleWire P := by
  intro t
  unfold Scene.scaleWire
  rw [periodic_j1 (h.send)]

private theorem scaleWire_zero (t : ℝ) (x : V 3) (h : s.paint.send.j1 t x = 0) :
    s.scaleWire t x = 0 := by
  rw [scaleWire, h]
  rfl

theorem footprint_scaleWire : footprint s.scaleWire ⊆ footprint s.paint.send :=
  (footprint_of_zero (scaleWire_zero)).trans footprint_j1

theorem Timed.scaleWire (h : s.Timed pad) (hs : 0 < s.setup.span) (hp : 0 < pad) :
    Late s.setup.span pad s.scaleWire :=
  ((h.send).j1 hs hp).of_zero (scaleWire_zero)

/-- Concatenated actuator profiles. -/
def actuator (s : Scene) : ℕ → Ground Param :=
  s.setup.weave s.XWire s.CWire s.AWire s.scaleWire

theorem Periodic.actuator (h : s.Periodic P) (i : ℕ) :
    Function.Periodic (s.actuator i) P :=
  s.setup.weave_pred (fun v => Function.Periodic v P)
    h.XWire h.CWire h.AWire h.scaleWire i

theorem Timed.actuator (h : s.Timed pad) (hs : 0 < s.setup.span) (hp : 0 < pad) (i : ℕ) :
    Late s.setup.span pad (s.actuator i) :=
  s.setup.weave_pred _ (h.XWire hs hp) h.CWire h.AWire (h.scaleWire hs hp) i

theorem Smooth.actuator (h : s.Smooth (k+1)) (i : ℕ) :
    Profile k (s.actuator i) :=
  let h' := h.of_le (show k ≤ k+1 by simp)
  s.setup.weave_pred _ h.XWire h'.CWire h'.AWire h.scaleWire i

theorem footprint_actuator (s : Scene) (i : ℕ) :
    footprint (s.actuator i) ⊆ s.senders :=
  s.setup.weave_pred (fun v => footprint v ⊆ s.senders)
    (fun j => ((footprint_XWire j).trans (s.setup.sendX_subset j)).trans subset_union_left)
    (fun j => ((footprint_CWire j).trans (s.setup.sendC_subset j)).trans subset_union_left)
    (fun j => ((footprint_AWire j).trans (s.setup.sendA_subset j)).trans subset_union_left)
    (footprint_scaleWire.trans subset_union_right) i

variable {m m' : Signals ℝ}

theorem act_eq_push (s : Scene) (m : Signals ℝ) :
    s.act m = push s.setup.span s.setup.total s.actuator (s.setup.pack m) := by
  funext t x
  rw [push]
  unfold actuator Setup.pack
  simp_rw [Setup.weave_map₂ s.setup (fun (r : ℝ) (u : Ground Param) => r • u t x)]
  rw [Setup.weave_sum]
  rfl

theorem footprint_act (s : Scene) (m : Signals ℝ) :
    footprint (s.act m) ⊆ s.senders := by
  rw [act_eq_push]
  exact footprint_push s.footprint_actuator

theorem Timed.act (h : s.Timed pad) (hs : 0 < s.setup.span) (hp : 0 < pad)
    (m : Signals ℝ) :
    Late s.setup.span pad (s.act m) := by
  rw [act_eq_push]
  exact Late.push (h.actuator hs hp)

theorem act_add (s : Scene) (m m' : Signals ℝ) : s.act (m+m') = s.act m + s.act m' := by
  simp only [act_eq_push, Setup.pack_add, push_add]

theorem act_smul (s : Scene) (a : ℝ) (m : Signals ℝ) : s.act (a • m) = a • s.act m := by
  simp only [act_eq_push, Setup.pack_smul, push_smul]

theorem act_zero (s : Scene) : s.act 0 = 0 := by
  simpa only [zero_smul] using s.act_smul 0 0

theorem act_sub (s : Scene) (m m' : Signals ℝ) : s.act (m-m') = s.act m - s.act m' := by
  rw [eq_sub_iff_add_eq, ← s.act_add, sub_add_cancel]

theorem act_congr (s : Scene)
    (h : m.at (slabNo s.setup.span t) = m'.at (slabNo s.setup.span t)) :
    s.act m t = s.act m' t := by
  rw [act_eq_push, act_eq_push]
  exact push_congr (fun _ => rfl) (s.setup.pack_congr h)

theorem Periodic.act_shift (h : s.Periodic P) (d : ℤ)
    (he : ∀ n, m.at (n + d * s.setup.reps P) = m'.at n) (t : ℝ) :
    s.act m (t + d * P) = s.act m' t := by
  rw [act_eq_push, act_eq_push]
  apply push_congr (fun i => period_add P (h.actuator i) d t)
  rw [h.setup.slabNo_shift]
  exact s.setup.pack_congr (he _)

theorem Periodic.act (h : s.Periodic P)
    (he : Function.Periodic m.at (s.setup.reps P : ℤ)) :
    Function.Periodic (s.act m) P := by
  intro t
  simpa only [Int.cast_one, one_mul] using
    h.act_shift (m := m) (m' := m) 1 (by rw [one_mul]; exact he) t

end Scene

namespace Shape

variable {m m' : Signals ℝ}

theorem act (h : Shape (k+1) s) (m : Signals ℝ) : Profile k (s.act m) := by
  rw [Scene.act_eq_push]
  obtain ⟨_,hp,ht⟩ := h.timed
  exact Profile.push h.smooth.actuator (ht.actuator h.span_pos hp) h.span_pos hp _ _

theorem act_off (h : Shape k s) (m : Signals ℝ) (ht : t ∈ first s.setup.span n) :
    s.act m =ᶠ[𝓝 t] 0 :=
  let ⟨_,hp,hp'⟩ := h.timed
  (hp'.act h.span_pos hp m).eventually_zero_of_first h.span_pos hp ht

theorem act_congr_germ (h : Shape k s) (hT : Listens s.setup.span T)
    (he : ∀ n, first s.setup.span n ⊆ T → m.at n = m'.at n) (ht : t ∈ T) :
    s.act m =ᶠ[𝓝 t] s.act m' := by
  rcases lt_or_ge (s.setup.span/2) (t - slabNo s.setup.span t * s.setup.span) with lt | le
  · have hl := sub_pos.mp ((half_pos h.span_pos).trans lt)
    filter_upwards [eventually_slabNo h.span_pos hl] with r hr
    apply s.act_congr
    rw [hr]
    exact he _ (hT t ht lt)
  · have hf : t ∈ first s.setup.span (slabNo s.setup.span t) :=
      ⟨slabNo_le h.span_pos t, by rw [add_comm]; exact sub_le_iff_le_add.mp le⟩
    exact (h.act_off m hf).trans (h.act_off m' hf).symm

theorem act_congr (h : Shape k s) (hT : Listens s.setup.span T)
    (he : ∀ n, first s.setup.span n ⊆ T → m.at n = m'.at n) :
    EqOn (s.act m) (s.act m') T :=
  fun _ ht => (h.act_congr_germ hT he ht).eq_of_nhds

end Shape

/-! ## Sensor transposition -/

namespace Duty

def jetReadL : X →L[ℝ] (Jet1 G →L[ℝ] X) →L[ℝ] Jet1 G :=
  bundle₂ jetRead
    (by intros; simp only [jetRead, add_dotProduct]; rfl)
    (by intros; simp only [jetRead, smul_dotProduct]; rfl)
    (by intros; simp only [jetRead, add_apply, dotProduct_add]; rfl)
    (by intros; simp only [jetRead, smul_apply, dotProduct_smul]; rfl)

theorem jetRead_zero (l : Jet1 G →L[ℝ] X) : jetRead 0 l = 0 := by
  simp only [jetRead, zero_dotProduct]
  rfl

private theorem jet_expansion (j : Jet1 G) :
    j = ∑ k, j.1 k • ((Pi.single k 1, 0) : Jet1 G) +
      ∑ i, ∑ k, j.2 i k • ((0, Pi.single i (Pi.single k 1)) : Jet1 G) := by
  apply Prod.ext
  · funext k
    simp [Prod.fst_sum, Pi.single_apply]
  · funext i k
    simp [Prod.snd_sum, Pi.single_apply, apply_ite]

theorem dot_jetRead (a : X) (l : Jet1 G →L[ℝ] X) (j : Jet1 G) :
    Delay.dot (jetRead a l) j = a ⬝ᵥ l j := by
  conv_rhs => rw [jet_expansion j]
  simp only [map_add, map_sum, map_smul, dotProduct_add, dotProduct_sum, dotProduct_smul,
    smul_eq_mul, mul_comm _ (_ ⬝ᵥ _)]
  rfl

theorem dot_val (a : G) (j : Jet1 G) : Delay.dot (a, 0) j = a ⬝ᵥ j.1 := by
  simp [Delay.dot]

variable (d : Duty) (s : Scene)

/-- A way of proving a predicate of the sensor profiles. -/
theorem delay_sensor_pred (p : Ground (Jet1 G) → Prop)
    (hx : ∀ i, p (valSensor (s.setup.recvX i)))
    (hc : ∀ i, p (d.jetSensor (s.setup.recvC i)))
    (ha : ∀ i, p (valSensor (s.setup.recvA i)))
    (hs : p (valSensor s.paint.recv)) (i : ℕ) :
    p ((d.delay s).sensor i) :=
  s.setup.weave_pred p hx hc ha hs i

theorem delay_sender (i : ℕ) :
    (d.delay s).sender i = d.sender (s.actuator i) :=
  (s.setup.weave_map _ _ _ _ d.sender i).symm

theorem delay_readings (w : Ground G) :
    (d.delay s).readings w = s.setup.pack (d.touch s w) := by
  funext n i
  change sample s.setup.span n
    (fun t x => Delay.dot ((d.delay s).sensor i t x) (w.j1 t x)) = _
  have step (u : Ground G) :
      sample s.setup.span n (fun t x => Delay.dot (valSensor u t x) (w.j1 t x)) =
      sample s.setup.span n (fun t x => u t x ⬝ᵥ w t x) := by
    simp_rw [valSensor, dot_val]
    rfl
  simp only [Setup.pack, delay]
  apply s.setup.weave_pair (fun (v : Ground (Jet1 G)) y => sample s.setup.span n
    (fun t x => Delay.dot (v t x) (w.j1 t x)) = y)
  · exact fun _ => step _
  · intro j
    simp_rw [jetSensor, dot_jetRead]
    rfl
  · exact fun _ => step _
  · exact step _

theorem delay_act (w : Ground G) (t : ℝ) (x : V 3) :
    (d.delay s).act w t x = d.recv t x (s.act (d.touch s w) t x) := by
  rw [Delay.act, delay_readings, Scene.act_eq_push, push, push, map_sum]
  simp_rw [delay_sender, map_smul]
  rfl

private theorem val_zero {u : Ground G} (t : ℝ) (x : V 3) (h : u t x = 0) :
    valSensor u t x = 0 := by rw [valSensor, h]; rfl

private theorem jet_zero {u : Ground X} (t : ℝ) (x : V 3) (h : u t x = 0) :
    d.jetSensor u t x = 0 := by rw [jetSensor, h, jetRead_zero]

private theorem sender_zero {u : Ground Param} (t : ℝ) (x : V 3) (h : u t x = 0) :
    d.sender u t x = 0 := by rw [sender, h, map_zero]

theorem delay_sensor_subset (i : ℕ) :
    footprint ((d.delay s).sensor i) ⊆ s.sensors := by
  apply delay_sensor_pred d s (fun v => footprint v ⊆ s.sensors)
  · exact fun i => (footprint_of_zero val_zero).trans
      ((s.setup.recvX_subset i).trans subset_union_left)
  · exact fun i => (footprint_of_zero (jet_zero d)).trans
      ((s.setup.recvC_subset i).trans subset_union_left)
  · exact fun i => (footprint_of_zero val_zero).trans
      ((s.setup.recvA_subset i).trans subset_union_left)
  · exact (footprint_of_zero val_zero).trans subset_union_right

theorem delay_sender_subset (i : ℕ) :
    footprint ((d.delay s).sender i) ⊆ s.senders := by
  rw [delay_sender]
  exact (footprint_of_zero (sender_zero d)).trans (s.footprint_actuator i)

variable {s}

theorem delay_timed (h : s.Timed pad) (hs : 0 < s.setup.span) (hp : 0 < pad) :
    (d.delay s).Timed pad where
  sensor := delay_sensor_pred d s (Early s.setup.span pad)
    (fun i => (h.setup.recvX i).of_zero val_zero)
    (fun i => (h.setup.recvC i).of_zero (jet_zero d))
    (fun i => (h.setup.recvA i).of_zero val_zero)
    (h.recv.of_zero val_zero)
  sender i := by
    rw [delay_sender]
    exact (h.actuator hs hp i).of_zero (sender_zero d)

theorem delay_sensor_periodic (h : s.Periodic P) (hd : Function.Periodic d.feed P) (i : ℕ) :
    Function.Periodic ((d.delay s).sensor i) P := by
  apply delay_sensor_pred d s (fun v => Function.Periodic v P)
  · intro j t
    unfold valSensor
    rw [h.setup.recvX]
  · intro j t
    unfold jetSensor
    rw [h.setup.recvC, hd]
  · intro j t
    unfold valSensor
    rw [h.setup.recvA]
  · intro t
    unfold valSensor
    rw [h.recv]

theorem delay_sender_periodic (h : s.Periodic P) (hd : Function.Periodic d.recv P) (i : ℕ) :
    Function.Periodic ((d.delay s).sender i) P := by
  rw [delay_sender]
  intro t
  unfold sender
  rw [h.actuator, hd]

theorem delay_sensor_continuousOn (h : s.Smooth k) {R : Set (V 4)}
    (hd : ContinuousOn d.feed.uncurry R) (i : ℕ) :
    ContinuousOn ((d.delay s).sensor i).uncurry R := by
  apply delay_sensor_pred d s (fun v => ContinuousOn v.uncurry R)
  · exact fun j => (h.setup.recvX j).cd.continuous.continuousOn.prodMk continuousOn_const
  · exact fun j => (jetReadL.continuous.comp
      (h.setup.recvC j).cd.continuous).continuousOn.clm_apply hd
  · exact fun j => (h.setup.recvA j).cd.continuous.continuousOn.prodMk continuousOn_const
  · exact h.paint.recv.cd.continuous.continuousOn.prodMk continuousOn_const

theorem delay_sender_continuousOn (h : s.Smooth (k+1)) {R : Set (V 4)}
    (hd : ContinuousOn d.recv.uncurry R) (i : ℕ) :
    ContinuousOn ((d.delay s).sender i).uncurry R := by
  rw [delay_sender]
  exact hd.clm_apply (h.actuator i).cd.continuous.continuousOn

theorem delay_sensor_cd (h : s.Smooth k) (hd : ContDiffAt ℝ k d.feed.uncurry z) (i : ℕ) :
    ContDiffAt ℝ k ((d.delay s).sensor i).uncurry z := by
  apply delay_sensor_pred d s (fun v => ContDiffAt ℝ k v.uncurry z)
  · exact fun j => (h.setup.recvX j).cd.contDiffAt.prodMk contDiffAt_const
  · intro j
    have hc := (ContinuousLinearMap.contDiff (F := (Jet1 G →L[ℝ] X) →L[ℝ] Jet1 G)
      jetReadL).comp (h.setup.recvC j).cd
    exact hc.contDiffAt.clm_apply hd
  · exact fun j => (h.setup.recvA j).cd.contDiffAt.prodMk contDiffAt_const
  · exact h.paint.recv.cd.contDiffAt.prodMk contDiffAt_const

theorem delay_sender_cd (h : s.Smooth (k+1)) (hd : ContDiffAt ℝ k d.recv.uncurry z) (i : ℕ) :
    ContDiffAt ℝ k ((d.delay s).sender i).uncurry z := by
  rw [delay_sender]
  exact hd.clm_apply (h.actuator i).cd.contDiffAt

theorem delay_sensor_tper (h : s.Smooth k) (hd : TPer (d.feed t)) (i : ℕ) :
    TPer ((d.delay s).sensor i t) := by
  apply delay_sensor_pred d s (fun v => TPer (v t))
  · exact fun j => ((h.setup.recvX j).prodMk (Profile.const 0)).per t
  · intro j x m
    rw [jetSensor, jetSensor, (h.setup.recvC j).per _ _ _, hd]
  · exact fun j => ((h.setup.recvA j).prodMk (Profile.const 0)).per t
  · exact (h.paint.recv.prodMk (Profile.const 0)).per t

theorem delay_sender_tper (h : s.Smooth (k+1)) (hd : TPer (d.recv t)) (i : ℕ) :
    TPer ((d.delay s).sender i t) := by
  intro x m
  rw [delay_sender, sender, sender, (h.actuator i).per _ _ _, hd]

end Duty

theorem cube_shift (x : V 3) : ∃ k : Λ 3, x + grid k ∈ cube := by
  refine ⟨fun i => -round (x i), ?_⟩
  rw [cube, Metric.mem_closedBall, dist_zero_right,
    pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  intro i
  rw [Pi.add_apply, grid, Int.cast_neg, ← sub_eq_add_neg, Real.norm_eq_abs]
  exact abs_sub_round _

theorem Profile.of_footprint [NormedAddCommGroup E] [NormedSpace ℝ E] {u : Ground E}
    (hp : ∀ t, TPer (u t)) (h : ∀ z ∈ footprint u, ContDiffAt ℝ k u.uncurry z) :
    Profile k u := by
  refine ⟨contDiff_iff_contDiffAt.mpr ?_, hp⟩
  intro z
  obtain ⟨m,hm⟩ := cube_shift (sp z)
  rw [unc_translate (a := 0) (b := grid m) (u := u) (v := u)
    (fun t x => by rw [add_zero, hp _ _ _])]
  refine ContDiffAt.comp (g := u.uncurry) z ?_ (contDiffAt_id.add contDiffAt_const)
  change ContDiffAt ℝ k u.uncurry (z + tx 0 (grid m))
  by_cases hf : z + tx 0 (grid m) ∈ footprint u
  · exact h _ hf
  have hs : sp (z + tx 0 (grid m)) ∈ cube := by
    change sp z + sp (tx 0 (grid m)) ∈ cube
    rwa [sp_tx]
  exact contDiffAt_const.congr_of_eventuallyEq
    (eventually_zero_of_notMem_footprint hs hf)

namespace Duty

variable (d : Duty)

theorem delay_sensor_profile (h : s.Smooth k) (hp : ∀ t, TPer (d.feed t))
    (hd : ∀ z ∈ s.sensors, ContDiffAt ℝ k d.feed.uncurry z) (i : ℕ) :
    Profile k ((d.delay s).sensor i) :=
  Profile.of_footprint (fun t => d.delay_sensor_tper h (hp t) i) fun z hz =>
    d.delay_sensor_cd h (hd z (d.delay_sensor_subset s i hz)) i

theorem delay_sender_profile (h : s.Smooth (k+1)) (hp : ∀ t, TPer (d.recv t))
    (hd : ∀ z ∈ s.senders, ContDiffAt ℝ k d.recv.uncurry z) (i : ℕ) :
    Profile k ((d.delay s).sender i) :=
  Profile.of_footprint (fun t => d.delay_sender_tper h (hp t) i) fun z hz =>
    d.delay_sender_cd h (hd z (d.delay_sender_subset s i hz)) i

end Duty

/-! ## Application to linearization -/

namespace Doctrine

variable (D : Doctrine) (s : Scene) (u v : Ground G)

theorem duty_feel : (D.duty s u).feel v = D.dlocalC s u v := rfl

theorem duty_touch : (D.duty s u).touch s v = D.dsignals s u v := by
  rw [Duty.touch, duty_feel, dsignals, dsignalsξ, add_zero]

theorem delay_act (t : ℝ) (x : V 3) :
    (D.delay s u).act v t x = (D.duty s u).recv t x (D.denv s u v t x) := by
  rw [delay, Duty.delay_act, duty_touch]
  rfl

variable {D s u} {t : ℝ} {x : V 3}

theorem devalξ_split (dxi : Slots ℝ) (h : D.form.smoothAt (D.env s u t x, u t x)) :
    D.devalξ s u v dxi t x = (D.lc s u t x).resid (v.j2 t x) +
      (D.duty s u).recv t x (D.denvξ s u v dxi t x) := by
  rw [lc, Form.smoothAt.lin_resid (z := D.state s u t x) h]
  refine Eq.trans ?_ (map_add (fderiv ℝ D.form.resid (D.state s u t x))
    (0, v.j2 t x) (D.denvξ s u v dxi t x, 0))
  rw [Prod.mk_add_mk, zero_add, add_zero]
  rfl

theorem deval_split (h : D.form.smoothAt (D.env s u t x, u t x)) :
    D.deval s u v t x = (D.lc s u t x).resid (v.j2 t x) +
      (D.delay s u).act v t x := by
  rw [delay_act]
  exact devalξ_split v 0 h

end Doctrine

/-! ## Component identities -/

section
variable [AddCommMonoid E] [Module ℝ E] [AddCommMonoid F] [Module ℝ F]

private theorem push_prod (count : ℕ) (u : ℕ → Ground E) (v : ℕ → Ground F) (m : Slots ℝ)
    (t : ℝ) (x : V 3) :
    push span count (fun i t x => (u i t x, v i t x)) m t x =
    (push span count u m t x, push span count v m t x) := by
  apply Prod.ext
  · simp only [push, Prod.fst_sum]; rfl
  · simp only [push, Prod.snd_sum]; rfl

private theorem push_off (count : ℕ) (m : Slots ℝ) (t : ℝ) (x : V 3) :
    push span count (fun _ _ _ => (0 : E)) m t x = 0 := by simp [push]

end

section
variable [NormedAddCommGroup E] [NormedSpace ℝ E] {u v : Ground E}

-- Pointwise counterparts of slab lemmas in Reg.WaveDefs; here without importing wave calculus.

variable {x : V 3}

theorem j1_add_at (hu : ContDiffAt ℝ 1 u.uncurry (tx t x))
    (hv : ContDiffAt ℝ 1 v.uncurry (tx t x)) :
    (u+v).j1 t x = u.j1 t x + v.j1 t x :=
  Prod.ext rfl (funext fun i => pds_add (l := [i]) hu hv)

theorem j2_add_at (hu : ContDiffAt ℝ 2 u.uncurry (tx t x))
    (hv : ContDiffAt ℝ 2 v.uncurry (tx t x)) :
    (u+v).j2 t x = u.j2 t x + v.j2 t x :=
  Prod.ext (j1_add_at (hu.of_le (by decide)) (hv.of_le (by decide)))
    (funext fun i => funext fun j => pds_add (l := [i,j]) hu hv)

theorem j1_smul_at (a : ℝ) (u : Ground E) (t : ℝ) (x : V 3) :
    (a • u).j1 t x = a • u.j1 t x :=
  Prod.ext rfl (funext fun i => pds_const_smul (f := u.uncurry) (x := tx t x) (l := [i]) a)

theorem j2_smul_at (a : ℝ) (u : Ground E) (t : ℝ) (x : V 3) :
    (a • u).j2 t x = a • u.j2 t x :=
  Prod.ext (j1_smul_at ..) (funext fun i => funext fun j =>
    pds_const_smul (f := u.uncurry) (x := tx t x) (l := [i,j]) a)

theorem Profile.j1_add (hu : Profile 1 u) (hv : Profile 1 v) :
    (u+v).j1 = u.j1+v.j1 :=
  funext fun _ => funext fun _ => j1_add_at hu.cd.contDiffAt hv.cd.contDiffAt

theorem Profile.j1_sum {ι : Type*} (s : Finset ι) {v : ι → Ground E}
    (h : ∀ i, Profile 1 (v i)) :
    (∑ i∈s, v i).j1 = ∑ i∈s, (v i).j1 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    funext t x
    simpa using j1_smul_at 0 (0 : Ground E) t x
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      (h i).j1_add (.sum fun j _ => h j), ih]

theorem Late.j1_poke (h : Late span pad u) (hs : 0 < span) (hp : 0 < pad) (m : ℤ → ℝ) :
    (Ha.poke span u m).j1 = Ha.poke span u.j1 m := by
  funext t x
  have step := j1_congr (x := tx t x) (h.poke_germ (m := m) hs hp)
  rw [← Ground.uncurry_j1, ← Ground.uncurry_j1, Ground.uncurry_tx, Ground.uncurry_tx,
    j1_smul_at] at step
  exact step

theorem Profile.j1_push (count : ℕ) {v : ℕ → Ground E}
    (h : ∀ i, Profile 1 (v i)) (hl : ∀ i, Late span pad (v i))
    (hs : 0 < span) (hp : 0 < pad) (m : Slots ℝ) :
    (Ha.push span count v m).j1 = Ha.push span count (fun i => (v i).j1) m := by
  rw [push_eq_sum, push_eq_sum, j1_sum _ (fun i => (h i).poke (hl i) hs hp _)]
  exact Finset.sum_congr rfl (fun i _ => (hl i).j1_poke hs hp _)

theorem push_clm [NormedAddCommGroup F] [NormedSpace ℝ F] (count : ℕ)
    (v : ℕ → Ground E) (L : E →L[ℝ] F) (m : Slots ℝ) (t : ℝ) (x : V 3) :
    push span count (fun i t x => L (v i t x)) m t x =
    L (push span count v m t x) := by
  simp only [push, map_sum, map_smul]

private theorem push_neg (count : ℕ) (v : ℕ → Ground E) (m : Slots ℝ)
    (t : ℝ) (x : V 3) :
    push span count (fun i t x => -v i t x) m t x =
    -push span count v m t x := by
  simp only [push, smul_neg, Finset.sum_neg_distrib]

end

namespace Scene

variable (s : Scene) (m : Signals ℝ)

/-- Raw X-actuation (gauge target offset). -/
def actX : Ground X := push s.setup.span s.setup.nx s.setup.sendX m.x

def actS : Ground PDE.Ein.Settings := fun t x => PDE.Ein.target (s.actX m t x)

/-- Actuation on scale. -/
def actDell : Ground X := poke s.setup.span s.paint.send m.scale

/-- Actuation on stress. -/
def actStress : Ground Reduced.LoadPair := fun t x =>
  (push s.setup.span s.setup.na s.setup.sendA m.a t x,
   -push s.setup.span s.setup.nc s.setup.sendC m.c t x)

theorem act_components (t : ℝ) (x : V 3) :
    s.act m t x =
    (targetJet (push s.setup.span s.setup.nx (fun i => (s.setup.sendX i).j1) m.x t x),
      poke s.setup.span s.paint.send.j1 m.scale t x, s.actStress m t x, 0) := by
  unfold act CWire AWire scaleWire
  rw [show s.XWire = _ from funext (s.XWire_eq)]
  simp only [Pi.add_apply, push_prod, push_off, push_clm, push_neg]
  simp only [Prod.mk_add_mk, zero_add, add_zero, Prod.smul_mk, smul_zero]
  rfl

private theorem push_fst [AddCommMonoid E] [Module ℝ E] [AddCommMonoid F] [Module ℝ F]
    (count : ℕ) (v : ℕ → Ground (E × F)) (m : Slots ℝ) (t : ℝ) (x : V 3) :
    (push span count v m t x).1 = push span count (fun i t x => (v i t x).1) m t x := by
  simp only [push, Prod.fst_sum]
  rfl

theorem act_S (t : ℝ) (x : V 3) :
    (s.act m t x).1.1 = s.actS m t x := by
  rw [act_components]
  exact congrArg PDE.Ein.target (push_fst _ (fun i => (s.setup.sendX i).j1) m.x t x)

theorem act_dell (t : ℝ) (x : V 3) :
    (s.act m t x).2.1.1 = s.actDell m t x := by rw [act_components]; rfl

theorem act_stress (t : ℝ) (x : V 3) :
    (s.act m t x).2.2.1 = s.actStress m t x := by rw [act_components]

theorem act_lam (t : ℝ) (x : V 3) : (s.act m t x).2.2.2 = 0 := by rw [act_components]

theorem footprint_actX : footprint (s.actX m) ⊆ s.setup.Xsenders :=
  footprint_push fun i _ h => mem_iUnion.mpr ⟨i,h⟩

theorem footprint_actDell : footprint (s.actDell m) ⊆ footprint s.paint.send :=
  footprint_poke

theorem footprint_actStress :
    footprint (s.actStress m) ⊆ s.setup.Csenders ∪ s.setup.Asenders := by
  refine footprint_prod
    (u := push s.setup.span s.setup.na s.setup.sendA m.a)
    (v := -push s.setup.span s.setup.nc s.setup.sendC m.c) ?_ ?_
  · exact footprint_push fun i _ h => .inr (mem_iUnion.mpr ⟨i,h⟩)
  · exact (footprint_of_zero (u := push _ _ _ _) (fun _ _ hu => neg_eq_zero.mpr hu)).trans
      (footprint_push fun i _ h => .inl (mem_iUnion.mpr ⟨i,h⟩))

theorem actStress_no_alloc (h : s.setup.na = 0) :
    s.actStress m = fun t x => (0, -push s.setup.span s.setup.nc s.setup.sendC m.c t x) := by
  funext t x
  simp [actStress, h, push]

end Scene

namespace Shape

variable (h : Shape k s) (m : Signals ℝ)
include h

theorem actX : Profile k (s.actX m) :=
  let ⟨_,hp,ht⟩ := h.timed
  Profile.push h.smooth.setup.sendX ht.setup.sendX h.span_pos hp _ _

theorem actS : Profile k (s.actS m) :=
  (h.actX m).clm Scene.targetL

theorem actDell : Profile k (s.actDell m) :=
  let ⟨_,hp,ht⟩ := h.timed
  h.smooth.paint.send.poke ht.send h.span_pos hp _

theorem actStress : Profile k (s.actStress m) :=
  let ⟨_,hp,ht⟩ := h.timed
  (Profile.push h.smooth.setup.sendA ht.setup.sendA h.span_pos hp _ _).prodMk
    (Profile.push h.smooth.setup.sendC ht.setup.sendC h.span_pos hp _ _).neg

omit h

theorem j1_actS (h : Shape 1 s) (m : Signals ℝ) (t : ℝ) (x : V 3) :
    (s.actS m).j1 t x = Scene.targetJet ((s.actX m).j1 t x) :=
  Prod.ext rfl (funext fun i =>
    pd_clm_comp (i := i) Scene.targetL (((h.actX m).cd.differentiable (by simp)) (tx t x)))

theorem act_components (h : Shape 1 s) (m : Signals ℝ) (t : ℝ) (x : V 3) :
    s.act m t x =
    ((s.actS m).j1 t x, (s.actDell m).j1 t x, s.actStress m t x, 0) := by
  obtain ⟨_,hp,ht⟩ := h.timed
  rw [Scene.act_components, h.j1_actS, Scene.actX,
    Profile.j1_push _ h.smooth.setup.sendX ht.setup.sendX h.span_pos hp,
    Scene.actDell, ht.send.j1_poke h.span_pos hp]

end Shape

namespace Doctrine

variable (D : Doctrine) (s : Scene) (u v : Ground G) (dxi : Slots ℝ)

theorem env_lam (t : ℝ) (x : V 3) :
    (D.env s u t x).2.2.2 = s.paint.lam t x :=
  (congrArg (_+·) (s.act_lam _ t x)).trans (add_zero _)

theorem env_stress (t : ℝ) (x : V 3) :
    (D.env s u t x).2.2.1 = s.actStress (D.signals s u) t x :=
  (zero_add _).trans (s.act_stress _ t x)

theorem env_S (t : ℝ) (x : V 3) :
    (D.env s u t x).1.1 = s.setup.localS t x + s.actS (D.signals s u) t x :=
  congrArg (s.setup.localS t x + ·) (s.act_S _ t x)

theorem env_dell (t : ℝ) (x : V 3) :
    (D.env s u t x).2.1.1 = s.paint.dell t x + s.actDell (D.signals s u) t x :=
  congrArg (s.paint.dell t x + ·) (s.act_dell _ t x)

variable {s}

theorem env_components (h : Shape 1 s) (t : ℝ) (x : V 3) :
    D.env s u t x =
    ((s.setup.localS + s.actS (D.signals s u)).j1 t x,
     (s.paint.dell + s.actDell (D.signals s u)).j1 t x,
     s.actStress (D.signals s u) t x, s.paint.lam t x) := by
  rw [env, Pi.add_apply, Pi.add_apply, Scene.envBase, h.act_components,
    h.smooth.setup.localS.j1_add (h.actS _), h.smooth.paint.dell.j1_add (h.actDell _)]
  exact Prod.ext rfl (Prod.ext rfl (Prod.ext (zero_add _) (add_zero _)))

theorem denvξ_components (h : Shape 1 s) (t : ℝ) (x : V 3) :
    D.denvξ s u v dxi t x =
    ((s.actS (D.dsignalsξ s u v dxi)).j1 t x,
     (s.actDell (D.dsignalsξ s u v dxi)).j1 t x,
     s.actStress (D.dsignalsξ s u v dxi) t x, 0) :=
  h.act_components ..

end Doctrine

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha
