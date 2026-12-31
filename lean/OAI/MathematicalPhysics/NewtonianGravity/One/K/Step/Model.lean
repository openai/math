module

public import OAI.MathematicalPhysics.NewtonianGravity.One.K.Step.StepBase
public import OAI.MathematicalPhysics.NewtonianGravity.Extra
public import OAI.MathematicalPhysics.NewtonianGravity.NC.Elementary
import Mathlib.Analysis.Calculus.Deriv.Prod
import OAI.MathematicalPhysics.NewtonianGravity.CAt
import OAI.MathematicalPhysics.NewtonianGravity.Kepler.Invariants
import OAI.MathematicalPhysics.NewtonianGravity.VF.Flow
import OAI.MathematicalPhysics.NewtonianGravity.NC.Implicit
import OAI.MathematicalPhysics.NewtonianGravity.VectorTactic.Vector

/-!
# Model for one flight step

Paper I §K, "The error in one revolution." We study one step of the apocenter
map by comparison with free motion (binary Kepler orbit plus straight site
motion). For complex estimates and NC evaluation we exhibit a fixed analytic
germ, with NC evaluation, around each regular free initial datum. To do this near
infinity:

* Use particle positions relative to the initial sites.
* Replace forces between particles at different sites by analytic expressions in
  compactifying parameters, tending to zero with the reciprocal site gap.
* Split the parameters into a part for the shape of the interaction and a part
  for the amplitude. Changes in shape alone from the limiting parameters have
  no effect; amplitude is of second order in the reciprocal site gap.

We define the dynamical model, couple to physical flows, and carry out the local
analysis near each regular free datum. `T` specifies the traveler binary. `s` is
direction of time traversal.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.One.K.Step

open Set Filter Metric NC
open scoped Topology RealInnerProductSpace
open scoped OAI.MathematicalPhysics.NewtonianGravity.FastNormed
    OAI.MathematicalPhysics.NewtonianGravity.FastBox OAI.MathematicalPhysics.NewtonianGravity.FastCoord

/-! ## Model and its physical interpretation -/

section
variable {ι κ : Type} {d : ℕ} (T : Train ι κ) (i : Option κ) (s : Side)

/-! ### Compactification of one interaction

If `x` is the initial site gap and `y` the additional displacement, normalize
the squared distance by the squared gap to write `grav (x+y)` as
`kernel (pole x) y`.
-/

/-- Shape `b` (first component) and amplitudes `c, λ`. -/
abbrev Pole (d : ℕ) := V d × (V d × ℝ)

def pole (x : V d) : Pole d :=
  ((‖x‖ ^ 2)⁻¹ • x, grav x, (‖x‖ ^ 3)⁻¹)

def factorSq (b y : V d) := 1 + 2 * ⟪b,y⟫ + ‖b‖ ^ 2 * ‖y‖ ^ 2

def kernel (p : Pole d) (y : V d) :=
  ((√(factorSq p.1 y)) ^ 3)⁻¹ • (p.2.1 + p.2.2 • y)

theorem kernel_zero_amp {p : Pole d} (hp : p.2 = 0) (y : V d) :
    kernel p y = 0 := by
  simp only [kernel, hp, Prod.fst_zero, Prod.snd_zero, zero_smul, add_zero, smul_zero]

theorem factorSq_zero (y : V d) : factorSq 0 y = 1 := by
  simp [factorSq]

private theorem pole_norm {x : V d} (hx : x ≠ 0) (y : V d) :
    ‖x+y‖ = ‖x‖ * √(factorSq (pole x).1 y) := by
  have h := norm_pos_iff.mpr hx
  have e : ‖x+y‖^2 = ‖x‖^2 * factorSq (pole x).1 y := by
    rw [norm_add_sq_real, factorSq, pole]
    dsimp only
    rw [real_inner_smul_left, norm_smul, Real.norm_of_nonneg (by positivity)]
    field_simp
  rw [← Real.sqrt_sq (norm_nonneg (x+y)), e, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h.le]

def AllowedPole (p : Pole d) (y : V d) : Prop :=
  p.2 = 0 ∨ 0 < factorSq p.1 y

theorem pole_sep {x y : V d} (hx : x ≠ 0) (hy : AllowedPole (pole x) y) :
    x+y ≠ 0 := by
  have h := norm_pos_iff.mpr hx
  apply norm_pos_iff.mp
  rw [pole_norm hx]
  rcases hy with ha | ha
  · exact False.elim ((inv_pos.mpr (pow_pos h 3)).ne' (congrArg Prod.snd ha))
  · exact mul_pos h (Real.sqrt_pos.mpr ha)

theorem kernel_pole {x : V d} (hx : x ≠ 0) (y : V d) :
    kernel (pole x) y = grav (x+y) := by
  rw [kernel, grav, pole_norm hx, mul_pow, mul_inv_rev, mul_smul, smul_add _ x]
  rfl

/-! ### Sites and interaction patterns -/

abbrev Site (κ : Type) := Option (Option κ)
abbrev Edge (κ : Type) := Site κ × Site κ
abbrev Param (κ : Type) (d : ℕ) := Edge κ → Pole d

def allEdges : Set (Edge κ) := {e | e.1 ≠ e.2}

def dockEdges (i : Option κ) : Set (Edge κ) :=
  { (Y.traveler, Y.station i), (Y.station i, Y.traveler) }

def delta (e : Edge κ) (r : R κ d) := r.1 e.1 - r.1 e.2

def Large (A : Set (Edge κ)) (k : ℝ) (r : R κ d) : Prop :=
  ∀ e ∈ A, k ≤ ‖delta e r‖

theorem dockEdges_subset : dockEdges i ⊆ allEdges := by
  rintro _ (rfl|h)
  · exact (Y.station_ne_traveler i).symm
  · obtain rfl := mem_singleton_iff.mp h
    exact Y.station_ne_traveler i

section
variable {i}
theorem exterior_of_not_dock {e : Edge κ} (ha : e ∈ allEdges)
    (hn : e ∉ dockEdges i) : Exterior i e.1 e.2 :=
  ⟨ha, fun h => hn (.inl (Prod.ext h.1 h.2)), fun h => hn (.inr (Prod.ext h.1 h.2))⟩

theorem delta_dock {e : Edge κ} (he : e ∈ dockEdges i) :
    (delta e : R κ d → V d) = active i ∨
      delta e = fun r : R κ d => -active i r := by
  rcases he with rfl|h
  · exact .inl rfl
  · obtain rfl := mem_singleton_iff.mp h
    exact .inr (funext fun r => (neg_sub ..).symm)

variable [Fintype κ] [Fintype ι]
theorem large_iso {P : Set (D ι κ d)} {k : ℝ} {z}
    (hz : z ∈ IsoZone i P k) :
    Large (dockEdges i) k z.1 := by
  intro e he
  rcases delta_dock (d := d) he with h|h
  · rw [h]; exact hz.2
  · rw [h, norm_neg]; exact hz.2

theorem large_full {P : Set (D ι κ d)} {k : ℝ} {z}
    (hz : z ∈ FullZone i P k) :
    Large allEdges k z.1 := by
  intro e he
  by_cases hd : e ∈ dockEdges i
  · exact large_iso hz.1 e hd
  exact hz.2 ⟨e, exterior_of_not_dock he hd⟩
end

open Classical

def pack (A : Set (Edge κ)) (r : R κ d) : Param κ d :=
  fun e => if e ∈ A then pole (delta e r) else 0

/-! ### Offset dynamics

The field is defined by order of particle labels: first attracts second.
For inter-site forces, use parameters indexed by site pairs.

The domain conditions serve two purposes: (i) with physical parameters we
can rule out collisions and thus are tracking true orbits; (ii) for an edge
with zero amplitude, *even the domain* does not depend on its shape parameter.
-/

def interaction (p : Param κ d) (q : Config ι d) (j l : ι) :=
  if T.site j = T.site l then grav (q j - q l)
  else kernel (p (T.site j, T.site l)) (q j - q l)

def Permitted (p : Param κ d) (q : Config ι d) : Prop :=
  ∀ j l, if T.site j = T.site l then j ≠ l → q j ≠ q l
    else AllowedPole (p (T.site j, T.site l)) (q j - q l)

section
variable [Fintype ι]

def force (m : Mass ι) (p : Param κ d) (q : Config ι d) : Config ι d :=
  fun l => ∑ j, m j • interaction T p q j l

/-- Use the C¹ locus to automatically get a vector field. -/
def field (m : Mass ι) (p : Param κ d) : VF (Phase ι d) :=
  VF.ofVec {x | Permitted T p x.1} fun x => (x.2, force T m p x.1)

theorem field_vec (m : Mass ι) (p : Param κ d) (x : Phase ι d) :
    (field T m p).vec x = (x.2, force T m p x.1) := rfl

theorem permitted_of_mem {m : Mass ι} {p : Param κ d} {x : Phase ι d}
    (hx : x ∈ (field T m p).dom) : Permitted T p x.1 :=
  interior_subset hx.1

/-! ### Return and response

We use the closest-root convention with the radial function of the flow.
Pathological choices don't matter (even values where the flow is undefined
are allowed here): near regular free data the choice is unambiguous.

The "response" records the result of one step. On the consistency locus
with zero forcing parameters, this gives exactly a Kepler return. The step
maps are defined also *off* this locus: we add the response **difference**
to the linear shear. Thus for analytic estimates we can work on ordinary open
sets rather than a submanifold.
-/

def radial (m : Mass ι) (x : Phase ι d) :=
  ⟪(T.binary m x).1, (T.binary m x).2⟫

abbrev Data (ι κ : Type) (d : ℕ) := D ι κ d × Param κ d

def launch (u : D ι κ d) : Phase ι d :=
  phase T (0, u)

def cycle (u : D ι κ d) : ℝ := per (T.k u.m) s u.b

def times (w : Data ι κ d) := (field T w.1.m w.2).times (launch T w.1)
def arc (w : Data ι κ d) (t : ℝ) := (field T w.1.m w.2).flow t (launch T w.1)

def residual (w : Data ι κ d) (r : ℝ) := radial T w.1.m (arc T w (cycle T s w.1 * r))

def fraction (w : Data ι κ d) := ratio fun r => residual T s w r = 0

def duration (w : Data ι κ d) := cycle T s w.1 * fraction T s w

def output (m : Mass ι) (x : Phase ι d) (t : ℝ) : State ι κ d :=
  ((T.sites m x.1, t), record T s m (T.binary m x) (T.sites m x.2))

def response (w : Data ι κ d) : State ι κ d :=
  output T s w.1.m (arc T w (duration T s w)) (duration T s w)

def load (A : Set (Edge κ)) (z : State ι κ d) : Data ι κ d :=
  (z.2, pack A z.1)

def jump (A : Set (Edge κ)) (z : State ι κ d) : State ι κ d :=
  (z.1 + W z.2, z.2) + (response T s (load A z) - response T s (z.2, 0))

def maps : Maps ι κ d where
  iso := jump T s (dockEdges i)
  full := jump T s allEdges

theorem jump_empty (z : State ι κ d) :
    jump T s ∅ z = (z.1 + W z.2, z.2) := by
  have h : pack ∅ z.1 = 0 := funext fun _ => ite_eq_right (notMem_empty _)
  rw [jump, load, h, sub_self, add_zero]

theorem jump_sub (A B : Set (Edge κ)) (z : State ι κ d) :
    jump T s A z - jump T s B z =
      response T s (load A z) - response T s (load B z) := by
  rw [jump, jump, add_sub_add_left_eq_sub, sub_sub_sub_cancel_right]

/-- Changing the shape of an interaction of zero amplitude has no effect. -/
theorem response_congr (u : D ι κ d) {p p' : Param κ d}
    (hc : ∀ e, p e = p' e ∨ ((p e).2 = 0 ∧ (p' e).2 = 0)) :
    response T s (u,p) = response T s (u,p') := by
  have kern (e) (y) :
      kernel (p e) y = kernel (p' e) y ∧
      AllowedPole (p e) y = AllowedPole (p' e) y := by
    rcases hc e with h | ⟨h, h'⟩
    · rw [h]
      exact ⟨rfl, rfl⟩
    · rw [kernel_zero_amp h, kernel_zero_amp h']
      exact ⟨rfl, propext (iff_of_true (.inl h) (.inl h'))⟩
  have hk (e) (y) := (kern e y).1
  have ha (e) (y) := (kern e y).2
  have he : field T u.m p = field T u.m p' := by
    unfold field force
    simp only [interaction, Permitted, ha, hk]
  simp only [response, duration, fraction, residual, arc, he]

/-! ### Analytic vector field near zero parameter -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Coord E] {x : E}

private theorem ncAt_factorSq {b y : E → V d} (hb : NCAt b x) (hy : NCAt y x) :
    NCAt (fun a => factorSq (b a) (y a)) x := by
  unfold factorSq
  nc

private theorem ncAt_kernel {p : E → Pole d} {y : E → V d} (hp : NCAt p x)
    (hy : NCAt y x) (h : (p x).1 = 0) :
    NCAt (fun a => kernel (p a) (y a)) x := by
  have hf : 0 < factorSq (p x).1 (y x) := by rw [h, factorSq_zero]; exact one_pos
  have hs := (ncAt_factorSq hp.fst hy).sqrt hf.ne'
  exact ((hs.pow 3).inv (pow_pos (Real.sqrt_pos.mpr hf) _).ne').smul
    (hp.snd.fst.add (hp.snd.snd.smul hy))

def Split (q : Config ι d) : Prop :=
  q (T.bin 1) ≠ q (T.bin 0)

omit [Fintype ι] in
theorem split_of_rel {q : Config ι d} {m} (h : T.relBin m q ≠ 0) : Split T q :=
  fun e => h (by rw [T.relBin_apply, e, sub_self, smul_zero])

omit [Fintype ι] in
theorem same_site {j l : ι} (he : T.site j = T.site l) (hn : j ≠ l) :
    (j = T.bin 1 ∧ l = T.bin 0) ∨ (l = T.bin 1 ∧ j = T.bin 0) := by
  induction j using T.cases_lab <;> induction l using T.cases_lab
  · rename_i a b
    fin_cases a <;> fin_cases b
    · exact (hn rfl).elim
    · exact .inr ⟨rfl, rfl⟩
    · exact .inl ⟨rfl, rfl⟩
    · exact (hn rfl).elim
  · rw [T.site_bin, T.site_sta] at he
    exact (Y.station_ne_traveler _ he.symm).elim
  · rw [T.site_sta, T.site_bin] at he
    exact (Y.station_ne_traveler _ he).elim
  · rw [T.site_sta, T.site_sta] at he
    exact (hn (congrArg _ (Y.station_injective he))).elim

omit [Fintype ι] in
theorem Split.sep {T : Train ι κ} {q : Config ι d} (h : Split T q)
    {j l} (he : T.site j = T.site l) (hn : j ≠ l) : q j ≠ q l := by
  rcases same_site T he hn with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact h
  · exact Ne.symm h

variable [Fintype κ]

private theorem ncAt_interaction {p : E → Param κ d} {q : E → Config ι d}
    (hp : NCAt p x) (hq : NCAt q x) (h0 : p x = 0) (hs : Split T (q x)) (j l : ι) :
    NCAt (fun a => interaction T (p a) (q a) j l) x := by
  have hd : NCAt (fun a => q a j - q a l) x := by nc
  by_cases he : T.site j = T.site l
  · simp only [interaction, he, ite_true]
    by_cases hn : j = l
    · simp only [hn, sub_self, grav, smul_zero]
      nc
    · have h := hd.norm (sub_ne_zero.mpr (hs.sep he hn))
      exact ((h.pow 3).inv (pow_ne_zero _ (norm_ne_zero_iff.mpr
        (sub_ne_zero.mpr (hs.sep he hn))))).smul hd
  · simp only [interaction, ite_eq_right he]
    exact ncAt_kernel (by nc) hd (by rw [h0]; rfl)

theorem ncAt_field {p : E → Param κ d} {m : E → Mass ι} {y : E → Phase ι d}
    (hp : NCAt p x) (hm : NCAt m x) (hy : NCAt y x)
    (h0 : p x = 0) (hs : Split T (y x).1) :
    NCAt (fun a => (field T (m a) (p a)).vec (y a)) x := by
  simp only [field_vec]
  unfold force
  exact hy.snd.pair (.pi fun l => .sum fun j _ =>
    .smul (by nc) (ncAt_interaction T hp hy.fst h0 hs j l))

private theorem eventually_permitted {p : E → Param κ d} {q : E → Config ι d}
    (hp : NCAt p x) (hq : NCAt q x) (h0 : p x = 0) (hs : Split T (q x)) :
    ∀ᶠ a in 𝓝 x, Permitted T (p a) (q a) := by
  unfold Permitted
  refine eventually_all.mpr fun j => eventually_all.mpr fun l => ?_
  by_cases he : T.site j = T.site l
  · simp only [he, ite_true]
    have hj : NCAt (fun a => q a j) x := by nc
    have hl : NCAt (fun a => q a l) x := by nc
    by_cases hn : j = l
    · exact Eventually.of_forall fun _ h => (h hn).elim
    · exact ((hj.sub hl).continuousAt.eventually_ne (sub_ne_zero.mpr
        (hs.sep he hn))).mono fun _ h _ => sub_ne_zero.mp h
  · simp only [ite_eq_right he]
    have h : NCAt (fun a => factorSq (p a (T.site j, T.site l)).1 (q a j - q a l)) x :=
      ncAt_factorSq (by nc) (by nc)
    refine (h.continuousAt.eventually (lt_mem_nhds (a := 0) ?_)).mono fun _ h => .inr h
    dsimp only
    rw [h0, Pi.zero_apply, Prod.fst_zero, factorSq_zero]
    exact one_pos

theorem eventually_dom {p : E → Param κ d} {m : E → Mass ι} {y : Phase ι d}
    (hp : NCAt p x) (hm : NCAt m x) (h0 : p x = 0) (hs : Split T y.1) :
    ∀ᶠ z in 𝓝 (x,y), z.2 ∈ (field T (m z.1) (p z.1)).dom := by
  have hp' := hp.fun_comp (NCAt.id (x := (x,y))).fst
  filter_upwards [(ncAt_field T hp' (hm.fun_comp NCAt.id.fst) NCAt.id.snd h0 hs).eventually,
    eventually_eventually_nhds.mpr
      (eventually_permitted T hp' NCAt.id.snd.fst h0 hs)] with z hz he
  exact VF.ofVec_mem ((continuousAt_const.prodMk_nhds tendsto_id).eventually he)
    ((hz.analyticAt.contDiffAt.comp z.2 (contDiffAt_const.prodMk contDiffAt_id)))

theorem free_mem_dom (m : Mass ι) (y : Phase ι d) (hs : Split T y.1) :
    y ∈ (field T m 0).dom :=
  (eventually_dom T (NCAt.id (x := ((0 : Param κ d),m))).fst NCAt.id.snd rfl hs).self_of_nhds

end

/-! ### Physical interpretation

Add back the initial site positions. In full mode, offset solutions then solve
the physical equations. In isolated mode one obtains a physical solution on the
encounter triple by restriction. We prove these together for an injection
specifying a connected component of the interaction pattern.
-/

def lab (r : R κ d) (y : Phase ι d) := (T.spread r.1 + y.1, y.2)

theorem lab_sub (r : R κ d) (y : Phase ι d) (j l) :
    (lab T r y).1 j - (lab T r y).1 l =
      delta (T.site j, T.site l) r + (y.1 j - y.1 l) :=
  add_sub_add_comm ..

theorem binary_lab (m : Mass ι) (r : R κ d) (y : Phase ι d) :
    T.binary m (lab T r y) = T.binary m y := by
  refine Prod.ext ?_ rfl
  change T.relBin m (lab T r y).1 = T.relBin m y.1
  rw [T.relBin_apply, T.relBin_apply, lab_sub, T.site_bin, T.site_bin, delta]
  simp only [sub_self, zero_add]

theorem lab_launch (z : State ι κ d) :
    lab T z.1 (launch T z.2) = phase T z := by
  refine Prod.ext ?_ rfl
  funext j
  change _ + (T.offset z.2.m j • z.2.b.1 + 0) = _
  rw [add_zero]
  exact add_comm ..

variable {ν : Type} {A : Set (Edge κ)}

private def Bond (A : Set (Edge κ)) (j l : ι) : Prop :=
  T.site j = T.site l ∨ (T.site j, T.site l) ∈ A

def Separated (A : Set (Edge κ)) (r : R κ d) : Prop :=
  ∀ e ∈ A, delta e r ≠ 0

theorem Large.separated {r : R κ d} {k} (h : Large A k r) (hk : 0 < k) :
    Separated A r :=
  fun e he => norm_pos_iff.mp (hk.trans_le (h e he))

private theorem bond_physical {r : R κ d} {y : Phase ι d}
    (hr : Separated A r) (hy : Permitted T (pack A r) y.1)
    {j l} (hb : Bond T A j l) :
    interaction T (pack A r) y.1 j l = grav ((lab T r y).1 j - (lab T r y).1 l) ∧
      (j ≠ l → (lab T r y).1 j ≠ (lab T r y).1 l) := by
  have h := hy j l
  rw [← sub_ne_zero (a := (lab T r y).1 j), lab_sub, interaction]
  by_cases he : T.site j = T.site l
  · rw [ite_eq_left he] at h ⊢
    rw [delta, he]
    simp only [sub_self, zero_add]
    exact ⟨trivial, fun hn => sub_ne_zero.mpr (h hn)⟩
  · have ha := Or.resolve_left hb he
    rw [ite_eq_right he, pack, ite_eq_left ha] at h ⊢
    exact ⟨kernel_pole (hr _ ha) _, fun _ => pole_sep (hr _ ha) h⟩

private theorem interaction_zero {j l} (hn : ¬ Bond T A j l) (r : R κ d) (q) :
    interaction T (pack A r) q j l = 0 := by
  obtain ⟨h, h'⟩ := not_or.mp hn
  rw [interaction, ite_eq_right h, pack, ite_eq_right h']
  exact kernel_zero_amp rfl _

private def Component (A : Set (Edge κ)) (label : ν → ι) : Prop :=
  Function.Injective label ∧ ∀ j l, Bond T A j (label l) ↔ j ∈ range label

private theorem component_all : Component T allEdges id :=
  ⟨Function.injective_id, fun j _ => iff_of_true (Classical.em _) ⟨j, rfl⟩⟩

private theorem body_range (j) :
    j ∈ range (T.dock i).body ↔ T.site j = Y.traveler ∨ T.site j = Y.station i := by
  constructor
  · rintro ⟨n, rfl⟩
    have h (s : Triple.Split) : ∀ j, j = s.a ∨ j = s.b ∨ j = s.c := by
      cases s <;> decide
    rcases h (Train.split i) n with rfl|rfl|rfl
    · exact .inl (by rw [T.body_a, T.site_bin])
    · exact .inl (by rw [T.body_b, T.site_bin])
    · exact .inr (by rw [T.body_c, T.site_sta])
  · induction j using T.cases_lab
    · rename_i a
      intro _
      fin_cases a
      · exact ⟨_, T.body_a i⟩
      · exact ⟨_, T.body_b i⟩
    · rw [T.site_sta, or_iff_right (Y.station_ne_traveler _)]
      intro he
      rw [Y.station_injective he]
      exact ⟨_, T.body_c i⟩

private theorem component_dock : Component T (dockEdges i) (T.dock i).body := by
  refine ⟨fun _ _ e => Sum.inl.inj ((T.dock i).lab.injective e), fun j l => ?_⟩
  rw [body_range]
  rcases (body_range T i _).mp ⟨l, rfl⟩ with h|h
  · simp only [Bond, h, dockEdges, mem_insert_iff, mem_singleton_iff, Prod.mk.injEq,
      (Y.station_ne_traveler i).symm, and_false, false_or, and_true]
  · rw [or_comm]
    simp only [Bond, h, dockEdges, mem_insert_iff, mem_singleton_iff, Prod.mk.injEq,
      Y.station_ne_traveler, and_false, or_false, and_true]

open ContinuousLinearMap

private def restrictTo (I : ν → ι) : Phase ι d →L[ℝ] Phase ν d :=
  let S : Config ι d →L[ℝ] Config ν d := pi fun j => proj (I j)
  prodMap S S

variable [Fintype ι] [Fintype ν] {r : R κ d} {z : State ι κ d}

private theorem component_vec (hr : Separated A r)
    {I : ν → ι} (hI : Component T A I)
    {m : Mass ι} {y : Phase ι d} (hy : y ∈ (field T m (pack A r)).dom) :
    let X := Mass.vf (m ∘ I) d
    let x := restrictTo I (lab T r y)
    x ∈ X.dom ∧ restrictTo I ((field T m (pack A r)).vec y) = X.vec x := by
  have h (a b) := bond_physical T hr (permitted_of_mem T hy)
    ((hI.2 (I a) b).mpr ⟨a, rfl⟩)
  refine ⟨mem_regularConfig.mpr fun a b hn => (h a b).2 (hI.1.ne hn), Prod.ext rfl ?_⟩
  funext b
  change force T m _ _ (I b) = Mass.accel _ _ _
  unfold force Mass.accel
  symm
  apply Fintype.sum_of_injective I hI.1
  · intro j hj
    rw [interaction_zero T ((hI.2 j b).not.mpr hj), smul_zero]
  · intro a
    rw [(h a b).1]
    rfl

private theorem component_flow (hz : Separated A z.1)
    {I : ν → ι} (hI : Component T A I) {t}
    (ht : t ∈ times T (load A z)) :
    let X := Mass.vf (z.2.m ∘ I) d
    let x := restrictTo I (phase T z)
    t ∈ X.times x ∧ X.flow t x = restrictTo I (lab T z.1 (arc T (load A z) t)) := by
  intro X
  rw [← lab_launch]
  have he (y : Phase ι d) :
      restrictTo I (lab T z.1 y) = restrictTo I (T.spread z.1.1, 0) + restrictTo I y := by
    rw [← map_add, Prod.mk_add_mk, zero_add]
    rfl
  have h := (field T z.2.m (pack A z.1)).flow_map_arc X 1 ht
    (fun y => restrictTo I (lab T z.1 y)) (by
      intro r hr
      have hv := component_vec T hz hI ((field T _ _).flow_mem
        ((field T z.2.m _).uIcc_subset_times ht hr))
      refine ⟨hv.1, ?_⟩
      rw [one_smul]
      constructor
      · rw [funext he]
        exact (differentiableAt_const _).add (restrictTo I).differentiableAt
      · rw [funext he, fderiv_const_add, ContinuousLinearMap.fderiv]
        exact hv.2)
  rw [one_mul] at h
  exact h

theorem flow_all (hz : Separated allEdges z.1) {t}
    (ht : t ∈ times T (load allEdges z)) :
    t ∈ (z.2.m.vf d).times (phase T z) ∧
    (z.2.m.vf d).flow t (phase T z) = lab T z.1 (arc T (load allEdges z) t) :=
  component_flow T hz (component_all T) ht

theorem flow_dock (hz : Separated (dockEdges i) z.1) {t}
    (ht : t ∈ times T (load (dockEdges i) z)) :
    let X := ((T.dock i).triple z.2.m).vf d
    let x := part T i (phase T z)
    t ∈ X.times x ∧
    X.flow t x = part T i (lab T z.1 (arc T (load (dockEdges i) z) t)) :=
  component_flow T hz (component_dock T i) ht

theorem vec_dock (hz : Separated (dockEdges i) z.1) {t}
    (ht : t ∈ times T (load (dockEdges i) z)) :
    part T i ((field T z.2.m (pack (dockEdges i) z.1)).vec (launch T z.2)) =
      (((T.dock i).triple z.2.m).vf d).vec (part T i (phase T z)) := by
  rw [← lab_launch]
  exact (component_vec T hz (component_dock T i)
    ((field T z.2.m _).mem_dom ht)).2

/-- A station with no incoming forcing. -/
theorem force_station (m : Mass ι) (p : Param κ d) (j : Option κ)
    (hp : ∀ l, p (l, Y.station j) = 0)
    (q : Config ι d) :
    force T m p q (T.sta j) = 0 := by
  apply Finset.sum_eq_zero
  intro a _
  rw [interaction, T.site_sta]
  split_ifs with he
  · have ha : a = T.sta j := by
      induction a using T.cases_lab
      · rw [T.site_bin] at he
        exact (Y.station_ne_traveler _ he.symm).elim
      · rw [T.site_sta] at he
        rw [Y.station_injective he]
    rw [ha, sub_self, grav, smul_zero, smul_zero]
  · rw [hp, kernel_zero_amp rfl, smul_zero]

theorem inert_dock (z : State ι κ d) (t : ℝ) (j : Option κ) (hj : j ≠ i) :
    (arc T (load (dockEdges i) z) t).2 (T.sta j) = z.2.v (Y.station j) := by
  let A : Phase ι d →L[ℝ] V d := (proj (T.sta j) : Config ι d →L[ℝ] V d).comp (snd ℝ _ _)
  have hp (l) : pack (dockEdges i) z.1 (l, Y.station j) = 0 := by
    rw [pack, ite_eq_right]
    simp only [dockEdges, mem_insert_iff, mem_singleton_iff, Prod.mk.injEq,
      Y.station_injective.ne hj, Y.station_ne_traveler, and_false, or_self, not_false_eq_true]
  apply Eq.trans ((field T z.2.m _).eq_of_first_integral (f := A)
    (fun _ _ => A.differentiableAt) (fun x _ => by
      rw [A.fderiv]
      exact force_station T _ _ j hp _) t (launch T z.2))
  exact T.lay_sta ..

end

/-!
## The free cycle and the apocenter return

Base point (regular data, zero forcing parameters): Kepler return, transverse.
Near it: the step is defined unambiguously by a root near ratio 1; like the flow
itself, it is analytic and NC.
-/

open ContinuousLinearMap

variable {ι κ : Type} {d : ℕ} (T : Train ι κ) (s : Side)

/-! ### Free motion -/

section
variable [Fintype ι] [Fintype κ] {m : Mass ι}

omit [Fintype ι] [Fintype κ] in
theorem lay_gap (hm : m.Pos) (y : V d) (q : Sites κ d) :
    T.lay m y q (T.bin 1) - T.lay m y q (T.bin 0) = (√(T.μ m))⁻¹ • y := by
  rw [T.lay_apply, T.lay_apply, T.site_bin, T.site_bin, add_sub_add_right_eq_sub,
    ← sub_smul, T.offset_diff hm]

private theorem free_force (hm : m.Pos) (y : V d) (q : Sites κ d) :
    force T m 0 (T.lay m y q) = T.lay m (Kepler.force (T.k m) y) 0 := by
  funext l
  induction l using T.cases_lab with
  | hs =>
    rw [force_station _ _ _ _ (fun _ => rfl), T.lay_sta]
    rfl
  | hb b =>
    rw [force, T.sum_lab]
    rw [Finset.sum_eq_zero, add_zero, T.lay_apply, Pi.zero_apply, add_zero]
    swap
    · intro j _
      rw [interaction, T.site_sta, T.site_bin, ite_eq_right (Y.station_ne_traveler _),
        kernel_zero_amp rfl, smul_zero]
    simp only [interaction, T.site_bin, ite_true, Kepler.force, Train.k]
    obtain ⟨h₀, h₁⟩ := T.offset_bin hm
    have hp := (inv_pos.mpr (T.sqrt_pos hm)).le
    rcases (by decide : ∀ a : Fin 2, a = 0 ∨ a = 1) b with rfl|rfl
    · rw [sub_self, grav_zero, lay_gap T hm, grav_smul hp, inv_pow, inv_inv, grav]
      vector [h₀]
    · rw [sub_self, grav_zero, ← neg_sub, grav_neg, lay_gap T hm, grav_smul hp,
        inv_pow, inv_inv, grav]
      vector [h₁]

private theorem free_solves {b : ℝ → Bin d} (hm : m.Pos)
    (hb : ∀ t, (b t).1 ≠ 0 ∧ HasDerivAt b (Kepler.vec (T.k m) (b t)) t)
    (v : Sites κ d) :
    (field T m 0).SolvesOn
      (fun t => (T.lay m (b t).1 (t • v), T.lay m (b t).2 v)) univ := by
  constructor
  · intro t _
    apply free_mem_dom
    apply split_of_rel T (m := m)
    rw [T.relBin_lay hm]
    exact (hb t).1
  · intro t _
    apply HasDerivAt.hasDerivWithinAt
    rw [field_vec]
    dsimp only
    rw [free_force T hm]
    have h : HasDerivAt (fun a : ℝ => a • v) v t := by
      simpa only [one_smul] using (hasDerivAt_id' t).smul_const v
    have hq := (fst ℝ _ _).hasFDerivAt.comp_hasDerivAt t (hb t).2
    have hp := (snd ℝ _ _).hasFDerivAt.comp_hasDerivAt t (hb t).2
    have hx := ((T.insert m).hasFDerivAt.comp_hasDerivAt t hq).add
      (T.spread.hasFDerivAt.comp_hasDerivAt t h)
    have hy := ((T.insert m).hasFDerivAt.comp_hasDerivAt t hp).add
      (T.spread.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_const t v))
    exact hx.prodMk hy

end

theorem differentiable_G : Differentiable ℝ (Bin.G (d := d)) :=
  (wedge.differentiable.comp differentiable_fst).clm_apply differentiable_snd

private theorem invariant
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : ℝ} {b : ℝ → Bin d} (hb : ∀ t, (b t).1 ≠ 0 ∧ HasDerivAt b (Kepler.vec k (b t)) t)
    (I : Bin d → F)
    (hI : ∀ x : Bin d, x.1 ≠ 0 →
      DifferentiableAt ℝ I x ∧ fderiv ℝ I x (Kepler.vec k x) = 0)
    (t : ℝ) :
    I (b t) = I (b 0) := by
  have h (r) : HasDerivAt (I ∘ b) 0 r := by
    obtain ⟨h₁, h₂⟩ := hI _ (hb r).1
    rw [← h₂]
    exact h₁.hasFDerivAt.comp_hasDerivAt r (hb r).2
  exact is_const_of_deriv_eq_zero (fun r => (h r).differentiableAt) (fun r => (h r).deriv) t 0

structure Elliptic (k : ℝ) (b : Bin d) : Prop where
  ne : b.1 ≠ 0
  ang : b.G ≠ 0
  energy : b.H k < 0

theorem Regular.elliptic {T : Train ι κ} {s : Side} {u : D ι κ d} (hu : Regular T s u) :
    Elliptic (T.k u.m) u.b :=
  ⟨hu.ne, hu.ang, hu.energy⟩

private theorem Elliptic.orbit
    {k : ℝ} {b : ℝ → Bin d} (h0 : Elliptic k (b 0))
    (hb : ∀ t, (b t).1 ≠ 0 ∧ HasDerivAt b (Kepler.vec k (b t)) t)
    (t : ℝ) :
    Elliptic k (b t) := by
  refine ⟨(hb t).1, ?_, ?_⟩
  · rw [invariant hb Bin.G (fun x _ => ⟨differentiable_G x, Kepler.fderiv_wedge_vec k x⟩)]
    exact h0.ang
  · rw [invariant hb (Bin.H k)]
    · exact h0.energy
    · intro x hx
      refine ⟨?_, Kepler.fderiv_energy_vec k hx⟩
      exact (Kepler.analyticAt_energy analyticAt_const analyticAt_fst analyticAt_snd
        hx).differentiableAt

variable [Fintype ι]

structure Free (u : D ι κ d) (t : ℝ) : Prop where
  time : t ∈ times T (u,0)
  elliptic : Elliptic (T.k u.m) (T.binary u.m (arc T (u,0) t))
  split : Split T (arc T (u,0) t).1
  pos : T.sites u.m (arc T (u,0) t).1 = t • u.v
  vel : T.sites u.m (arc T (u,0) t).2 = u.v
  cycle_eq : t = cycle T s u → T.binary u.m (arc T (u,0) t) = u.b

variable {T s} {u : D ι κ d}

theorem Regular.free [Fintype κ] (hu : Regular T s u) (t) : Free T s u t := by
  obtain ⟨b, h0, hp, hb⟩ := Kepler.exists_periodic (T.k_pos hu.mass) hu.ang hu.energy
  change b 0 = u.b at h0
  obtain ⟨ht, he⟩ := (free_solves T hu.mass hb u.v).flow (x := launch T u)
    ordConnected_univ trivial (by rw [h0, zero_smul]; rfl) (mem_univ t)
  change arc T (u,0) t = _ at he
  have he' : T.binary u.m (arc T (u,0) t) = b t := by
    rw [he]
    exact Prod.ext (T.relBin_lay hu.mass ..) (T.relBin_lay hu.mass ..)
  have hEll : Elliptic (T.k u.m) (T.binary u.m (arc T (u,0) t)) := by
    rw [he']
    exact Elliptic.orbit (h0.symm ▸ hu.elliptic) hb t
  refine ⟨ht, hEll, split_of_rel T (m := u.m) hEll.ne, ?_, ?_, ?_⟩
  · rw [he, T.sites_lay hu.mass]
  · rw [he, T.sites_lay hu.mass]
  · intro h
    rw [he', h, ← h0]
    cases s
    · exact hp.eq
    · exact hp.neg.eq

theorem Regular.cycle_arc [Fintype κ] (hu : Regular T s u) :
    T.binary u.m (arc T (u,0) (cycle T s u)) = u.b :=
  (hu.free _).cycle_eq rfl

omit [Fintype ι] in
theorem Regular.cycle_pos (hu : Regular T s u) : 0 < s.time (cycle T s u) := by
  rw [cycle, per, s.time_time]
  exact Kepler.period_pos (T.k_pos hu.mass) hu.energy

omit [Fintype ι] in
theorem Regular.cycle_ne (hu : Regular T s u) : cycle T s u ≠ 0 :=
  fun e => hu.cycle_pos.ne' (by rw [e, s.time_zero])

/-! ### Transversality -/

section
variable (T)

def test (z : Data ι κ d × ℝ) := radial T z.1.1.m (arc T z.1 z.2)

theorem arc_zero (w : Data ι κ d) : arc T w 0 = launch T w.1 := VF.flow_zero ..

omit [Fintype ι] in
theorem binary_launch (hp : u.m.Pos) :
    T.binary u.m (launch T u) = u.b := binary_phase T (0,u) hp

def rate (w : Data ι κ d) (y : Phase ι d) :=
  let b := T.binary w.1.m y
  ⟪b.2,b.2⟫ + ⟪b.1,(T.binary w.1.m ((field T w.1.m w.2).vec y)).2⟫

private theorem test_deriv {w : Data ι κ d} {t} (ht : t ∈ times T w) :
    HasDerivAt (fun h => test T (w,h)) (rate T w (arc T w t)) t := by
  have h := (T.binary w.1.m).hasFDerivAt.comp_hasDerivAt t
    ((field T w.1.m w.2).hasDerivAt_flow ht)
  unfold rate
  rw [add_comm]
  have h' := HasDerivAt.inner ℝ ((fst ℝ _ _).hasFDerivAt.comp_hasDerivAt t h)
    ((snd ℝ _ _).hasFDerivAt.comp_hasDerivAt t h)
  exact h'

end

variable [Fintype κ]

private theorem Regular.rate_neg (hu : Regular T s u) {y : Phase ι d}
    (hy : T.binary u.m y = u.b) :
    rate T (u,0) y < 0 := by
  have he : (T.binary u.m ((field T u.m 0).vec y)).2 =
      Kepler.force (T.k u.m) u.b.1 := by
    change T.relBin u.m (force T u.m 0 y.1) = _
    rw [← T.lay_sites hu.mass y.1, free_force T hu.mass, T.relBin_lay hu.mass, ← hy]
    rfl
  dsimp only [rate]
  rw [he, hy, Kepler.force, real_inner_smul_right,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  est [norm_pos_iff.mpr hu.ne, hu.apo]

/-! ### Near free data -/

namespace Regular

theorem eventually (hu : Regular T s u) :
    ∀ᶠ a in 𝓝 u, Consistent T s a → Regular T s a := by
  have hm := ncAt_m (NCAt.id (x := u))
  have hb := (ncAt_b (NCAt.id (x := u))).continuousAt
  filter_upwards [
    hm.continuousAt.eventually (Mass.isOpen_pos.eventually_mem hu.mass),
    hb.fst.eventually_ne hu.ne,
    ((differentiable_G _).continuousAt.comp hb).eventually_ne hu.ang,
    (hb.fst.norm.mul (hb.snd.norm.pow 2)).eventually_lt
      (T.ncAt_k hm hu.mass).continuousAt hu.apo] with a hp hn hg hlt
  exact fun h => ⟨h, hp, hn, hg, hlt⟩

theorem ncAt_cycle (hu : Regular T s u) : NCAt (cycle T s) u :=
  ncAt_per s (T.ncAt_k (by nc) hu.mass) (by nc) (T.k_pos hu.mass) hu.ne hu.energy

theorem ncAt_launch (hu : Regular T s u) : NCAt (launch T) u :=
  ncAt_phase T (by nc) hu.mass

theorem transverse (hu : Regular T s u) :
    ∀ᶠ w in 𝓝 ((u,0) : Data ι κ d), rate T w (launch T w.1) < 0 := by
  have he := binary_launch T (u := u) hu.mass
  have hs := (hu.free 0).split
  rw [arc_zero] at hs
  have hi := NCAt.id (x := ((u,0) : Data ι κ d))
  have hm := ncAt_m hi.fst
  have hl := hu.ncAt_launch.fun_comp hi.fst
  have hr : NCAt (fun w => rate T w (launch T w.1)) (u,0) := by
    have hb := T.ncAt_binary hm hu.mass hl
    have ha := ncAt_field T hi.snd hm hl rfl hs
    exact (hb.snd.inner hb.snd).add
      (hb.fst.inner (T.ncAt_binary hm hu.mass ha).snd)
  exact hr.continuousAt.eventually (gt_mem_nhds (hu.rate_neg he))

theorem arc_local (hu : Regular T s u) (t : ℝ) :
    NCAt (Function.uncurry (arc T)) ((u,0),t) ∧
    ∀ᶠ z in 𝓝 ((u,0),t), z.2 ∈ times T z.1 := by
  have hi := NCAt.id (x := ((u,0) : Data ι κ d))
  obtain ⟨he, hf⟩ := VF.ncAt_flow_param (fun w : Data ι κ d => field T w.1.m w.2)
    (p := (u,0)) (x := launch T u) (hu.free t).time
    (fun r _ => by
      have h := eventually_dom T (y := arc T (u,0) r) hi.snd (ncAt_m hi.fst) rfl (hu.free r).split
      exact h)
    (fun r _ => by
      have hj := NCAt.id (x := (((u,0) : Data ι κ d), arc T (u,0) r))
      exact ncAt_field T hj.fst.snd (ncAt_m hj.fst.fst) hj.snd rfl (hu.free r).split)
  have hid := NCAt.id (x := (((u,0) : Data ι κ d),t))
  have hg := hid.fst.pair (hid.snd.pair (hu.ncAt_launch.fun_comp hid.fst.fst))
  have ha := hf.comp (f := fun z : Data ι κ d × ℝ => (z.1, z.2, launch T z.1.1))
    (x := ((u,0),t)) hg
  exact ⟨ha, hg.continuousAt.eventually he⟩

private theorem branch (hu : Regular T s u) {t}
    (hy : T.binary u.m (arc T (u,0) t) = u.b) :
    ∃ g : Data ι κ d → ℝ, g (u,0) = t ∧ NCAt g (u,0) ∧
      ∀ᶠ z in 𝓝 ((u,0),t), z.2 ∈ times T z.1 ∧ (test T z = 0 ↔ g z.1 = z.2) := by
  obtain ⟨ha, ht⟩ := hu.arc_local t
  have hb := T.ncAt_binary (ncAt_m (NCAt.id (x := (((u,0) : Data ι κ d),t))).fst.fst)
    hu.mass ha
  have hc : NCAt (test T) ((u,0),t) := hb.fst.inner hb.snd
  have hz : test T ((u,0),t) = 0 := by
    dsimp only [test, radial]
    rw [hy]
    exact hu.stop
  have hd : deriv (fun a => test T ((u,0),a)) t ≠ 0 := by
    rw [(test_deriv T (hu.free t).time).deriv]
    exact (hu.rate_neg hy).ne
  obtain ⟨g, h0, hg, -, he⟩ := hc.exists_implicit hz (fderiv_isInvertible_real hd)
  exact ⟨g, h0, hg, ht.and he⟩

theorem spacing (hu : Regular T s u) :
    ∀ᶠ z in 𝓝 ((u,0),0), z.2 ∈ times T z.1 ∧
      (Regular T s z.1.1 → z.2 ≠ 0 → radial T z.1.1.m (arc T z.1 z.2) ≠ 0) := by
  obtain ⟨g, -, -, he⟩ := hu.branch (t := 0) (by rw [arc_zero, binary_launch T hu.mass])
  filter_upwards [he, (continuousAt_fst.prodMk_nhds tendsto_const_nhds).eventually he]
    with z hz hz0
  refine ⟨hz.1, fun hr hn heq => hn ((hz.2.mp heq).symm.trans (hz0.2.mp ?_))⟩
  dsimp only [test, radial]
  rw [arc_zero, binary_launch T hr.mass]
  exact hr.stop

end Regular

/-! ### Closest root -/

theorem ratio_eq {p : ℝ → Prop} {x : ℝ}
    (h : ∀ r : ℝ, |r - 1| ≤ |x - 1| → (p r ↔ r = x)) : ratio p = x := by
  have hx := (h _ le_rfl).mpr rfl
  have hex : ∃ r, p r ∧ ∀ y, p y → |r - 1| ≤ |y - 1| := by
    refine ⟨x, hx, fun y hy => ?_⟩
    rcases le_total |y-1| |x-1| with h'|h'
    · exact le_of_eq (by rw [(h _ h').mp hy])
    · exact h'
  have he := Classical.epsilon_spec hex
  exact (h _ (he.2 x hx)).mp he.1

private theorem closer {X : Type} [TopologicalSpace X] {x : X} {f : X → ℝ}
    {P : X × ℝ → Prop} (hf : Tendsto f (𝓝 x) (𝓝 1)) (h : ∀ᶠ z in 𝓝 (x,1), P z) :
    ∀ᶠ a in 𝓝 x, ∀ r : ℝ, |r - 1| ≤ |f a - 1| → P (a,r) := by
  rw [nhds_prod_eq] at h
  obtain ⟨s, hs, t, ht, hst⟩ := mem_prod_iff.mp h
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp ht
  filter_upwards [hs, hf (ball_mem_nhds _ hδ)] with a ha hf' r hr
  exact hst ⟨ha, hball (hr.trans_lt hf')⟩

variable (T s) in
/-- The solution, certified within the entire closed interval of closer ratios. -/
def Accept (w : Data ι κ d) (x : ℝ) : Prop :=
  ∀ r : ℝ, |r - 1| ≤ |x - 1| →
    cycle T s w.1 * r ∈ times T w ∧ (residual T s w r = 0 ↔ r = x)

variable (T s) in
def Certified (w : Data ι κ d) : Prop :=
  Accept T s w (fraction T s w)

omit [Fintype κ] in
theorem Certified.returns {w : Data ι κ d} (h : Certified T s w) :
    duration T s w ∈ times T w ∧ radial T w.1.m (arc T w (duration T s w)) = 0 :=
  ⟨(h _ le_rfl).1, (h _ le_rfl).2.mpr rfl⟩

namespace Regular

-- At the root near one full cycle, convert the implicit function of physical
-- time back into a ratio. Every closer ratio also lies within the domain and
-- the uniqueness neighborhood; thus epsilon-selection agrees locally.

private theorem at_fraction (hu : Regular T s u) :
    fraction T s (u,0) = 1 ∧ NCAt (fraction T s) (u,0) ∧
    ∀ᶠ w in 𝓝 (u,0), Certified T s w := by
  obtain ⟨g, h0, hg, he⟩ := hu.branch hu.cycle_arc
  let c := fun w : Data ι κ d => cycle T s w.1
  let f := fun w => g w / c w
  have hc : NCAt c (u,0) := hu.ncAt_cycle.fun_comp (g := cycle T s) (f := Prod.fst) NCAt.id.fst
  have hf : NCAt f (u,0) := hg.div hc hu.cycle_ne
  have h1 : f (u,0) = 1 := by dsimp only [f, c]; rw [h0, div_self hu.cycle_ne]
  have ht : Tendsto (fun z : Data ι κ d × ℝ => (z.1, c z.1 * z.2))
      (𝓝 ((u,0),1)) (𝓝 ((u,0),c (u,0))) := by
    refine continuousAt_fst.prodMk_nhds ?_
    rw [← mul_one (c (u,0))]
    have hid := continuousAt_id (x := (((u,0) : Data ι κ d),(1 : ℝ)))
    exact (hc.continuousAt.tendsto.comp hid.fst).mul hid.snd
  have ha : ∀ᶠ w in 𝓝 (u,0), Accept T s w (f w) := by
    filter_upwards [hc.continuousAt.eventually_ne hu.cycle_ne,
      closer (h1 ▸ hf.continuousAt.tendsto) (ht.eventually he)] with w hn hw r hr
    obtain ⟨hm, hi⟩ := hw r hr
    exact ⟨hm, hi.trans (by rw [eq_div_iff hn, mul_comm, eq_comm])⟩
  have heq : fraction T s =ᶠ[𝓝 (u,0)] f :=
    ha.mono fun _ h => ratio_eq (fun r hr => (h r hr).2)
  refine ⟨heq.eq_of_nhds.trans h1, hf.congr heq.symm, ?_⟩
  filter_upwards [ha, heq] with w hw hw'
  unfold Certified
  rw [hw']
  exact hw

theorem certified (hu : Regular T s u) :
    ∀ᶠ w in 𝓝 (u,0), Certified T s w := hu.at_fraction.2.2

theorem duration_eq (hu : Regular T s u) : duration T s (u,0) = cycle T s u := by
  rw [duration, hu.at_fraction.1, mul_one]

theorem response_eq (hu : Regular T s u) :
    response T s (u,0) = (W u, u) := by
  dsimp only [response, output]
  rw [hu.duration_eq, hu.cycle_arc, (hu.free _).vel, (hu.free _).pos,
    hu.toConsistent.record, hu.correct]
  rfl

theorem ncAt_duration (hu : Regular T s u) : NCAt (duration T s) (u,0) :=
  (hu.ncAt_cycle.fun_comp NCAt.id.fst).mul hu.at_fraction.2.1

theorem ncAt_response (hu : Regular T s u) : NCAt (response T s) (u,0) := by
  have ht := hu.ncAt_duration
  have hm := ncAt_m (NCAt.id (x := ((u,0) : Data ι κ d))).fst
  have ha := (hu.arc_local (duration T s (u,0))).1.fun_comp
    (x := (u,0)) (f := fun w => (w, duration T s w)) (NCAt.id.pair ht)
  have hb := T.ncAt_binary hm hu.mass ha
  have h := (hu.free (duration T s (u,0))).elliptic
  exact ((T.ncAt_sites hm hu.mass ha.fst).pair ht).pair
    (ncAt_record T s hm hb (T.ncAt_sites hm hu.mass ha.snd) hu.mass h.ne h.energy)

end Regular

end OAI.MathematicalPhysics.NewtonianGravity.One.K.Step
