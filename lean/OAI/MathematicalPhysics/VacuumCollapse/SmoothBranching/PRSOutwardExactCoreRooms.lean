module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Outward.Exact.CoreGLin
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.SpaceFacts
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CylLocUltra

/-!
# Rooms for the split equations

Towards the solves across the overlap in the PRS exactness argument. We use
uniformly local spacetime Sobolev spaces (`hLoc`), with radius-normalized
Cartesian fields. A `room` gauge imposes both echo and support (e.g. in one
of the two closed chambers, or in their overlap). `rooms`: instead impose
unit twist on paired fields. No boundary restrictions besides support.

Besides gauge membership and asymptotic estimates, we record validity,
separation, completeness and Gate (compact balls in pointwise topology).
No period lower bound needed here.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section

noncomputable section

section
namespace PRS.Outward.Exact

open Set Filter Function Ultra Render Cyl
open scoped Topology FastInstances Render.ModuleShortcut

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def room (p : ℕ) (A : Set (V 4)) (s : ℕ) : Gauge (V 4 → E) :=
  ⟨fun f r => Echo p f ∧ support f ⊆ A ∧ hLoc s f r⟩

def rooms (p : ℕ) (z : Circle) (A : Set (V 4)) (s : ℕ) : Gauge (Fin 2 → V 4 → E) :=
  ⟨fun f r => LoopTwist p z f ∧ (∀ i, support (f i) ⊆ A) ∧ ∀ i, hLoc s (f i) r⟩

end

/-! ## Gauge tools -/

section

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {p : Gauge E}

/-- Implies completeness if Hausdorff with continuous subtraction. -/
structure Snug [TopologicalSpace E] (p : Gauge E) : Prop where
  valid : p.Valid
  separated : p.Separated
  compact (r : ℝ) : IsCompact {x | p x r}

theorem restrict_valid (hp : p.Valid) {P : E → Prop} (h0 : P 0)
    (ha : ∀ ⦃x y⦄, P x → P y → P (x + y)) (hs : ∀ (c : ℝ) ⦃x⦄, P x → P (c • x)) :
    (p.pullOn P id).Valid :=
  hp.pullOn h0 ha hs (fun _ _ _ _ => rfl) (fun _ _ _ => rfl)

variable [TopologicalSpace E]

theorem Snug.restrict (hp : Snug p) {P : E → Prop} (hv : (p.pullOn P id).Valid)
    (hc : IsClosed {x | P x}) : Snug (p.pullOn P id) where
  valid := hv
  separated _ h := hp.separated h.2
  compact r := (hp.compact r).inter_left hc

theorem Snug.prod {F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    {q : Gauge F} (hp : Snug p) (hq : Snug q) : Snug (p.prod q) where
  valid := hp.valid.prod hq.valid
  separated _ h := Prod.ext (hp.separated h.1) (hq.separated h.2)
  compact r := (hp.compact r).prod (hq.compact r)

variable [T2Space E] [ContinuousSub E]

theorem Snug.complete (hp : Snug p) : p.Complete :=
  hp.valid.complete_of_compact hp.compact

theorem Snug.gate {q : Gauge E} (hp : Snug p) (hq : Snug q)
    (h : ∀ x r, p x r → q x r) : Gate p q where
  src := hp.valid
  tgt := hq.valid
  ball := h _ _
  closed {x r f} ht hb := by
    obtain ⟨y, hy, hcl⟩ := (hp.compact r).exists_mapClusterPt_of_frequently hb.frequently
    have he : y = x := by
      refine sub_eq_zero.mp (hq.separated (hq.valid.closed fun ε hε => ?_))
      exact ((hq.compact ε).isClosed.preimage (continuous_id.sub continuous_const)
        ).mem_of_mapClusterPt hcl (ht ε hε)
    exact he ▸ hy

end

section

variable {ι E : Type*} [AddCommGroup E] [Module ℝ E] [Nonempty ι]
variable {p : ι → Gauge E}

/-- Without the nonnegativity check, for nonempty products. -/
def rack (p : ι → Gauge E) : Gauge (ι → E) :=
  ⟨fun x r => ∀ i, p i (x i) r⟩

theorem rack_eq (hp : ∀ i, (p i).Valid) : rack p = Gauge.pi p := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact Gauge.ext (fun _ _ => ⟨fun h => ⟨(hp i).nonneg (h i), h⟩, fun h => h.2⟩)

theorem rack_valid (hp : ∀ i, (p i).Valid) : (rack p).Valid :=
  rack_eq hp ▸ Gauge.pi_valid hp

theorem rack_snug [TopologicalSpace E] (hp : ∀ i, Snug (p i)) : Snug (rack p) where
  valid := rack_valid (fun i => (hp i).valid)
  separated _ h := funext (fun i => (hp i).separated (h i))
  compact r := isCompact_pi_infinite fun i => (hp i).compact r

theorem Snug.pi [TopologicalSpace E] (hp : ∀ i, Snug (p i)) : Snug (Gauge.pi p) :=
  rack_eq (fun i => (hp i).valid) ▸ rack_snug hp

variable [Finite ι]

omit [Nonempty ι] in
theorem rack_mem (hp : ∀ i, (p i).Valid) {x : ι → E} :
    (rack p).mem x ↔ ∀ i, (p i).mem (x i) := by
  refine ⟨fun ⟨r, h⟩ i => ⟨r, h i⟩, fun h => ?_⟩
  choose r hr using h
  obtain ⟨R, hR⟩ := (Set.finite_range r).bddAbove
  exact ⟨R, fun i => (hp i).mono (hr i) (hR (mem_range_self i))⟩

omit [Nonempty ι] in
theorem anchor (i : Hy ι) : ∃ j : ι, Ev (i = j) := by
  by_contra! h
  have h' : Ev (∀ j, i ≠ j) := eventually_all.mpr fun j => ev_not.mpr (h j)
  obtain ⟨_, h''⟩ := h'.exists
  exact h'' _ rfl

variable {w : Hy (ι → Gauge E)} {B : Budget} {R : Hy ℝ → Hy ℝ → Prop} [hr : GRel R B]
include hr
variable {x : Hy (ι → E)} {a : Hy ℝ}

theorem pi_gbound (hp : ∀ i : ι, EvValid (w i)) :
    GBound R (Gauge.pi w) x a ↔ ∀ i : ι, GBound R (w i) (x i) a := by
  have hp' : Ev (∀ i, (w i).Valid) := eventually_all.mpr hp
  rw [gbound_pi_iff hp']
  refine ⟨fun h i => h i, fun h i => ?_⟩
  obtain ⟨j, hj⟩ := anchor i
  refine (h j).map ?_
  filter_upwards [hj] with _ hj
  rw [hj]
  exact fun _ => id

theorem rack_gbound (hp : ∀ i : ι, EvValid (w i)) :
    GBound R (rack w) x a ↔ ∀ i : ι, GBound R (w i) (x i) a :=
  ⟨fun h i => h.map (.of_forall fun _ h => h i),
    fun h => ((pi_gbound hp).mpr h).map (.of_forall fun _ h => h.2)⟩

end

/-! ## The supported spaces -/

section

theorem support_in {ι E : Type*} [Zero E] {f : ι → E} {A : Set ι} :
    support f ⊆ A ↔ ∀ x, x ∉ A → f x = 0 :=
  support_subset_iff.trans (forall_congr' fun _ => not_imp_comm)

private theorem closed_support {ι E : Type*} [TopologicalSpace E] [T2Space E] [Zero E]
    (A : Set ι) : IsClosed {f : ι → E | support f ⊆ A} := by
  simp only [support_in, ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_eq (continuous_apply _) continuous_const

end

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

section

variable {p s : ℕ} {z : Circle} {A : Set (V 4)}
local notation "H" => hLoc (n := 4) (E := E)

private abbrev bare (A : Set (V 4)) (s : ℕ) : Gauge (V 4 → E) :=
  (H s).pullOn (fun f => support f ⊆ A) id

private abbrev bares (A : Set (V 4)) (s : ℕ) : Gauge (Fin 2 → V 4 → E) :=
  (rack (fun _ => H s)).pullOn (fun f => ∀ i, support (f i) ⊆ A) id

private theorem bare_valid : (bare (E := E) A s).Valid :=
  restrict_valid (loc_valid _) (by simp)
    (fun _ _ h k => (support_add ..).trans (union_subset h k))
    (fun c _ h => (support_smul_subset_right (fun _ => c) _).trans h)

private theorem bares_valid : (bares (E := E) A s).Valid :=
  restrict_valid (rack_valid (fun _ => loc_valid _)) (by simp)
    (fun _ _ h k i => (support_add ..).trans (union_subset (h i) (k i)))
    (fun c _ h i => (support_smul_subset_right (fun _ => c) _).trans (h i))

theorem room_valid : (room (E := E) p A s).Valid :=
  restrict_valid (P := Echo p) bare_valid (fun _ => rfl)
    (fun _ _ h k x => congrArg₂ (· + ·) (h x) (k x)) (fun c _ h x => congrArg (c • ·) (h x))

theorem rooms_valid : (rooms (E := E) p z A s).Valid :=
  restrict_valid (P := LoopTwist p z) bares_valid .zero
    (fun _ _ => LoopTwist.add) (fun c _ h => h.smul c)

theorem room_sep : (room (E := E) p A s).Separated :=
  fun _ h => loc_separated _ h.2.2

theorem rooms_sep : (rooms (E := E) p z A s).Separated :=
  fun _ h => funext (fun i => loc_separated _ (h.2.2 i))

theorem room_mem {f : V 4 → E} :
    (room p A s).mem f ↔ Echo p f ∧ support f ⊆ A ∧ (H s).mem f :=
  ⟨fun ⟨r, h, g, k⟩ => ⟨h, g, r, k⟩, fun ⟨h, g, r, k⟩ => ⟨r, h, g, k⟩⟩

theorem rooms_mem {f : Fin 2 → V 4 → E} :
    (rooms p z A s).mem f ↔
      LoopTwist p z f ∧ (∀ i, support (f i) ⊆ A) ∧ ∀ i, (H s).mem (f i) := by
  rw [← rack_mem (fun _ => loc_valid _)]
  exact ⟨fun ⟨r, h, g, k⟩ => ⟨h, g, r, k⟩, fun ⟨h, g, r, k⟩ => ⟨r, h, g, k⟩⟩

variable {t : ℕ} {r : ℝ}

theorem room_mono (hs : t ≤ s) {f : V 4 → E} (h : room p A s f r) : room p A t f r :=
  ⟨h.1, h.2.1, LocBall.of_le h.2.2 (by exact_mod_cast hs)⟩

theorem rooms_mono (hs : t ≤ s) {f : Fin 2 → V 4 → E} (h : rooms p z A s f r) :
    rooms p z A t f r :=
  ⟨h.1, h.2.1, fun i => LocBall.of_le (h.2.2 i) (by exact_mod_cast hs)⟩

variable [FiniteDimensional ℝ E]

theorem hLoc_snug (hs : 4 ≤ s) : Snug (H s) :=
  ⟨loc_valid _, loc_separated _, loc_isCompact (by
    have : (4 : ℝ) ≤ s := by exact_mod_cast hs
    exact lt_of_lt_of_le (by norm_num) this)⟩

theorem room_snug (hs : 4 ≤ s) : Snug (room (E := E) p A s) := by
  have hb : Snug (bare (E := E) A s) :=
    (hLoc_snug hs).restrict bare_valid (closed_support _)
  refine hb.restrict (P := Echo p) room_valid ?_
  simp only [Echo, ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_eq (continuous_apply _) (continuous_apply _)

theorem rooms_snug (hs : 4 ≤ s) : Snug (rooms (E := E) p z A s) := by
  have ha (i : Fin 2) : Continuous (fun f : Fin 2 → V 4 → E => f i) := continuous_apply _
  have hb : Snug (bares (E := E) A s) := by
    refine (rack_snug fun _ => hLoc_snug hs).restrict bares_valid ?_
    rw [ofPred_forall]
    exact isClosed_iInter fun i => (closed_support A).preimage (ha i)
  refine hb.restrict (P := LoopTwist p z) rooms_valid ?_
  simp only [LoopTwist, Twisted, cscale_apply, ofPred_forall]
  refine isClosed_iInter fun i => isClosed_eq (continuous_pi fun x => by
    simp only [scroll_apply]
    exact (continuous_apply _).comp (ha i)) ?_
  exact continuous_finsetSum _ (fun j _ => (ha j).const_smul (cscaleMat z i j))

theorem room_gate (hs : 4 ≤ t) (hst : t ≤ s) : Gate (room (E := E) p A s) (room p A t) :=
  (room_snug (hs.trans hst)).gate (room_snug hs) (fun _ _ => room_mono hst)

theorem rooms_gate (hs : 4 ≤ t) (hst : t ≤ s) :
    Gate (rooms (E := E) p z A s) (rooms p z A t) :=
  (rooms_snug (hs.trans hst)).gate (rooms_snug hs) (fun _ _ => rooms_mono hst)

end

/-! ## Asymptotic estimates -/

variable {p s : Hy ℕ} {z : Hy Circle} {A : Hy (Set (V 4))}

theorem room_evValid : EvValid (room (E := E) p A s) :=
  Ev.of_forall room_valid

theorem rooms_evValid : EvValid (rooms (E := E) p z A s) :=
  Ev.of_forall rooms_valid

variable {R : Hy ℝ → Hy ℝ → Prop} {a : Hy ℝ}

theorem room_gbound {f : Hy (V 4 → E)} :
    GBound R (room p A s) f a ↔ Ev (Echo p f) ∧ Ev (support f ⊆ A) ∧ GBound R (hLoc s) f a :=
  (gbound_restrict (p := bare A s) (s := Echo p)).trans
    (and_congr_right fun _ => gbound_restrict)

theorem rooms_gbound {B : Budget} [GRel R B] {f : Hy (Fin 2 → V 4 → E)} :
    GBound R (rooms p z A s) f a ↔ Ev (LoopTwist p z f) ∧
      Ev (∀ i, support (f i) ⊆ A) ∧ ∀ i : Fin 2, GBound R (hLoc s) (f i) a := by
  rw [← rack_gbound (fun _ => Ev.of_forall (loc_valid _))]
  exact (gbound_restrict (p := bares A s) (s := LoopTwist p z)).trans
    (and_congr_right fun _ => gbound_restrict)

/-! ## Twist one -/

theorem rooms_one (p : ℕ) (A : Set (V 4)) (s : ℕ) :
    rooms (E := E) p 1 A s = rack (fun _ => room p A s) := by
  refine Gauge.ext fun x r => ?_
  have h : LoopTwist p 1 x ↔ ∀ i, Echo p (x i) := by
    simp only [LoopTwist, Twisted, Circle.coe_one, cscale_one, ← loops_field, Loops]
  exact ⟨fun g i => ⟨h.mp g.1 i, g.2.1 i, g.2.2 i⟩, fun g =>
    ⟨h.mpr (fun i => (g i).1), (fun i => (g i).2.1), fun i => (g i).2.2⟩⟩

theorem rooms_one_gbound {B : Budget} [GRel R B] {f : Hy (Fin 2 → V 4 → E)} :
    GBound R (rooms p 1 A s) f a ↔ ∀ i : Fin 2, GBound R (room p A s) (f i) a := by
  simp only [rooms_one]
  exact rack_gbound (fun _ => room_evValid)

end PRS.Outward.Exact
end

namespace Ultra.GBound

open PRS.Outward.Exact Set Filter Function Render Cyl
open scoped FastInstances Render.ModuleShortcut

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {p : Hy ℕ} {z : Hy Circle} {S T : Hy (Set (V 4))} {s t : ℕ} {a : Hy ℝ}
variable {f : Hy (V 4 → E)} {g : Hy (Fin 2 → V 4 → E)}
variable {R : Hy ℝ → Hy ℝ → Prop}

theorem room_loc (h : GBound R (room p S s) f a) : GBound R (hLoc s) f a :=
  (room_gbound.mp h).2.2

theorem room_lower (h : GBound R (room p S s) f a) (ht : t ≤ s) :
    GBound R (room p S t) f a :=
  h.map (.of_forall fun _ => room_mono ht)

theorem rooms_lower (h : GBound R (rooms p z S s) g a) (ht : t ≤ s) :
    GBound R (rooms p z S t) g a :=
  h.map (.of_forall fun _ => rooms_mono ht)

theorem room_widen (h : GBound R (room p S s) f a) (ht : Ev (S ⊆ T)) :
    GBound R (room p T s) f a :=
  h.map (ht.mono fun ht _ h => ⟨h.1, h.2.1.trans ht, h.2.2⟩)

theorem rooms_widen (h : GBound R (rooms p z S s) g a) (ht : Ev (S ⊆ T)) :
    GBound R (rooms p z T s) g a :=
  h.map (ht.mono fun ht _ h => ⟨h.1, fun i => (h.2.1 i).trans ht, h.2.2⟩)

end

/-! ## Multiplication in rooms -/

section
open scoped FilterAll

variable {E F G : Type}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable [NormedAddCommGroup G] [NormedSpace ℝ G]

private theorem tw_mul {p : ℕ} {z : Circle} {f : V 4 → E} {g : Fin 2 → V 4 → F}
    (hf : Echo p f) (hg : LoopTwist p z g) (M : E →L[ℝ] F →L[ℝ] G) :
    LoopTwist p z (fun i x => M (f x) (g i x)) := by
  intro i
  funext x
  change M (f (dy p x)) (scroll p (g i) x) = _
  simp only [hf x, hg.eq, cscale_apply, Finset.sum_apply, Pi.smul_apply, map_sum, map_smul]

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]
variable [DilationAPI] [Micro.TorBoxAPI]
variable {B : Budget} {R : Hy ℝ → Hy ℝ → Prop} [GRel R B]
variable {p : Hy ℕ} {z : Hy Circle} {S T U : Hy (Set (V 4))} {s : ℕ}
variable {a b : Hy ℝ} {f : Hy (V 4 → E)}

theorem rooms_bilin {g : Hy (Fin 2 → V 4 → F)}
    (hf : f ≲g[B, room p S s] a) (hg : GBound R (rooms p z T s) g b)
    (hs : 4 ≤ s) (h : Ev (S ∩ T ⊆ U)) (M : E →L[ℝ] F →L[ℝ] G) :
    GBound R (rooms p z U s) (fun i x => M (f x) (g i x)) (a * b) := by
  obtain ⟨h1, h2, h3⟩ := room_gbound.mp hf
  obtain ⟨g1, g2, g3⟩ := rooms_gbound.mp hg
  refine rooms_gbound.mpr ⟨filter_all _ => tw_mul ¡h1 ¡g1 M, ?_, fun i => ?_⟩
  · filter_upwards [h2, g2, h] with _ h2 g2 h i
    rw [support_subset_iff]
    intro x hx
    refine h ⟨h2 ?_, g2 i ?_⟩ <;>
      rw [mem_support] <;> intro he <;> simp [he] at hx
  · have hs' : Micro.SobProd 4 s s s :=
      .inl ⟨by positivity, le_rfl, le_rfl, by
        rw [add_sub_cancel_right]
        exact lt_of_lt_of_le (by norm_num) (show (4 : ℝ) ≤ s by exact_mod_cast hs)⟩
    simpa only [ContinuousLinearMap.flip_apply, mul_comm] using
      (g3 i).loc_bilin h3 M.flip hs'

theorem room_bilin {g : Hy (V 4 → F)}
    (hf : f ≲g[B, room p S s] a) (hg : GBound R (room p T s) g b)
    (hs : 4 ≤ s) (h : Ev (S ∩ T ⊆ U)) (M : E →L[ℝ] F →L[ℝ] G) :
    GBound R (room p U s) (fun x => M (f x) (g x)) (a * b) := by
  have hg' : GBound R (rooms p 1 T s) (fun _ => g) b :=
    rooms_one_gbound.mpr fun _ => hg
  exact rooms_one_gbound.mp (hf.rooms_bilin hg' hs h M) 0

end

end Ultra.GBound

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
