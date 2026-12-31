module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Handle
public import OAI.NumberTheory.Langlands.BlochKato.TP.TowerGauge
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Altitude

/-!
Mass filtration on node tails via window evaluation kernels. Finest
filtration in the vertical argument. At baseline D it induces some
depth in excess; 'fog level t' = kernel at the window of mass t (duration
t/log p at the standard p-clock).

The filtration on rationalized tails satisfies Depth at any positive
sampling step. This will let us do both movement by (constant) gain
and solving by power series.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Tower

open FIN Function
variable {R : Type} [Ring R] {X Y Z : Tower R} {p : ℕ}

lemma vanish_L (a : X ⟶t Y) (h : ∀ n x, a.f n x = 0) (x : X.L p) :
    a.L p x = 0 := by
  obtain rfl : a=0 := by ext; exact h ..
  rw [Hom.zero_L]; rfl

lemma vanish_on_L (a : X ⟶t Y) (b : X ⟶t Z)
    (h : ∀ n x, a.f n x = 0 → b.f n x = 0)
    {x : X.L p} (hx : a.L p x = 0) : b.L p x = 0 := by
  obtain ⟨y,rfl⟩ := (a.L_ker_exact p x).mp hx
  rw [←LinearMap.comp_apply, ←Hom.comp_L]
  exact vanish_L (b.comp a.ker.incl) (fun n z => h n z.1 z.2) y


lemma lift_kernel_L (a : X ⟶t Y) (b : Y ⟶t Z)
    (ha : ∀ n, Injective (a.f n))
    (h : ∀ n x, b.f n x = 0 → x ∈ LinearMap.range (a.f n))
    {x : Y.L p} (hx : b.L p x = 0) : x ∈ LinearMap.range (a.L p) := by
  obtain ⟨k,y,rfl,e⟩ := Ob.ker_Lmap p x hx
  obtain ⟨z,rfl⟩ := (a.mem_range_lim ha y).mpr
    (fun n => h n _ ((congrArg (Z.π n) e).trans (map_zero _)))
  exact ⟨_, a.L_frac p k z⟩

lemma kernel_depth_L (xs : X.Flat p) {U : ℕ → Tower R} (f : ∀ i, X ⟶t U i)
    (hu : ∀ i, (U i).Budget p)
    (anti : ∀ n, Antitone (fun i => LinearMap.ker ((f i).f n)))
    (sep : ∀ n x, (∀ i, (f i).f n x = 0) → x = 0)
    (glue : ∀ n (y : ℕ → X.X n),
      (∀ i, (f i).f n (y (i+1) - y i) = 0) →
      ∃ x, ∀ i, (f i).f n (x - y i) = 0) :
    (X.gauge p).Depth (fun i => LinearMap.ker ((f i).L p)) := by
  simp_rw [fun i => ((f i).L_ker_exact p).linearMap_ker_eq]
  apply depth_L _ xs.budget (fun i => (f i).ker_budget xs (hu i))
    (fun i => (f i).ker.incl_injective)

  all_goals simp_rw [← fun i n => ((f i).ker_exact n).linearMap_ker_eq]
  · exact anti
  · exact sep
  · exact glue

end OAI.NumberTheory.Langlands.BlochKato.TP.Tower

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN

open Function Studio Local CMP
open scoped Tower

/- Gluing on windows in each layer -/

private theorem cap_sep_glue {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D]
    [IsOrderedAddMonoid D] (F : Fabric R D) (S : List (ℝ →+o D))
    (K : Set D) (d : D)
    (t : ℕ → ℝ) (ht : ∀ i, 0 ≤ t i)
    (mt : Monotone t) (co : ∀ r, ∃ i, r ≤ t i) (n : ℤ) :
    let f := fun i => (F.capEval S K d (t i) (ht i)).cycles n
    (∀ x, (∀ i, f i x = 0) → x = 0) ∧
    (∀ y : ℕ → _, (∀ i, f i (y (i+1)-y i) = 0) →
      ∃ x, ∀ i, f i (x-y i) = 0) := by
  intro f
  let π := F.capEval S K d
  constructor
  · intro x h
    apply Subtype.ext
    apply F.cap_ext
    intro r hr
    obtain ⟨i,hi⟩ := co r
    rw [← F.capEval_short S K d hr hi, ← F.capEval_short S K d hr hi (0 : (F.cap S K d).cycles n)]
    exact congrArg _ (congrArg Subtype.val ((h i).trans (map_zero (f i)).symm))
  intro y h

  have pair (r) (hr : 0 ≤ r) (i j) (hi : r ≤ t i) (hj : r ≤ t j) :
      (π r hr).f (y i) = (π r hr).f (y j) := by
    have seq (k l) (hk : r ≤ t k) (e : k ≤ l) :
        (π r hr).f (y k) = (π r hr).f (y l) := by
      induction l, e using Nat.le_induction with
      | base => rfl
      | succ l el ih =>
        refine ih.trans ?_
        unfold π
        rw [← F.capEval_short S K d hr (hk.trans (mt el)),
            ← F.capEval_short S K d hr (hk.trans (mt el)) (y (l+1))]
        have h' := h l
        rw [map_sub, sub_eq_zero] at h'
        exact congrArg _ (congrArg Subtype.val h'.symm)
    rcases le_total i j with e|e
    · exact seq _ _ hi e
    · exact (seq _ _ hj e).symm
  choose k hk using co
  let x := F.capMk S K d (fun r hr => (π r hr).f (y (k r)))
    (fun {r s} hr e => (F.capEval_short _ _ _ _ e _).trans
      (pair r hr _ _ (e.trans (hk s)) (hk r)))
  have eva (r) (hr : 0 ≤ r) : (F.capEval S K d r hr).f x =
      (F.capEval S K d r hr).f (y (k r)) := rfl
  have xc : x ∈ (F.cap S K d).cycles n := by
    rw [DC.mem_cycles]
    constructor
    · apply F.cap_ext
      intro r hr
      rw [← DC.Hom.p_f, eva, DC.Hom.p_f, (DC.mem_cycles.mp (y (k r)).2).1]

    · apply F.cap_ext
      intro r hr
      rw [← DC.Hom.d_f, eva, DC.Hom.d_f, (DC.mem_cycles.mp (y (k r)).2).2]
  refine ⟨⟨x,xc⟩, fun i => ?_⟩
  rw [map_sub, sub_eq_zero]
  exact Subtype.ext ((eva _ _).trans (pair _ _ _ i (hk _) le_rfl))


def duration (u : Tuner) (t : ℝ) : ℝ := max 0 (t/u.gain)

lemma dnonneg (u t) : 0 ≤ duration u t := le_max_left ..

lemma dmono (u : Tuner) : Monotone (duration u) := fun _ _ i =>
  max_le_max le_rfl (div_le_div_of_nonneg_right i u.pos.le)

lemma dur (u : Tuner) {t} (ht : 0 ≤ t) : duration u t = t/u.gain :=
  max_eq_right (div_nonneg ht u.pos.le)

lemma mass (u : Tuner) {t} (ht : 0 ≤ t) : duration u t * u.gain = t := by
  rw [dur u ht, div_mul_cancel₀ _ u.pos.ne']

variable {K R : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K] [Ring R]
namespace Node

variable (N : Node K R) (p : ℕ) (d : Holes) (u : Tuner) (x : ℕ)

abbrev look (t : ℝ) := (N.window d u x (duration u t) (dnonneg u t)).cycles 0

def fog (t : ℝ) : Submodule R ((N.Tail d u x).L p) :=
  LinearMap.ker ((N.look d u x t).L p)

lemma look_anti (m) : Antitone (fun t => LinearMap.ker ((N.look d u x t).f m)) := by
  intro s t i z h
  apply LinearMap.mem_ker.mpr
  apply Subtype.ext
  exact ((N.W.F m).capEval_short [u.trig K x] N.cuts (N.twist d)
      (dnonneg u s) (dmono u i) z.1).symm.trans
    ((congrArg _ (congrArg Subtype.val (LinearMap.mem_ker.mp h))).trans (map_zero _))


lemma fog_anti : Antitone (N.fog p d u x) := by
  intro s t i z h
  exact Tower.vanish_on_L (N.look d u x t) (N.look d u x s)
    (fun m _ hm => N.look_anti d u x m i hm) h

namespace Handle
variable {N p x} {T} (h : N.Handle p T)

include h

lemma fog_depth (hx : x ∈ T) {D : ℝ} (hD : 0 < D) :
    ((N.Tail d u x).gauge p).Depth (altimeter (N.fog p d u x) D) := by
  let w := fun i : ℕ => i*D
  have wm : Monotone w := fun _ _ e =>
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr e) hD.le
  let t (i) := duration u (w i)
  have co (s : ℝ) : ∃ i, s ≤ t i := by
    obtain ⟨i,hi⟩ := exists_nat_ge (s*u.gain/D)
    exact ⟨i, ((le_div_iff₀ u.pos).mpr ((div_le_iff₀ hD).mp hi)).trans (le_max_right _ _)⟩
  have sg (m) := cap_sep_glue (N.W.F m) [u.trig K x] N.cuts (N.twist d)
    t (fun _ => dnonneg ..) ((dmono u).comp wm) co 0
  exact Tower.kernel_depth_L (h.tail_flat d u hx) (fun i => N.look d u x (w i))
    (fun _ => (h.window_cycles_flat d u hx (dnonneg ..)).budget)
    (fun m => (N.look_anti d u x m).comp_monotone wm)
    (fun m => (sg m).1) (fun m => (sg m).2)


lemma fog_eq_up {d e} (he : e ≤ d) {t : ℝ} (eq : d u.v - e u.v = t) :
    N.fog p e u N.x t = LinearMap.range (((N.up he).tail u N.x).L p) :=
  (Tower.Hom.L_left_exact p _ (N.look e u N.x t) (h.tail_inj he u) (fun m =>
    (h.cap_short he u m (dnonneg u t)
      (eq.trans (mass u (eq ▸ sub_nonneg.mpr (he _))).symm)).exact_cycles 0)).linearMap_ker_eq

end Handle

lemma fog_zero : N.fog p d u x 0 = ⊤ := by
  have mem : 0 ∈ N.panes u x (duration u 0) := by
    simp [panes, Local.panes, duration]
  apply top_unique
  intro v _
  apply LinearMap.mem_ker.mpr
  refine Tower.vanish_L _ (fun m z => Subtype.ext ?_) v
  generalize (((N.look d u x 0).f m z)).val = y
  have e := ((N.W.F m).guard_mem mem le_rfl).zero le_rfl (add_zero _).le y
  rw [Fabric.up_self] at e
  exact e

end Node

lemma Beam.fog {N M : Node K R} {d e} (a : Beam N d M e)
    {p u x t} {v} (h : v ∈ N.fog p d u x t) :
    (a.tail u x).L p v ∈ M.fog p e u x t := by
  apply LinearMap.mem_ker.mpr
  rw [←LinearMap.comp_apply, ←Tower.Hom.comp_L]
  refine Tower.vanish_on_L (N.look d u x t) _ (fun m z hz => ?_) h

  have hz' := hz.trans (map_zero ((N.look d u x t).f m)).symm
  have w := a.window u x _ (dnonneg u t) m (x := z.1) (y := 0) (congrArg Subtype.val hz')
  rw [map_zero, map_zero] at w
  exact Subtype.ext w

end OAI.NumberTheory.Langlands.BlochKato.TP.FIN
