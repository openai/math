module
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Probe.Mixed
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Probe.Gaussian

/-!
# Periodizing pairwise corrections

We first solve on a relative echo shift; sum over shifts, supported on the
first sheet. The second summation periodizes that response just like a single.
-/

set_option autoImplicit false
@[expose] public section
noncomputable section

open scoped Extensions.Matrix SmoothBranching.Ultra.Grow SmoothBranching.Ultra.Plateau.Tac
open SmoothBranching SmoothBranching.Rig

open SmoothBranching.Ultra SmoothBranching.Bichar SmoothBranching.Cyl SmoothBranching.EAlg SmoothBranching.Render SmoothBranching.WJ SmoothBranching.Rig.Zoom Filter
open Matrix
open scoped Matrix.Norms.Elementwise ContDiff Topology ComplexConjugate
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

sb_fix_matrix

open Carrier
abbrev PhaseFun := V 4 → ℂ

/-- No other echo visible here. -/
def solo (p : ℕ) (u : CField) (x : V 4) : Prop :=
  ∀ i : ℤ, i ≠ 0 → dy (i * p) x ∉ tsupport u

section
variable [Zoom] [Depth]

structure Note (g : Hy Fabric) (α : Hy ℝ) (φ : Hy PhaseFun) (u : Hy CField)
    : Prop extends SheetSpec g α φ u where
  shelf : Shelf u

structure Played (p : Hy ℕ) (w : Hy CField) : Prop where
  echo : Ev (Echo p w)
  zero : Ev (w 0 = 0)
  jet {x : Hy (V 4)} : Ev (x ∈ X) → Grade r 1 w x

structure Single (g : Hy Fabric) (α : Hy ℝ) (p : Hy ℕ) (u : Hy CField) : Prop
    extends Played p u where
  residual {x : Hy (V 4)} : Ev (x ∈ region α) → TinyJet (gravC g u) x

structure Double (g : Hy Fabric) (α : Hy ℝ) (p : Hy ℕ) (u v w : Hy CField) : Prop
    extends Played p w where
  residual {x : Hy (V 4)} : Ev (x ∈ region α) → TinyJet (mixed g u v w) x

/-- Exports both a local pair field and its periodized counterpart. -/
structure Harmony (g : Hy Fabric) (α : Hy ℝ) (p : Hy ℕ) (φ ψ : Hy PhaseFun)
    (u v w w' : Hy CField) : Prop where
  localPair : Pair.Good (duo g φ ψ u v) α w
  periodic : Double g α p (replay p u) (replay p v) w'
  agrees : Ev (∀ x ∈ X, solo p u x → solo p v x → w' =ᶠ[𝓝 x] w)

def Clear (g : Hy Fabric) (p : Hy ℕ) (φ ψ : Hy PhaseFun) (u v : Hy CField) : Prop :=
  ∀ (i : Hy ℤ) (x : Hy (V 4)), Ev (x ∈ tsupport u) → Ev (dy (i * p) x ∈ tsupport v) →
    1 ≲[subp] ‖denominator g φ (scroll (i * p) ψ) x‖

end

/-! ## Mixed additivity and covariance -/

section
variable {p : ℕ} {x : V 4} {g : Fabric} {u v : CField}

lemma gravC_sheet (hg : Echo p g) (u : CField) (i : ℤ) :
    gravC g (scroll (i * p) u) = scroll (i * p) (gravC g u) := by
  funext x
  change packC (gravLin g (scroll (i * p) (red u)) x, gravLin g (scroll (i * p) (blue u)) x) = _
  rw [gravLin_sheet hg, gravLin_sheet hg]; rfl

lemma hess_sheet (hg : Echo p g) (u v : Fabric) (i : ℤ) :
    gravHess g (scroll (i * p) u) (scroll (i * p) v) = scroll (i * p) (gravHess g u v) := by
  conv => lhs; rw [← echo_scroll hg i]
  funext x; simp only [gravHess, rj2_scroll, scroll_apply, puncture, Set.indicator,
    Set.mem_compl_iff, Set.mem_singleton_iff, dy_eq_zero]

lemma stress_sheet (hg : Echo p g) (u v : CField) (i : ℤ) :
    stress g (scroll (i * p) u) (scroll (i * p) v) = scroll (i * p) (stress g u v) := by
  have a (j : ℤ) u : red (scroll j u) = scroll j (red u) := rfl
  have b (j : ℤ) u : blue (scroll j u) = scroll j (blue u) := rfl
  funext x; simp only [stress, a, b, hess_sheet hg]; rfl

lemma cd_red {k} (h : IsCd k u) : IsCd k (red u) := h.post realPart.map_zero fun _ _ =>
    (realPart (ι := Fin 10)).contDiff.contDiffAt
lemma cd_blue {k} (h : IsCd k u) : IsCd k (blue u) := h.post imagPart.map_zero fun _ _ =>
    (imagPart (ι := Fin 10)).contDiff.contDiffAt

variable {ι : Type} {s : Finset ι}

lemma red_sum (w : ι → CField) : red (∑ i ∈ s, w i) = ∑ i ∈ s, red (w i) := by
  funext x; simp [red]
lemma blue_sum (w : ι → CField) : blue (∑ i ∈ s, w i) = ∑ i ∈ s, blue (w i) := by
  funext x; simp [blue]

lemma gravC_eq (g : Fabric) (u : CField) (x) : gravC g u x =
    packC (gravLin g (red u) x, gravLin g (blue u) x) := rfl

variable (g)

lemma gravC_sum {w : ι → CField} (h : ∀ i ∈ s, IsCd 2 (w i)) :
    gravC g (∑ i ∈ s, w i) = ∑ i ∈ s, gravC g (w i) := by
  funext x
  simp only [Finset.sum_apply, gravC_eq, red_sum, blue_sum,
    linear_sum (gravLin_linear g) (fun i hi => cd_red (h i hi)),
    linear_sum (gravLin_linear g) (fun i hi => cd_blue (h i hi)), ← map_sum]
  congr 1; apply Prod.ext <;> simp [Prod.fst_sum, Prod.snd_sum]

lemma hess_sum_left {w : ι → Fabric} (h : ∀ i ∈ s, IsCd 2 (w i)) (v) :
    gravHess g (∑ i ∈ s, w i) v = ∑ i ∈ s, gravHess g (w i) v := by
  funext x; by_cases e : x = 0
  · simp [e, gravHess]
  simp [gravHess, puncture_eq _ e, linear_sum rj2_linear h]

lemma hess_sum_right {w : ι → Fabric} (h : ∀ i ∈ s, IsCd 2 (w i)) (v) :
    gravHess g v (∑ i ∈ s, w i) = ∑ i ∈ s, gravHess g v (w i) := by
  funext x; by_cases e : x = 0
  · simp [e, gravHess]
  simp [gravHess, puncture_eq _ e, linear_sum rj2_linear h]

lemma stress_sum_left {w : ι → CField} (h : ∀ i ∈ s, IsCd 2 (w i)) (v) :
    stress g (∑ i ∈ s, w i) v = ∑ i ∈ s, stress g (w i) v := by
  funext x; simp only [Finset.sum_apply, stress, red_sum, blue_sum,
    hess_sum_left g (fun i hi => cd_red (h i hi)),
    hess_sum_left g (fun i hi => cd_blue (h i hi)), ← map_sum]
  congr 1; apply Prod.ext <;> simp [Prod.fst_sum, Prod.snd_sum,
    Finset.sum_sub_distrib, Finset.sum_add_distrib]

lemma mixed_sum_left {u w : ι → CField} (h : ∀ i ∈ s, IsCd 2 (u i))
    (k : ∀ i ∈ s, IsCd 2 (w i)) (v) :
    mixed g (∑ i ∈ s, u i) v (∑ i ∈ s, w i) = ∑ i ∈ s, mixed g (u i) v (w i) := by
  rw [mixed, stress_sum_left g h, gravC_sum g k, ← Finset.sum_add_distrib]; rfl

lemma stress_sum_right {w : ι → CField} (h : ∀ i ∈ s, IsCd 2 (w i)) (v) :
    stress g v (∑ i ∈ s, w i) = ∑ i ∈ s, stress g v (w i) := by
  funext x; simp only [Finset.sum_apply, stress, red_sum, blue_sum,
    hess_sum_right g (fun i hi => cd_red (h i hi)),
    hess_sum_right g (fun i hi => cd_blue (h i hi)), ← map_sum]
  congr 1; apply Prod.ext <;> simp [Prod.fst_sum, Prod.snd_sum,
    Finset.sum_sub_distrib, Finset.sum_add_distrib]

lemma mixed_sum_right {u w : ι → CField} (h : ∀ i ∈ s, IsCd 2 (u i))
    (k : ∀ i ∈ s, IsCd 2 (w i)) (v) :
    mixed g v (∑ i ∈ s, u i) (∑ i ∈ s, w i) = ∑ i ∈ s, mixed g v (u i) (w i) := by
  rw [mixed, stress_sum_right g h, gravC_sum g k, ← Finset.sum_add_distrib]; rfl

variable {g} {w : CField} {t : Finset ℤ}

lemma mixed_sheet (hg : Echo p g) (hv : Echo p v) (u w) (i : ℤ) :
    mixed g (scroll (i * p) u) v (scroll (i * p) w) = scroll (i * p) (mixed g u v w) := by
  conv => lhs; rw [← echo_scroll hv i]
  rw [mixed, stress_sheet hg, gravC_sheet hg]; rfl

lemma CoverAt.mixed_left (hg : Echo p g) (hv : Echo p v) (a : IsCd 2 u) (b : IsCd 2 w)
    (s : tsupport w ⊆ tsupport u) (h : CoverAt p u x t) :
    mixed g (replay p u) v (replay p w) =ᶠ[𝓝 x] ∑ i ∈ t, scroll (i * p) (mixed g u v w) := by
  have k : CoverAt p w x t := h.mono fun _ e i m => e i (s m)
  simp_rw [← mixed_sheet hg hv, ← mixed_sum_left g (fun i _ => cd_scroll a (i * p))
    (fun i _ => cd_scroll b (i * p))]
  filter_upwards [h.germ.eventually_nhds,
    k.germ.eventually_nhds] with y h k using mixed_congr h .rfl k

lemma CoverAt.gravC_germ (hg : Echo p g) (a : IsCd 2 u) (h : CoverAt p u x t) :
    gravC g (replay p u) =ᶠ[𝓝 x] ∑ i ∈ t, scroll (i * p) (gravC g u) := by
  simp_rw [← gravC_sheet hg, ← gravC_sum g (fun i _ => cd_scroll a (i * p))]
  exact h.germ.eventually_nhds.mono fun _ e => gravC_congr g e

lemma mixed_right {w : ℤ → CField}
    (a : IsCd 2 v) (b : ∀ i ∈ t, IsCd 2 (w i))
    (h : x ∈ tsupport u → CoverAt p v x t) :
    mixed g u (replay p v) (∑ i ∈ t, w i) =ᶠ[𝓝 x] ∑ i ∈ t, mixed g u (scroll (i * p) v) (w i) := by
  rw [← mixed_sum_right g (fun i _ => cd_scroll a (i * p)) b]
  by_cases e : x ∈ tsupport u
  · exact (h e).germ.eventually_nhds.mono fun _ k => mixed_congr .rfl k .rfl
  filter_upwards [(notMem_tsupport_iff_eventuallyEq.mp e).eventually_nhds] with y e
  have z (v) : stress g u v y = 0 := by rw [stress_congr e .rfl, (stress_zero ..).2]; rfl
  simp only [mixed, Pi.add_apply, z]

lemma scroll_mem {j} (h : x ∈ tsupport (scroll j u)) : dy j x ∈ tsupport u := by
  by_contra m
  apply notMem_tsupport_iff_eventuallyEq.mpr _ h
  exact (contDiff_dy (m := 0) j).continuous.continuousAt.eventually
    (notMem_tsupport_iff_eventuallyEq.mp m)

lemma pickup {w : ℤ → CField}
    (s : ∀ i ∈ t, tsupport (w i) ⊆ tsupport (scroll (i * p) v))
    (z : 0 ∈ t) (h : solo p v x) :
    (∑ i ∈ t, w i) =ᶠ[𝓝 x] w 0 := by
  have k : ∀ᶠ y in 𝓝 x, ∀ i ∈ t, i ≠ 0 → w i y = 0 := by
    rw [eventually_all_finset]; intro i m
    rw [eventually_imp_distrib_left]
    exact fun e => notMem_tsupport_iff_eventuallyEq.mp fun k => h i e (scroll_mem (s i m k))
  filter_upwards [k] with y k
  rw [Finset.sum_apply]; exact Finset.sum_eq_single_of_mem 0 z k

lemma fsupp {w : ι → CField} (h : ∀ i ∈ s, tsupport (w i) ⊆ tsupport u) :
    tsupport (∑ i ∈ s, w i) ⊆ tsupport u := by
  apply closure_minimal _ (isClosed_tsupport u)
  intro x hx; by_contra m
  apply hx
  rw [Finset.sum_apply]
  exact Finset.sum_eq_zero fun i k => image_eq_zero_of_notMem_tsupport fun e => m (h i k e)

end

/-! ## Periodic estimates -/

section
variable [Zoom] [Depth] {g : Hy Fabric} {p : Hy ℕ} {α : Hy ℝ} {φ ψ : Hy PhaseFun}
  {u v w : Hy CField}

lemma SheetSpec.shifted (h : SheetSpec g α φ u) (hg : Ev (Echo p g)) (i : Hy ℤ) :
    SheetSpec g α (scroll (i * p) φ) (scroll (i * p) u) where
  mem := h.mem.mono fun m _ k => (dy_eq_zero _).not.mp (m (scroll_mem k))
  phase hx := (h.phase (hx.mono scroll_mem)).scroll
  profile hx := (h.profile (hx.mono scroll_mem)).scroll
  jet hx := (h.jet (hx.mono ((dy_eq_zero _).not.mpr ·))).scroll
  residual hx := ((h.residual (hx.mono fun k => region_dy k _)).scroll).congr
    (hg.mono fun e => EventuallyEq.of_eq (gravC_sheet e _ _))

structure Stem (w : Hy CField) : Prop where
  mem : Ev (tsupport w ⊆ X)
  jet {x : Hy (V 4)} : Ev (x ∈ X) → Grade r 1 w x

lemma Note.stem (h : Note g α φ u) : Stem u := ⟨h.mem, h.jet⟩

lemma Stem.zero (h : Stem w) : Ev (w 0 = 0) :=
  h.mem.mono fun m => image_eq_zero_of_notMem_tsupport fun k => m k rfl

lemma Stem.played (h : Stem w) (s : Shelf w) (hp : Ev (0 < p)) : Played p (replay p w) :=
  ⟨.of_forall (echo_replay _ _), h.zero.mono replay_zero,
    fun hx => s.grade hp hx fun _ => h.jet (hx.mono ((dy_eq_zero _).not.mpr ·))⟩

variable [Early] [Slow]

lemma playable (h : Ev (w 0 = 0)) (m : ∀ x : Hy (V 4), Ev (x ∈ X) → Grade r 1 w x)
    (n : ℕ) : Ev (IsCd n w) := by
  have k : Ev (∀ x ∈ X, ContDiffAt ℝ n w x) := ev_forall.mpr fun x => ev_imp.mpr fun hx =>
    (m x hx).cd (.r_small hx) n
  exact (h.and k).mono fun z => ⟨z.1, z.2 _⟩

lemma Played.cd (h : Played p w) (n : ℕ) : Ev (IsCd n w) := playable h.zero (fun _ => h.jet) n

lemma Stem.cd (h : Stem w) : Ev (IsCd 2 w) := playable h.zero (fun _ => h.jet) 2

lemma Note.single (h : Note g α φ u) (hp : Ev (0 < p)) (hg : Ev (Echo p g)) :
    Single g α p (replay p u) := by
  refine ⟨h.stem.played h.shelf hp, fun {x} hx => ?_⟩
  obtain ⟨t, c, k⟩ := h.shelf.atPoint hp (hx.mono fun z => z.1)
  refine (TinyJet.fsum c (f := fun i => scroll (i * p) (gravC g u))
    fun _ _ => (h.residual (hx.mono fun z => region_dy z _)).scroll).congr ?_
  filter_upwards [k, hg, h.stem.cd] with i k g c using k.gravC_germ g c

structure Duplex (g : Hy Fabric) (α : Hy ℝ) (p : Hy ℕ) (u v w : Hy CField) : Prop
  extends Stem w where
  supp : Ev (tsupport w ⊆ tsupport u)
  residual {x : Hy (V 4)} : Ev (x ∈ region α) → TinyJet (mixed g u (replay p v) w) x

omit [Depth] [Early] [Slow] in
lemma Shelf.of_subset (s : Shelf u) (h : Ev (tsupport w ⊆ tsupport u)) : Shelf w :=
  fun x hx m => s x hx ((h.and m).mono fun z => z.1 z.2)

lemma Duplex.periodic (d : Duplex g α p u v w) (h : Note g α φ u) (hp : Ev (0 < p))
    (hg : Ev (Echo p g)) : Double g α p (replay p u) (replay p v) (replay p w) := by
  refine ⟨d.played (h.shelf.of_subset d.supp) hp, fun {x} hx => ?_⟩
  obtain ⟨t, c, k⟩ := h.shelf.atPoint hp (hx.mono fun z => z.1)
  refine (TinyJet.fsum c (f := fun i => scroll (i * p) (mixed g u (replay p v) w))
    fun _ _ => (d.residual (hx.mono fun z => region_dy z _)).scroll).congr ?_
  filter_upwards [k, hg, h.stem.cd, d.cd, d.supp] with i k g a b s using
    k.mixed_left g (echo_replay _ _) a b s

omit [Early] [Slow] in
lemma relative (a : Note g α φ u) (b : Note g α ψ v) (hp : Ev (0 < p)) :
    ∃ t : Hy (Finset ℤ),
      Ev (0 ∈ t) ∧ ↑(t.card) ≲[subp] 1 ∧ Ev (∀ x ∈ tsupport u, CoverAt p v x t) := by
  obtain ⟨C, c, _, h⟩ := subp.uniform (fun x => x ∈ tsupport u) ell (fun _ => 1) fun x hx =>
    a.shelf x ((a.mem.and hx).mono fun z => z.1 z.2) hx
  obtain ⟨s, d, k⟩ := b.shelf.cover hp 0 C (subp.bound_one.mpr c)
  let t : Hy (Finset ℤ) := insert 0 s
  have e : Ev (0 ≤ (t.card : ℝ) ∧ (t.card : ℝ) ≤ s.card + 1) :=
    .of_forall ⟨Nat.cast_nonneg _, by exact_mod_cast Finset.card_insert_le 0 s⟩
  refine ⟨t, .of_forall (Finset.mem_insert_self ..), by ugrow [d, e], ?_⟩
  filter_upwards [k, h, a.mem] with i k h m x hx
  exact (k x (m hx) (by simpa using h x hx)).mono fun _ z j w => Finset.mem_insert_of_mem (z j w)

lemma combine (hp : Ev (0 < p)) (hg : Ev (Echo p g))
    (a : Note g α φ u) (b : Note g α ψ v)
    {w : Hy (ℤ → CField)}
    (h : ∀ i : Hy ℤ, Pair.Good (duo g φ (scroll (i * p) ψ) u (scroll (i * p) v)) α (w i)) :
    ∃ z : Hy CField, Harmony g α p φ ψ u v (w 0) z := by
  obtain ⟨t, o, c, k⟩ := relative a b hp
  let z : Hy CField := ∑ i ∈ t, w i
  have s : Ev (∀ i, tsupport (w i) ⊆ tsupport u ∩ tsupport (scroll (i * p) v)) :=
    ev_forall.mpr fun i => (h i).supp
  have m (i : Hy ℤ) : Stem (w i) :=
    ⟨(s.and a.mem).mono (fun t _ e => t.2 (t.1 i e).1), fun _ => (h i).jet⟩
  have cd : Ev (∀ i, IsCd 2 (w i)) := ev_forall.mpr fun i => (m i).cd
  have r : Ev (tsupport z ⊆ tsupport u) :=
    s.mono fun s => fsupp fun i _ _ e => (s i e).1
  have d : Duplex g α p u v z := by
    refine ⟨⟨(r.and a.mem).mono (fun t => t.1.trans t.2),
      fun _ => Grade.fsum c fun i _ => (h i).jet⟩,
      r, fun {x} hx => ?_⟩
    refine (TinyJet.fsum c (f := fun i => mixed g u (scroll (i * p) v) (w i))
      fun i _ => (h i).residual hx).congr ?_
    filter_upwards [k, b.stem.cd, cd] with _ k a b using mixed_right a (fun i _ => b i) (k x)
  refine ⟨replay p z, by simpa using h 0, d.periodic a hp hg,
    ev_forall.mpr fun x => ev_imp.mpr fun hx => ev_imp.mpr fun e => ev_imp.mpr fun f => ?_⟩
  have l := (a.shelf.of_subset r).clean hp hx ((e.and r).mono fun t i ne m => t.1 i ne (t.2 m))
  filter_upwards [l, s, o, f] with _ l s o f using l.trans (pickup (fun i _ _ m => (s i m).2) o f)

lemma harmony [Gravity.API] [GeometryAPI]
    (hp : Ev (0 < p)) (hg : Ev (Echo p g))
    (bg : Background g) (vac : Ev (Cap α (grav g)))
    (a : Note g α φ u) (b : Note g α ψ v) (clear : Clear g p φ ψ u v) :
    ∃ w z : Hy CField, Harmony g α p φ ψ u v w z := by
  obtain ⟨W, h⟩ := Pair.solve_family α
  let w : Hy (ℤ → CField) := fun i => W (duo g φ (scroll (i * p) ψ) u (scroll (i * p) v))
  refine ⟨_, combine hp hg a b (w := w) fun i => h _ ?_⟩
  exact ready bg vac a.toSheetSpec (b.shifted hg i) fun x m n => clear i x m (n.mono scroll_mem)

section
variable {ι : Type} (g : Hy (ι → Fabric)) (α : Hy (ι → ℝ)) (p : Hy (ι → ℕ))
  (φ ψ : Hy (ι → PhaseFun)) (u v w z : Hy (ι → CField))

omit [Slow]
lemma plat_played : Plateau (fun i : Hy ι => Played (p i) (z i)) := by plateau [plat_grade]

lemma plat_double : Plateau (fun i : Hy ι => Double (g i) (α i) (p i) (u i) (v i) (z i)) := by
  plateau [plat_played, plat_tiny]

lemma plat_harmony : Plateau (fun i : Hy ι =>
    Harmony (g i) (α i) (p i) (φ i) (ψ i) (u i) (v i) (w i) (z i)) := by
  plateau [Pair.plat_good, plat_double]
end

lemma PacketSpec.note {d : Hy BeamPath} {A : Hy CField} (k : PacketSpec α d φ A u)
    (m : Input d) : Note d.g α φ u where
  mem := ev_forall.mpr fun _ => ev_imp.mpr fun h => (k.tube m h).mem
  phase h := k.phase.slow (k.tube m h).tube
  profile h := let e := (k.tube m h).mem; (k.profile e).shrink (.rpow e (by norm_num))
    (by ugrow [pitch])
  jet := k.jet
  residual := k.residual
  shelf := k.shelf m

end

/-! ## Pointed experiment

Voices share a scene (event, protected set Z for privacy, other observation
set Y). Each voice has a ray extending to the past with clearance,
and to the future (through a cap, if applicable). -/

open Branching.Rig.Flight SmoothBranching.Rig.Flight

structure Scene where
  g : Fabric
  x : V 4
  Y : Set (V 4)
  Z : Set (V 4)
  p : ℕ
  α : ℝ
  ν : ℝ
  deriving Inhabited

structure Voice where
  p : V 3
  freq : ℝ
  B : ℝ
  hi : ℝ
  L : VField
  H : Ten ℂ
  deriving Inhabited

def path (s : Scene) (v : Voice) (lo : ℝ) : BeamPath :=
  ⟨s.g, s.x, v.p, v.freq, lo, if s.α < 1 then v.hi else -lo, v.L, v.H⟩

lemma path_hi {s : Scene} {v : Voice} {lo q : ℝ}
    (h : q ≤ (path s v lo).hi) : s.α < 1 → q ≤ v.hi :=
  fun k => by simpa [path, k] using h

def point (s : Scene) (v : Voice) := (path s v 0).center
def pitchCov (s : Scene) (v : Voice) := (path s v 0).covector (s.x 0)

structure FrameOK (s : Scene) : Prop where
  period : 0 < s.p
  echo : Echo s.p s.g
  vac : Cap s.α (grav s.g)
  Y : s.Y ⊆ X
  Z : s.Z ⊆ X
  event : s.x ∈ s.Y
  inside : lat s.x < s.α

structure Script (s : Scene) (v : Voice) : Prop where
  band : rad v.p * rad s.x = 1
  freq : v.freq ≠ 0
  base : 0 < v.B
  hi : s.x 0 < v.hi
  clears : s.α < 1 → s.α < lat (point s v v.hi)
  route : ∀ q, (s.α < 1 → q ≤ v.hi) → Reach (met s.g) s.x v.p q ∧ Bounds v.B s.ν (met s.g) s.x v.p q
  hit : ∀ q, (s.α < 1 → q ≤ v.hi) → point s v q ∈ s.Y → q = s.x 0
  separation : ∀ q, (s.α < 1 → q ≤ v.hi) → ∀ (i : ℤ) (z : V 4), (z ∈ s.Z ∨ z ∈ s.Y ∧ i ≠ 0) →
    rad (point s v q) ≤ cost v.B s.ν s.x q * dist (point s v q) (dy (i * s.p) z)
  pairing : pitchCov s v ⬝ᵥ v.L s.x ≠ 0
  pol : cx (einSymbol (s.g s.x) (pitchCov s v)) *ᵥ v.H = 0 ∧
    cx (axial (v.L s.x)) *ᵥ v.H = 0

def VoiceCd (k : ℕ) (v : Voice) := IsCd k v.L ∧ HasCompactSupport v.L ∧ tsupport v.L ⊆ X

structure Recording where
  φ : PhaseFun
  A : CField
  u : CField
  deriving Inhabited

/-! ## Macro estimates -/

section
open SmoothBranching.Extensions
variable {E F : Type*} [NormedAddCommGroup E]

structure Band (K : Hy (Set E)) : Prop where
  std : Std 2 K
  compact : Ev (IsCompact K)

variable {K : Hy (Set E)} {x : Hy E}

lemma Band.cost (h : Band K) (m : Ev (x ∈ K)) {f : Hy (E → ℝ)}
    (s : Std 2 f) (c : Ev (ContinuousOn f K)) : f x ≲[mac] 1 := by
  rw [Budget.bound_one]
  refine ⟨sSup ((fun y => |f y|) '' K), by ustd [h.std, s], ?_⟩
  filter_upwards [m, h.compact, c] with _ m k c using
    le_csSup (k.image_of_continuousOn c.abs).bddAbove ⟨_, m, rfl⟩

variable [NormedAddCommGroup F] [NormedSpace ℝ E] [NormedSpace ℝ F]

lemma Band.jet (h : Band K) (m : Ev (x ∈ K)) {f : Hy (E → F)} (s : Std 2 f)
    (c : ∀ n : ℕ, Ev (∀ x ∈ K, ContDiffAt ℝ n f x)) : AllJetAt mac 1 f x := by
  intro n
  refine ⟨(m.and (c n)).mono (fun t => t.2 x t.1), h.cost m (by ustd [s]) ?_⟩
  exact (c n).mono fun k y m => (k y m).continuousAt_jnorm.continuousWithinAt

end

variable [Zoom]

structure OpenScene (s : Hy Scene) : Prop where
  sceneStd : Std 2 s
  frame : Ev (FrameOK s)
  bg : Background s.g
  slow : s.ν ≲ rate S

structure Audition (s : Hy Scene) (v : Hy Voice) : Prop extends OpenScene s where
  std : Std 2 v
  script : Ev (Script s v)
  cd (n : ℕ) : Ev (VoiceCd n v)

variable [Early] {s : Hy Scene} {v : Hy Voice}

lemma cheap {x : Hy ℝ} (h : Std 2 x) : x ≲[subp] 1 := by ugrow [mac_subp, h.level_bound]

lemma full {x : Hy ℝ} (h : Std 2 x) (e : Ev (x ≠ 0)) : x ≐[subp] 1 := by
  ugrow [e, cheap h, cheap (h.map (·⁻¹))]

lemma Audition.axis (h : Audition s v) {y : Hy (V 4)} (m : Ev (y ∈ X)) :
    Grade 1 1 v.L y := by
  by_cases e : Ev (y ∈ tsupport v.L)
  · have k : Band (tsupport v.L) := ⟨by ustd [h.std], (h.cd 0).mono fun t => t.2.1⟩
    have a : rad y ≲[mac] 1 := k.cost e (by ustd []) (.of_forall continuous_rad.continuousOn)
    have b : AllJetAt mac 1 v.L y :=
      k.jet e (h.std.map _) fun n => (h.cd n).mono fun t _ hy => t.1.contDiffAt (t.2.2 hy)
    exact ((Scale.one m).grade_id.mono (by ugrow [a, mac_subp])).post (b.mono_budget mac_subp)
  exact Grade.of_zero ((ev_not.mpr e).mono notMem_tsupport_iff_eventuallyEq.mp)

namespace OpenScene

variable (h : OpenScene s)
include h
omit [Early] in lemma period : Ev (0 < s.p) := h.frame.mono FrameOK.period
omit [Early] in lemma echo : Ev (Echo s.p s.g) := h.frame.mono FrameOK.echo
omit [Early] in lemma vac : Ev (Cap s.α (grav s.g)) := h.frame.mono FrameOK.vac
omit [Early] in lemma event : Ev (s.x ∈ s.Y) := h.frame.mono FrameOK.event
omit [Early] in lemma mem : Ev (s.x ∈ X) := h.frame.mono fun t => t.Y t.event
lemma size : rad s.x ≐[subp] 1 :=
  full (by ustd [h.sceneStd]) (h.mem.mono fun t => (rad_pos_iff.mpr t).ne')

lemma inside {y : Hy (V 4)} (e : dist y s.x ≺[subp] 1) : Ev (y ∈ region s.α) := by
  have k : dist y s.x ≺[subp] rad s.x := by ugrow [e, h.size]
  have p := h.frame.mono FrameOK.inside
  have a : s.α - lat s.x ≐[subp] 1 :=
    full (by ustd [h.sceneStd]) (p.mono fun t => (sub_pos.mpr t).ne')
  have b : Ev (lat y - lat s.x < s.α - lat s.x) := by ugrow [lat_near k, a, p]
  exact ((rad_cmp k.strict).1.and b).mono fun t => ⟨t.1, (sub_lt_sub_iff_right _).mp t.2⟩
end OpenScene

variable [Depth]

def leg [UIdx] (s : Scene) (v : Voice) : BeamPath := path s v (-Real.exp T)

def line [UIdx] (s : Scene) (v : Voice) := trimmed (leg s v)

lemma Audition.mission (h : Audition s v) : Mission s.α v.B s.ν (leg s v) where
  bg := h.bg
  vac := h.vac
  size := h.size
  band := by
    show rad s.x * rad v.p ≐[subp] 1
    ugrow [h.script.mono Script.band]
  base := cheap (by ustd [h.std])
  slow := h.slow
  left := .of_forall rfl
  endpoint := by
    by_cases k : Ev (s.α < 1)
    swap
    · exact .inl ((ev_not.mpr k).mono fun k => by simp [leg, path, k])
    have eq : Ev ((leg s v).hi = v.hi) := k.mono fun k => by simp [leg, path, k]
    have pos := (h.script.and k).mono (fun h => h.1.clears h.2)
    right
    constructor
    · ugrow [cheap (h.std.map Voice.hi), eq]
    · filter_upwards [eq, pos, h.script] with j e p h
      rw [e]; exact ⟨h.hi.le, p⟩
    · refine ((full (x := lat (point s v v.hi) - s.α) (by ustd [h.std, h.sceneStd])
        (pos.mono fun p => (sub_pos.mpr p).ne')).2).trans
        (.of_ev_eq (eq.mono fun e => ?_))
      rw [e]; rfl
    · refine ((full (x := lat (point s v v.hi) - lat s.x) (by ustd [h.std, h.sceneStd])
        ((pos.and h.frame).mono fun t => (sub_pos.mpr (t.2.inside.trans t.1)).ne')).2).trans
        (.of_ev_eq (eq.mono fun e => ?_))
      rw [e]; rfl
  path := h.script.mono fun t q k => t.route q (path_hi k)
  freq := full (h.std.map Voice.freq) (h.script.mono Script.freq)
  axis := h.axis
  pairing := full (x := pitchCov s v ⬝ᵥ v.L s.x) (by ustd [h.std, h.sceneStd])
    (h.script.mono Script.pairing)
  pol := h.script.mono Script.pol
  pol_size := cheap (h.std.map (‖·.H‖))

structure Tape (s : Hy Scene) (v : Hy Voice) (a : Hy Recording) : Prop extends Audition s v where
  played : PacketSpec s.α (line s v) a.φ a.A a.u

variable [TrailTheory] [Slow]

lemma press [PacketAPI] (s : Hy Scene) :
    ∃ w : Hy (Voice → Recording), ∀ v : Hy Voice, Audition s v → Tape s v (w v) := by
  obtain ⟨w, k⟩ := Plateau.select (p := fun (v : Hy Voice) (a : Hy Recording) =>
    PacketSpec s.α (line s v) a.φ a.A a.u)
    (by plateau [plat_packet])
  refine ⟨w, fun v h => ⟨h, k v ?_⟩⟩
  obtain ⟨φ, A, u, m⟩ := PacketAPI.make h.mission.packet
  exact ⟨⟨φ, A, u⟩, m⟩

namespace Tape

variable {a : Hy Recording} {y : Hy (V 4)} (h : Tape s v a)
include h
lemma input : Input (line s v) := h.mission.packet.toInput

lemma note : Note s.g s.α a.φ a.u := h.played.note h.input

lemma single : Single s.g s.α s.p (replay s.p a.u) := h.note.single h.period h.echo

lemma onTube (e : Ev (y ∈ tsupport a.u)) : OnTube (line s v) y := h.played.tube h.input e

omit [TrailTheory] in
lemma separated {q : Hy ℝ} {i : Hy ℤ} (k : Ev (q ≤ (leg s v).hi)) (c : q ≲[attic] 1)
    (e : Ev (y ∈ s.Z ∨ y ∈ s.Y ∧ i ≠ 0)) :
    rad (point s v q) ≲[subp] dist (dy (i * s.p) y) (point s v q) := by
  have m : Ev (0 ≤ rad (point s v q) ∧ rad (point s v q) ≤ cost v.B s.ν s.x q *
    dist (dy (i * s.p) y) (point s v q)) := by
    filter_upwards [h.script, k, e] with _ t k e
    rw [dist_comm]
    exact ⟨rad_nonneg _, t.separation q (path_hi k) i y e⟩
  have g : cost v.B s.ν s.x q ≲[subp] 1 := h.mission.fee c
  ugrow [m, g]

lemma clear {i : Hy ℤ} (e : Ev (y ∈ s.Z ∨ y ∈ s.Y ∧ i ≠ 0)) :
    Ev (dy (i * s.p) y ∉ tsupport a.u) := ev_not.mpr fun m => by
  have t := h.onTube m
  exact (Mission.close t.tube) (h.separated (Mission.upper t.time) (h.mission.archive t.time) e)

lemma solo_y (e : Ev (y ∈ s.Y)) : Ev (solo s.p a.u y) :=
  ev_forall.mpr fun _ => ev_imp.mpr fun k => h.clear ((e.and k).mono Or.inr)

lemma clean (e : Ev (y ∈ s.Y)) : Ev (replay s.p a.u =ᶠ[𝓝 y] a.u) :=
  h.note.shelf.clean h.period ((h.frame.and e).mono fun t => t.1.Y t.2) (h.solo_y e)

lemma silent (e : Ev (y ∈ s.Z)) : Ev (∀ i : ℤ, dy (i * s.p) y ∉ tsupport a.u) :=
  ev_forall.mpr fun _ => h.clear (e.mono Or.inl)

lemma solo_z (e : Ev (y ∈ s.Z)) : Ev (solo s.p a.u y ∧ y ∉ tsupport a.u) :=
  (h.silent e).mono fun m => ⟨fun i _ => m i, by simpa using m 0⟩

lemma hush : Ev (∀ y ∈ s.Z, replay s.p a.u =ᶠ[𝓝 y] 0) :=
  ev_forall.mpr fun _ => ev_imp.mpr fun e =>
    h.note.shelf.quiet h.period ((h.frame.and e).mono fun t => t.1.Z t.2) (h.silent e)

lemma replay_mem (e : Ev (y ∈ s.Y)) (m : Ev (y ∈ tsupport (replay s.p a.u))) :
    Ev (y ∈ tsupport a.u) := by
  filter_upwards [h.clean e, m] with _ eq m
  by_contra z
  exact notMem_tsupport_iff_eventuallyEq.mpr (eq.trans (notMem_tsupport_iff_eventuallyEq.mp z)) m

lemma axial (k : dist y s.x ≺[subp] 1) : Ev (cx (axial (v.L y)) *ᵥ a.u y = 0) := by
  have m : Ev ((line s v).L y = v.L y) := h.mission.agrees k
  filter_upwards [h.played.axial_zero, m] with _ z m
  rw [← m, z]

omit [Zoom] [Depth] [Early] [TrailTheory] [Slow] h in
@[simp] lemma point_event (s : Scene) (v : Voice) : point s v (s.x 0) = s.x := by
  simp [point, path, BeamPath.center, Flight.pos]

omit [TrailTheory] [Depth] [Slow] h in
lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Probe.Gaussian.OpenScene.near_size (o : OpenScene s)
    (k : dist y s.x ≺[subp] 1) :
    rad y ≐[subp] 1 := by ugrow [rad_close s.x y, o.size, k]

lemma point_near (k : dist y s.x ≺[subp] 1) :
    dist y (point s v (y 0)) ≲[subp] dist y s.x := by
  have f {z : Hy (V 4)} (e : dist z s.x ≺[subp] 1) :
    Grade 1 1 (fun y => point s v (y 0)) z := by
    obtain ⟨t, r⟩ := h.mission.near_event e
    exact (local_jets h.mission.bg (h.mission.reach (Mission.upper t)) h.mission.freq
      (h.mission.speed t) r).1.mono (h.near_size e).1
  have m := Grade.segment (y := y) (x := s.x) (by ugrow [k, h.size])
    fun _ e => f (by ugrow [seg_dist e, k])
  simp only [point_event, ← dist_eq_norm] at m
  have b : Ev (0 ≤ dist y (point s v (y 0)) ∧ dist y (point s v (y 0)) ≤
    dist y s.x + dist (point s v (y 0)) s.x) := .of_forall ⟨dist_nonneg, dist_triangle_right ..⟩
  ugrow [m, b, h.size]

omit [TrailTheory] h in
lemma slow_δ (k : dist y s.x ≺[subp] width r) : dist y s.x ≺[subp] 1 := by
  unfold width at k; ugrow [k, pitch]

lemma inner (k : dist y s.x ≺[subp] width r) :
    Ev (y ∈ (line s v).tube (width r) ∧ |y 0 - s.x 0| < width r) := by
  have e := slow_δ k
  obtain ⟨t, g⟩ := h.mission.near_event e
  have m : Ev (|y 0 - s.x 0| ≤ dist y s.x) :=
    .of_forall (by intro; rw [dist_eq_norm]; exact norm_le_pi_norm (y - s.x) 0)
  change rad y ≐[subp] rad (point s v (y 0)) at g
  have p : Ev (0 ≤ rad (point s v (y 0))) := .of_forall (rad_nonneg _)
  unfold width at *
  refine ev_and.mpr ⟨ev_and.mpr ⟨t, ?_⟩, by ugrow [m, k, pitch]⟩
  change Ev (dist y (point s v (y 0)) < _ * rad (point s v (y 0)))
  ugrow [k, h.point_near e, pitch, h.near_size e, g, p]

lemma innerTube (k : dist y s.x ≺[subp] width r) : OnTube (line s v) y :=
  ⟨h.input, (h.inner k).left⟩

lemma model (k : dist y s.x ≺[subp] width r) : Model y a.φ a.A a.u :=
  let t := h.innerTube k
  ⟨t.mem, h.played.phase.slow t.tube,
    (h.played.phase.pos.and t.tube).mono (fun z => z.1 y z.2),
    (h.played.amp.slow t.tube).mono (by ugrow [h.near_size (slow_δ k)]),
    (h.played.full (h.inner k)).small (.r_small t.mem) _⟩

lemma replay_model (e : Ev (y ∈ s.Y)) (k : dist y s.x ≺[subp] width r) :
    Model y a.φ a.A (replay s.p a.u) := (h.model k).congr (h.clean e)

lemma phase_event :
    Ev (a.φ s.x = 0 ∧ ∀ i, pd i a.φ s.x = pitchCov s v i) := by
  filter_upwards [h.played.phase.ray, h.input.event.right] with _ p m
  have e := p (s.x 0) m
  rw [show (line s v).center (s.x 0) = s.x from point_event ..] at e
  exact e

end Tape

/-! ## Two-voice recordings -/

structure Chord where
  pair : CField
  w : CField
  deriving Inhabited

abbrev ChordSpec (s : Hy Scene) (a b : Hy Recording) (c : Hy Chord) :=
  Harmony s.g s.α s.p a.φ b.φ a.u b.u c.pair c.w

structure Duet (s : Hy Scene) (v w : Hy Voice) (a b : Hy Recording) (c : Hy Chord) : Prop where
  left : Tape s v a
  right : Tape s w b
  chord : ChordSpec s a b c

lemma record [Gravity.API] [GeometryAPI] (s : Hy Scene) :
    ∃ c : Hy (Recording → Recording → Chord), ∀ (v w : Hy Voice) (a b : Hy Recording),
      Tape s v a → Tape s w b → Clear s.g s.p a.φ b.φ a.u b.u → Duet s v w a b (c a b) := by
  obtain ⟨d, k⟩ := Plateau.select
    (p := fun (z : Hy (Recording×Recording)) c => ChordSpec s z.1 z.2 c)
    (by unfold ChordSpec; plateau [plat_harmony])
  refine ⟨fun a b => d (a, b), fun v w a b l t e => ⟨l, t, k (a, b) ?_⟩⟩
  obtain ⟨u, v, h⟩ := harmony l.period l.echo l.bg l.vac l.note t.note e
  exact ⟨⟨u, v⟩, h⟩

def overtone (r : ℝ) (s : Scene) (a b : Recording) :=
  beatAmp r s.g a.φ b.φ a.A b.A

namespace Duet

variable {w : Hy Voice} {a b : Hy Recording} {c : Hy Chord}
  (h : Duet s v w a b c) {y : Hy (V 4)}
include h

omit [Early] [TrailTheory] [Slow] in
lemma periodic : Double s.g s.α s.p (replay s.p a.u) (replay s.p b.u) c.w := h.chord.periodic

lemma clean (e : Ev (y ∈ s.Y)) : Ev (c.w =ᶠ[𝓝 y] c.pair) := by
  filter_upwards [h.chord.agrees, h.left.frame, e, h.left.solo_y e, h.right.solo_y e]
    with _ k m e l t using k y (m.Y e) l t

lemma mem (e : Ev (y ∈ s.Y))
    (m : Ev (y ∈ tsupport c.w)) : Ev (y ∈ tsupport a.u ∩ tsupport b.u) := by
  filter_upwards [m, h.clean e, h.chord.localPair.supp] with _ m k s
  apply s; by_contra z
  exact notMem_tsupport_iff_eventuallyEq.mpr (k.trans (notMem_tsupport_iff_eventuallyEq.mp z)) m

lemma hush : Ev (∀ y ∈ s.Z, c.w =ᶠ[𝓝 y] 0) := by
  refine ev_forall.mpr fun y => ev_imp.mpr fun e => ?_
  filter_upwards [h.chord.agrees, h.left.frame, e, h.left.solo_z e,
    h.right.solo_z e, h.chord.localPair.supp]
    with _ k m e l t s
  exact (k y (m.Z e) l.1 t.1).trans
    (notMem_tsupport_iff_eventuallyEq.mp fun z => l.2 (s z).1)

lemma response (e : Ev (y ∈ s.Y)) (k : dist y s.x ≺[subp] width r)
    (gap : 1 ≲[subp] ‖denominator s.g a.φ b.φ y‖) :
    Model y (a.φ + b.φ) (overtone r s a b) c.w :=
  ((h.left.model k).pair (h.right.model k) h.left.bg gap
    (h.chord.localPair.near (h.left.inside (Tape.slow_δ k)))).congr (h.clean e)

end Duet

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Probe.Gaussian
