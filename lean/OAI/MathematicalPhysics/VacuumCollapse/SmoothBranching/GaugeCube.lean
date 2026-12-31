module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GaugeUltra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.CubeAffine

/-!
# Mixed difference gauges

`p.cube k s` is a gauge on functions, measuring uniform bounds for their
mixed differences on affine cubes in `s` of dimension at most `k`. Includes
pointwise bounds. All side lengths up to one; `Box.Aff 1`. Values measured
in a target gauge `p`. See `cube_ofNorm_iff` for the link to `AxBound`.

We prove it is valid / complete when `p` is; a recursive description by
first differences; useful commutation (nested cubes, operators);
triangle of mixed orders vs total order (`cube_curry`,
`Valid.cube_uncurry`); uniformization and characterization of asymptotic
cube bounds (`EvValid.cube_iff`, `EvValid.cube_curry_iff`) with `Budget`s,
including little-oh versions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section
noncomputable section

open Filter Topology

section
namespace Gauge
open Ultra

variable {E F : Type*} [SeminormedAddCommGroup E]
variable {k k' : ℕ} {s s' : Set E} {r : ℝ}

section
variable [AddCommGroup F] {p : Gauge F} {f g : E → F}

/-- Uniform mixed differences through order `k`. The domain need not be
convex. Test only cubes with all vertices in the domain. -/
def cube (p : Gauge F) (k : ℕ) (s : Set E) : Gauge (E → F) :=
  ⟨fun f r => 0 ≤ r ∧ ∀ b : Box, b.dim ≤ k → ∀ x : Cu E,
    b.Aff 1 x → b.At (x ∈ s) → p (cdif b.axes (f x)) (r * b.step b.axes)⟩

theorem cube_of_le (hf : p.cube k s f r) (h : k' ≤ k) : p.cube k' s f r :=
  ⟨hf.1, fun b hd => hf.2 b (hd.trans h)⟩

theorem cube_mono (hf : p.cube k s f r) (h : s' ⊆ s) : p.cube k s' f r :=
  ⟨hf.1, fun b hd x ha hs => hf.2 b hd x ha fun _ hi => h (hs hi)⟩

theorem cube_congr (hf : p.cube k s f r) (h : Set.EqOn f g s) : p.cube k s g r := by
  refine ⟨hf.1, fun b hd x ha hs => ?_⟩
  have e : b.At (g x = f x) := fun _ hi => (h (hs hi)).symm
  rw [cdif_congr e]
  exact hf.2 b hd x ha hs

theorem cube_apply (hf : p.cube k s f r) {x : E} (hx : x ∈ s) : p (f x) r := by
  have h := hf.2 (Box.unit ∅) (by simp [Box.dim]) x
    (Box.aff_empty rfl x) (fun _ _ => hx)
  rw [Box.axes_unit, cdif_empty, Box.step_empty, mul_one] at h
  exact h

theorem cube_zero_iff : p.cube 0 s f r ↔ 0 ≤ r ∧ ∀ x ∈ s, p (f x) r := by
  refine ⟨fun h => ⟨h.1, fun _ => cube_apply h⟩, fun h => ⟨h.1, fun b hd x _ hs => ?_⟩⟩
  rw [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hd), cdif_empty, Box.step_empty, mul_one]
  exact h.2 _ (hs.vertex (Finset.empty_subset _))

variable [Module ℝ F]

theorem Valid.cube (hp : p.Valid) (k : ℕ) (s : Set E) : (p.cube k s).Valid where
  nonneg _ _ h := h.1
  mono _ _ _ h he := ⟨h.1.trans he, fun b hd x ha hs =>
    hp.mono (h.2 b hd x ha hs) (mul_le_mul_of_nonneg_right he (b.step_nonneg _))⟩
  closed _ _ h := by
    refine ⟨le_of_forall_gt_imp_ge_of_dense fun _ hr => (h _ hr).1, fun b hd x ha hs => ?_⟩
    refine hp.closed fun c hc => ?_
    simpa only [div_mul_cancel₀ _ (b.step_pos _).ne'] using
      (h _ ((lt_div_iff₀ (b.step_pos _)).mpr hc)).2 b hd x ha hs
  zero := ⟨le_rfl, fun b _ _ _ _ => by
    rw [zero_mul]; simp only [Pi.zero_apply, cdif_zero]; exact hp.zero⟩
  add f g _ _ hf hg := ⟨add_nonneg hf.1 hg.1, fun b hd x ha hs => by
    rw [add_mul]
    convert hp.add (hf.2 b hd x ha hs) (hg.2 b hd x ha hs) using 1
    exact cdif_add _ (f x) (g x)⟩
  smul c f _ hf := ⟨mul_nonneg (abs_nonneg _) hf.1, fun b hd x ha hs => by
    rw [mul_assoc]
    convert hp.smul c (hf.2 b hd x ha hs) using 1
    exact cdif_const_smul _ c (f x)⟩

theorem Valid.cube_const (hp : p.Valid) {y : F} (hy : p y r) : p.cube k s (fun _ => y) r := by
  refine ⟨hp.nonneg hy, fun b _ _ _ _ => ?_⟩
  rcases b.axes.eq_empty_or_nonempty with h|h
  · rw [h, cdif_empty, Box.step_empty, mul_one]
    exact hy
  · rw [cdif_const h]
    exact hp.zero_of_nonneg (mul_nonneg (hp.nonneg hy) (b.step_nonneg _))

theorem Valid.coeff_iff (hp : p.Valid) {b : Box} {a : Finset ℕ} {y : Cu F} :
    p (b.coeff a y) r ↔ p (cdif a y) (r * b.step a) := by
  constructor
  · intro h
    rw [← Box.step_smul_coeff b a y, mul_comm]
    simpa only [abs_of_pos (b.step_pos _)] using hp.smul (b.step a) h
  · intro h
    simpa only [Box.coeff, abs_of_pos (inv_pos.mpr (b.step_pos a)), mul_comm r,
      inv_mul_cancel_left₀ (b.step_pos a).ne'] using hp.smul (b.step a)⁻¹ h

theorem Valid.cube_coeff_iff (hp : p.Valid) :
    p.cube k s f r ↔ 0 ≤ r ∧ ∀ b : Box, b.dim ≤ k → ∀ x : Cu E,
      b.Aff 1 x → b.At (x ∈ s) → p (b.coeff b.axes (f x)) r := by
  simp only [hp.coeff_iff]; rfl

end

theorem cube_ofNorm_iff [SeminormedAddCommGroup F] {f : E → F} :
    ofNorm.cube k s f r ↔ 0 ≤ r ∧ AxBound k s 1 1 (fun _ => r) f :=
  ⟨fun h => ⟨h.1, fun b hd _ => h.2 b hd⟩, fun h => ⟨h.1, fun b hd => h.2 b hd b.mesh_le_one⟩⟩

/-! ## Recursion -/

variable [AddCommGroup F] {p : Gauge F} {f : E → F}

open Finset in
theorem cube_delta (hf : p.cube (k+1) s f r) {a : E} {h : ℝ}
    (hp : 0 < h) (hh : h ≤ 1) (ha : ‖a‖ ≤ h) :
    p.cube k {z | z ∈ s ∧ z + a ∈ s} (fun z => f (z+a) - f z) (r * h) := by
  refine ⟨mul_nonneg hf.1 hp.le, fun b hd x hx hs => ?_⟩
  obtain ⟨i, hi⟩ := exists_notMem b.axes
  have he := hf.2 (b.extend i h hp hh) (by rw [Box.dim_extend hi]; exact Nat.succ_le_succ hd)
    (cjoin i x (x+a)) (hx.extend_cjoin hi (by rw [one_mul]; exact ha) (fun _ _ => rfl))
    ((onCube_cjoin hi x (x+a) (· ∈ s)).mpr
      ⟨fun _ hj => (hs hj).1, fun _ hj => (hs hj).2⟩)
  rw [Box.axes_extend, Box.step_extend hi, ← mul_assoc, cdif_map_cjoin hi f x (x+a)] at he
  exact he

open Finset in
theorem cube_succ_iff :
    p.cube (k+1) s f r ↔ (0 ≤ r ∧ ∀ x ∈ s, p (f x) r) ∧
      ∀ a : E, ∀ h ∈ Set.Ioc (0 : ℝ) 1, ‖a‖ ≤ h →
        p.cube k {z | z ∈ s ∧ z + a ∈ s} (fun z => f (z+a) - f z) (r * h) := by
  refine ⟨fun hf => ⟨⟨hf.1, fun _ => cube_apply hf⟩, fun _ _ h => cube_delta hf h.1 h.2⟩, ?_⟩
  rintro ⟨⟨hr,hf⟩,h⟩
  refine ⟨hr, fun b hd x hx hs => ?_⟩
  rcases b.axes.eq_empty_or_nonempty with h0|⟨i, hi⟩
  · rw [h0, cdif_empty, Box.step_empty, mul_one]; exact hf _ (hs.vertex (empty_subset _))
  obtain ⟨a, ha, he⟩ := hx.edge hi
  rw [one_mul] at ha
  rw [← Box.dim_erase_add_one hi] at hd
  obtain ⟨hs₀, hs₁⟩ := (onCube_erase hi).mp hs
  have hv : (b.erase i).At (cshift {i} (f x) - f x = f (x+a) - f x) :=
    fun _ hj => congrArg (fun z => f z - f x) (he hj)
  rw [Box.step_erase_axes hi, ← mul_assoc]
  rw [← insert_erase hi, cdif_insert' (notMem_erase _ _), ← Box.axes_erase, cdif_congr hv]
  exact (h a _ ⟨b.pos i, b.le_one i⟩ ha).2 _ (Nat.le_of_succ_le_succ hd) x (hx.erase i)
    fun _ hj => ⟨hs₀ hj, he hj ▸ hs₁ hj⟩

/-! ## Commutation and operators -/

theorem cube_all {ι : Sort*} (p : ι → Gauge F) (k : ℕ) (s : Set E) :
    (all p).cube k s = all (fun i => (p i).cube k s) := by
  apply Gauge.ext
  exact fun _ _ => ⟨fun h => ⟨h.1, fun i => ⟨h.1, fun b hd x hx hs =>
      (h.2 b hd x hx hs).2 i⟩⟩,
    fun h => ⟨h.1, fun b hd x hx hs => ⟨mul_nonneg h.1 (b.step_nonneg _),
      fun i => (h.2 i).2 b hd x hx hs⟩⟩⟩

theorem cube_both (q : Gauge F) :
    (p.both q).cube k s = (p.cube k s).both (q.cube k s) := by
  apply Gauge.ext
  exact fun _ _ => ⟨fun h =>
      ⟨⟨h.1, fun _ hd _ hx hs => (h.2 _ hd _ hx hs).1⟩,
       ⟨h.1, fun _ hd _ hx hs => (h.2 _ hd _ hx hs).2⟩⟩,
    fun h => ⟨h.1.1, fun b hd x hx hs => ⟨h.1.2 b hd x hx hs, h.2.2 b hd x hx hs⟩⟩⟩

section
variable {G A : Type*} [AddCommGroup G] {q : Gauge G}
variable [FunLike A F G] [AddMonoidHomClass A F G]

theorem cube_pull_iff (L : A) :
    (q.pull L).cube k s f r ↔ q.cube k s (fun x => L (f x)) r := by
  change (0 ≤ r ∧ ∀ b : Box, _ → ∀ x : Cu E, _ → _ → q (L (cdif b.axes (f x))) _) ↔ _
  simp only [map_cdif]; rfl

theorem cube_map (L : A) {c : ℝ} (hL : p.op q L c) (hf : p.cube k s f r) :
    q.cube k s (fun x => L (f x)) (c*r) := by
  refine (cube_pull_iff L).mp ⟨mul_nonneg hL.1 hf.1, fun b hd x hx hs => ?_⟩
  rw [mul_assoc]
  exact hL.2 (hf.2 b hd x hx hs)

theorem cube_prod_iff {f : E → F × G} :
    (p.prod q).cube k s f r ↔ p.cube k s (fun x => (f x).1) r ∧
      q.cube k s (fun x => (f x).2) r := by
  rw [prod, cube_both]
  exact and_congr (cube_pull_iff (AddMonoidHom.fst F G)) (cube_pull_iff (AddMonoidHom.snd F G))

end

theorem cube_pi_iff {ι : Type*} {V : ι → Type*} [∀ i, AddCommGroup (V i)]
    {p : ∀ i, Gauge (V i)} {f : E → ∀ i, V i} :
    (pi p).cube k s f r ↔ 0 ≤ r ∧ ∀ i, (p i).cube k s (fun x => f x i) r := by
  rw [pi, cube_all]
  exact and_congr_right' (forall_congr' fun i => cube_pull_iff (Pi.evalAddMonoidHom V i))

theorem cube_flip {E' : Type*} [SeminormedAddCommGroup E']
    {t : Set E'} {f : E → E' → F} (hf : (p.cube k' t).cube k s f r) :
    (p.cube k s).cube k' t (fun y x => f x y) r := by
  refine ⟨hf.1, fun b hd y hy ht => ?_⟩
  let L : (E' → F) →+ F :=
    { toFun := fun g => cdif b.axes (g y)
      map_zero' := cdif_zero _
      map_add' := fun g h => cdif_add _ (g y) (h y) }
  have hL : (p.cube k' t).op p L (b.step b.axes) :=
    ⟨b.step_nonneg _, fun _ _ hg => by rw [mul_comm]; exact hg.2 b hd y hy ht⟩
  rw [mul_comm r]
  refine cube_congr (cube_map L hL hf) fun x _ => ?_
  exact (cdif_apply b.axes (fun x => f x y) x).symm

theorem Valid.cube_op_iff {G : Type*} [AddCommGroup G] [Module ℝ G]
    {q : Gauge G} {L : E → G → F} (hq : q.Valid) :
    (q.op p).cube k s L r ↔ q.op (p.cube k s) (fun y x => L x y) r := by
  constructor
  · intro h
    refine ⟨h.1, fun y _ hy => ⟨mul_nonneg h.1 (hq.nonneg hy), fun b hd x hx hs => ?_⟩⟩
    rw [mul_right_comm, ← cdif_apply b.axes (L x) y]
    exact (h.2 b hd x hx hs).2 hy
  · intro h
    refine ⟨h.1, fun b hd x hx hs => ⟨mul_nonneg h.1 (b.step_nonneg _), fun y _ hy => ?_⟩⟩
    rw [mul_right_comm, cdif_apply]
    exact (h.2 hy).2 b hd x hx hs

theorem Separated.cube_eqOn (hp : p.Separated) {g : E → F}
    (h : p.cube k s (f-g) 0) : Set.EqOn f g s :=
  fun _ hx => sub_eq_zero.mp (hp (cube_apply h hx))

theorem Separated.cube (hp : p.Separated) :
    (p.cube k (Set.univ : Set E)).Separated :=
  fun _ h => funext fun _ => hp (cube_apply h (Set.mem_univ _))

variable [Module ℝ F]

theorem Valid.cube_space_iff (hp : p.Valid) {g : E → hp.Space}
    (e : Set.EqOn f (fun x => (g x).val) s) :
    p.cube k s f r ↔ 0 ≤ r ∧ AxBound k s 1 1 (fun _ => r) g := by
  rw [← cube_ofNorm_iff]
  have h : p.pull (Valid.Space.val (hp := hp)) = ofNorm :=
    Gauge.ext fun _ _ => Valid.Space.ball_iff
  rw [← h]
  let L : hp.Space →+ F := ⟨⟨Valid.Space.val, rfl⟩, fun _ _ => rfl⟩
  refine Iff.trans ?_ (cube_pull_iff L).symm
  exact ⟨fun h => cube_congr h e, fun h => cube_congr h e.symm⟩

theorem Valid.exists_cube_space (hp : p.Valid) (hf : p.cube k s f r) :
    ∃ g : E → hp.Space, Set.EqOn f (fun x => (g x).val) s ∧
      AxBound k s 1 1 (fun _ => r) g := by
  classical
  let g (x : E) : hp.Space := if hx : x ∈ s then ⟨f x, r, cube_apply hf hx⟩ else 0
  have e : Set.EqOn f (fun x => (g x).val) s := by
    intro x hx; dsimp only [g]; erw [dite_eq_left hx]; rfl
  exact ⟨g, e, ((hp.cube_space_iff e).mp hf).2⟩

/-! ## Closed balls and completeness -/

section
variable {ι : Type*} {l : Filter ι} [l.NeBot]

omit [Module ℝ F] in
private theorem cube_closed (cv : (ι → F) → F → Prop)
    (sub : ∀ ⦃x y a b⦄, cv x a → cv y b → cv (fun i => x i - y i) (a-b))
    (cl : ∀ ⦃x a⦄, cv x a → ∀ ⦃r⦄, (∀ᶠ i in l, p (x i) r) → p a r)
    {g : ι → E → F} (hc : ∀ x ∈ s, cv (fun i => g i x) (f x))
    (h : ∀ᶠ i in l, p.cube k s (g i) r) : p.cube k s f r := by
  induction k generalizing s f g r with
  | zero =>
    exact cube_zero_iff.mpr ⟨h.exists.choose_spec.1, fun x hx =>
      cl (hc x hx) (h.mono fun _ hi => cube_apply hi hx)⟩
  | succ k ih =>
    have hk := ih hc (h.mono fun _ hi => cube_of_le hi (Nat.le_succ k))
    exact cube_succ_iff.mpr ⟨⟨hk.1, fun _ => cube_apply hk⟩, fun a d hd ha =>
      ih (fun _ hz => sub (hc _ hz.2) (hc _ hz.1))
        (h.mono fun _ hi => cube_delta hi hd.1 hd.2 ha)⟩

omit [l.NeBot] in
private theorem cv_sub (hp : p.Valid) ⦃x y : ι → F⦄ ⦃a b : F⦄
    (hx : p.Tendsto x l a) (hy : p.Tendsto y l b) :
    p.Tendsto (fun i => x i - y i) l (a-b) := by
  intro ε hε
  filter_upwards [hx _ (half_pos hε), hy _ (half_pos hε)] with i hi hi'
  rw [sub_sub_sub_comm, ← add_halves ε]
  exact hp.sub hi hi'

theorem Valid.cube_of_tendsto (hp : p.Valid)
    {g : ι → E → F} (hc : ∀ x ∈ s, p.Tendsto (fun i => g i x) l (f x))
    (h : ∀ᶠ i in l, p.cube k s (g i) r) : p.cube k s f r :=
  cube_closed (fun x => p.Tendsto x l) (cv_sub hp) (fun _ _ h _ => hp.ball_of_tendsto h) hc h

end

theorem Valid.cube_complete (hp : p.Valid) (hc : p.Complete) :
    (p.cube k s).Complete := by
  intro g hm hg
  classical
  have (x : E) : ∃ z, x ∈ s → p.Tendsto (fun i => g i x) atTop z := by
    by_cases hx : x ∈ s
    · obtain ⟨z, _, h⟩ := hc (fun i => g i x)
        (fun i => ⟨_, cube_apply (hm i).choose_spec hx⟩)
        (fun ε hε => (hg ε hε).imp fun _ hh i hi j hj =>
          cube_apply (f := g i - g j) (hh _ hi _ hj) hx)
      exact ⟨z, fun _ => h⟩
    · exact ⟨0, fun h => False.elim (hx h)⟩
  choose f hf using this
  have h : (p.cube k s).Tendsto g atTop f := by
    intro ε hε
    obtain ⟨n, hn⟩ := hg ε hε
    refine (eventually_ge_atTop n).mono fun i hi => hp.cube_of_tendsto ?_
      ((eventually_ge_atTop n).mono fun _ hj => hn _ hi _ hj)
    intro x hx
    refine cv_sub hp ?_ (hf x hx)
    exact fun _ h => .of_forall fun _ => by rw [sub_self]; exact hp.zero_of_nonneg h.le
  refine ⟨f, ?_, h⟩
  obtain ⟨i, hi⟩ := (h 1 one_pos).exists
  simpa using (hp.cube k s).sub_mem (hm i) ⟨_, hi⟩

variable [TopologicalSpace F] [ContinuousSub F]
omit [Module ℝ F]

theorem isClosed_cube (h : ∀ r, IsClosed {x | p x r}) :
    IsClosed {f | p.cube k s f r} := by
  apply isClosed_iff_clusterPt.mpr
  intro f hf
  let l := 𝓝[{g | p.cube k s g r}] f
  have : l.NeBot := hf
  refine cube_closed (l := l) (fun x a => Filter.Tendsto x l (𝓝 a))
    (fun _ _ _ _ hx hy => hx.sub hy)
    (fun _ _ hx _ => (h _).mem_of_tendsto hx)
    (g := id) (fun x _ => (continuous_apply x).continuousWithinAt)
    self_mem_nhdsWithin

theorem isCompact_cube [T2Space F] (h : ∀ r, IsCompact {x | p x r}) :
    IsCompact {f : E → F | p.cube k Set.univ f r} :=
  (isCompact_pi_infinite (fun _ : E => h r)).of_isClosed_subset
    (isClosed_cube fun r => (h r).isClosed)
    fun _ hf _ => cube_apply hf (Set.mem_univ _)

end Gauge
end

/-! ## Mixed vs joint regularity -/

section
namespace Gauge

open Ultra

variable {E G F : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup G]
variable [AddCommGroup F] {p : Gauge F}
variable {k : ℕ} {s : Set E} {t : Set G} {r : ℝ}

theorem cube_comp {L : G → E} {f : E → F} (hf : p.cube k s f r)
    (ha : ∀ b : Box, ∀ y : Cu G, b.Aff 1 y → b.Aff 1 (L y)) (h : Set.MapsTo L t s) :
    p.cube k t (fun y => f (L y)) r :=
  ⟨hf.1, fun b hd y hy ht => hf.2 b hd _ (ha b y hy) fun _ hi => h (ht hi)⟩

theorem cube_translate {t : Set E} {a : E} {f : E → F} (hf : p.cube k s f r)
    (h : Set.MapsTo (· + a) t s) :
    p.cube k t (fun x => f (x+a)) r :=
  cube_comp hf (fun _ _ hx => hx.add_const _) h

variable {f : E × G → F}

theorem cube_curry {i j : ℕ} (hf : p.cube (i+j) (s ×ˢ t) f r) :
    (p.cube j t).cube i s (fun x y => f (x,y)) r := by
  induction i generalizing s f r with
  | zero =>
    rw [Nat.zero_add] at hf
    exact cube_zero_iff.mpr ⟨hf.1, fun x hx => cube_comp (L := fun y => (x,y)) hf
      (fun b _ hy => (b.aff_const zero_le_one x).prod hy) (fun _ hy => ⟨hx, hy⟩)⟩
  | succ i ih =>
    rw [Nat.succ_add] at hf
    refine cube_succ_iff.mpr
      ⟨⟨hf.1, fun _ => cube_apply (ih (cube_of_le hf (Nat.le_succ _)))⟩, fun a _ ha ha' => ?_⟩
    have d := cube_delta (a := (a,0)) hf ha.1 ha.2 (by simpa using ha')
    have eq (x : E × G) : x + (a,0) = (x.1 + a,x.2) := Prod.ext rfl (add_zero _)
    simp only [eq] at d
    exact ih (s := {x | x ∈ s ∧ x+a ∈ s}) (f := fun z => f (z.1+a,z.2) - f z)
      (cube_mono d fun _ hz => ⟨⟨hz.1.1,hz.2⟩,hz.1.2,hz.2⟩)

variable [Module ℝ F]

theorem Valid.cube_uncurry (hp : p.Valid)
    (h : ∀ i j : ℕ, i+j = k → (p.cube j t).cube i s (fun x y => f (x,y)) r) :
    p.cube k (s ×ˢ t) f (2^k * r) := by
  induction k generalizing s t f r with
  | zero =>
    rw [pow_zero, one_mul]
    exact cube_zero_iff.mpr ⟨(h 0 0 rfl).1, fun _ hz =>
      cube_apply (cube_apply (h 0 0 rfl) hz.1) hz.2⟩
  | succ k ih =>
    have hv := h (k+1) 0 rfl
    have hr : r ≤ 2^(k+1)*r :=
      le_mul_of_one_le_left hv.1 (one_le_pow₀ (by norm_num))
    refine cube_succ_iff.mpr ⟨⟨hv.1.trans hr, fun _ hz =>
      hp.mono (cube_apply (cube_apply hv hz.1) hz.2) hr⟩, ?_⟩
    rintro ⟨a,b⟩ d hd hd'
    rw [Prod.norm_def] at hd'
    obtain ⟨ha,hb⟩ := max_le_iff.mp hd'
    let sa := {x | x ∈ s ∧ x+a ∈ s}
    let tb := {y | y ∈ t ∧ y+b ∈ t}
    have hx : p.cube k (sa ×ˢ t) (fun z => f (z.1+a,z.2) - f z) (2^k*(r*d)) := by
      apply ih
      intro i j hij
      exact cube_delta (a := a) (h (i+1) j (by omega)) hd.1 hd.2 ha
    have hy : p.cube k (s ×ˢ tb) (fun z => f (z.1,z.2+b) - f z) (2^k*(r*d)) := by
      apply ih
      intro i j hij
      have u := cube_delta (a := b) (cube_flip (h i (j+1) (by omega))) hd.1 hd.2 hb
      exact cube_flip u
    let u := {z | z ∈ s ×ˢ t ∧ z+(a,b) ∈ s ×ˢ t}
    have e (z : E × G) : z + (a,0) = (z.1+a,z.2) := Prod.ext rfl (add_zero _)
    have hm : Set.MapsTo (· + (a,0)) u (s ×ˢ tb) := by
      intro z hz; dsimp only; rw [e]; exact ⟨hz.2.1, hz.1.2, hz.2.2⟩
    rw [pow_succ', two_mul, add_mul, add_mul, mul_assoc]
    refine cube_congr ((hp.cube k u).add (cube_translate hy hm)
      (cube_mono hx fun _ hz => ⟨⟨hz.1.1,hz.2.1⟩,hz.1.2⟩)) ?_
    intro z _
    rw [Pi.add_apply, e, sub_add_sub_cancel]; rfl

end Gauge
end

/-! ## Asymptotic cube bounds -/

section
namespace Ultra
open scoped FilterAll

variable {E F : Hy (Type*)} [∀ [UIdx], SeminormedAddCommGroup E] [∀ [UIdx], AddCommGroup F]
variable {p : [UIdx] → Gauge F} {k : Hy ℕ} {s : [UIdx] → Set E}
variable {f : [UIdx] → E → F} {r : Hy ℝ}
variable {R : Hy ℝ → Hy ℝ → Prop} {b : Budget}

theorem GBound.cube_apply (h : GBound R (p.cube k s) f r)
    {x : [UIdx] → E} (hx : Ev (x ∈ s)) : GBound R p (f x) r :=
  h.map (filter_all _i => fun _ h => Gauge.cube_apply h ¡hx)

theorem GBound.cube_cdif [GRel R b] (h : GBound R (p.cube k s) f r)
    {d : Hy Box} (hd : Ev (d.dim ≤ k))
    (x : [UIdx] → Cu E) (ha : Ev (d.Aff 1 x)) (hs : Ev (d.At (x ∈ s))) :
    GBound R p (cdif d.axes (f x)) (r * d.step d.axes) :=
  let ⟨t, ht, h⟩ := h
  ⟨t * d.step d.axes, filter_all _i => (¡ht).2 d ¡hd x ¡ha ¡hs, GRel.mul_left h (.refl _)⟩

namespace EvValid

variable [∀ [UIdx], Module ℝ F] (hp : EvValid p)
include hp

theorem cube (k : Hy ℕ) (s : [UIdx] → Set E) : EvValid (p.cube k s) :=
  hp.ev.mono fun hp => hp.cube _ _

variable [hr : GRel R b]
include hr

theorem coeff_iff {d : Hy Box} {a : Hy (Finset ℕ)} {y : [UIdx] → Cu F} :
    GBound R p (d.coeff a y) r ↔ GBound R p (cdif a y) (r * d.step a) := by
  constructor
  · rintro ⟨t, ht, h⟩
    exact ⟨_, filter_all _i => (¡hp).coeff_iff.mp ¡ht, GRel.mul_left h (.refl _)⟩
  · intro h
    have g : (d.step a)⁻¹ ≲[b] (d.step a)⁻¹ := .refl _
    have e [UIdx] : (d.step a)⁻¹ * (r * d.step a) = r := by
      rw [mul_comm r, inv_mul_cancel_left₀ (d.step_pos a).ne']
    simpa only [Box.coeff, e] using hp.smul g h

theorem cube_coeff_iff :
    GBound R (p.cube k s) f r ↔ ∀ d : Hy Box, Ev (d.dim ≤ k) → ∀ x : [UIdx] → Cu E,
      Ev (d.Aff 1 x) → Ev (d.At (x ∈ s)) → GBound R p (d.coeff d.axes (f x)) r := by
  refine ⟨fun h _ hd x ha hs => hp.coeff_iff.mpr (h.cube_cdif hd x ha hs), fun h => ?_⟩
  obtain ⟨t, ht, ht', g⟩ := hp.uniform_const (R := R)
    (fun z : Box × Cu E => z.1.dim ≤ k ∧ z.1.Aff 1 z.2 ∧ z.1.At (z.2 ∈ s))
    (fun z => z.1.coeff z.1.axes (f z.2)) r
    fun z hz => h z.1 (hz.mono fun h => h.1) z.2 (hz.mono fun h => h.2.1) (hz.mono fun h => h.2.2)
  exact ⟨t, filter_all _i => (¡hp).cube_coeff_iff.mpr
    ⟨¡ht', fun d hd x ha hs => (¡g) (d,x) ⟨hd,ha,hs⟩⟩, ht⟩

theorem cube_iff :
    GBound R (p.cube k s) f r ↔ ∀ d : Hy Box, Ev (d.dim ≤ k) → ∀ x : [UIdx] → Cu E,
      Ev (d.Aff 1 x) → Ev (d.At (x ∈ s)) →
        GBound R p (cdif d.axes (f x)) (r * d.step d.axes) := by
  rw [hp.cube_coeff_iff]
  simp only [hp.coeff_iff]

end EvValid
end Ultra
end

namespace Ultra

variable {E G F : Hy (Type*)} [∀ [UIdx], SeminormedAddCommGroup E]
variable [∀ [UIdx], SeminormedAddCommGroup G]
variable {R : Hy ℝ → Hy ℝ → Prop} {b : Budget} [hr : GRel R b]
variable {r : Hy ℝ}
include hr

theorem gbound_finset {ι : Type*} {V : [UIdx] → ι → Type*}
    [∀ [UIdx] i, AddCommGroup (V i)] [∀ [UIdx] i, Module ℝ (V i)]
    (u : Finset ι) (p : ∀ [UIdx] i, Gauge (V i)) (x : ∀ [UIdx] i, V i)
    (hp : Ev (∀ i ∈ u, (p i).Valid)) (h : ∀ i ∈ u, GBound R (p i) (x i) r) :
    ∃ t : Hy ℝ, R t r ∧ Ev (0 ≤ t ∧ ∀ i ∈ u, p i (x i) t) := by
  classical
  induction u using Finset.induction_on with
  | empty =>
    exact ⟨0, GRel.zero, .of_forall ⟨le_rfl, fun i hi => (Finset.notMem_empty i hi).elim⟩⟩
  | @insert i u _ ih =>
    obtain ⟨t, ht, g⟩ := ih (hp.mono fun hp _ hi => hp _ (Finset.mem_insert_of_mem hi))
      (fun _ hi => h _ (Finset.mem_insert_of_mem hi))
    obtain ⟨c, hc, hc'⟩ := h i (Finset.mem_insert_self ..)
    refine ⟨t+c, GRel.add ht hc', ?_⟩
    filter_upwards [hp, g, hc] with _ hp g hc
    have h0 := (hp i (Finset.mem_insert_self ..)).nonneg hc
    refine ⟨add_nonneg g.1 h0, fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl|hj'
    · exact (hp _ hj).mono hc (le_add_of_nonneg_left g.1)
    · exact (hp _ hj).mono (g.2 j hj') (le_add_of_nonneg_right h0)

variable [∀ [UIdx], AddCommGroup F] [∀ [UIdx], Module ℝ F]

theorem EvValid.cube_curry_iff {s : [UIdx] → Set E} {t : [UIdx] → Set G} {k : ℕ}
    {f : [UIdx] → E × G → F} {p : [UIdx] → Gauge F} (hp : EvValid p) :
    GBound R (p.cube k (s ×ˢ t)) f r ↔ ∀ i j : ℕ, i+j = k →
      GBound R ((p.cube j t).cube i s) (fun x y => f (x,y)) r := by
  constructor
  · rintro h i j rfl; exact h.map (.of_forall fun _ => Gauge.cube_curry)
  · intro h
    obtain ⟨c, hc, g⟩ := gbound_finset (Finset.range (k+1))
      (fun i => (p.cube (k-i) t).cube i s) (fun _ x y => f (x,y))
      (hp.ev.mono fun hp _ _ => (hp.cube _ _).cube _ _)
      (fun i hi => h i _ (by rw [Finset.mem_range] at hi; omega))
    refine ⟨2^k * c, ?_, GRel.pre (b.of_bound (.const_mul _ (.refl _))) hc⟩
    filter_upwards [hp, g] with _ hp g
    apply hp.cube_uncurry
    intro i j he
    rw [show j = k-i by omega]
    exact g.2 i (Finset.mem_range.mpr (by omega))

end Ultra

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
