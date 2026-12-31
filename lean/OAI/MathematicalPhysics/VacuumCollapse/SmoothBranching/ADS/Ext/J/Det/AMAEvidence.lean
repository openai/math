module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det.AMALedger
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.FieldLaws
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Ward
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorRing.Gen

/-!
# Action ledger identities

Use polynomial recipes for support rules at assembled series
and use field identities on each packet.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det

set_option autoImplicit false

@[expose] public section
noncomputable section

section
open ZoomCalc EE.Formal

variable [Zoom] {σ : Type} [Finite σ]

/-! ## From jet recipes back to field operators -/

namespace Evidence

/-- Like `Rest.post`, allowing an auxiliary argument. -/
def file (G : Rest) (lam : Series σ KC) (g h : Series σ MF) (X : K4) :
    Invoice.File σ KC
  | .aux a => ⟨fun n => jet4 (h n) X a⟩
  | .metric a => G.post lam g X (.metric a)
  | .di => G.post lam g X .di
  | .lam => lam
  | .vol => G.post lam g X .vol

variable {G : Rest} {lam : Series σ KC} {g : Series σ MF}

theorem ready (hG : G.Valid) (head : g 0 = G.gc) (h) (X) :
    (file G lam g h X).Ready := by
  change (Series.C (G.gc X).det⁻¹ : Series σ KC) 0 * (packM g X).det 0 = 1
  rw [Series.C_zero, det_zero, head]
  apply inv_mul_cancel₀
  rw [Rest.gc, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  exact (map_ne_zero _).mpr (hG.neg X).ne

section
variable (hG : G.Valid) (head : g 0 = G.gc)
include hG head

theorem mu (h X) :
    (file G lam g h X).mu = pack (vol g G.mu) X := by
  rw [(ready hG head h X).mu_eq, pack_vol, head]
  rfl

theorem inv (h X) :
    (file G lam g h X).inv = packM (upper g) X := by
  rw [(ready hG head h X).inv_eq, packM_upper, head]
  rfl

theorem packed_density (h X) :
    (file G lam g h X).density = packM (density lam (vol g G.mu) g) X := by
  rw [packM_density, Invoice.File.density, mu hG head, inv hG head]; rfl

theorem packed_lagr (h X) :
    (file G lam g h X).lagr = pack (lagr lam (vol g G.mu) g) X := by
  rw [pack_lagr, Invoice.File.lagr, mu hG head, inv hG head]; rfl

theorem packed_boundary (h X) :
    (file G lam g h X).boundary = packV (boundary (vol g G.mu) g h) X := by
  rw [packV_boundary, Invoice.File.boundary, mu hG head, inv hG head]; rfl

variable [Cal.ZoomTheory]

omit hG head in
theorem file_zero (X) : file G lam g 0 X = G.post lam g X := by
  funext a
  cases a with
  | aux a =>
    apply Series.ext
    intro n
    change jet4 0 X a = 0
    rw [Rest.jet4_zero, Pi.zero_apply]
  | _ => rfl

theorem scrap_eq :
    G.scrap lam g = density lam (vol g G.mu) g := by
  apply ext_packM; intro X
  change (G.post lam g X).density = _
  rw [← file_zero]
  exact packed_density hG head 0 X

theorem paper_eq :
    G.paper lam g = lagr lam (vol g G.mu) g := by
  apply ext_pack; intro X
  change (G.post lam g X).lagr = _
  rw [← file_zero]
  exact packed_lagr hG head 0 X

end

/-! ## Closure under recipes -/

/-- Scalar field property stable under the recipe operations. -/
structure Medal (P : MI σ → (K4 → KC) → Prop) : Prop where
  zero (m) : P m 0
  const (c) : P 0 (fun _ => c)
  neg {m f} : P m f → P m (-f)
  add {m f g} : P m f → P m g → P m (f+g)
  mul {m n f g} : P m f → P n g → P (m+n) (f*g)
  D {m f} : P m f → ∀ i, P m (Cal.D i f)

namespace Medal

variable {P : MI σ → (K4 → KC) → Prop} (p : Medal P)
include p

omit [Finite σ] in
theorem recipe {F : K4 → Invoice.File σ KC}
    (atoms : ∀ m a, P m (fun X => F X a m))
    {m d c} {x} (r : Invoice.Recipe m d c x) :
    P m (fun X => x (F X)) := by
  induction r with
  | atom => exact atoms ..
  | zero => exact p.zero _
  | one => exact p.const _
  | half => exact p.const _
  | mono _ _ ih => exact ih
  | neg _ ih => exact p.neg ih
  | add _ _ ih jh => exact p.add ih jh
  | mul _ _ ih jh => exact p.mul ih jh

omit [Finite σ] in
theorem jet {m} {u : MF} (hu : ∀ i j, P m (fun X => u X i j)) (a) :
    P m (fun X => jet4 u X a) := by
  cases a with
  | v i j => exact hu ..
  | d k i j => exact p.D (hu i j) k
  | dd k l i j => exact p.D (p.D (hu i j) l) k

theorem seed {u : K4 → KC} (hu : P 0 u) (m) :
    P m (fun X => (Series.C (u X) : Series σ KC) m) := by
  classical
  by_cases hm : m = 0
  · simpa [hm]
  · simp only [Series.C_apply, ite_eq_right hm]
    exact p.zero _

theorem file_atoms {h : Series σ MF}
    (base : ∀ a, P 0 (fun X => G.base X a))
    (labels : ∀ m, P m (fun _ => lam m))
    (hg : ∀ m i j, P m (fun X => g m X i j))
    (hh : ∀ m i j, P m (fun X => h m X i j))
    (m a) :
    P m (fun X => file G lam g h X a m) := by
  cases a with
  | metric a => exact p.jet (hg m) a
  | aux a => exact p.jet (hh m) a
  | di => exact p.seed (base .di) m
  | vol => exact p.seed (base .vol) m
  | lam => exact labels m

theorem post_atoms
    (base : ∀ a, P 0 (fun X => G.base X a))
    (labels : ∀ m, P m (fun _ => lam m))
    (hg : ∀ m i j, P m (fun X => g m X i j))
    (m a) :
    P m (fun X => G.post lam g X a m) := by
  cases a with
  | metric a => exact p.jet (hg m) a
  | aux _ => exact p.zero _
  | di => exact p.seed (base .di) m
  | vol => exact p.seed (base .vol) m
  | lam => exact labels m

end Medal

variable [ArcTheory] [TransferTheory] [FilterTheory]

/-- Label and shortness at degrees involving certain letters. -/
structure Tone (l : σ → Label) (B : σ → Prop) (m : MI σ) (u : K4 → KC) : Prop where
  reg : Reg u
  flo : Flo (MI.weight l m) u
  short (b) : B b → 0 < m b → Short u

theorem medal_tone (l : σ → Label) (B : σ → Prop) : Medal (Tone l B) where
  zero _ := ⟨.zero, .zero, fun _ _ _ => .zero⟩
  const c := ⟨.const c, by simpa using (Still.const c).flo, by simp⟩
  neg h := ⟨h.reg.neg, h.flo.neg, fun b hb hp => (h.short b hb hp).neg⟩
  add h k := ⟨h.reg.add k.reg, h.flo.add k.flo,
    fun b hb hp => (h.short b hb hp).add (k.short b hb hp)⟩
  mul h k := by
    refine ⟨h.reg.mul k.reg, ?_, ?_⟩
    · rw [MI.weight_add]
      exact h.flo.mul k.flo
    · intro b hb hp
      rcases Nat.add_pos_iff_pos_or_pos.mp hp with a|a
      · exact (h.short b hb a).mono fun _ hx => by rw [Pi.mul_apply, hx, zero_mul]
      · exact (k.short b hb a).mono fun _ hx => by rw [Pi.mul_apply, hx, mul_zero]
  D h i := ⟨h.reg.D i, h.flo.D h.reg.holAt i, fun b hb hp => (h.short b hb hp).D i⟩

section
variable {l : σ → Label} (back : G.BackgroundLaw) (pages : Pages G l g lam)

local notation "P" => Tone l (fun b => Bound b g lam)

include back in
omit [ArcTheory] [TransferTheory] [FilterTheory] in
theorem tone_base (a) : P 0 (fun X => G.base X a) :=
  ⟨back.reg_base a, by simpa using (back.still_base a).flo, by simp⟩

include pages

theorem tone_lam (m) : P m (fun _ => lam m) := by
  by_cases h : lam m = 0
  · rw [h]
    exact (medal_tone ..).zero m
  exact ⟨.const _, (Still.const _).flo.syn (neutral_iff.mp (pages.params _ h)).symm,
    fun _ hb hp => (h (hb m hp).2).elim⟩

omit [ArcTheory] [TransferTheory] [FilterTheory] in
theorem tone_g (m i j) : P m (fun X => g m X i j) :=
  ⟨(pages.wears m).reg.entry i j, (pages.wears m).flo.entry i j,
    fun _ hb hp => (hb m hp).1.entry i j⟩

include back

theorem tone_bill (m) : P m (G.paper lam g m) :=
  let med := medal_tone l (fun b => Bound b g lam)
  med.recipe (med.post_atoms (tone_base back) (tone_lam pages) (tone_g pages)) (Invoice.lagr m)

theorem tone_scrap (m i j) : P m (fun X => G.scrap lam g m X i j) :=
  let med := medal_tone l (fun b => Bound b g lam)
  med.recipe (med.post_atoms (tone_base back) (tone_lam pages) (tone_g pages))
    (Invoice.density m i j)

end

end Evidence

theorem Pages.dressed {G : Rest} {l} {g : Series σ MF} {lam} (h : Pages G l g lam) :
    Dressed G g :=
  ⟨h.head, fun _ => (h.wears _).reg, fun _ => (h.wears _).sym⟩

omit [Finite σ] in
theorem isSymmAt {g : Series σ MF} (reg : ∀ m, Reg (g m)) (sym : ∀ m, SymF (g m)) (X) :
    IsSymmAt g X := fun m =>
  ⟨fun i j => ((reg m).entry i j).holAt X, Filter.Eventually.of_forall (sym m)⟩

omit [Finite σ] in
theorem Dressed.metric {G : Rest} {g : Series σ MF} (h : Dressed G g) (hG : G.Valid) (X) :
    IsMetricAt g X := by
  refine ⟨isSymmAt h.reg h.sym X, ?_⟩
  rw [h.head, Rest.gc, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  exact (map_ne_zero _).mpr (hG.neg X).ne

theorem Dressed.scrap_sym [Cal.ZoomTheory]
    {G : Rest} {g : Series σ MF} (h : Dressed G g) (hG : G.Valid) (lam m) :
    SymF (G.scrap lam g m) := by
  intro X
  have hg := h.metric hG X
  have : (packM (G.scrap lam g) X).IsSymm := by
    rw [Evidence.scrap_eq hG h.head, packM_density, upper_eq_inv hg.det_ne]
    exact hg.jet.density_isSymm hg.jet.isSymm.inv ..
  exact Matrix.IsSymm.ext fun i j => congrArg (· m) (this.apply i j)

namespace Evidence

theorem pave_div_zero [IntegrationTheory] [GenericTheory] {f : Wind}
    (prof : ∀ i, Profile 0 (fun X => f X i)) : pave (EE.Spot.div f) = 0 := by
  let Df (X : K4) (i) := Cal.D i (fun Y => f Y i) X
  change (pave fun X => ∑ i, Df X i) = 0
  rw [pave_sum]
  exact Finset.sum_eq_zero fun i _ => (prof i).pave_D i

variable [ArcTheory] [TransferTheory] [FilterTheory] [Cal.ZoomTheory]
variable {G : Rest} (hG : G.Valid) (back : G.BackgroundLaw)
         {l : σ → Label} {g : Series σ MF} {lam : Series σ KC}
         (pages : Pages G l g lam)

include hG back pages

theorem content : Content G l g lam where
  scrap m :=
    ⟨Reg.matrix (fun i j => (tone_scrap back pages m i j).reg),
     Flo.matrix (fun i j => (tone_scrap back pages m i j).flo),
     pages.dressed.scrap_sym hG lam m⟩
  reg m := (tone_bill back pages m).reg
  flo m := (tone_bill back pages m).flo
  short hb _ hp :=
    ⟨Short.matrix (fun i j => (tone_scrap back pages _ i j).short _ hb hp),
     (tone_bill back pages _).short _ hb hp⟩

omit [Cal.ZoomTheory] in
theorem tone_boundary {t : Series σ MF}
    (ht : ∀ n i j, Tone l (fun a => Bound a g lam) n (fun X => t n X i j))
    (m i) :
    Tone l (fun a => Bound a g lam) m (fun X => boundary (vol g G.mu) g t m X i) := by
  have hmed := medal_tone l (fun i => Bound i g lam)
  have atoms := hmed.file_atoms (tone_base back) (tone_lam pages) (tone_g pages) ht
  have h := hmed.recipe atoms (Invoice.boundary m i)
  simp only [packed_boundary hG pages.head, packV_apply] at h
  exact h

omit [Cal.ZoomTheory] in
theorem boundary_zero' [IntegrationTheory] [GenericTheory] {t : Tensor σ (Fin 4) K KC}
    (ht : ∀ n i j, Tone l (fun a => Bound a g lam) n (fun X => t n X i j))
    {b m} (hb : Bound b g lam) (hp : 0 < (m : MI σ) b) (hn : Neutral (MI.weight l m)) :
    pave (div (boundary (vol g G.mu) g t) m) = 0 := by
  rw [div_apply]
  apply pave_div_zero
  intro i
  have h := tone_boundary hG back pages (t := t) ht m i
  exact ⟨h.reg, h.short _ hb hp, h.flo.syn (neutral_iff.mp hn)⟩

omit [Cal.ZoomTheory] in
/-- Integrated boundary term vanishes. -/
theorem boundary_zero [IntegrationTheory] [GenericTheory] (w : σ → KC)
    {b m} (hb : Bound b g lam) (hp : 0 < (m : MI σ) b) (hn : Neutral (MI.weight l m)) :
    pave (div (boundary (vol g G.mu) g (euler w g)) m) = 0 := by
  have hmed := medal_tone l (fun i => Bound i g lam)
  have ht (n i j) : Tone l (fun a => Bound a g lam) n (fun X => euler w g n X i j) := by
    simp only [euler_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]
    have := hmed.mul (hmed.const (MI.weight w n)) (tone_g pages n i j)
    rw [zero_add] at this
    exact this
  exact boundary_zero' hG back pages (t := euler w g) ht hb hp hn

end Evidence

namespace Evidence

/-! ## Integrate a first variation -/

abbrev Ta (σ : Type) := Tensor σ (Fin 4) K KC
abbrev Sc (σ : Type) := Scalar σ (Fin 4) K KC

theorem pave_pair (g h : Ta σ) (m) :
    pave (pair g h m) = ∑ n ∈ m.box, couple (h n) (g (m-n)) := by
  have : pair g h m = fun X => ∑ n ∈ m.box, pairing (h n) (g (m-n)) X := by
    funext X
    rw [← pack_apply, pack_pair, EE.pair_comm, EE.pair]
    simp only [Series.sum_apply, Series.mul_apply, MI.split_sum_eq, packM_apply, pairing, EE.pair]
    rw [Finset.sum_comm (t := (Finset.univ : Finset (Fin 4))) (s := m.box)]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [this]
  exact pave_sum m.box _

theorem pave_first_variation (w : σ → KC) (L : Sc σ) (D g : Ta σ) (B : Sc σ)
    (h : euler w L = pair D (euler w g) + B)
    (m) (hb : pave (B m) = 0) :
    MI.weight w m * pave (L m) =
      ∑ n ∈ m.box, MI.weight w n * couple (g n) (D (m-n)) := by
  have a : pave (euler w L m) = MI.weight w m * pave (L m) :=
    pave_smul (L m) (MI.weight w m)
  have pave_add' (f g : K4 → KC) : pave (f+g) = pave f + pave g := pave_add f g
  rw [← a, h, Series.add_apply, pave_add', hb, add_zero, pave_pair]
  simp only [euler_apply, couple_smul_left]

structure FirstVariation (G : Rest) : Prop where
  eqn {σ : Type} [Finite σ] {g : Ta σ} (h : Dressed G g) (w : σ → KC) :
    euler w (lagr G.rate (vol g G.mu) g) =
      pair (density G.rate (vol g G.mu) g) (euler w g) +
        div (boundary (vol g G.mu) g (euler w g))

variable [ArcTheory] [TransferTheory] [FilterTheory] [Cal.ZoomTheory]
         [IntegrationTheory] [GenericTheory]

theorem action {G : Rest} (hG : G.Valid) (back : G.BackgroundLaw)
    (fv : FirstVariation G) : ActionRule G where
  euler {σ} _ l g m b i head wears short hn hp := by
    classical
    have p : Pages G l g G.rate := by
      refine ⟨head, fun n => ?_, fun n h => ?_⟩
      · by_cases hn : n = 0
        · rw [hn, head, MI.weight_zero]
          exact ⟨back.reg_gc, back.still_gc.flo, back.sym_gc⟩
        by_cases h : g n = 0
        · rw [h]; exact .zero
        exact wears n hn h
      · obtain rfl : n = 0 := by contrapose! h; simp [Rest.rate, Series.C_apply, h]
        rw [MI.weight_zero, neutral_iff]
        exact .refl _
    have hb : Bound b g G.rate := by
      intro n hn
      have : n ≠ 0 := by rintro rfl; exact (lt_irrefl _ hn)
      refine ⟨?_, by simp [Rest.rate, Series.C_apply, this]⟩
      by_cases h : g n = 0
      · rw [h]; exact .zero
      · exact short n hn h

    let w : σ → KC := fun j => if i = j then 1 else 0
    have hw (n) : MI.weight w n = (n i : KC) := by simp [w, MI.weight]
    have h := pave_first_variation _ _ _ _ _ (fv.eqn p.dressed w) m
      (boundary_zero hG back p w hb hp hn)
    rw [Rest.bill, paper_eq hG head, Rest.hit, scrap_eq hG head]
    simpa only [hw, nsmul_eq_mul] using h

end Evidence

/-! ## First-order differences on letter b -/

variable {R : Type} {b : σ}

/-- Two series agree off b; there is a third carrying
their marked difference. -/
structure Change [Sub R] (b : σ) (u v w : Series σ R) : Prop where
  low (n : MI σ) : n b = 0 → u n = v n
  base (n : MI σ) : n b = 0 → w n = u n
  diff (n : MI σ) : n b = 1 → w n = u n - v n

namespace Change

omit [Finite σ] [Zoom] in
theorem of_mark [Sub R] {u v w : Series σ R}
    (low : ∀ n : MI σ, n b = 0 → u n = v n)
    (base : ∀ n : MI σ, n b = 0 → w n = u n)
    (diff : ∀ n : MI σ, n b = 0 →
      w (n + MI.basis b) = u (n + MI.basis b) - v (n + MI.basis b)) :
    Change b u v w := by
  refine ⟨low, base, fun n hn => ?_⟩
  have le : MI.basis b ≤ n := MI.basis_le_iff.mpr (by omega)
  have h : (n - MI.basis b) b = 0 := by simp [hn]
  simpa only [tsub_add_cancel_of_le le] using diff _ h

omit [Finite σ] [Zoom] in
theorem report [AddCommGroup R] {u v w : Series σ R}
    (h : Change b u v w) (D : R → R)
    (hw : ∀ m, w.lower b m = D (w m)) (m : MI σ) (hm : m b = 0) :
    u (m + MI.basis b) - v (m + MI.basis b) = D (u m) := by

  rw [← h.base m hm, ← hw, Series.lower_apply, hm, zero_add, one_smul, h.diff _ (by simp [hm])]

omit [Zoom] [Finite σ] in
theorem base_le [Sub R] {u v w : Series σ R}
    (h : Change b u v w) {m : MI σ} (hm : m b = 0) (n) (hn : n ≤ m) : w n = u n :=
  h.base n (Nat.eq_zero_of_le_zero ((hn b).trans hm.le))

omit [Zoom] [Finite σ] in
theorem low_le [Sub R] {u v w : Series σ R}
    (h : Change b u v w) {m : MI σ} (hm : m b = 0) (n) (hn : n ≤ m) : u n = v n :=
  h.low n (Nat.eq_zero_of_le_zero ((hn b).trans hm.le))

omit [Zoom] [Finite σ] in
theorem recipe [CommRing R] [Algebra ℚ R] {u v w : Invoice.File σ R}
    (h : ∀ a, Change b (u a) (v a) (w a))
    {n d c} {x : Invoice.File σ R → R} (r : Invoice.Recipe n d c x)
    (hn : n b = 1) :
    x w = x u - x v := by
  refine (r.read (i := MI.basis b) b (by omega) ?_ ?_ ?_).symm
  · intro j _ hj a
    rw [MI.basis_le_iff] at hj
    exact (h a).low j (by omega)
  · intro j le pos a
    have : j b ≤ n b := le b
    exact (h a).diff j (by omega)
  · intro j le a
    apply (h a).base
    simpa [hn] using le b

variable (G : Rest) [Cal.ZoomTheory] {u v w : Series σ MF} {p q r : Series σ KC}
    (hu : Dressed G u) (hv : Dressed G v)
    (metrics : Change b u v w) (params : Change b p q r)

include hu hv metrics params

theorem post (X a) :
    Change b (G.post p u X a) (G.post q v X a) (G.post r w X a) where
  low _ hn := G.post_congr (params.low _ hn) (metrics.low _ hn) X a
  base _ hn := G.post_congr (params.base _ hn) (metrics.base _ hn) X a
  diff n hn := by
    classical
    have h : n ≠ 0 := by rintro rfl; exact Nat.zero_ne_one hn
    cases a with
    | lam => exact params.diff n hn
    | metric a =>
      change jet4 (w n) X a = _
      rw [metrics.diff n hn, Rest.jet4_sub ((hu.reg n).holAt X) ((hv.reg n).holAt X)]
      rfl
    | _ => simp [Rest.post, Series.C_apply, h]

theorem scrap :
    Change b (G.scrap p u) (G.scrap q v) (G.scrap r w) where
  low _ hn := G.scrap_congr (params.low_le hn) (metrics.low_le hn)
  base _ hn := G.scrap_congr (params.base_le hn) (metrics.base_le hn)
  diff n hn := funext fun X => Matrix.ext fun i j =>
    recipe (post G hu hv metrics params X) (Invoice.density n i j) hn

theorem paper :
    Change b (G.paper p u) (G.paper q v) (G.paper r w) where
  low _ hn := G.paper_congr (params.low_le hn) (metrics.low_le hn)
  base _ hn := G.paper_congr (params.base_le hn) (metrics.base_le hn)
  diff n hn := funext fun X => recipe (post G hu hv metrics params X) (Invoice.lagr n) hn

end Change

namespace Evidence

/-! ## Extending in one formal variable -/

section
variable [AddCommGroup R] [Module KC R]

def step (b : σ) (f : R → R) (u : Series σ R) (m : MI σ) : R :=
  if _h : m b = 0 then u m
  else (m b : KC)⁻¹ • f (step b f u (m-MI.basis b))
termination_by m b
decreasing_by simp; omega

def walk (b : σ) (f : R → R) (u : Series σ R) : Series σ R :=
  ⟨step b f u⟩

variable (f : R → R) (u : Series σ R)
omit [Finite σ]

theorem walk_base (m : MI σ) (hm : m b = 0) :
    walk b f u m = u m := by
  rw [walk]
  change step _ _ _ _ = _
  rw [step, dite_eq_left hm]

theorem walk_next (m : MI σ) (hm : m b ≠ 0) :
    walk b f u m = (m b : KC)⁻¹ • f (walk b f u (m-MI.basis b)) := by
  change step _ _ _ _ = _
  rw [step, dite_eq_right hm]; rfl

theorem walk_lower (m : MI σ) : (walk b f u).lower b m = f (walk b f u m) := by
  rw [Series.lower_apply, walk_next _ _ _ (by simp), add_tsub_cancel_right, Pi.add_apply,
    MI.basis_self, ← Nat.cast_smul_eq_nsmul KC, smul_inv_smul₀]
  exact_mod_cast Nat.succ_ne_zero (m b)

theorem walk_induction (P : R → Prop) (pu : ∀ m, P (u m))
    (closure : ∀ x, P x → ∀ c : KC, P (c • f x)) (m : MI σ) :
    P (walk b f u m) := by
  by_cases h : m b = 0
  · rw [walk_base _ _ _ h]
    exact pu m
  rw [walk_next _ _ _ h]
  exact closure _ (walk_induction P pu closure _) _
termination_by m b
decreasing_by simp; omega

theorem walk_change (v : Series σ R)
    (low : ∀ n : MI σ, n b = 0 → u n = v n)
    (diff : ∀ n : MI σ, n b = 0 →
      u (n + MI.basis b) - v (n + MI.basis b) = f (u n)) :
    Change b u v (walk b f u) := by
  apply Change.of_mark low (walk_base f u)
  intro n hn
  have h := walk_lower (b := b) f u n
  rw [walk_base _ _ n hn, Series.lower_apply, hn, zero_add, one_smul] at h
  rw [h, diff n hn]

end

end Evidence

/-! ## Lie derivative of metrics -/

theorem lieCov_entry (Z : Wind) (u : MF) (i j) :
    (fun X => EE.Spot.lieCov Z u X i j) =
      ∑ a, ((fun X => Z X a) * Cal.D a (fun X => u X i j) +
            Cal.D i (fun X => Z X a) * (fun X => u X a j) +
            Cal.D j (fun X => Z X a) * (fun X => u X i a)) := by
  funext X; rw [Finset.sum_apply]; rfl

theorem sym_lieCov (Z : Wind) {u : MF} (s : SymF u) :
    SymF (EE.Spot.lieCov Z u) := by
  apply SymF.iff.mpr
  intro X i j
  have h (i j) : (fun X => u X j i) = fun X => u X i j :=
    funext fun X => s.apply X i j
  apply congrFun (f := fun X => EE.Spot.lieCov Z u X j i)
    (g := fun X => EE.Spot.lieCov Z u X i j)
  rw [lieCov_entry, lieCov_entry]
  apply Finset.sum_congr rfl; intro a _
  rw [h i j, h i a, h a j, add_right_comm]

variable [ArcTheory] [TransferTheory] [FilterTheory]

theorem reg_lieCov {Z : Wind} (h : Reg Z) {u : MF} (hu : Reg u) :
    Reg (EE.Spot.lieCov Z u) := by
  apply Reg.matrix; intro i j; rw [lieCov_entry]
  exact .sum fun a _ =>
    (((h.apply a).mul ((hu.entry i j).D a)).add (((h.apply a).D i).mul (hu.entry a j))).add
      (((h.apply a).D j).mul (hu.entry i a))

/-! ## Gauge Ward from a flow -/

namespace Evidence

/-- Integrate a formal Lie-and-scale variation in a mark variable.
Then the equation density evolves by the Lie derivative, the
action by Lie plus scale. -/
structure Flow (G : Rest) : Prop where
  evolve {σ : Type} [Finite σ] (b : σ)
    {Z : Wind} (hZ : Reg Z) (χ : KC)
    {g : Series σ MF} {lam : Series σ KC}
    (h : Dressed G g)
    (vel : ∀ m, g.lower b m = Lie Z χ (g m))
    (cosmo : ∀ m, lam.lower b m = -(χ * lam m)) :
    (∀ m, (G.scrap lam g).lower b m = EE.Spot.lieDen Z (G.scrap lam g m)) ∧
    (∀ m, (G.paper lam g).lower b m =
      divProduct Z (G.paper lam g m) + χ • G.paper lam g m)

omit [Finite σ] in
theorem dressed_walk {G : Rest} {Z : Wind} (hZ : Reg Z)
    {v : Series σ MF} (h : Dressed G v) (χ : KC) (b : σ) :
    Dressed G (walk b (Lie Z χ) v) where
  head := (walk_base _ _ 0 rfl).trans h.head
  reg := walk_induction _ _ _ h.reg fun _ hx c =>
    ((reg_lieCov hZ hx).add (hx.const_smul χ)).const_smul c
  sym := walk_induction _ _ _ h.sym fun _ hx c =>
    ((sym_lieCov Z hx).add (hx.const_smul χ)).const_smul c

theorem ward [Cal.ZoomTheory] {G : Rest} (flow : Flow G)
    {v w : Duel σ} (hv : Dressed G v) (hw : Dressed G w)
    {Z : Wind} (hZ : Reg Z) {χ : KC}
    (base : ∀ m : Code σ, m none = 0 → v m = w m)
    (marked : ∀ m : Code σ, m none = 0 →
      v (m+mark) - w (m+mark) = Lie Z χ (v m)) :
    Ward G v w Z χ (χ * G.lam) := by
  let f (a : KC) := -(χ * a)
  have c : Change none (G.rate : Series (Option σ) KC)
      (rates G (χ * G.lam)) (walk none f G.rate) := by
    apply walk_change
    · intro m hm
      have : m ≠ mark := by rintro rfl; simp [mark] at hm
      simp [rates, this]
    · classical
      intro m _
      change G.rate (m+mark) - rates _ _ (m+mark) = _
      by_cases hm : m = 0 <;> simp [f, rates, Rest.rate, Series.C_apply, hm]
  have d := walk_change (Lie Z χ) v w base marked
  obtain ⟨s,p⟩ := flow.evolve none hZ χ (dressed_walk hZ hv χ none) (walk_lower _ _)
    (walk_lower f G.rate)
  exact ⟨(Change.scrap G hv hw d c).report _ s,
    (Change.paper G hv hw d c).report (fun u => divProduct Z u + χ • u) p⟩

end Evidence

namespace Evidence

/-! ## Returning from packets to fields -/

omit [ArcTheory] [TransferTheory] [FilterTheory]

theorem nice_C {Z : Wind} (hz : Reg Z) (X) (m) :
    Cal.niceV ((Series.C Z : Series σ Wind) m) X := by
  rw [Cal.niceV_zoom]
  apply Reg.holAt
  classical
  rw [Series.C_apply]
  split
  · exact hz
  · exact .zero

theorem div_smv_C (Z : Wind) (f : Sc σ) (m) :
    div (smv f (Series.C Z)) m = divProduct Z (f m) := by
  have : smv f (Series.C Z) m = fun X i => f m X * Z X i := by
    funext X i
    rw [← packV_apply, packV_smv, packV_C, Pi.smul_apply, smul_eq_mul,
        Series.mul_C_apply, pack_apply]
  rw [div_apply, this]; rfl

variable [Cal.ZoomTheory]

theorem packDV_C (Z : Wind) (X i a) :
    packDV (Series.C Z : Series σ Wind) X i a = Series.C (EE.Spot.dv Z X i a) := by
  classical
  apply Series.ext
  intro n
  rw [packDV, packV_apply, dv_apply, Series.C_apply, Series.C_apply]
  split
  · rfl
  · exact Cal.D_const (x := X) i (0 : KC)

theorem lieCov_C (Z : Wind) (g : Ta σ) (m) :
    lieCov (Series.C Z) g m = EE.Spot.lieCov Z (g m) := by
  funext X; ext i j : 1
  rw [← packM_apply, packM_lieCov, EE.lieCov, Matrix.of_apply]
  simp only [Series.sum_apply, Series.add_apply, packV_C, packDV_C, Series.C_mul_apply]
  rfl

theorem lieDen_C (Z : Wind) (g : Ta σ) (m) :
    lieDen (Series.C Z) g m = EE.Spot.lieDen Z (g m) := by
  funext X; ext i j : 1
  rw [← packM_apply, packM_lieDen, EE.lieDen, Matrix.of_apply]
  simp only [Series.sum_apply, Series.add_apply, Series.sub_apply, packV_C,
    packDV_C, Series.C_mul_apply]
  rfl

abbrev Ve (σ : Type) := EE.Formal.Vector σ (Fin 4) K KC

def FlowResult (b : σ) (χ : KC) (Y : Ve σ) (D : Ta σ) (L : Sc σ) : Prop :=
  D.lower b = lieDen Y D ∧
  L.lower b = div (smv L Y) + χ • L

structure PacketFlow (G : Rest) : Prop where
  eqn {σ : Type} [Finite σ] {b : σ} {Y : Ve σ} {χ : KC}
      {g : Ta σ} {lam : Series σ KC} (h : Dressed G g)
      (ny : ∀ X n, Cal.niceV (Y n) X)
      (vel : g.lower b = lieCov Y g + χ • g)
      (cosmo : lam.lower b = -(Series.C χ * lam)) :
    FlowResult b χ Y (density lam (vol g G.mu) g) (lagr lam (vol g G.mu) g)

theorem FlowResult.out {b : σ} {Z : Wind} {χ : KC}
    {D : Ta σ} {L : Sc σ} (e : FlowResult b χ (Series.C Z) D L) :
    (∀ m, D.lower b m = EE.Spot.lieDen Z (D m)) ∧
    (∀ m, L.lower b m = divProduct Z (L m) + χ • L m) := by
  simp only [e.1, e.2, lieDen_C, Series.add_apply, div_smv_C, Series.smul_apply, implies_true, and_self]

theorem flow {G : Rest} (hG : G.Valid) (p : PacketFlow G) : Flow G where
  evolve b _ hZ χ _ _ h vel cosmo := by
    rw [scrap_eq hG h.head, paper_eq hG h.head]
    apply FlowResult.out
    apply p.eqn h (nice_C hZ)
    · apply Series.ext
      intro m
      rw [vel, Series.add_apply, lieCov_C]; rfl
    · apply Series.ext
      intro m
      rw [cosmo, Series.neg_apply, Series.C_mul_apply]

end Evidence

end

section
open ZoomCalc
variable [Zoom]

/-! ## Lie derivative rules -/

namespace Evidence
open scoped TensorRing.Gen

theorem tensor_identity (z : Fin 4 → KC) (dz : Fin 4 → Fin 4 → KC)
    (u v : Matrix (Fin 4) (Fin 4) KC)
    (du dv : Fin 4 → Matrix (Fin 4) (Fin 4) KC) :
    EE.pair (EE.lieCov z dz u du) v + EE.pair u (EE.lieDen z dz v dv) =
      ∑ i, ((∑ j, ∑ k, (du i j k * v j k + u j k * dv i j k)) * z i +
            EE.pair u v * dz i i) := by
  simp only [EE.pair, EE.lieCov, EE.lieDen, Matrix.of_apply]
  tensor_ring over ℚ

variable [Cal.ZoomTheory] {Z : Wind}

theorem lie_dual (hz : Reg Z) {u v : MF} (hu : Reg u) (hv : Reg v) :
    pairing (EE.Spot.lieCov Z u) v + pairing u (EE.Spot.lieDen Z v) =
      divProduct Z (pairing u v) := by
  funext X
  rw [Pi.add_apply, pairing, pairing, EE.Spot.lieCov, EE.Spot.lieDen, tensor_identity,
    divProduct]
  symm
  apply Finset.sum_congr rfl; intro i _
  have p : Cal.nice (pairing u v) X := Cal.nice_zoom.mpr ((hu.eePair hv).holAt X)
  rw [Cal.D_mul p (Cal.nice_zoom.mpr ((hz.apply i).holAt X))]
  congr 2
  have n j k : Cal.nice (fun Y => u Y j k * v Y j k) X :=
    Cal.nice_zoom.mpr (((hu.entry j k).mul (hv.entry j k)).holAt X)
  unfold pairing EE.pair
  rw [Cal.D_sum (fun j => Cal.nice_sum (n j))]
  apply Finset.sum_congr rfl; intro j _
  rw [Cal.D_sum (n j)]
  exact Finset.sum_congr rfl fun k _ =>
    Cal.D_mul (Cal.nice_zoom.mpr ((hu.entry j k).holAt X))
      (Cal.nice_zoom.mpr ((hv.entry j k).holAt X)) i

theorem lie_light (hz : Horizontal Z) {u : MF} (hl : Light u) :
    Light (EE.Spot.lieCov Z u) := by
  refine ⟨sym_lieCov Z hl.sym, fun X j => ?_⟩
  simp [EE.Spot.lieCov, EE.lieCov, EE.Spot.dm, EE.Spot.dv, hl.row,
        show ∀ i X, _ from hz, Cal.D_const]

theorem lie_null (hz : Horizontal Z) {u : MF} (he : keepOff 1 u = 0) :
    keepOff 1 (EE.Spot.lieDen Z u) = 0 := by
  rw [← keepOff_zero 1, keepOff_eq_iff] at he ⊢
  simp only [Pi.zero_apply, Matrix.zero_apply] at he ⊢
  intro X i j hi hj
  rw [EE.Spot.lieDen, EE.lieDen, Matrix.of_apply]
  apply Finset.sum_eq_zero; intro a _
  simp only [EE.Spot.dm, EE.Spot.dv, Matrix.of_apply,
    he _ i j hi hj, Cal.D_const]
  by_cases ha : a = 1
  · simp [ha, show ∀ i X, _ from hz]
  · simp [he X a j ha hj, he X i a hi ha]

theorem lie_cov_zero (Z : Wind) : EE.Spot.lieCov Z 0 = 0 := by
  funext X; ext i j : 1
  simp [EE.Spot.lieCov, EE.lieCov, EE.Spot.dm, Cal.D_const]

theorem lie_zero (Z : Wind) (χ : KC) : Lie Z χ 0 = 0 := by
  rw [Lie, lie_cov_zero, smul_zero, add_zero]

theorem lie_rules [ArcTheory] [TransferTheory] [FilterTheory]
    (hz : Reg Z) : LieRules Z where
  dual := lie_dual hz
  light he _ _ := lie_light he
  null he _ _ := lie_null he
  wear hz' _ _ hu := by
    refine ⟨reg_lieCov hz hu.reg, Flo.matrix ?_, sym_lieCov Z hu.sym⟩
    intro i j
    rw [lieCov_entry]
    apply Flo.sum; intro a _
    exact (((hz'.apply a).mul ((hu.flo.entry i j).D (hu.reg.entry i j).holAt a)).add
      (((hz'.apply a).D (hz.apply a).holAt i).mul (hu.flo.entry a j))).add
        (((hz'.apply a).D (hz.apply a).holAt j).mul (hu.flo.entry i a))

end Evidence

/-! ## The first mixed Ward identities

We read two or three slots, using the Ward rule at a series with
just individual leaves and their marked changes. For the Killing
identity, the marked metric variation starts above the singleton
level, so we read it via the sparse mixed Hessian rule.
-/

namespace Evidence

variable {σ : Type} [Finite σ]

/-- Spine with head `g`, mark `H`, legs `u` and marked changes `t`. -/
abbrev spine (g H : MF) (u t : σ → MF) : Duel σ :=
  flush g H fun i => (u i, t i)

omit [Finite σ] in
theorem spine_on (P : MF → Prop) {g H : MF} {u t : σ → MF}
    (zero : P 0) (head : P g) (h : P H) (legs : ∀ i, P (u i)) (marks : ∀ i, P (t i))
    (m) : P (spine g H u t m) := by
  by_cases hz : spine g H u t m = 0
  · rw [hz]; exact zero
  rcases flush_support _ _ _ hz with rfl|rfl|⟨i,rfl⟩|⟨i,rfl⟩
  · rw [flush_zero]; exact head
  · rw [flush_mark]; exact h
  · rw [flush_leg]; exact legs i
  · rw [flush_marked]; exact marks i

omit [Finite σ] in
theorem spine_off (g H : MF) (u t : σ → MF) {m : Code σ}
    (hs : m none = 0) (hz : m ≠ 0) (hn : ∀ i, m ≠ leg i) :
    spine g H u t m = 0 ∧ spine g H u t (m+mark) = 0 := by
  classical

  constructor
  · refine flush_other _ _ _ hz ?_ hn ?_
    · rintro rfl; simp [mark] at hs
    · rintro i rfl; simp [leg, mark, MI.basis_apply] at hs
  · refine flush_other _ _ _ (by simp [hz]) (by simpa) ?_ (by simpa)
    intro i e
    have := congrFun e none
    simp [hs, leg, mark, MI.basis_apply] at this

omit [Finite σ] in
theorem spine_change (g : MF) (D : MF → MF) (hd : D 0 = 0) (u : σ → MF)
    {m : Code σ} (hs : m none = 0) :
    let v := spine g (D g) u (D ∘ u)
    let w := spine g 0 u 0
    v m = w m ∧ v (m+mark) - w (m+mark) = D (v m) := by
  dsimp only
  by_cases hz : m = 0
  · simp [hz, spine]
  by_cases hl : ∃ i, m = leg i
  · obtain ⟨i, rfl⟩ := hl
    simp [spine]
  push Not at hl
  simp [spine_off _ _ _ _ hs hz hl, hd]

theorem rates_eq (G : Rest) : rates (ι := σ) G 0 = G.rate := by
  apply Series.ext; intro m; simp [rates]

variable [LedgerTheory] [Cal.ZoomTheory] {G : Rest} (hG : G.Valid)
include hG

theorem spine_ward [ArcTheory] [TransferTheory] [FilterTheory]
    (back : G.BackgroundLaw)
    {Z : Wind} (hz : Reg Z) {χ : KC} (hx : χ * G.lam = 0)
    (u : σ → MF) (hu : ∀ i, Reg (u i)) (su : ∀ i, SymF (u i))
    {m : Code σ} (hs : m none = 0) :
    let D := Lie Z χ
    let v := spine G.gc (D G.gc) u (D ∘ u)
    let w := spine G.gc 0 u 0
    G.hit v (m+mark) - G.hit w (m+mark) = EE.Spot.lieDen Z (G.hit v m) := by
  intro D v w
  have r {a} (ha : Reg a) : Reg (D a) := (reg_lieCov hz ha).add (ha.const_smul χ)
  have s {a} (ha : SymF a) : SymF (D a) := (sym_lieCov Z ha).add (ha.const_smul χ)
  have hv : Dressed G v :=
    ⟨flush_zero .., spine_on _ .zero back.reg_gc (r back.reg_gc) hu (fun i => r (hu i)),
     spine_on _ .zero back.sym_gc (s back.sym_gc) su (fun i => s (su i))⟩
  have hw : Dressed G w :=
    ⟨flush_zero .., spine_on _ .zero back.reg_gc .zero hu (fun _ => Reg.zero),
     spine_on _ .zero back.sym_gc .zero su (fun _ => SymF.zero)⟩

  have h := (LedgerTheory.ward hG hv hw hz (χ := χ)
    (fun _ hh => (spine_change _ D (lie_zero ..) u hh).1)
    (fun _ hh => (spine_change _ D (lie_zero ..) u hh).2)).scrap m hs
  rw [hx, rates_eq] at h
  exact h

/-- In the marked cubic term we can change the mark on one
leg; the effect on the density is via the Hessian. -/
theorem spine_step (H : MF) (u t s : σ → MF)
    {i j : σ} (hne : i ≠ j) (same : ∀ k, k ≠ i → t k = s k)
    (ht : Reg (t i)) (hs : Reg (s i)) :
    let v := spine G.gc H u t
    let w := spine G.gc H u s
    G.hit v (leg i + leg j + mark) - G.hit w (leg i + leg j + mark) =
      G.D2 (u j) (t i - s i) := by
  classical
  have low (m : Code σ) (_ : m ≤ leg i + mark + leg j) (hle : ¬ leg i + mark ≤ m) :
      spine G.gc H u t m = spine G.gc H u s m := by
    by_cases e : ∃ k, m = leg k + mark
    · obtain ⟨k, rfl⟩ := e
      rw [flush_marked, flush_marked]
      exact same k (by rintro rfl; exact hle le_rfl)
    simp [spine, flush, e]
  have top (f : σ → MF) : spine G.gc H u f (leg i + mark + leg j) = 0 := by
    rw [add_right_comm]
    exact (spine_off _ _ _ _ (by simp [leg, MI.basis_apply]) (by simp [leg]) (by
      intro k e; have := congrArg MI.size e; simp [leg] at this)).2

  dsimp only
  rw [add_right_comm, hG.hit_sub_mark (flush_zero ..) (by simp [leg])
        (by simp [leg, mark, MI.basis_apply, Ne.symm hne]) low,
      top, top, sub_self, LedgerTheory.L_zero hG, zero_add, flush_leg,
      flush_marked, flush_marked]
  · rw [flush_marked]; exact ht
  · rw [flush_marked]; exact hs
  · rw [top]; exact .zero
  · rw [top]; exact .zero

theorem spine_two (law : G.HessLaw) (H : MF) (u t : Bool → MF)
    (ht : ∀ i, Reg (t i)) :
    let m := leg false + leg true + mark
    G.hit (spine G.gc H u t) m - G.hit (spine G.gc H u 0) m =
      G.D2 (t false) (u true) + G.D2 (u false) (t true) := by
  let s (i : Bool) := if i then t i else 0
  have a := spine_step hG H u t s (i := false) (j := true)
    (by decide) (by simp [s]) (ht _) Reg.zero
  have b := spine_step hG H u s 0 (i := true) (j := false)
    (by decide) (by simp [s]) (ht true) Reg.zero
  simp only [s, ite_false, Bool.false_eq_true, sub_zero] at a
  simp only [s, ite_true, Pi.zero_apply, sub_zero] at b
  rw [add_comm (leg true)] at b
  dsimp only
  rw [law.D2_comm (t false), ← a, ← b, sub_add_sub_cancel]

omit [LedgerTheory] [Cal.ZoomTheory] in
theorem spine_single (H : MF) (u t : σ → MF) (i) :
    G.hit (spine G.gc H u t) (leg i) = G.L (u i) := by
  rw [hG.hit_basis (flush_zero ..), flush_leg]

omit [LedgerTheory] [Cal.ZoomTheory] in
theorem spine_mixed (H : MF) (u t : σ → MF) (i) :
    G.hit (spine G.gc H u t) (leg i + mark) = G.L (t i) + G.D2 H (u i) := by
  rw [add_comm (leg i), hG.hit_pair (flush_zero ..) (by simp),
    add_comm mark (leg i), flush_marked, flush_mark, flush_leg]

omit [Cal.ZoomTheory] in
theorem spine_pair (H : MF) (u t : Bool → MF) :
    G.hit (spine G.gc H u t) (leg false + leg true) = G.D2 (u false) (u true) := by
  unfold spine; rw [flush_hit_pair hG _ _ (by decide)]

theorem gauge_rules [ArcTheory] [TransferTheory] [FilterTheory]
    (back : G.BackgroundLaw) (law : G.HessLaw)
    {Z : Wind} (hz : Reg Z) : GaugeRules G Z where
  first χ hx u hu su := by
    classical
    have s := spine_ward hG back hz hx (fun _ => u) (fun _ => hu) (fun _ => su)
      (m := leg ()) (by simp [leg, MI.basis_apply])
    simpa only [spine_mixed hG, spine_single hG, Function.comp_apply,
      Pi.zero_apply, law.D2_zero, law.L_zero, add_zero, sub_zero] using s
  killing hK x y hx hy sx sy := by
    classical
    let u (i : Bool) := if i then y else x
    have hu : ∀ i, Reg (u i) := by rintro (_|_); exact hx; exact hy
    have su : ∀ i, SymF (u i) := by rintro (_|_); exact sx; exact sy
    have s := spine_ward hG back hz (zero_mul _) u hu su
      (m := leg false + leg true) (by simp [leg, MI.basis_apply])
    have : Lie Z 0 = EE.Spot.lieCov Z := funext fun _ => by simp [Lie]
    have r (i) : Reg ((EE.Spot.lieCov Z ∘ u) i) := reg_lieCov hz (hu i)
    simp only [this, hK, spine_two hG law 0 u _ r, spine_pair hG] at s
    simp only [u, Function.comp_apply, ite_true, Bool.false_eq_true, ite_false] at s
    exact s

end Evidence

omit [Zoom] in
theorem Evidence.gaugeTheory [LedgerTheory] [ArcTheory] [TransferTheory] [FilterTheory]
    [Cal.ZoomTheory] (fields : ∀ [Zoom] {G : Rest}, G.Valid → G.FieldLaws) :
    GaugeTheory where
  lie := Evidence.lie_rules
  gauge hG _ := Evidence.gauge_rules hG (fields hG).toBackgroundLaw (fields hG).toHessLaw

end

open ZoomCalc EE.Formal
namespace Evidence

/-! ## Read the local Einstein variation identities -/

variable [Zoom] {σ : Type} [Finite σ]

theorem euler_rate (G : Rest) (w : σ → KC) : euler w G.rate = 0 := by
  classical
  apply Series.ext
  intro n
  by_cases h : n = 0 <;> simp [h, euler_apply, Rest.rate, Series.C_apply]

theorem pack_smul_C (a : KC) (f : Sc σ) (X) :
    pack (a • f) X = Series.C a * pack f X := by
  apply Series.ext; intro n; rw [Series.C_mul_apply]; rfl

variable [Cal.ZoomTheory] {G : Rest} (hG : G.Valid) (back : G.BackgroundLaw)
include hG back

theorem volume {g : Ta σ} (h : Dressed G g) (X) : IsVolumeAt g (vol g G.mu) X := by
  refine (h.metric hG X).isVolumeAt (back.volumeAt X).1
    (Filter.Eventually.of_forall fun y => ?_)
  change algebraMap K KC (EE.Spot.vol G.g y) ^ 2 = _
  rw [← map_pow, EE.Spot.vol_sq, abs_of_neg (hG.neg y), map_neg, RingHom.map_det, h.head]
  rfl

variable [EE.Theory]

theorem firstVariation : FirstVariation G where
  eqn h w := by
    apply ext_pack
    intro X
    have hg := h.metric hG X
    have hv := volume hG back h X
    rw [hg.euler_lagr _ hv, euler_rate, mul_zero, add_zero,
      hg.first_variation _ hv (hg.isSymmAt.euler w), pack_add, pack_pair]

theorem packetFlow : PacketFlow G where
  eqn {σ} _ {b Y χ g lam} h ny vel cosmo := by
    have card : Fintype.card (Fin 4) = 4 := Fintype.card_fin _
    constructor
    · apply ext_packM; intro X
      have hg := h.metric hG X
      have hv := volume hG back h X
      rw [hg.lower_density _ hv, vel, cosmo, linDensity_add _ _ _
          (nice_lieCov (ny X) hg.nice) (hg.isSymmAt.smul χ).nice,
        linDensity_smul _ _ _ _ hg.nice, hg.linDensity_self card, hg.linDensity_lie _ hv (ny X)]
      rw [smul_smul, mul_neg, mul_left_comm _ (Series.C χ), neg_smul, add_neg_cancel_right]
    · apply ext_pack; intro X
      have hg := h.metric hG X
      have hv := volume hG back h X
      rw [hg.lower_lagr _ hv, vel, cosmo, linLagr_add _ _ _
          (nice_lieCov (ny X) hg.nice) (hg.isSymmAt.smul χ).nice,
        linLagr_smul _ _ _ _ hg.nice, hg.linLagr_self card, hg.linLagr_lie _ hv (ny X),
        pack_add, pack_smul_C]
      rw [smul_eq_mul, mul_add, mul_neg, mul_left_comm _ (Series.C χ), ← add_assoc, add_neg_cancel_right]

end Evidence

theorem Evidence.ledgerTheory [ArcTheory] [TransferTheory] [FilterTheory]
    [IntegrationTheory] [GenericTheory] [Cal.ZoomTheory] [EE.Theory]
    (fields : ∀ [Zoom] {G : Rest}, G.Valid → G.FieldLaws) :
    LedgerTheory where
  content hG := Evidence.content hG (fields hG).toBackgroundLaw
  L_zero hG := (fields hG).L_zero
  action hG :=
    let back := (fields hG).toBackgroundLaw
    Evidence.action hG back (Evidence.firstVariation hG back)
  ward hG :=
    let back := (fields hG).toBackgroundLaw
    Evidence.ward (Evidence.flow hG (Evidence.packetFlow hG back))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det
