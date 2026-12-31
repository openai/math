module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FirstStatTone
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Stat.ConeCheck -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Auer -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Tone API: basic properties

Basic operations for estimating torus fields.

* First the spatial estimates (`ToneS`). Addition, integration etc.:
  instead of proving separate versions for matrix bounds, deterministic
  bounds and continuity, we check uniform estimates in any one compatible
  internal cone (see `via` and the file `ConeCheck`). Spatial operators:
  see `map` (applying `ToneMap`, defined just using operator bounds in
  sup norm or in L² depending on the mode).
* Then corresponding API for spacetime (`ToneT`), using `ToneS` on
  slices, or in the slab case directly on spacetime. `map` here applies
  a family of spatial operators, assuming a continuous periodic result.

Still without packet (frequency localization) hypotheses; see `PriceAPI`
for further estimates, including using frequency bounds.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Stat

open scoped Accelerate FastAdditive

public section
noncomputable section
set_option autoImplicit false

open MeasureTheory

-- begin internal
-- For the mode-indexed constructor fields not applicable.

local macro "wrongMode" : term => `(fun e => (nomatch e))

-- end internal

open Torus

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {N : Scale} {d : ℕ} {m : Mode} {e e' l : ℝ}
variable {P P' A B A' B' : ℋ Type} [∀ [Cur], Fintype A] [∀ [Cur], Fintype B]
  [∀ [Cur], Fintype A'] [∀ [Cur], Fintype B']

theorem Few.const (ι : Type) [Fintype ι] : Few N ι := /-impl-/ (N.const_bd _).modt

theorem Few.prod (h : Few N A) (h' : Few N B) : Few N (A × B) := /-impl-/ h.couple h'

namespace ToneS

variable {f g : ℋ (P → A → B → X d → E)}

-- begin internal

private def ChecksTone (N : Scale) (m : Mode) (q : ℋ (Checks P A B d E)) : Prop :=
  ∀ {f : ℋ (P → A → B → X d → E)} {e}, ToneS N m e f →
    ∀ r, e < r → Ev (q (N.val ^ r) f)

private lemma ChecksTone.get {q : ℋ (Checks P A B d E)}
    (hq : ChecksTone N m q) (h : ToneS N m e f) :
    ∃ c : ℋ ℝ, N.Bd e c ∧ Ev (q c f) := by
  obtain ⟨c, hc, _, h⟩ := tighten (p := fun c => q c f) (hq h)
  exact ⟨_, hc, h⟩

private lemma ChecksTone.all {q : ℋ (Checks P A B d E)}
    {ι : ℋ Type} [∀ [Cur], Nonempty ι]
    {s : ℋ (ι → Prop)} {f : ℋ (ι → P → A → B → X d → E)}
    (hq : ChecksTone N m q) (h : ∀ i : ℋ ι, Ev (s i) → ToneS N m e (f i)) :
    ∃ c : ℋ ℝ, N.Bd e c ∧ Ev (0 < c) ∧ Ev (∀ i, s i → q c (f i)) :=
  tighten (p := fun c => ∀ i, s i → q c (f i)) fun _ hr =>
    Ev.forall_dep.mpr fun i => Ev.imp_iff.mpr fun hi => hq (h i hi) _ hr

private lemma via
    (h : ∀ q : ℋ (Checks P A B d E), Ev (ConeCheck q) → ChecksTone N m q →
      ∀ r, e < r → Ev (q (N.val ^ r) f)) : ToneS N m e f := by
  constructor
  · exact h _ (Ev.all ConeCheck.first) (fun hf _ _ => hf.cper) _ (lt_add_one _)
  · intro hm p x r hr
    exact (h _ (Ev.all (ConeCheck.point p x)) (fun hf _ hs =>
      hf.cper.and (bd_le (hf.sup hm p x) hs)) _ hr).mono fun hf =>
      (Real.norm_of_nonneg (rss_nonneg _)).trans_le hf.2
  · intro hm p r hr
    exact (h _ (Ev.all (ConeCheck.rms p continuous_id)) (fun hf _ hs =>
      hf.cper.and (bd_le (hf.mass hm p) hs)) _ hr).mono fun hf =>
      (Real.norm_of_nonneg (rss_nonneg _)).trans_le hf.2
  · intro hm J _ hj s hs r hr
    exact (h _ (hs.mono fun hs => ConeCheck.white hs (fun a (_ : B × J) => a)
      (fun _ i => i.1) (fun _ i => i.2))
      (fun hf _ ht => hf.cper.and (hf.pos hm hj _ hs _ ht)) _ hr).mono fun hf => hf.2
  · intro hm J _ hj s hs r hr
    exact (h _ (hs.mono fun hs => ConeCheck.white hs (fun (i : A × J) _ => i.1)
      (fun _ b => b) (fun i _ => i.2))
      (fun hf _ ht => hf.cper.and (hf.neg hm hj _ hs _ ht)) _ hr).mono fun hf => hf.2

-- end internal

theorem mono (h : ToneS N m e f) (he : e ≤ e') : ToneS N m e' f := /-impl-/
  via fun _ _ ht _ hr => ht h _ (he.trans_lt hr)

theorem close (h : ∀ b, e < b → ToneS N m b f) : ToneS N m e f := /-impl-/ by
  refine via fun _ _ ht r hr => ?_
  obtain ⟨s, hs, hsr⟩ := exists_between hr
  exact ht (h _ hs) _ hsr

theorem congr (h : ToneS N m e f) (he : Ev (f = g)) : ToneS N m e g := /-impl-/ by
  refine via fun _ _ ht _ hr => ?_
  evt [ht h _ hr, he] with h he
  rwa [← he]

theorem zero : ToneS N m e (fun (_ : P) (_ : A) (_ : B) (_ : X d) => (0 : E)) := /-impl-/ by
  refine via fun _ hq _ _ _ => hq.mono fun hq => ?_
  exact hq.mono hq.zero (Real.rpow_nonneg N.pos.le _)

theorem add (h : ToneS N m e f) (h' : ToneS N m e g) :
    ToneS N m e (fun p a b x => f p a b x + g p a b x) := /-impl-/ by
  refine via fun _ hq ht _ hr => ?_
  obtain ⟨c, hc, h⟩ := ht.get h
  obtain ⟨c', hc', h'⟩ := ht.get h'
  evt [hq, h, h', bd_le (hc.add hc') hr] with hq h h' he
  exact hq.mono (hq.add h h') he

theorem smul {c : ℋ ℝ} (h : ToneS N m e f) (hc : N.Bd l c) :
    ToneS N m (l+e) (fun p a b x => c • f p a b x) := /-impl-/ by
  refine via fun _ hq ht _ hr => ?_
  obtain ⟨b, hb, h⟩ := ht.get h
  evt [hq, h, bd_le (hc.norm.mul hb) hr] with hq h he
  exact hq.mono (hq.smul c h) he

theorem negF (h : ToneS N m e f) : ToneS N m e (fun p a b x => -f p a b x) := /-impl-/ by
  simpa using h.smul (N.const_bd (-1 : ℝ))

theorem sub (h : ToneS N m e f) (h' : ToneS N m e g) :
    ToneS N m e (fun p a b x => f p a b x - g p a b x) := /-impl-/ by
  simp only [sub_eq_add_neg]
  exact h.add h'.negF

theorem finsetSum {ι : ℋ Type} [∀ [Cur], Nonempty ι]
    {s : ℋ (Finset ι)} {u : ℋ (ι → P → A → B → X d → E)}
    (hs : N.Bd l (Nat.cast (R := ℝ) s.card))
    (h : ∀ i : ℋ ι, Ev (i ∈ s) → ToneS N m e (u i)) :
    ToneS N m (l+e) (fun p a b x => ∑ i ∈ s, u i p a b x) := /-impl-/ by
  refine via fun _ hq ht _ hr => ?_
  obtain ⟨c, hc, _, h⟩ := ht.all (s := fun i => i ∈ s) (f := u) h
  evt [hq, h, bd_le (hs.mul hc) hr] with hq h he
  refine hq.mono (hq.sum (c := fun _ => c) h) ?_
  simpa using he

/-- Integrate with a real weight. Need only qualitative domination for continuity.
The weighted product should be measurable; u itself needn't be. -/
theorem integral [FiniteDimensional ℝ E]
    {Y : Type} [Nonempty Y] [MeasurableSpace Y]
    {μ : ℋ (Measure Y)} {s : ℋ (Set Y)} {w : ℋ (Y → ℝ)}
    {u : ℋ (Y → P → A → B → X d → E)}
    (hs : Ev (∀ᵐ y ∂μ, y ∈ s))
    (hw : Ev (Integrable w μ)) (hc : N.Bd l (∫ y, |w y| ∂μ))
    (hm : Ev (∀ p a b x, AEStronglyMeasurable (fun y => w y • u y p a b x) μ))
    (hd : Ev (∀ p a b, ∃ c, Integrable c μ ∧
      ∀ᵐ y ∂μ, ∀ x, ‖w y • u y p a b x‖ ≤ c y))
    (h : ∀ y : ℋ Y, Ev (y ∈ s) → ToneS N m e (u y)) :
    ToneS N m (l+e) (fun p a b x => ∫ y, w y • u y p a b x ∂μ) := /-impl-/ by
  refine via fun q hq ht r hr => ?_
  obtain ⟨c, hc', _, h⟩ := ht.all (s := fun y => y ∈ s) (f := u) h
  have he := (hc.mul hc').ev_lt (N.pow_mag r).lo hr
  evt [he, hs, hw, hm, hd, h, hq]
  have hi : ∀ᵐ y ∂μ, q (|w y| * c) (w y • u y) :=
    hs.mono fun y hy => hq.smul (w y) (h y hy)
  refine hq.integral (hw.abs.mul_const _) (fun p a b =>
    ⟨hi.mono fun _ hy => hq.cp hy p a b, hm p a b, hd p a b⟩) hi ?_
  rw [integral_mul_const]
  exact (le_abs_self _).trans_lt (he.trans_eq
    (Real.norm_of_nonneg (Real.rpow_nonneg N.pos.le _)))

/-- Better than all powers pointwise ⇒ any price (polynomial label sets). -/
theorem negl [∀ [Cur], Nonempty P] [∀ [Cur], Nonempty A] [∀ [Cur], Nonempty B]
    (hA : Few N A) (hB : Few N B) (hc : Ev (∀ p a b, CPer (f p a b)))
    (h : ∀ (p : ℋ P) (a : ℋ A) (b : ℋ B) (x : ℋ (X d)), N.Negl (f p a b x)) :
    ToneS N m e f := /-impl-/ by
  have hs (r : ℝ) : Ev (∀ p a b x, ‖f p a b x‖ ≤ N.val ^ r) :=
    Ev.forall_dep.mpr fun p => Ev.forall_dep.mpr fun a =>
      Ev.forall_dep.mpr fun b => Ev.forall_iff.mpr fun x =>
        h p a b x _ _ (sub_one_lt r)
  have hm (r : ℝ) : Ev (∀ p a b, Torus.mass (f p a b) ≤ N.val ^ r) := by
    evt [hc, hs r] with hc hs
    exact fun p a b => mass_le (hc p a b).1 (hs p a b)
  refine ⟨hc, ?_, ?_, ?_, ?_⟩
  · exact fun _ p x => bd_rss_coarse (hA.prod hB) fun r =>
      (hs r).mono fun hs _ => hs p _ _ x
  · exact fun _ p => bd_rss_coarse (hA.prod hB) fun r =>
      (hm r).mono fun hm _ => (Real.norm_of_nonneg (mass_nonneg _)).trans_le (hm p _ _)
  · intro _ J _ hj s h
    refine white_coarse hA (hB.prod hj) fun r => ?_
    evt [h, hc, hm r] with h hc hm
    exact fun p a i => (le_rss _ _).trans ((h.bound (hc p a i.1)).trans (hm ..))
  · intro _ J _ hj s h
    refine white_coarse (hA.prod hj) hB fun r => ?_
    evt [h, hc, hm r] with h hc hm
    exact fun p i b => (le_rss _ _).trans ((h.bound (hc p i.1 b)).trans (hm ..))

theorem toSlice (h : ToneS N .sup e f) : ToneS N .slice e f := /-impl-/ by
  refine ⟨h.cper, wrongMode, ?_, wrongMode, wrongMode⟩
  intro _ p r hr
  have hs : Ev (∀ x, ‖rss (fun i : A × B => f p i.1 i.2 x)‖ ≤ N.val ^ r) :=
    Ev.forall_iff.mpr fun x => h.sup rfl p x r hr
  evt [hs, h.cper] with hs hc
  rw [Real.norm_of_nonneg (rss_nonneg _), rss_mass]
  · exact mass_le (rss_continuous fun i : A × B => (hc p i.1 i.2).1) hs
  · exact fun i => (hc p i.1 i.2).1

/-- A deterministic estimate without input labels gives a white one
(the field can be its own feature). -/
theorem toPos [∀ [Cur], Nonempty P]
    {u : ℋ (P → Unit → B → X d → E)}
    (h : ToneS N .slice e u) : ToneS N .pos e u := /-impl-/ by
  refine ⟨h.cper, wrongMode, wrongMode, ?_, wrongMode⟩
  intro _ J _ _ s hs r hr
  have hm : Ev (∀ p, rss (fun i : Unit × B => Torus.mass (u p i.1 i.2)) ≤ N.val ^ r) :=
    Ev.forall_dep.mpr fun p => bd_le (h.mass (.inl rfl) p) hr
  evt [hm, hs, h.cper] with hm hs hc
  refine ww_vector (fun p => ?_) (Real.rpow_nonneg N.pos.le _)
  refine le_trans ?_ (hm p)
  rw [rss_prod, rss_prod (ι := Unit), rss_unique (ι := Unit), Real.norm_of_nonneg (rss_nonneg _)]
  exact rss_mono fun i => (Real.norm_of_nonneg (rss_nonneg _)).trans_le
    ((hs.bound (hc p default i)).trans (le_abs_self _))

theorem reparam (h : ToneS N m e f) (q : ℋ (P' → P)) :
    ToneS N m e (fun p => f (q p)) := /-impl-/ by
  refine ⟨h.cper.mono fun hc _ _ _ => hc .., fun hm p => h.sup hm (q p),
    fun hm p => h.mass hm (q p), ?_, ?_⟩
  · intro hm J _ hj s hs _ hr
    exact (h.pos hm hj s hs _ hr).mono fun h => h.compParam _
  · intro hm J _ hj s hs _ hr
    exact (h.neg hm hj s hs _ hr).mono fun h => h.compParam _

theorem reindex (h : ToneS N m e f)
    {α : ℋ (A' → A)} {β : ℋ (B' → B)}
    (hα : Ev (Function.Injective α)) (hβ : Ev (Function.Injective β)) :
    ToneS N m e (fun p a b => f p (α a) (β b)) := /-impl-/ by
  refine ⟨h.cper.mono fun hc _ _ _ => hc .., ?_, ?_, ?_, ?_⟩
  · intro hm p x
    refine smaller (h.sup hm p x) (Ev.all (rss_nonneg _)) ?_
    evt [hα, hβ]
    simpa only [Prod.map_fst, Prod.map_snd] using
      rss_restrict (fun i : A×B => f p i.1 i.2 x) (hα.prodMap hβ)
  · intro hm p
    refine smaller (h.mass hm p) (Ev.all (rss_nonneg _)) ?_
    evt [hα, hβ]
    simpa only [Prod.map_fst, Prod.map_snd] using
      rss_restrict (fun i : A×B => Torus.mass (f p i.1 i.2)) (hα.prodMap hβ)
  · intro hm J _ hj s hs
    exact ((h.pos hm hj s hs).restrict_in hα).restrict_out (f := Prod.map β id)
      (hβ.mono fun h => h.prodMap Function.injective_id)
  · intro hm J _ hj s hs
    exact ((h.neg hm hj s hs).restrict_out hβ).restrict_in (f := Prod.map α id)
      (hα.mono fun h => h.prodMap Function.injective_id)

-- begin internal

private lemma braid {A I J : Type} :
    Function.Injective (fun x : (A × I) × J => ((x.1.1, x.2), x.1.2)) :=
  fun _ _ e => congrArg (fun x : (A × J) × I => ((x.1.1, x.2), x.1.2)) e

-- end internal

/-- Tensor with an identity on extra labels. -/
theorem amp (h : ToneS N m e f) (hm : m = .pos ∨ m = .neg)
    (I : ℋ Type) [∀ [Cur], Fintype I] [∀ [Cur], DecidableEq I] :
    ToneS N m e (fun p (a : A × I) (b : B × I) =>
      if a.2 = b.2 then f p a.1 b.1 else 0) := /-impl-/ by
  constructor
  · evt [h.cper] with hc
    intro p a b
    split
    · exact hc ..
    · exact CPer.zero
  · intro em
    rcases hm with rfl | rfl <;> cases em
  · rintro (em | em)
    all_goals rcases hm with rfl | rfl <;> cases em
  · intro em J _ hj s hs
    refine (((h.pos em hj s hs).amp I).restrict_out
      (f := fun x : (B × I) × J => ((x.1.1, x.2), x.1.2))
      (Ev.all (fun [_inst : Cur] => braid))).congr ?_
    evt [hs]
    funext p a i
    dsimp only
    split
    · rfl
    · rw [hs.zero]; rfl
  · intro em J _ hj s hs
    refine (((h.neg em hj s hs).amp I).restrict_in
      (f := fun x : (A × I) × J => ((x.1.1, x.2), x.1.2))
      (Ev.all (fun [_inst : Cur] => braid))).congr ?_
    evt [hs]
    funext p i b
    dsimp only
    split
    · rfl
    · rw [hs.zero]; rfl

/-- Start a white estimate in both orientations when there are no parameters. -/
theorem entry {u : ℋ (A → X d → E)}
    (hu : Ev (∀ i, CPer (u i)))
    (h : ∀ x : ℋ (A → ℝ), Ev (rss x ≤ 1) →
      N.Bd e (Torus.mass fun y => ∑ i, x i • u i y)) :
    ToneS N .pos e (fun (_ : P) i (_ : Unit) => u i) ∧
    ToneS N .neg e (fun (_ : P) (_ : Unit) i => u i) := /-impl-/ by
  obtain ⟨c, hc, _, he⟩ := tighten (N := N) (e := e) (p := fun r => ∀ x : A → ℝ, rss x ≤ 1 →
    Torus.mass (fun y => ∑ i, x i • u i y) ≤ r) fun _ hr =>
    Ev.forall_dep.mpr fun x => Ev.imp_iff.mpr fun hx => bd_le (h x hx) hr
  constructor
  · refine ⟨hu.mono (fun h _ i _ => h i), wrongMode, wrongMode, ?_, wrongMode⟩
    intro _ J _ _ s hs
    refine white_const P (smaller (hc.add hc) (Ev.all (op_nonneg _)) ?_)
    evt [hu, hs, he]
    have hi : Function.Injective (@Prod.snd Unit J) :=
      fun _ _ => Prod.ext (Subsingleton.elim ..)
    exact (op_restrict_out (fun i => s (u i)) hi).trans (hs.matrix hu he)
  · refine ⟨hu.mono (fun h _ _ i => h i), wrongMode, wrongMode, wrongMode, ?_⟩
    intro _ J _ _ s hs
    refine white_const P (smaller (hc.add hc) (Ev.all (op_nonneg _)) ?_)
    evt [hu, hs, he]
    have hi : Function.Injective (@Prod.snd Unit J) :=
      fun _ _ => Prod.ext (Subsingleton.elim ..)
    rw [← op_swap]
    exact (op_restrict_out (fun i => s (u i)) hi).trans (hs.matrix hu he)

-- begin internal

private lemma white_unscale {v : ℋ (P → A → B → ℂ)} {r : ℋ ℝ}
    (hr : N.Bd l r) (hp : Ev (0 < r)) (h : White N e (r⁻¹ • v)) :
    White N (l+e) v := by
  obtain ⟨_, hb, hw⟩ := h.get
  refine white_of (hr.norm.mul hb) ?_
  evt [hp, hw]
  have hh := hw.real_smul r
  rwa [smul_inv_smul₀ hp.ne'] at hh

private theorem map_aux (h : ToneS N m e f)
    {L : ℋ ((X d → E) → X d → F)} {c : ℋ ℝ}
    (hL : Ev (ToneMap m c L)) (hc : N.Bd l c)
    (hsup : m = .sup → ∀ (p : ℋ P) (x : ℋ (X d)),
      N.Bd (l+e) (rss fun i : A × B => L (f p i.1 i.2) x)) :
    ToneS N m (l+e) (fun p a b => L (f p a b)) := by
  obtain ⟨r, hr, hp, hcr⟩ := tighten (p := fun r => c ≤ r) (fun _ he => bd_le hc he)
  constructor
  · evt [h.cper, hL] with hf hL
    exact fun p a b => hL.cper (hf p a b)
  · exact hsup
  · intro hm p
    have hne : m ≠ .sup := by rcases hm with rfl | rfl <;> decide
    refine smaller (hc.mul (h.mass hm p)) (Ev.all (rss_nonneg _)) ?_
    evt [h.cper, hL] with hf hL
    refine rss_le_mul _ hL.nonneg (fun i => ?_)
    rw [Real.norm_of_nonneg (mass_nonneg _), Real.norm_of_nonneg (mass_nonneg _)]
    exact hL.mass hne (hf p i.1 i.2)
  · intro hm J _ hj s hs
    have ht : Ev (Sample (fun u => r⁻¹ • s (L u))) := by
      evt [hs, hL, hp, hcr]
      exact hL.sample (by rw [hm]; decide) hs hp hcr
    exact white_unscale hr hp (h.pos hm hj _ ht)
  · intro hm J _ hj s hs
    have ht : Ev (Sample (fun u => r⁻¹ • s (L u))) := by
      evt [hs, hL, hp, hcr]
      exact hL.sample (by rw [hm]; decide) hs hp hcr
    exact white_unscale hr hp (h.neg hm hj _ ht)

-- end internal

theorem translate (h : ToneS N m e f) (y : ℋ (X d)) :
    ToneS N m e (fun p a b x => f p a b (x+y)) := /-impl-/ by
  rw [← zero_add e]
  refine h.map_aux (L := fun f x => f (x+y)) (Ev.all (toneMap_translate y))
    (N.const_bd _) (fun hm p x => ?_)
  rw [zero_add]
  exact h.sup hm p (x+y)

theorem clmField (h : ToneS N m e f) {L : ℋ (X d → E →L[ℝ] F)}
    (hL : Ev (CPer L)) (hb : ∀ x : ℋ (X d), N.Bd l (L x)) :
    ToneS N m (l+e) (fun p a b x => L x (f p a b x)) := /-impl-/ by
  obtain ⟨c, hc, _, hcx⟩ := tighten_all (x := fun x => ‖L x‖) fun x => (hb x).norm
  refine h.map_aux (L := fun f x => L x (f x)) ?_ hc (fun hm p x => ?_)
  · evt [hL, hcx]
    exact toneMap_clm hL hcx
  · refine smaller ((hb x).norm.mul (h.sup hm p x)) (Ev.all (rss_nonneg _)) ?_
    exact Ev.all (rss_le_mul _ (norm_nonneg _) fun _ => (L x).le_opNorm _)

theorem clm (h : ToneS N m e f) (L : E →L[ℝ] F) :
    ToneS N m e (fun p a b x => L (f p a b x)) := /-impl-/ by
  simpa only [zero_add] using h.clmField (L := fun _ => L) (Ev.all (CPer.const _))
    (fun _ => N.const_bd _)

theorem map [FiniteDimensional ℝ F] (h : ToneS N m e f)
    {L : ℋ ((X d → E) → X d → F)} {c : ℋ ℝ}
    (hL : Ev (ToneMap m c L)) (hc : N.Bd l c) :
    ToneS N m (l+e) (fun p a b => L (f p a b)) := /-impl-/ by
  refine h.map_aux hL hc ?_
  rintro rfl p x
  obtain ⟨r, hr, _, hb⟩ := tighten_all
    (x := fun x => rss fun i : A × B => f p i.1 i.2 x) (h.sup rfl p)
  rw [← zero_add (l+e)]
  refine smaller ((N.const_bd (Module.finrank ℝ F : ℝ)).mul (hc.mul hr))
    (Ev.all (rss_nonneg _)) ?_
  evt [hL, h.cper, hb] with hL hf hb
  exact hL.sup_rss (fun i : A × B => hf p i.1 i.2) hb x

end ToneS

namespace ToneT

variable {f g : ℋ (P → A → B → X 4 → E)}

theorem sup_iff :
    ToneT N .sup e f ↔
      Ev (∀ p a b, CPer (f p a b)) ∧ ∀ (p : ℋ P) (x : ℋ (X 4)),
        N.Bd e (rss fun i : A × B => f p i.1 i.2 x) := /-impl-/ by
  constructor
  · intro h
    refine ⟨h.cper, fun p x => ?_⟩
    simpa only [X.cons_tail] using (h.slice (by decide) (x 0)).sup rfl p (X.tail x)
  · rintro ⟨hc, h⟩
    refine ⟨hc, ?_, wrongMode⟩
    intro _ t
    exact ⟨hc.mono fun hc p a b => (hc p a b).slice t,
      fun _ p y => h p (X.cons t y),
      wrongMode, wrongMode, wrongMode⟩

theorem slice_iff :
    ToneT N .slice e f ↔
      Ev (∀ p a b, CPer (f p a b)) ∧ ∀ (p : ℋ P) (t : ℋ ℝ),
        N.Bd e (rss fun i : A × B => mass fun y => f p i.1 i.2 (X.cons t y)) := /-impl-/ by
  constructor
  · exact fun h => ⟨h.cper, fun p t => (h.slice (by decide) t).mass (.inl rfl) p⟩
  · rintro ⟨hc, h⟩
    refine ⟨hc, ?_, wrongMode⟩
    intro _ t
    exact ⟨hc.mono fun hc p a b => (hc p a b).slice t,
      wrongMode, fun _ p => h p t, wrongMode, wrongMode⟩

theorem slab_iff :
    ToneT N .slab e f ↔
      Ev (∀ p a b, CPer (f p a b)) ∧ ∀ p : ℋ P,
        N.Bd e (rss fun i : A × B => mass (f p i.1 i.2)) := /-impl-/ by
  constructor
  · exact fun h => ⟨h.cper, (h.slab rfl).mass (.inr rfl)⟩
  · rintro ⟨hc, h⟩
    exact ⟨hc, fun h => (h rfl).elim, fun _ =>
      ⟨hc, wrongMode, fun _ => h, wrongMode, wrongMode⟩⟩

theorem mono (h : ToneT N m e f) (he : e ≤ e') : ToneT N m e' f := /-impl-/
  ⟨h.cper, fun hm t => (h.slice hm t).mono he, fun hm => (h.slab hm).mono he⟩

theorem close (h : ∀ b, e < b → ToneT N m b f) : ToneT N m e f := /-impl-/
  ⟨(h _ (lt_add_one _)).cper, fun hm t => ToneS.close fun _ hb => (h _ hb).slice hm t,
    fun hm => ToneS.close fun _ hb => (h _ hb).slab hm⟩

theorem congr (h : ToneT N m e f) (he : Ev (f = g)) : ToneT N m e g := /-impl-/ by
  refine ⟨?_, fun hm t => (h.slice hm t).congr ?_, fun hm => (h.slab hm).congr he⟩
  · evt [h.cper, he] with hc he
    rwa [← he]
  · evt [he]
    rw [he]

theorem zero : ToneT N m e (fun (_ : P) (_ : A) (_ : B) (_ : X 4) => (0 : E)) := /-impl-/
  ⟨Ev.all (fun _ _ _ => CPer.zero), fun _ _ => ToneS.zero, fun _ => ToneS.zero⟩

theorem add (h : ToneT N m e f) (h' : ToneT N m e g) :
    ToneT N m e (fun p a b x => f p a b x + g p a b x) := /-impl-/ by
  refine ⟨?_, fun hm t => (h.slice hm t).add (h'.slice hm t),
    fun hm => (h.slab hm).add (h'.slab hm)⟩
  evt [h.cper, h'.cper] with hc hc'
  exact fun p a b => (hc p a b).add (hc' p a b)

theorem negF (h : ToneT N m e f) : ToneT N m e (fun p a b x => -f p a b x) := /-impl-/
  ⟨h.cper.mono fun hc p a b => (hc p a b).neg,
    fun hm t => (h.slice hm t).negF, fun hm => (h.slab hm).negF⟩

theorem sub (h : ToneT N m e f) (h' : ToneT N m e g) :
    ToneT N m e (fun p a b x => f p a b x - g p a b x) := /-impl-/ by
  simp only [sub_eq_add_neg]
  exact h.add h'.negF

theorem smul {c : ℋ ℝ} (h : ToneT N m e f) (hc : N.Bd l c) :
    ToneT N m (l+e) (fun p a b x => c • f p a b x) := /-impl-/
  ⟨h.cper.mono fun hf p a b => (hf p a b).smul _,
    fun hm t => (h.slice hm t).smul hc, fun hm => (h.slab hm).smul hc⟩

theorem clm (h : ToneT N m e f) (L : E →L[ℝ] F) :
    ToneT N m e (fun p a b x => L (f p a b x)) := /-impl-/
  ⟨h.cper.mono fun hf p a b => (hf p a b).clm L,
    fun hm t => (h.slice hm t).clm L, fun hm => (h.slab hm).clm L⟩

theorem clmField (h : ToneT N m e f) {L : ℋ (X 4 → E →L[ℝ] F)}
    (hL : Ev (CPer L)) (hb : ∀ x : ℋ (X 4), N.Bd l (L x)) :
    ToneT N m (l+e) (fun p a b x => L x (f p a b x)) := /-impl-/ by
  refine ⟨?_, ?_, fun hm => (h.slab hm).clmField hL hb⟩
  · evt [h.cper, hL] with hc hL
    exact fun p a b => hL.apply (hc p a b)
  · exact fun hm t => (h.slice hm t).clmField (L := fun y => L (X.cons t y))
      (hL.mono fun h => h.slice t) (fun y => hb (X.cons t y))

theorem sum {ι : Type} [Fintype ι] {u : ℋ (ι → P → A → B → X 4 → E)}
    (h : ∀ i : ι, ToneT N m e (u i)) :
    ToneT N m e (fun p a b x => ∑ i, u i p a b x) := /-impl-/ by
  simpa only [Finset.sum_fn] using
    Finset.sum_induction (s := Finset.univ) _ _ (fun _ _ => add) zero (fun i _ => h i)

/-- Reduction to scalar estimates by finite dimensionality. -/
theorem of_scalar [FiniteDimensional ℝ E]
    (h : ∀ L : E →L[ℝ] ℂ, ToneT N m e (fun p a b x => L (f p a b x))) :
    ToneT N m e f := /-impl-/ by
  let u : ℋ (Fin (Module.finrank ℝ E) → P → A → B → X 4 → E) :=
    fun i p a b x => Auer.incl E i (Auer.proj E i (f p a b x))
  have hu (i : Fin (Module.finrank ℝ E)) : ToneT N m e (u i) :=
    (h (Complex.ofRealCLM.comp (Auer.proj E i))).clm
      ((Auer.incl E i).comp Complex.reCLM)
  exact (sum (u := u) hu).congr (Ev.all (by intro; funext p a b x; exact Auer.sum _))

theorem translate (h : ToneT N m e f) (y : ℋ (X 4)) :
    ToneT N m e (fun p a b x => f p a b (x+y)) := /-impl-/ by
  refine ⟨h.cper.mono fun hc p a b => (hc p a b).translate y, ?_,
    fun hm => (h.slab hm).translate y⟩
  intro hm t
  simpa only [X.cons_add, X.cons_tail] using (h.slice hm (t+y 0)).translate (X.tail y)

theorem reparam (h : ToneT N m e f) (q : ℋ (P' → P)) :
    ToneT N m e (fun p => f (q p)) := /-impl-/
  ⟨h.cper.mono fun hc _ _ _ => hc .., fun hm t => (h.slice hm t).reparam q,
    fun hm => (h.slab hm).reparam q⟩

theorem reindex (h : ToneT N m e f)
    {α : ℋ (A' → A)} {β : ℋ (B' → B)}
    (hα : Ev (Function.Injective α)) (hβ : Ev (Function.Injective β)) :
    ToneT N m e (fun p a b => f p (α a) (β b)) := /-impl-/
  ⟨h.cper.mono fun hc _ _ _ => hc .., fun hm t => (h.slice hm t).reindex hα hβ,
    fun hm => (h.slab hm).reindex hα hβ⟩

theorem finsetSum {ι : ℋ Type} [∀ [Cur], Nonempty ι]
    {s : ℋ (Finset ι)} {u : ℋ (ι → P → A → B → X 4 → E)}
    (hs : N.Bd l (Nat.cast (R := ℝ) s.card))
    (h : ∀ i : ℋ ι, Ev (i ∈ s) → ToneT N m e (u i)) :
    ToneT N m (l+e) (fun p a b x => ∑ i ∈ s, u i p a b x) := /-impl-/ by
  constructor
  · have hc : Ev (∀ i ∈ s, ∀ p a b, CPer (u i p a b)) :=
      Ev.forall_dep.mpr fun i => Ev.imp_iff.mpr fun hi => (h i hi).cper
    exact hc.mono fun hc p a b => CPer.sum (fun i hi => hc i hi p a b)
  · intro hm t
    exact ToneS.finsetSum (u := fun i p a b y => u i p a b (X.cons t y))
      hs (fun i hi => (h i hi).slice hm t)
  · exact fun hm => ToneS.finsetSum (u := u) hs fun i hi => (h i hi).slab hm

/-- Better than all powers pointwise ⇒ any price (polynomial label sets). -/
theorem negl [∀ [Cur], Nonempty P] [∀ [Cur], Nonempty A] [∀ [Cur], Nonempty B]
    (hA : Few N A) (hB : Few N B) (hc : Ev (∀ p a b, CPer (f p a b)))
    (h : ∀ (p : ℋ P) (a : ℋ A) (b : ℋ B) (x : ℋ (X 4)), N.Negl (f p a b x)) :
    ToneT N m e f := /-impl-/
  ⟨hc, fun _ t => ToneS.negl hA hB (hc.mono fun hc p a b => (hc p a b).slice t)
    (fun p a b x => h p a b (X.cons t x)), fun _ => ToneS.negl hA hB hc h⟩

theorem toSlice (h : ToneT N .sup e f) : ToneT N .slice e f := /-impl-/
  ⟨h.cper, fun _ t => (h.slice (by decide) t).toSlice, wrongMode⟩

theorem toSlab (h : ToneT N .slice e f) : ToneT N .slab e f := /-impl-/ by
  obtain ⟨hc, h⟩ := slice_iff.mp h
  refine slab_iff.mpr ⟨hc, fun p r hr => ?_⟩
  have hs : Ev (∀ t, ‖rss (fun i : A × B => mass fun y => f p i.1 i.2 (X.cons t y))‖ ≤ N.val ^ r) :=
    Ev.forall_iff.mpr fun t => h p t _ hr
  evt [hc, hs]
  let z (i : A × B) (x : X 4) := mass fun y => f p i.1 i.2 (X.cons (x 0) y)
  have hz (i : A × B) : Continuous (z i) :=
    (hc p i.1 i.2).continuous_mass_slice.comp (continuous_apply _)
  have he : (fun i : A × B => mass (f p i.1 i.2)) = fun i => mass (z i) :=
    funext fun i => (hc p i.1 i.2).mass_slice.symm
  rw [Real.norm_of_nonneg (rss_nonneg _), he, rss_mass hz]
  exact mass_le (rss_continuous hz) (fun x => hs (x 0))

/-- A deterministic estimate without input labels gives a white one
(the field can be its own feature). -/
theorem toPos [∀ [Cur], Nonempty P]
    {u : ℋ (P → Unit → B → X 4 → E)}
    (h : ToneT N .slice e u) : ToneT N .pos e u := /-impl-/
  ⟨h.cper, fun _ t => (h.slice (by decide) t).toPos, wrongMode⟩

/-- Integrate with a real weight. Need only qualitative domination for continuity.
The weighted product should be measurable; u itself needn't be. -/
theorem integral [FiniteDimensional ℝ E]
    {Y : Type} [Nonempty Y] [MeasurableSpace Y]
    {μ : ℋ (Measure Y)} {s : ℋ (Set Y)} {w : ℋ (Y → ℝ)}
    {u : ℋ (Y → P → A → B → X 4 → E)}
    (hs : Ev (∀ᵐ y ∂μ, y ∈ s))
    (hw : Ev (Integrable w μ)) (hc : N.Bd l (∫ y, |w y| ∂μ))
    (hm : Ev (∀ p a b x, AEStronglyMeasurable (fun y => w y • u y p a b x) μ))
    (hd : Ev (∀ p a b, ∃ c, Integrable c μ ∧
      ∀ᵐ y ∂μ, ∀ x, ‖w y • u y p a b x‖ ≤ c y))
    (h : ∀ y : ℋ Y, Ev (y ∈ s) → ToneT N m e (u y)) :
    ToneT N m (l+e) (fun p a b x => ∫ y, w y • u y p a b x ∂μ) := /-impl-/ by
  constructor
  · have hq : Ev (∀ y ∈ s, ∀ p a b, CPer (u y p a b)) :=
      Ev.forall_iff.mpr fun y => Ev.imp_iff.mpr fun hy => (h y hy).cper
    evt [hs, hm, hd, hq]
    intro p a b
    exact ConeCheck.Dom.integral_cper (f := fun y x => w y • u y p a b x)
      ⟨hs.mono fun y hy => (hq y hy p a b).smul _, hm p a b, hd p a b⟩
  · intro hne t
    refine ToneS.integral (u := fun y p a b x => u y p a b (X.cons t x))
      hs hw hc (hm.mono fun hm p a b x => hm p a b (X.cons t x)) ?_
      (fun y hy => (h y hy).slice hne t)
    evt [hd]
    intro p a b
    obtain ⟨_, hint, hb⟩ := hd p a b
    exact ⟨_, hint, hb.mono fun _ hy x => hy (X.cons t x)⟩
  · exact fun he => ToneS.integral (u := u) hs hw hc hm hd fun y hy => (h y hy).slab he

/-- Tensor with an identity on extra labels. -/
theorem amp (h : ToneT N m e f) (hm : m = .pos ∨ m = .neg)
    (I : ℋ Type) [∀ [Cur], Fintype I] [∀ [Cur], DecidableEq I] :
    ToneT N m e (fun p (a : A × I) (b : B × I) =>
      if a.2 = b.2 then f p a.1 b.1 else 0) := /-impl-/ by
  constructor
  · evt [h.cper] with hc
    intro p a b
    split
    · exact hc ..
    · exact CPer.zero
  · intro hn t
    refine ((h.slice hn t).amp hm I).congr ?_
    apply Ev.all; intro
    funext p a b x
    split <;> rfl
  · exact fun he => (h.slab he).amp hm I

theorem map [FiniteDimensional ℝ F] (h : ToneT N m e f)
    {L : ℋ (ℝ → (X 3 → E) → X 3 → F)} {c : ℋ ℝ}
    (hL : Ev (∀ t, ToneMap m c (L t))) (hc : N.Bd l c)
    {u : ℋ (P → A → B → X 4 → F)}
    (hu : Ev (∀ p a b, CPer (u p a b)))
    (he : Ev (∀ p a b t y, u p a b (X.cons t y) =
      L t (fun z => f p a b (X.cons t z)) y)) :
    ToneT N m (l+e) u := /-impl-/ by
  refine ⟨hu, ?_, ?_⟩
  · intro hn t
    refine ((h.slice hn t).map (L := L t) (hL.mono fun h => h t) hc).congr ?_
    evt [he]
    funext p a b x
    exact (he ..).symm
  · rintro rfl
    refine ⟨hu, wrongMode, ?_, wrongMode, wrongMode⟩
    intro _ p
    refine smaller (hc.mul ((h.slab rfl).mass (.inr rfl) p)) (Ev.all (rss_nonneg _)) ?_
    evt [hL, he, hu, h.cper] with hL he hu hf
    refine rss_le_mul _ (hL 0).nonneg ?_
    rintro ⟨a, b⟩
    dsimp only
    rw [Real.norm_of_nonneg (mass_nonneg _), Real.norm_of_nonneg (mass_nonneg _),
      ← (hu p a b).mass_slice, ← (hf p a b).mass_slice]
    refine mass_le_mul ((hu p a b).continuous_mass_slice.comp (continuous_apply _))
      ((hf p a b).continuous_mass_slice.comp (continuous_apply _)) (hL 0).nonneg fun x => ?_
    simp only [Function.comp_apply, Real.norm_of_nonneg (mass_nonneg _), he]
    exact (hL (x 0)).mass (by decide) ((hf p a b).slice _)

end ToneT

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Stat
