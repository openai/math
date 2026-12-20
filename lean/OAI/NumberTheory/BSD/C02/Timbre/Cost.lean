module

public import OAI.NumberTheory.BSD.C02.Timbre.Gate
public import OAI.NumberTheory.BSD.C02.Timbre.Sheet
public import OAI.NumberTheory.BSD.C02.Chime.Tolls
import OAI.NumberTheory.RankCircuits.Cash

/-!
# Bell costs from frequency readings

We instantiate the Sheet abstraction, and derive the DCT upgrade from
`Bell.Charges` giving coherency of these sheets.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02.Timbre

open RankCircuits Spectrum Momentum
open Set Filter MeasureTheory Bell
open scoped RealInnerProductSpace

variable {p : Nat.Primes} {A : Type} [CommRing A] [Algebra (Cp p) A]
variable {b : Bell p A} {x : Base} {F : Frame scene}

def sheet (b : Bell p A) (x : Base) : Sheet scene (Cp p) A where
  Read y z a := b.Absorbs (tap p y (shift x z) a)
  scalar _ _ _ h := by
    rw [tap, taps_algebraMap _ _ _ (.of_forall fun _ => h)]
    exact (mul_one _).le
  sum h g := (h.mul g).mono (tap_add _ _ _ _)
  prod h g := (h.mul g).mono (tap_mul _ _ _ _ _)
  root h hn g := by
    obtain ⟨_,h⟩ := h
    exact (g.mul h).mono (tap_pow_recover _ _ _ _ hn)
  down h g := h.mono (tap_mono _ _ g)

lemma center {y r} : (sheet b x).Read y 0 r ↔ b.Absorbs (tap p y (loc x) r) := by
  rw [← shift_zero]; rfl

lemma Gate.push (E : Gate p A) (root x : Base) (b : Bell p A) :
    (sheet b x).Push (sheet (E.lift root b) x) E.f :=
  fun _ _ _ h => E.rise_tap _ h

private lemma tap_le {y z} (h : (sheet b x).Near y z) (r) :
    b * tap p y (loc x) r ≤ b * tap p z (loc x) r := by
  have s := tap_add (p := p) (y-z) z (loc x) r
  rw [sub_add_cancel] at s
  exact (mul_le_mul_right s b).trans (by
    rw [← mul_assoc]
    exact mul_le_mul_left (center.mp (h r)).le _)

lemma tap_eq {y z} (h : (sheet b x).Near y z) (r) :
    b * tap p y (loc x) r = b * tap p z (loc x) r :=
  le_antisymm (tap_le h r) (tap_le h.symm r)

/-- Site in the centered frame. -/
abbrev here (x : Base) (F : Frame scene) (v : F.M) := shift x (F.site v)

lemma here_zero (x : Base) (F : Frame scene) : here x F 0 = loc x := by
  simp [here, Frame.site]

lemma here_iso (x : Base) (F : Frame scene) (v w) :
    rho (here x F v) (here x F w) = dist v w :=
  (rho_shift ..).trans (rho_apt ..)

/-- A larger frame contains every translate. -/
lemma bigger (F : Frame scene) :
    ∃ (G : Frame scene) (i : F.M →ₗᵢ[ℝ] G.M) (j : Base →ₗᵢ[ℝ] G.M),
      ∀ (x d : Base) (v : F.M), here x G (i v + j d) = here (x+d) F v := by
  obtain ⟨c,f,hf⟩ := Site.exists_sub F.apt
  let i := Site.lift f
  refine ⟨Frame.ofApt c.apt, i, Site.carpet, fun x d v => ?_⟩
  change shift x (c.apt.site (Site.lift f v + Site.carpet d)) = shift (x+d) (F.apt.site v)
  rw [c.site_shift, hf, Site.site_sub, shift_shift, add_comm d x]

lemma here_inj (x : Base) (F : Frame scene) : Function.Injective (here x F) := by
  intro v w e
  rw [← dist_eq_zero, ← here_iso x, e, rho_self]

lemma rebase {x' : Base} {z} (hz : F.site z = loc (x'-x)) (v) :
    here x' F (v-z) = here x F v := by
  obtain ⟨G,i,j,h⟩ := bigger F
  have small (w) : here x G (i w) = here x F w := by simpa using h x 0 w
  have h' (w) : here x G (i w + j (x' - x)) = here x' F w := by
    simpa using h x (x'-x) w
  have e : i z = j (x'-x) := by
    apply here_inj x
    rw [small, ← zero_add (j _), ← map_zero i, h', here_zero, here, hz, shift_loc,
      sub_add_cancel]
  rw [← h', ← e, ← map_add, sub_add_cancel, small]

lemma move {x' : Base} {z} (hz : F.site z = loc (x'-x)) :
    (sheet b x).Move (sheet b x') F z := by
  intro y v a h
  change b.Absorbs (tap p y (here x' F (v-z)) a)
  rw [rebase hz]
  exact h

/-! ### Cost upgrade -/

def Low (b : Bell p A) (x : Base) (F : Frame scene) (y : A) (g : F.M → ℝ) : Prop :=
  Continuous g ∧ Bare b (here x F) (fun _ => y) (fun _ => g)

variable {y : A}

lemma low_const (F : Frame scene) {r} (h : (sheet b x).Read y 0 r) :
    Low b x F y (fun _ => r) := by
  refine ⟨continuous_const, ?_⟩
  have t : b.Absorbs (taps p (fun _ => y) (fun _ => here x F 0) (fun _ => r)) := by
    rw [here_zero]
    exact center.mp h
  convert (Bare.leaf (u := fun _ => 0) (site := here x F) t) using 1
  ext; simp [curve]

lemma Low.max {g k} (h : Low b x F y g) (i : Low b x F y k) :
    Low b x F y (fun q => max (g q) (k q)) :=
  ⟨h.1.max i.1, h.2.max i.2⟩

lemma low_of_clear {q r} (h : (sheet b x).Clear F q r y) :
    ∃ g, Low b x F y g ∧ r < g q := by
  induction h with
  | @single _ z a h lt =>
    refine ⟨(fun q => ⟪z,q⟫ + a), ⟨by fun_prop, ?_⟩,lt⟩
    exact Bare.leaf (u := fun _ => z) (b := fun _ => a) h
  | plus _ _ ih jh =>
    obtain ⟨_,h,l⟩ := ih
    obtain ⟨_,i,m⟩ := jh
    exact ⟨_,⟨h.1.min i.1,h.2.add i.2⟩,lt_min l m⟩

lemma relax_cash {c : Bell p A} {a}
    (h : ∀ d, a < d → b * c ≤ b * cash d) : b * c ≤ b * cash a := by
  apply le_of_cash
  intro ε hε
  rw [mul_assoc, ← cash_add]
  exact h _ (lt_add_of_pos_right _ hε)

lemma cost_cashes {c : Bell p A} {u a}
    (h : b * c ≤ b * cashes u) (hu : ∀ᶠ t in divF, u t ≤ a) :
    b * c ≤ b * cash a :=
  h.trans (mul_le_mul_right (cashes_le hu) _)

/-- Payment by path profiles (fixed signal y, varying requested profile). -/
def Priced (p : Nat.Primes) {A : Type} [CommRing A] [Algebra (Cp p) A]
    (x : Base) (F : Frame scene) (y : A) (f : ℕ+ → F.M → ℝ) (c : Bell p A) : Prop :=
  ∀ (s : Bell p A) (g H : ℕ+ → F.M → ℝ),
    Bare s (here x F) (fun _ => y) g → Cover H f g →
    s * c ≤ s * cashes (fun t => ∫ q, H t q ∂ν F.M t)

lemma Priced.clear {f : F.M → ℝ} {c}
    (hp : Priced p x F y (fun _ => f) c)
    (cf : Continuous f) (bf : BddAbove (range f))
    (hy : (sheet b x).Live y)
    (hz : (sheet b x).Clear F 0 (f 0) y)
    {H} (hi : Integrable H (Λ F.M))
    (pay : ∀ᵐ q ∂Λ F.M, 0 ≤ H q ∧
      ∀ r < f q - H q, (sheet b x).Clear F q r y) :
    b * c ≤ b * cash (∫ q, H q ∂Λ F.M) := by
  refine relax_cash fun d hd => ?_
  obtain ⟨_,hy⟩ := hy
  obtain ⟨g,h,_,ok⟩ := exists_profile (Low b x F y) (fun _ h => h.1)
    (fun _ _ => Low.max) ⟨_, low_const F hy⟩ cf bf (low_of_clear hz) hi
    (pay.mono fun _ h => ⟨h.1,fun _ hr => low_of_clear (h.2 _ hr)⟩) hd
  exact cost_cashes (hp _ _ (fun _ q => max (f q - g q) 0) h.2
    (.of_forall fun t => ⟨(ok t).1,.of_forall fun _ => le_rfl⟩))
    (.of_forall fun t => (ok t).2)

lemma Priced.tiny {f c} (hp : Priced p x F y f c) {g}
    (hg : Bare b (here x F) (fun _ => y) g)
    (w : ℕ+ → F.M → ℝ)
    (ok : ∀ ε, 0 < ε → ∀ᶠ t : ℕ+ in divF, Budget t (w t) ε)
    (dom : ∀ᶠ t in divF, ∀ q, f t q - g t q ≤ max (w t q) 0) :
    b.Absorbs c := by
  apply le_of_cash
  intro ε hε
  refine cost_cashes (hp _ _ (fun t q => max (w t q) 0) hg ?_)
    ((ok ε hε).mono fun _ h => h.2)
  filter_upwards [ok ε hε,dom] with t h d
  exact ⟨h.1,.of_forall fun q => max_le (d q) (le_max_right ..)⟩

variable [Charges]

lemma priced_taps (y : A) (u : ℕ+ → F.M) (a) :
    Priced p x F y (curve u a)
      (taps p (fun _ => y) (fun t => here x F (u t)) a) :=
  fun _ _ _ h k => Charges.taps_le (here_iso x F) h k

lemma priced_tap (y : A) (u : F.M) (a) :
    Priced p x F y (fun _ q => ⟪u,q⟫ + a) (tap p y (here x F u) a) :=
  priced_taps y (fun _ => u) _

lemma priced_center (x : Base) (F : Frame scene) (y : A) (a) :
    Priced p x F y (fun _ _ => a) (tap p y (loc x) a) := by
  simpa [here_zero] using priced_tap (p := p) (x := x) y (0 : F.M) a

lemma priced_masks (y : A) (u v : ℕ+ → F.M) {a d}
    (gap : ∀ᶠ t in divF, d t < a t) :
    Priced p x F y (fun t q => min (curve u a t q) (curve v d t q))
      (masks p (fun _ => y) (place (here x F) u a) (place (here x F) v d)) :=
  fun _ _ _ h k => Charges.masks_le (here_iso x F) h gap k

lemma priced_mask (y : A) (u v : F.M) {a d} (gap : d < a) :
    Priced p x F y (fun _ q => min (⟪u,q⟫+a) (⟪v,q⟫+d))
      (mask p y ⟨here x F u,a⟩ ⟨here x F v,d⟩) :=
  priced_masks y (fun _ => u) (fun _ => v) (.of_forall fun _ => gap)

lemma coherent (b : Bell p A) (x : Base) : (sheet b x).Coherent := by
  intro y hy F r h
  obtain ⟨hz,ha⟩ := ears_iff.mp h
  have cost := (priced_center (p := p) x F y r).clear continuous_const (by simp) hy hz
    (integrable_zero _ _ _) (ha.mono fun _ h => ⟨le_rfl,fun _ hr => h.down (by simpa using hr.le)⟩)
  exact Sheet.gain_le (center.mpr (by simpa [Bell.Absorbs] using cost))

lemma cost_cell {U : Set F.M} (hU : IsCell U) (h0 : 0 ∉ U)
    {z} (hp : (sheet b x).Image F U z y) {a}
    (hy : (sheet b x).gain y ≤ Real.exp (-a)) (r) :
    b * tap p y (loc x) r ≤ b * cash ((Λ F.M).real U * max (r-a) 0) := by
  have hμ := hU.isOpen.measurableSet
  rw [← smul_eq_mul _ (max (r-a) 0), ← setIntegral_const, ← integral_indicator hμ]
  apply (priced_center x F y r).clear continuous_const (by simp) hp.live
  · apply (sheet b x).note_zero_iff.mp
    exact (ears_iff.mp hp.projects).1.trans (ite_eq_right h0)
  · exact (integrable_indicator_iff hμ).mpr (integrableOn_const (lambda_cell hU h0).ne)
  · filter_upwards [(ears_iff.mp hp.projects).2] with q hq
    split at hq
    · rw [indicator_of_mem ‹_›]
      exact ⟨le_max_right .., fun _ ht => hp.live.clear
        (hy.trans_lt (Real.exp_lt_exp.mpr (by cash))) F q⟩
    · rw [indicator_of_notMem ‹_›]
      exact ⟨le_rfl, fun _ _ => (sheet b x).note_zero_iff.mp hq _⟩

omit [Charges] in
/-- From y+z and z, read y at the minimum; combine with direct reading. -/
lemma via_split {z : A} {f g k}
    (hy : Bare b (here x F) (fun _ => y) f)
    (hz : Bare b (here x F) (fun _ => z) g)
    (hk : Bare b (here x F) (fun _ => y+z) k) :
    Bare b (here x F) (fun _ => y) (fun t q => max (f t q) (min (k t q) (g t q))) := by
  apply hy.max
  simpa using hk.add hz.neg

omit [Charges] in
lemma bare_fixed {v : F.M} {a}
    (h : b.Absorbs (tap p y (here x F v) a)) :
    Bare b (here x F) (fun _ => y) (fun _ q => ⟪v,q⟫+a) :=
  Bare.leaf (u := fun _ => v) (b := fun _ => a) h

lemma tap_split {z : A} {l}
    (h : b.Absorbs (tap p (y+z) (loc x) l))
    (F : Frame scene) {v w : F.M} {a d}
    (hy : b.Absorbs (tap p y (here x F v) a))
    (hz : b.Absorbs (tap p z (here x F w) d))
    (cover : ∀ q, l ≤ max (⟪v,q⟫ + a) (⟪w,q⟫ + d)) :
    b.Absorbs (tap p y (loc x) l) := by
  have hb := via_split (bare_fixed hy) (bare_fixed hz) (low_const F (center.mpr h)).2
  rw [← here_zero x F]
  refine hb.absorb_taps (here_iso x F) (u := fun _ => 0) (b := fun _ => l)
    (.of_forall fun _ => .of_forall fun q => ?_)
  rw [curve,inner_zero_left]
  cash [cover q]

lemma fork_good {u d : ℕ+ → Shot}
    (h : ∀ᶠ t in divF, (d t).depth < (u t).depth) :
    Gate.Good p u d := by
  intro A _ _ y x
  exact (Charges.stock_masks (p := p) (u := Gate.translate x u) (d := Gate.translate x d)
    (fun _ => y) (h.mono fun _ ht => Or.inl ht)).pos

omit [Charges] in
lemma Gate.Free.gain {E : Gate p A} {root} (h : E.Free root b) (x y) :
    (sheet (E.lift root b) x).gain (E.f y) = (sheet b x).gain y := by
  unfold Sheet.gain
  congr 1
  ext
  rw [center,center, ← send_tap, h.absorbs_iff]

open Polynomial in
lemma bound_mask {U : Set F.M} {z} (hp : (sheet b x).Image F U y z)
    {v w : F.M} {a d} (gap : d < a)
    (h : b.Absorbs (mask p y ⟨here x F v, a⟩ ⟨here x F w, d⟩))
    {r} (hr : ∀ q ∈ U, r ≤ min (⟪v,q⟫ + a) (⟪w,q⟫ + d)) :
    (sheet b x).gain z ≤ Real.exp (-r) := by
  have g : Gate.Good p (fun _ => ⟨F.site v,a⟩) (fun _ => ⟨F.site w,d⟩) :=
    fork_good (.of_forall fun _ => gap)
  let E := Gate.fork g y X
  have he : E.Free x b := h
  rw [← he.gain]
  refine (hp.push (E.push _ x b)).bound (coherent _ _) (fun q hq t ht => ?_)
  change (sheet _ x).Clear F q t (C y)
  rw [show C y = X + (C y - X) by abel]
  obtain ⟨hv,hw⟩ := lt_min_iff.mp (ht.trans_le (hr q hq))
  exact .plus
    (.single (Gate.fork_up g y X x b) hv)
    (.single (Gate.fork_down g y X x b) hw)

end OAI.NumberTheory.BSD.C02.Timbre
