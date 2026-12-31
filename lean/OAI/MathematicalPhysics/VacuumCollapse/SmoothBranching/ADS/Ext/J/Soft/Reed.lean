module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Soft.Fabric
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.FieldAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Soft.Surface
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Soft.Key
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseCompactness

/-!
# Assembly of the gap sewings

* `ReedRows`: uniform pricing of arbitrary liftable families via
  countable detectable covers. Both smallness and nonzero input
  can be detected, so only need solver estimates and liftability
  restricted to good input and with uniform pricing.
* `Split`: Angular localization in pitch, with overlapping
  valuation thresholds for the two pieces. Projection via
  a lifted integer cutoff in the overlap. Works also for
  the songs giving constraint data on a section.
* `Loom`: promoting solvers to the full `Tools`, symmetrizing
  them and extending by 0.
* `Mend`, `Sew`: the gap tug (two halves via `Split`, `Jaw`
  and `Ell`) and high script insertion (use `Ell` for homogeneous
  seam, `Kick` for pinning). We can pin at MID using the
  exact same correction on the two sides because the jump
  before pinning is the Jacobi test and hence has no pins.
  Cf. the ADS junction gap construction.
* `Ladder`: prescribe arbitrary admissible constraint rows at any radius in the gap.
  The image has the slow-divisor gain by torque after demodulating; solved completely
  by angular decomposition followed by Bianchi propagation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Soft

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped XPay

section

open ZoomCalc
open scoped Matrix ComplexConjugate ZoomCalc.Tablet FastAdd

namespace Reed

variable {A B D R S T : Type} [Reps D T] {U : Set D} [Prices B]

structure Film (f : D → B) (U : Set D) : Prop where
  high (p : ℝ) : DetectOn U (fun d => High p (f d))
  not_price (p : ℝ) : DetectOn U (fun d => ¬ Price p (f d))
  some : ∀ d ∈ U, ∃ p, Price p (f d)

theorem Film.cover {f : D → B} (h : Film f U) (d) (hd : d ∈ U) :
    ∃ n : ℕ, High (-n : ℝ) (f d) := by
  obtain ⟨p,hp⟩ := h.some d hd
  obtain ⟨n,hn⟩ := exists_nat_gt (-p)
  exact ⟨n,hp.high (by simpa only [neg_neg] using neg_lt_neg hn)⟩

/-- Inspect `f` on a compact set. -/
theorem Film.scan {J V : Type} [Reps J V] {C : Type} [Prices C]
    {t : Set J} (ht : CompactZ t) {g : D × J → C} {f : D → B}
    (h : Film g (U ×ˢ t))
    (e : ∀ d ∈ U, ∀ p, Price p (f d) ↔ ∀ j ∈ t, Price p (g (d,j))) :
    Film f U where
  high p := by
    refine (DetectOn.exists_countable (fun q : {q : ℚ // p < q} =>
      (h.high q.val).forall_compactZ ht)).congr ?_
    intro d hd
    constructor
    · rintro ⟨q,hq⟩
      exact ⟨_,q.property,(e d hd _).mpr fun j hj => (hq j hj).price⟩
    · rintro ⟨r,hr,h⟩
      obtain ⟨q,hq,hqr⟩ := exists_rat_btwn hr
      exact ⟨⟨q,hq⟩,fun j hj => ((e d hd _).mp h j hj).high hqr⟩
  not_price p := ((h.not_price p).exists_compactZ ht).congr fun d hd => by
    rw [e d hd]
    push Not
    rfl
  some d hd := by
    have F (n : ℕ) : DetectOn t (fun j => High (-n : ℝ) (g (d,j))) :=
      (h.high _).comp (.pair (.const _) .id) fun _ hj => ⟨hd,hj⟩
    obtain ⟨n,hn⟩ := ht.uniform_cover F
      (fun _ _ _ _ hnm h => h.mono (neg_le_neg (Nat.cast_le.mpr hnm)))
      (fun _ hj => h.cover _ ⟨hd,hj⟩)
    exact ⟨_,(e d hd _).mpr fun j hj => (hn j hj).price⟩

variable [Zoom]

theorem Film.cart [AddCommGroup B] [Module K B] [Arcs B] [Cart B]
    [Reps B S] [AddCommGroup S] [Module ℝ S] [RepsCart B S] {f : D → B}
    (h : LiftsOn f U) : Film f U :=
  ⟨.high h, .not_price h, fun _ _ => exists_price _⟩

variable [Reps A R]

/-- Removing exceptional zero inputs, and reducing to jointly priced families. -/
theorem Film.upgrade [AddCommGroup B] [PriceGroup B]
    {f : D → B} (h : Film f U) {cost : ℝ}
    {k : D → MF} (hk : ∀ d ∈ U, ∀ p, Price p (f d) → Price (p-cost) (k d))
    (hl : ∀ V ⊆ U, (∀ d ∈ V, f d ≠ 0) →
      ∀ p, (∀ d ∈ V, Price p (f d)) → Rows k V) :
    Rows k U := by
  apply LiftsOn.glue_approx (Option ℕ)
  intro p
  let b := p + cost
  let P : Option ℕ → D → Prop
    | none, d => High b (f d)
    | Option.some n, d => (¬ Price (b+1) (f d)) ∧ High (-n : ℝ) (f d)
  refine ⟨fun n t => P n t.1, fun n => DetectOn.comp ?_ (.fst .id) (fun _ ht => ht.1), ?_, ?_⟩
  · cases n with
    | none => exact h.high _
    | some n => exact (h.not_price _).and (h.high _)
  · rintro ⟨d,X⟩ ht
    by_cases hd : Price (b+1) (f d)
    · exact ⟨none,hd.high (lt_add_one _)⟩
    obtain ⟨n,hn⟩ := h.cover d ht.1
    exact ⟨Option.some n,hd,hn⟩
  · rintro (_|n)
    · refine ⟨fun _ => 0,.const _,fun t ht hg => ?_⟩
      rw [zero_sub]
      have h0 := hk t.1 ht.1 b (High.price hg)
      rw [show b - cost = p from add_sub_cancel_right ..] at h0
      exact (h0 t.2).neg
    · refine ⟨_,(hl {d ∈ U | P (.some n) d} (fun _ hd => hd.1)
        (fun d hd e => hd.2.1 (by rw [e]; exact .zero)) _ (fun _ hd => hd.2.2.price)).mono ?_,
        fun t _ _ => by rw [sub_self]; exact .zero⟩
      exact fun _ ht => ⟨⟨ht.1.1,ht.2⟩,ht.1.2⟩

theorem upgrade [Reps B S] [AddCommGroup B] [PriceGroup B]
    (inBox : (A → B) → Prop) (hz : inBox 0)
    (h : ∀ {D T : Type} [Reps D T] {U : Set D} {f : D → A → B},
      Rows f U → (∀ d ∈ U, inBox (f d)) → Film f U) :
    Upgrade inBox := by
  intro ok he op h0 c hp D T _ U i f _ hf hk hl
  refine (h hf (fun d hd => (hk d hd).elim (he _ _) fun e => e.symm ▸ hz)).upgrade
    (cost := c) ?_ ?_
  · intro d hd p hp'
    rcases hk d hd with hg|e
    · exact hp _ _ _ hg hp'
    rw [e,h0]
    exact .zero
  · exact fun V hV g => hl V hV fun d hd => (hk d (hV hd)).resolve_right (g d hd)

theorem ribbon (w : ℝ) : Upgrade (Pad w) := by
  refine upgrade _ .zero ?_
  intro D T _ U f hl hf
  obtain ⟨z,hz⟩ := exists_cover w
  let g (p : D × Mark.box z) := f p.1 p.2
  refine Film.scan compactZ_tabular (g := g) (.cart ?_) ?_
  · exact hl.evalOn (.fst .id) (LiftsOn.id.snd.val) fun _ ht => ht.1
  · refine fun d hd p => ⟨fun h a _ => h a, ?_⟩
    intro h a
    by_cases e : f d a = 0
    · rw [e]; exact .zero
    exact h ⟨a,hz _ ((hf d hd).freq _ e)⟩ (Set.mem_univ _)

open Set

theorem compact (l r : K) : CompactZ (Icc l r) :=
  let ⟨w,h,k⟩ := rep_Icc l r
  ⟨w,fun {_} => h _,fun {_} hx => let ⟨_,h⟩ := k _ hx; ⟨_,h.2,h.1⟩⟩

theorem film_mf [GenericTheory] {r : ℝ} {f : D → MF} (hl : Rows f U)
    (hf : ∀ d ∈ U, Home r (f d)) : Film f U := by
  let b := mon (r-1)
  let g (p : D × K × K) := f p.1 (section4 p.2.1 p.2.2)
  refine Film.scan ((compact (-b) b).prod (compact 0 (2*K.pi))) (g := g)
    (.cart (hl.evalOn (.fst .id) (liftsOn_section (.fst (.snd .id)) (.snd (.snd .id)))
      fun _ ht => ht.1)) ?_
  refine fun d hd p => ⟨fun h j _ => h _, ?_⟩
  intro h X
  by_cases e : f d X = 0
  · rw [e]; exact .zero
  obtain ⟨⟨l,hf⟩,hs⟩ := hf d hd
  have hx : |X 2| < b := ((hs X e).high (sub_one_lt _)).abs_lt_mon
  exact hf.price_of_section X fun u hu => h (X 2,u) ⟨abs_le.mp hx.le,hu⟩

theorem mf [GenericTheory] (r : ℝ) : Upgrade (Home r) :=
  upgrade _ ⟨⟨0,.zero⟩, fun _ h => False.elim (h rfl)⟩ fun hl => film_mf hl

def echoes (f : Song) :=
  ∃ m, ∀ u k : K, IntK k → f (u + 2 * K.pi * k) = KC.wave (m*k) • f u

theorem film_song {f : D → Song} (hl : Rows f U) (hf : ∀ d ∈ U, echoes (f d)) :
    Film f U := by
  refine Film.scan (compact 0 (2*K.pi)) (.cart (hl.mono (prod_mono_right (subset_univ _)))) ?_
  refine fun d hd p => ⟨fun h u _ => h u, ?_⟩
  intro h u
  obtain ⟨m,hm⟩ := hf d hd
  obtain ⟨v,hv,k,hk,e⟩ := exists_section (section4 0 u)
  have huv : v + 2*K.pi*k = u := congrFun e 3
  rw [← huv,hm _ _ hk,← zero_add p]
  exact (Price.wave _).smul (h v hv)

theorem compact_set (z : Zed) : CompactZ z.set := by
  obtain ⟨t,h⟩ := compactZ_tabular (A := z.set)
  refine ⟨t, fun {x} hx => ?_, fun {a} ha => ?_⟩
  · obtain ⟨a,_,ha⟩ := h.sound hx
    exact ⟨a,a.property,ha⟩
  · exact h.complete (a := ⟨a,ha⟩) (mem_univ _)

variable [Request] [Design] [Forecast] [GenericTheory] {s : Stage} {xe : K}

theorem film_tick [AddCommGroup B] [PriceGroup B] {f : D → Beat → B}
    (h : Film (Function.uncurry f) (U ×ˢ univ)) (hf : ∀ d ∈ U, TickSupport s (f d)) :
    Film f U := by
  obtain ⟨z,hz⟩ := exists_cover (s.fy (20*s.b'))
  have ht := (compact_set z).prod (compact_set z)
  have hs := prod_mono_right (s := U) (subset_univ (Beat.box z))
  refine Film.scan ht (g := Function.uncurry f)
    ⟨fun p => (h.high p).mono hs,fun p => (h.not_price p).mono hs,
      fun d hd => h.some _ (hs hd)⟩ ?_
  refine fun d hd p => ⟨fun h i _ => h i, ?_⟩
  intro h i
  by_cases e : f d i = 0
  · rw [e]; exact .zero
  have hi := (hf d hd i e).2
  exact h i ⟨hz _ hi.1,hz _ hi.2⟩

omit [Request] [Design] [Forecast] [GenericTheory] [Prices B] [Zoom] in
theorem blocks_rows {C V : Type} [Reps B S] [Reps C V] {f : D → A → B → C}
    (h : Blocks f U) : Rows (Function.uncurry f) (U ×ˢ univ) :=
  h.evalOn (.fst (.fst .id)) (.pair (.snd (.fst .id)) (.snd .id)) fun _ hx => hx.1.1

theorem films {h : D → Chord} {f : D → Seal}
    (hh : Blocks h U) (hf : Blocks f U) (hl : ∀ a ∈ U, SettleIn s xe (h a) (f a)) :
    Film h U ∧ Film f U :=
  ⟨film_tick (film_mf (blocks_rows hh) fun _ hx => ((hl _ hx.1).chord _).home)
    fun a ha => (hl a ha).tick_h,
   film_tick (film_song (blocks_rows hf) fun _ hx => ⟨_,(hl _ hx.1).twist _⟩)
    fun a ha => (hl a ha).tick_f⟩

end Reed

open Soft.Reed

theorem rows_provider [GenericTheory] : ReedRows where
  ribbon := ribbon
  mf := mf
  some _ hl := by
    have ⟨hh,hf⟩ := films (D := K) (U := Set.univ) (hl := fun _ _ => hl)
      (LiftsOn.id.snd.post hl.lifts_h) (LiftsOn.id.snd.post hl.lifts_f)
    obtain ⟨p,hp⟩ := hh.some 0 (Set.mem_univ _)
    obtain ⟨q,hq⟩ := hf.some 0 (Set.mem_univ _)
    exact ⟨_,hp.mono (min_le_left ..),hq.mono (min_le_right ..)⟩
  blocks := by
    intro _ _ _ _ s xe D T _ U h f k _ hh hf hl hk
    have ⟨hh,hf⟩ := films hh hf hl
    let P (n : ℕ × ℕ) (d : D) := High (-(n.1 : ℝ)) (h d) ∧ High (-(n.2 : ℝ)) (f d)
    apply LiftsOn.glue (fun n t => P n t.1)
    · exact fun n => ((hh.high _).and (hf.high _)).comp (.fst .id) fun _ ht => ht.1
    · intro t ht
      obtain ⟨n,hn⟩ := hh.cover _ ht.1
      obtain ⟨m,hm⟩ := hf.cover _ ht.1
      exact ⟨(n,m),hn,hm⟩
    · exact fun n => (hk {d ∈ U | P n d} (fun _ hd => hd.1) _
        (fun _ hd => ⟨hd.2.1.price.mono (min_le_left ..), hd.2.2.price.mono (min_le_right ..)⟩)).mono
        fun _ ht => ⟨⟨ht.1.1,ht.2⟩,ht.1.2⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.J.Soft.rows_provider

/-! ## Splitting gap inputs -/

namespace Split
open Set Key
variable [Zoom]

section
def filt (z : Zed) (m : K) : (K → KC) →ₗ[KC] (K → KC) where
  toFun f := echo m (coeff m f) z
  map_add' f g := by
    funext u
    simp only [echo, coeff_add, Pi.add_apply, add_mul, integralZ_add]
  map_smul' c f := by
    funext u
    simp only [echo, coeff_smul, Pi.smul_apply, smul_eq_mul, mul_assoc, RingHom.id_apply]
    rw [integralZ_const_mul_c]

variable [GenericTheory] [IntegrationTheory]
variable {D T : Type} [Reps D T] {U : Set D}
variable {f : K → KC} {k z : Zed} {m : K} {p w : ℝ}

theorem liftsOn_filt {m u : D → K} {f : D → K → KC} (z : Zed)
    (hm : LiftsOn m U) (hf : Rows f U) (hu : LiftsOn u U) :
    LiftsOn (fun d => filt z (m d) (f d) (u d)) U :=
  LiftsOn.tabIntOn <|
    ((hf.coeff hm).evalOn (.fst .id) LiftsOn.id.snd.val (fun _ hx => hx.1)).mul
      (liftsOn_solo (Rows.ofLiftsOn hm) LiftsOn.id.snd.val (Rows.ofLiftsOn hu))

theorem price_filt (hw : 0 ≤ w) (hz : Price (-w) z.val) (m : K)
    (hf : Lifts f) (hp : Price p f) :
    Price (p-w) (filt z m f) := by
  intro u
  rw [sub_eq_add_neg,add_comm]
  refine price_tabInt (price_card_set hw hz) ?_ fun k => ?_
  · exact (LiftsOn.id.val.post (lifts_coeff m hf)).mul
      (liftsOn_solo (.const _) LiftsOn.id.val (.const _))
  · simpa only [add_zero] using ((price_coeff m hf hp).apply k).mul ((price_solo m k).apply u)

lemma coeff_filt [FourierTheory] (hf : Lifts f) (m : K) (hk : k ∈ z.set) :
    coeff m (filt z m f) k = coeff m f k := by
  change coeff m (echo _ _ _) k = _
  rw [coeff_eq_mean, against m (lifts_coeff m hf) (lifts_solo ..)]
  simp only [coeff_solo]
  rw [tabInt_single ⟨k, hk⟩]
  · simp
  · intro j h
    rw [ite_eq_right (fun hj => h (Subtype.ext hj.symm)), mul_zero]

variable [ElemTheory]

omit [GenericTheory] [IntegrationTheory] [ElemTheory] in
private theorem in_box (hz : Price (-w) z.val) (k : z.set) : Price (-w) k.val.val :=
  hz.of_abs_le (le_trans (by simpa using (show (|k.val|).val ≤ z.val from k.property))
    (le_abs_self _))

theorem filt_info (hm : Price (-w) m) (hz : Price (-w) z.val)
    (hf : Lifts f) : Round m (filt z m f) ∧ UniformZ w (filt z m f) := by
  have h := rows m z (lifts_coeff m hf)
  have hu (k : z.set) (_ : k ∈ univ) :
      UniformZ w (fun x => coeff m f k * solo m k x) :=
    (UniformZ.const _).mul' (uniform_solo hm (in_box hz k))
  exact ⟨h.round_integral (fun _ _ => (round_solo ..).smul _) hu,h.uniform_integral hu⟩

theorem hol_filt {A : Type} [Arcs A] {s : Set A} {f : A → K → KC} {u : A → K} {x : K}
    (hm : Price (-w) m) (hz : Price (-w) z.val)
    (hl : ∀ a ∈ s, Lifts (f a)) (hf : ∀ y, Hol (fun a => f a y) s)
    (hu : Hol u s) (hx : MapsTo u s (disc w x)) :
    Hol (fun a => filt z m (f a) (u a)) s := by
  apply hol_integralZ
  · intro k _
    refine Hol.mul ?_ (((uniform_solo hm (in_box hz k)).hol x).comp hu hx)
    simp only [coeff_eq_mean]
    apply hol_integralZ
    · exact fun _ _ => .mul (.const _) (hf _)
    · intro a ha
      apply Lifts.integrableZ
      exact ((LiftsOn.const _).mul .id).post ((lifts_solo ..).mul (hl a ha))
  · exact fun a ha => Lifts.integrableZ ((LiftsOn.id.val.post (lifts_coeff m (hl a ha))).mul
      (liftsOn_solo (.const _) LiftsOn.id.val (.const _))) _

theorem tall_rest [FourierTheory] (hw : Covers w z)
    (hm : Price (-w) m) (hf : Lifts f) : Tall m w (f - filt z m f) := by
  have h : Lifts (filt z m f) := (rows m z (lifts_coeff m hf)).lifts_integral
  refine (Tall.iff (hf.sub h) hm).mpr fun k hk => ?_
  change coeff m (f - filt z m f) k = 0
  rw [coeff_sub,Pi.sub_apply,coeff_filt hf m (hw _ hk),sub_self]

end

variable [Request] [Design] [Forecast] {s : Stage} {i : Beat}

structure Pairing (s : Stage) where
  valid : s.Valid
  z : Zed
  lo : ℝ
  hi : ℝ
  order : hi ≤ lo
  pos : 0 ≤ lo
  width : lo ≤ s.bandN
  cost : lo ≤ localToll s
  lab_cost : s.fy (24*s.b') ≤ hi
  cov : Covers hi z
  price : Price (-lo) z.val

theorem pairing {d d' : ℝ} (hs : s.Valid) (h : Ease s d d') :
    ∃ r : Pairing s, s.fy d' < r.hi ∧ r.lo < s.fy d := by
  obtain ⟨hi,h1,h2⟩ := exists_between (fy_strict s h.widen)
  obtain ⟨lo,h3,h4⟩ := exists_between h2
  have hpos : 0 ≤ lo := le_trans (mul_pos s.weight_pos h.d'_pos).le (h1.trans h3).le
  obtain ⟨z,hz,hp⟩ := exists_cutoff hpos
  have hu := le_trans h4.le ((fy_strict s).monotone h.inner)
  exact ⟨⟨hs,z,lo,hi,h3.le,hpos,
    hu.trans (by xpay s.weight_pos []),hu.trans (by xpay s.weight_pos []),
    le_trans (by xpay s.weight_pos []) (((fy_strict s).monotone h.outer).trans h1.le),
    covers h3 hz hp.low,hp.price⟩,h1,h4⟩

namespace Pairing

variable (r : Pairing s)

lemma ell_hi (hi : Tick s i) : Price (-r.hi) (lab s i).ell :=
  (lab_price r.valid hi).1.snd.mono (neg_le_neg r.lab_cost)

lemma ell (hi : Tick s i) : Price (-r.lo) (lab s i).ell :=
  (r.ell_hi hi).mono (neg_le_neg r.order)

variable {D T : Type} [Reps D T] {U : Set D} {p : ℝ}

/-! ### Songs -/

def melody (i : Beat) : Song →ₗ[KC] Song where
  toFun a u j := filt r.z (lab s i).ell (fun x => a x j) u
  map_add' a b := funext fun u => funext fun j =>
    congrFun (map_add (filt r.z _) (fun x => a x j) (fun x => b x j)) u
  map_smul' c a := funext fun u => funext fun j =>
    congrFun (map_smul (filt r.z _) c (fun x => a x j)) u

section
variable [GenericTheory] [IntegrationTheory] {a : Song}

theorem melody_rows {i : D → Beat} {a : D → Song} (hi : LiftsOn i U) (ha : Rows a U) :
    Rows (fun d => r.melody (i d) (a d)) U :=
  LiftsOn.pi fun j => liftsOn_filt r.z (Rows.ofLiftsOn (hi.post (lab_lifts s)).snd)
    ((ha.apply j).comp (.pair (.fst (.fst .id)) (.snd .id)) fun _ hx => ⟨hx.1.1,hx.2⟩)
    (.snd .id)

theorem price_melody (hl : Lifts a) (hp : Price p a) (i) :
    Price (p-r.lo) (r.melody i a) :=
  fun u j => price_filt r.pos r.price _ (hl.apply j) (fun x => hp x j) u

variable [FourierTheory]

theorem melody_coeff (hl : Lifts a) (i j) :
    coeff (lab s i).ell (fun u => r.melody i a u j) 0 =
      coeff (lab s i).ell (fun u => a u j) 0 :=
  coeff_filt (hl.apply j) _ (r.cov _ (.zero))

theorem melody_pays (hl : Lifts a) (hp : Pays s i p a) :
    Pays s i (p-r.lo) (r.melody i a) ∧ Pays s i (p-r.lo) (a - r.melody i a) := by
  have he := r.price_melody hl hp.price i
  have h := sub_le_self p r.pos
  refine ⟨⟨he, ?_⟩,⟨(hp.price.mono h).sub he, ?_⟩⟩
  · intro hi hi' j hj
    rw [r.melody_coeff hl]
    exact (hp.slow hi hi' j hj).mono h
  · intro _ _ j _
    change Price _ (_ • coeff _ ((fun u => a u j) - fun u => r.melody i a u j) _)
    rw [coeff_sub, Pi.sub_apply, r.melody_coeff hl, sub_self, smul_zero]
    exact .zero

theorem melody_ok [ElemTheory] (ha : TuneIn s s.bandN i a) :
    RungIn true s r.lo i (r.melody i a) ∧ RungIn false s r.hi i (a - r.melody i a) := by
  have hl := ha.uniform.lifts
  have hf := fun j => filt_info (r.ell ha.tick) r.price (hl.apply j)
  have hu : UniformZ r.lo (r.melody i a) := .pi fun j => (hf j).2
  have hm : TuneIn s s.bandN i (r.melody i a) := by
    refine ⟨ha.tick, hu.mono' r.width,
      fun u k hk => funext fun j => (hf j).1.twist u k hk, ?_⟩
    rintro rfl j hj
    have h := r.melody_coeff hl 0 j
    rw [lab_zero, show (0 : Label).ell = 0 from rfl] at h
    rw [← ha.mean_zero rfl j hj]
    simpa [coeff, harmonic] using h
  refine ⟨⟨hm,hu⟩,⟨⟨ha.tick, ha.uniform.sub' hm.uniform, ?_, ?_⟩,
    fun j => tall_rest r.cov (r.ell_hi ha.tick) (hl.apply j)⟩⟩
  · intro u k hk
    rw [Pi.sub_apply, ha.twist u k hk, hm.twist u k hk, Pi.sub_apply, smul_sub]
  · intro hi j hj
    simp only [Pi.sub_apply, mean_sub, ha.mean_zero hi j hj, hm.mean_zero hi j hj, sub_self]

end

end Pairing
end Split

section
variable [Zoom] {σ : K → K} {w : ℝ}

def shot (σ : K → K) (t u : K) := section4 (t * σ u) u

theorem Grid.slope_shot (h : Grid σ w) (t u : K) :
    slope σ (shot σ t u) = t :=
  h.slope_section4 ..

def wrap (σ : K → K) {A : Type} [SMul KC A] (l : Label) (f : K → K → A) (X : K4) :=
  KC.phase (l.b * X 0 + l.q * X 1) • f (slope σ X) (X 3)

theorem slope_shift (h : Grid σ w) (X : K4) (y u k : K) (hk : IntK k) :
    slope σ (X + shift4 y u k) = slope σ X := by
  change (_ + 0) / σ (_ + 2 * K.pi * k) = _
  rw [add_zero, h.periodic _ _ hk]
  rfl

variable {A : Type} [MulAction KC A] {l : Label} {f : K → K → A}

theorem wrap_shot (h : Grid σ w) (t u) :
    wrap σ l f (shot σ t u) = f t u := by
  rw [wrap, h.slope_shot]
  change KC.phase (_*0+_*0) • f t u = _
  simp

theorem flo_wrap (h : Grid σ w)
    (hf : ∀ t u k : K, IntK k →
      f t (u + 2 * K.pi * k) = KC.wave (l.ell * k) • f t u) :
    Flo l (wrap σ l f) := by
  intro X y u k hk
  rw [wrap, slope_shift h _ _ _ _ hk, wrap]
  change KC.phase (l.b * (X 0+y) + l.q * (X 1+u)) • f _ (X 3 + 2 * K.pi * k) = _
  rw [hf _ _ _ hk, ph, smul_smul, smul_smul, KC.wave, ← KC.phase_add, ← KC.phase_add]
  congr 2
  ring

variable {D T : Type} [Reps D T] {U : Set D}

theorem liftsOn_shot (h : Grid σ w) {t u : D → K}
    (ht : LiftsOn t U) (hu : LiftsOn u U) :
    LiftsOn (fun d => shot σ (t d) (u d)) U :=
  liftsOn_section (ht.mul (hu.post h.uniform.lifts)) hu

theorem lifts_slope (h : Grid σ w) : Lifts (slope σ) :=
  (LiftsOn.id.apply 2).div ((LiftsOn.id.apply 3).post h.uniform.lifts) fun _ _ => h.ne _

end

namespace Split.Pairing
open Set

variable [Zoom] [Request] [Design] [Forecast] {s : Stage} (r : Pairing s)
    {i : Beat} {d w p : ℝ} {f : MF}
    {D T : Type} [Reps D T] {U : Set D}

def sound (s : Stage) (f : MF) (t : K) (a b : Fin 4) (u : K) :=
  f (shot s.ξ t u) a b

def rhythm (i : Beat) : MF →ₗ[KC] MF where
  toFun f X := Matrix.of fun a b =>
    wrap s.ξ (lab s i) (fun t => filt r.z (lab s i).ell (sound s f t a b)) X
  map_add' f g := by
    ext X a b : 2
    simp only [Matrix.add_apply, Matrix.of_apply, Pi.add_apply, wrap]
    rw [show sound s (f+g) _ a b = sound s f _ a b + sound s g _ a b from rfl,
      map_add, Pi.add_apply, smul_add]
  map_smul' c f := by
    ext X a b : 2
    simp only [Matrix.smul_apply, Matrix.of_apply, Pi.smul_apply, wrap, RingHom.id_apply]
    rw [show sound s (c • f) _ a b = c • sound s f _ a b from rfl,
      map_smul, Pi.smul_apply, smul_comm]

theorem rhythm_sym (hf : SymF f) : SymF (r.rhythm i f) := by
  intro X
  ext a b : 1
  have h : ∀ t, sound s f t b a = sound s f t a b := fun t => funext fun _ => (hf _).apply _ _
  simp only [rhythm, LinearMap.coe_mk, AddHom.coe_mk, Matrix.transpose_apply, Matrix.of_apply, h]

variable [ArcTheory] [IntegrationTheory] [PlaneTheory]

lemma pitched_rhythm (i : Beat) (f : MF) (t u a b) :
    pitched s (r.rhythm i f) (t,u) a b = filt r.z (lab s i).ell (sound s f t a b) u :=
  wrap_shot (grid r.valid) t u (l := lab s i)
    (f := fun t => filt r.z (lab s i).ell (sound s f t a b))

lemma rhythm_support (hf : Sleeve s d i f) :
    Function.support (r.rhythm i f) ⊆ gap s d := by
  intro X hx
  by_contra e
  have h (a b) : sound s f (slope s.ξ X) a b = 0 := by
    funext u
    rw [sound, hf.van]
    · rfl
    · rw [mem_gap_lane r.valid] at e ⊢
      change ¬ Price _ (slope s.ξ _)
      rwa [(grid r.valid).slope_shot]
  apply hx
  ext a b : 1
  simp [rhythm, wrap, h]

lemma sound_lifts (hs : s.Valid) (hl : Lifts f) (t a b) : Lifts (sound s f t a b) :=
  ((liftsOn_shot (grid hs) (.const _) .id).post hl).entry a b

variable [GenericTheory]

theorem rhythm_price (hl : Lifts f) (hp : Price p f) (i) :
    Price (p-r.lo) (r.rhythm i f) := by
  intro X a b
  change Price _ (KC.phase _ • filt _ _ (sound s f _ a b) _)
  have h t := price_filt r.pos r.price (lab s i).ell (sound_lifts r.valid hl t a b)
    (fun u => hp _ a b)
  rw [← zero_add (p-r.lo)]
  exact (Price.phase _).smul (h _ _)

theorem liftsOn_rhythm {i : D → Beat} {f : D → MF} {X : D → K4}
    (hi : LiftsOn i U) (hf : Rows f U) (hx : LiftsOn X U) :
    LiftsOn (fun d => r.rhythm (i d) (f d) (X d)) U := by
  have hl := hi.post (lab_lifts s)
  refine LiftsOn.matrix fun a b =>
    ((hl.fst.fst.mul (hx.apply 0)).add (hl.fst.snd.mul (hx.apply 1))).phase.mul ?_
  exact liftsOn_filt _ hl.snd
    ((hf.evalOn (.fst .id) (liftsOn_shot (grid r.valid)
      (Rows.ofLiftsOn (hx.post (lifts_slope (grid r.valid)))) (.snd .id))
      (fun _ hx => hx.1)).entry _ _) (hx.apply 3)

theorem rhythm_rows {i : D → Beat} {f : D → MF}
    (hi : LiftsOn i U) (hf : Rows f U) :
    Rows (fun d => r.rhythm (i d) (f d)) U :=
  r.liftsOn_rhythm (Rows.ofLiftsOn hi) (hf.pull (.fst .id) fun _ hx => hx.1) (.snd .id)

variable [ElemTheory]

lemma rhythm_low {t} (hf : TugIn s d i f) (h : Fine s f t w) (u) :
    Hol (pitched s (r.rhythm i f)) (disc w t ×ˢ disc r.lo u) := by
  refine hol_pi_iff.mpr fun a => hol_pi_iff.mpr fun b => ?_
  have h' (y) : Hol (fun x : K × K => pitched s f (x.1,y) a b)
      (disc w t ×ˢ disc r.lo u) :=
    (((h y).apply a).apply b).comp (.pair (.fst .id) (.const y))
      fun _ hx => ⟨hx.1, mem_disc_self⟩
  exact (hol_filt (f := fun x : K × K => sound s f x.1 a b) (x := u)
    (r.ell hf.tick) r.price (fun _ _ => sound_lifts r.valid hf.reg.lifts _ _ _)
    h' (.snd .id) (fun _ hx => hx.2)).congr fun ⟨_,_⟩ _ => (r.pitched_rhythm ..).symm

lemma rhythm_fine {t} (hf : TugIn s d i f) (h : Fine s f t w) :
    Fine s (r.rhythm i f) t w :=
  fun u => (r.rhythm_low hf h u).mono (prod_mono_right (disc_anti r.width))

lemma rhythm_in (hf : TugIn s d i f) : TugIn s d i (r.rhythm i f) := by
  refine ⟨Sleeve.of_fine r.valid
    (r.liftsOn_rhythm (.const _) (.rconst hf.reg.lifts) .id)
    (r.rhythm_support hf.toSleeve) ?_ (fun t => r.rhythm_fine hf (hf.fine t)),
    hf.tick, r.rhythm_sym hf.sym⟩
  refine Flo.matrix fun a b =>
    flo_wrap (f := fun t => filt r.z (lab s i).ell (sound s f t a b))
      (grid r.valid) fun t => ?_
  exact (filt_info (r.ell hf.tick) r.price (sound_lifts r.valid hf.reg.lifts t a b)).1.twist

theorem rhythm_ok [FourierTheory] (hf : TugIn s d i f) :
    TeethIn true s d r.lo i (r.rhythm i f) ∧ TeethIn false s d r.hi i (f - r.rhythm i f) := by
  have hl := r.rhythm_in hf
  refine ⟨⟨hl, fun t => r.rhythm_low hf (hf.fine t)⟩, ⟨hf.sub hl, fun t a b => ?_⟩⟩
  have e : (fun u => pitched s (f - r.rhythm i f) (t,u) a b) =
      sound s f t a b - filt r.z (lab s i).ell (sound s f t a b) := by
    funext u
    rw [Pi.sub_apply, ← r.pitched_rhythm]
    rfl
  exact e.symm ▸ tall_rest r.cov (r.ell_hi hf.tick) (sound_lifts r.valid hf.reg.lifts t a b)

end Split.Pairing

/-! ## Promoting solutions to the `Tools` interface -/

namespace Loom

variable [Zoom]

section
variable {A : Type} [AddCommMonoid A] [Module KC A]

def avg (x y : A) : A := (2 : KC)⁻¹ • (x+y)

lemma avg_self (x : A) : avg x x = x := by
  rw [avg, ← two_smul KC, inv_smul_smul₀ (by norm_num : (2:KC) ≠ 0)]

lemma avg_comm (x y : A) : avg x y = avg y x := by rw [avg,add_comm,avg]

lemma avg_add (x x' y y' : A) : avg (x+x') (y+y') = avg x y + avg x' y' := by
  rw [avg, add_add_add_comm, smul_add, avg, avg]

lemma avg_smul (c : KC) (x y : A) : avg (c • x) (c • y) = c • avg x y := by
  rw [avg, ← smul_add, smul_comm, avg]

end

lemma avg_sub {A : Type} [AddCommGroup A] [Module KC A]
    (x x' y y' : A) : avg (x-x') (y-y') = avg x y - avg x' y' := by
  rw [avg, sub_add_sub_comm, smul_sub, avg, avg]

lemma bar_avg (x y : MF) : bar (avg x y) = avg (bar x) (bar y) := by
  simp only [avg, bar_smul, bar_add, map_inv₀, map_ofNat]

lemma rev_avg (x y : MF) : revF (avg x y) = avg (revF x) (revF y) := by
  rw [avg, revF_smul, revF_add, avg]

lemma price_half : Price 0 (2 : KC)⁻¹ := by
  have h : Price 0 (2 : K)⁻¹ := Price.one.of_abs_le (by norm_num)
  simpa using h.ofK

lemma price_avg {x y : MF} {p} (hx : Price p x) (hy : Price p y) :
    Price p (avg x y) :=
  zero_add p ▸ price_half.smul (hx.add hy)

section
variable {D T : Type} [Reps D T] {U : Set D} {x y : D → MF}

lemma rows_avg (hx : Rows x U) (hy : Rows y U) :
    Rows (fun d => avg (x d) (y d)) U :=
  (hx.radd hy).rsmul (.const _)

end

/-! ### Mirrors -/

variable {A B R S : Type} [Reps A R] [Reps B S]
  [AddCommGroup B] [Module KC B] [Prices B]

structure Mirror (α : KC → KC) (a : (A → B) → (A → B)) : Prop where
  twice : Function.Involutive a
  add (x y) : a (x+y) = a x + a y
  smul (c : KC) (x) : a (c • x) = α c • a x
  price {x p} : Price p x → Price p (a x)
  rows {D T : Type} [Reps D T] {U : Set D} {f : D → A → B} :
    Rows f U → Rows (fun d => a (f d)) U

lemma mirror_bar : Mirror conj bar :=
  ⟨bar_bar,bar_add,bar_smul,price_bar_iff.mpr, fun h => .rmatrix fun i j =>
    (h.rentry i j).conj⟩

lemma mirror_rev : Mirror id (revF : MF → MF) := by
  refine ⟨revF_revF,revF_add,revF_smul,price_revF _, ?_⟩
  intro D T _ U f h
  have hr : Lifts rev := .pi fun i => by
    simp only [rev_apply]
    exact (LiftsOn.const _).mul (LiftsOn.id.apply i)
  refine LiftsOn.matrix fun i j => ?_
  change LiftsOn (fun p : D × K4 => revF (f p.1) p.2 i j) _
  simp only [revF_apply]
  exact (LiftsOn.const _).smul ((h.rcomp (.rconst hr)).rentry i j)

lemma mirror_conjR : Mirror conj conjR :=
  ⟨conjR_conjR,conjR_add,conjR_smul,price_conjR,Rows.conjR⟩

lemma mirror_revR : Mirror id revR :=
  ⟨revR_revR,revR_add,revR_smul,price_revR,Rows.revR⟩

lemma Mirror.sub {α} {a : (A → B) → (A → B)} (ha : Mirror α a) (x y) :
    a (x-y) = a x - a y :=
  eq_sub_of_add_eq (by rw [← ha.add, sub_add_cancel])

variable [Request] [Design] [Forecast]

structure Raw (s : Stage) (ok : Beat → (A → B) → Prop)
    (op : Rest → Beat → (A → B) → MF) : Prop where
  plain {G} : Calm s G → Plain ok (op G)
  price {G i f p} : Calm s G → ok i f → Price p f → Price (p - toll s) (op G i f)
  lip {G H i f p δ} :
    Calm s G → Calm s H → ClosePilot G H δ → ok i f → Price p f →
    Price (p+δ - toll s) (op G i f - op H i f)

def turn (a : (A → B) → (A → B)) (b : MF → MF) (op : Rest → Beat → (A → B) → MF) :
    Rest → Beat → (A → B) → MF :=
  fun G i f => avg (op G i f) (b (op G (-i) (a f)))

variable {s : Stage} {ok : Beat → (A → B) → Prop} {op : Rest → Beat → (A → B) → MF}

lemma Raw.turned {α a b}
    (h : Raw s ok op) (ha : Mirror α a) (hb : Mirror α b)
    (hα : Function.Involutive α) (ho : ∀ ⦃i f⦄, ok i f → ok (-i) (a f)) :
    Raw s ok (turn a b op) where
  plain hG := by
    have k := h.plain hG
    refine ⟨?_, ?_, ?_⟩
    · intro i f g hf hg
      unfold turn
      rw [ha.add, k.add hf hg, k.add (ho hf) (ho hg), hb.add, avg_add]
    · intro i f c hf
      unfold turn
      rw [ha.smul, k.smul c hf, k.smul _ (ho hf), hb.smul, hα, avg_smul]
    · intro D T _ U i f p hi hf hok hp
      exact rows_avg (k.rows hi hf hok hp)
        (hb.rows (k.rows hi.neg (ha.rows hf) (fun d hd => ho (hok d hd))
          (fun d hd => ha.price (hp d hd))))
  price hG hf hp := price_avg (h.price hG hf hp)
    (hb.price (h.price hG (ho hf) (ha.price hp)))
  lip hG hH he hf hp := by
    rw [turn,turn, ← avg_sub, ← hb.sub]
    exact price_avg (h.lip hG hH he hf hp)
      (hb.price (h.lip hG hH he (ho hf) (ha.price hp)))

structure Safe (ok : Beat → (A → B) → Prop)
    (a b : (A → B) → (A → B)) : Prop where
  bar : Mirror conj a
  rev : Mirror id b
  commute : Function.Commute a b
  conj_ok : ∀ ⦃i f⦄, ok i f → ok (-i) (a f)
  rev_ok : ∀ ⦃i f⦄, ok i f → ok (-i) (b f)
  add : ∀ ⦃i f g⦄, ok i f → ok i g → ok i (f+g)
  smul : ∀ ⦃i f⦄, ok i f → ∀ c : KC, ok i (c • f)
  compact : ∃ P : (A → B) → Prop, Upgrade P ∧ (∀ i f, ok i f → P f)

open Classical in
def finish (ok : Beat → (A → B) → Prop) (a b : (A → B) → (A → B))
    (op : Rest → Beat → (A → B) → MF) : Rest → Beat → (A → B) → MF :=
  fun G i f => if ok i f then turn b revF (turn a bar op) G i f else 0

variable {a b : (A → B) → (A → B)}

omit [AddCommGroup B] [Module KC B] [Prices B] [Request] [Design] [Forecast] in
lemma finish_eq {i f} (hf : ok i f) {G} :
    finish ok a b op G i f = turn b revF (turn a bar op) G i f :=
  ite_eq_left hf

theorem Raw.finish_tools (h : Raw s ok op) (k : Safe ok a b) :
    Tools s (finish ok a b op) ok a b (toll s) := by
  have h' := (h.turned k.bar mirror_bar starRingEnd_self_apply k.conj_ok).turned
    k.rev mirror_rev (fun _ => rfl) k.rev_ok
  refine ⟨?_, ?_⟩
  · intro G hg
    have hz (i) : finish ok a b op G i 0 = 0 := by
      unfold finish
      split
      · rename_i hi
        simpa using ((h'.plain hg).add hi hi).symm
      · rfl
    have hp {i f p} (hf : ok i f) (hp : Price p f) :
        Price (p-toll s) (finish ok a b op G i f) :=
      (finish_eq hf).symm ▸ h'.price hg hf hp
    refine ⟨hz,?_, ?_, ?_, ?_, hp, ?_⟩
    · intro i f g hf hj
      rw [finish_eq hf, finish_eq hj, finish_eq (k.add hf hj), (h'.plain hg).add hf hj]
    · intro i f c hf
      rw [finish_eq hf, finish_eq (k.smul hf c), (h'.plain hg).smul c hf]
    · intro i f hf
      have e (j g) : turn a bar op G (-j) (a g) = bar (turn a bar op G j g) := by
        rw [turn, turn, bar_avg, k.bar.twice, neg_neg, bar_bar, avg_comm]
      rw [finish_eq hf, finish_eq (k.conj_ok hf), turn, e, ← k.commute, e]
      conv_rhs => rw [turn, bar_avg, bar_revF]
    · intro i f hf
      rw [finish_eq hf, finish_eq (k.rev_ok hf), turn]
      conv_rhs => rw [turn, rev_avg, revF_revF]
      rw [k.rev.twice, neg_neg, avg_comm]
    · intro D T _ U i f hi hf hok
      obtain ⟨_, hP, hC⟩ := k.compact
      refine hP _ hC _ hz (fun _ _ _ => hp) hi hf hok ?_
      intro V hv hgood p hp
      exact ((h'.plain hg).rows (hi.mono hv) (hf.rmono hv) hgood hp).rcongr
        fun d hd => (finish_eq (hgood d hd)).symm
  · intro G H i f δ p hg hh hf he hp
    rw [finish_eq hf, finish_eq hf]
    exact h'.lip hg hh he hf hp

lemma safe_tug [ReedRows] (hs : s.Valid) (d : ℝ) : Safe (TugIn s d) bar revF :=
  ⟨mirror_bar, mirror_rev, bar_revF, fun _ _ h => h.bar, fun _ _ h => h.revF hs,
    fun _ _ _ => TugIn.add, fun _ _ => TugIn.smul,
    ⟨_, ReedRows.mf _, fun _ _ h => h.toSleeve.home⟩⟩

lemma safe_needle [ReedRows] (s : Stage) : Safe (NeedleIn s) conjR revR :=
  ⟨mirror_conjR, mirror_revR, conjR_revR, fun _ _ h => h.conjR, fun _ _ h => h.revR,
    fun _ _ _ => NeedleIn.add, fun _ _ => NeedleIn.smul,
    ⟨_, ReedRows.ribbon _, fun _ _ h => h.pad⟩⟩

end Loom

namespace Mend
open Loom

variable [Zoom] [Request] [Design] [Forecast] {s : Stage} {G H : Rest}

lemma rev_verge (hs : s.Valid) {o : K} {X : K4} (hx : X ∈ verge s o) : rev X ∈ verge s o := by
  change -2 ≤ o * lane s (rev X)
  rwa [lane_rev hs]

variable [ProfileTheory]

theorem valid (h : Calm s G) : (pen s G).Valid :=
  h.timber.valid.field.pen (alpha_pos s).ne'

theorem gaussian (h : Calm s G) : (pen s G).Gaussian :=
  h.timber.valid.field.pen_gaussian h.timber.gaussian (alpha_pos s).ne'

omit [ProfileTheory] in
theorem reversible (h : Calm s G) : (pen s G).Reversible := by
  change revF (penF _ _) = _
  rw [revF_penF, h.reversible]
  rfl

variable {x y : MF}

theorem L_avg (hg : Calm s G) (hx : Reg x) (hy : Reg y) :
    (pen s G).L (avg x y) = avg ((pen s G).L x) ((pen s G).L y) := by
  rw [avg, (valid hg).field.L_smul (hx.add hy), (valid hg).field.L_add hx hy, avg]

/-! ### Gap tug -/

def Haul (s : Stage) (o : K) (d d' : ℝ) (G : Rest) (i : Beat) (f x : MF) : Prop :=
  Sleeve s d' i x ∧ NormalF x ∧ NoRougher s f x ∧
  Set.EqOn (surface s G x) (keepOff 2 f) (verge s o ∪ gap s d)

variable {o : K} {d d' : ℝ} {i : Beat} {f : MF}

theorem haul_bar (hg : Calm s G)
    (hx : Haul s o d d' G (-i) (bar f) x) :
    Haul s o d d' G i f (bar x) := by
  obtain ⟨hx,nx,rx,lx⟩ := hx
  refine ⟨by simpa only [neg_neg] using hx.bar, nx.bar,
    fun _ _ h hf => (rx _ _ h hf.bar).bar, ?_⟩
  intro X hX
  unfold surface at *
  rw [(valid hg).field.L_bar hx.reg, ← bar_keepOff]
  conv_rhs => rw [← bar_bar f, ← bar_keepOff]
  ext a b : 1
  rw [bar_apply, bar_apply, lx hX]

theorem haul_rev (hs : s.Valid) (hg : Calm s G)
    (hx : Haul s o d d' G (-i) (revF f) x) :
    Haul s o d d' G i f (revF x) := by
  obtain ⟨hx,nx,rx,lx⟩ := hx
  refine ⟨by simpa only [neg_neg] using hx.revF hs, nx.revF,
    fun _ _ h hf => (rx _ _ h (hf.revF hs)).revF hs, ?_⟩
  intro X hX
  unfold surface at *
  rw [(valid hg).field.L_rev (reversible hg) hx.reg nx.sym, ← revF_keepOff]
  conv_rhs => rw [← revF_revF f, ← revF_keepOff]
  ext a b : 1
  rw [revF_apply, revF_apply, lx]
  rcases hX with h|h
  · exact Or.inl (rev_verge hs h)
  · exact Or.inr h

theorem haul_avg (hg : Calm s G)
    (hx : Haul s o d d' G i f x) (hy : Haul s o d d' G i f y) :
    Haul s o d d' G i f (avg x y) := by
  obtain ⟨hx,nx,rx,lx⟩ := hx
  obtain ⟨hy,ny,ry,ly⟩ := hy
  refine ⟨(hx.add hy).const_smul _, (nx.add ny).const_smul _,
    fun _ _ h hf => (rx.add ry _ _ h hf).const_smul _, ?_⟩
  intro X hX
  unfold surface at *
  rw [L_avg hg hx.reg hy.reg, avg, keepOff_smul, keepOff_add, Pi.smul_apply, Pi.add_apply,
    lx hX, ly hX]
  exact avg_self _

lemma tug_finish [ReedRows] (hs : s.Valid) {op}
    (h : Raw s (TugIn s d) op)
    (hh : ∀ {G i f}, Calm s G → TugIn s d i f → Haul s o d d' G i f (op G i f)) :
    TugSpec s o d d' (finish (TugIn s d) bar revF op) := by
  refine ⟨h.finish_tools (safe_tug hs d), ?_⟩
  intro G i f hg hf
  have ht {j g} (hj : TugIn s d j g) : Haul s o d d' G j g (turn bar bar op G j g) :=
    haul_avg hg (hh hg hj) (haul_bar hg (hh hg hj.bar))
  rw [finish_eq hf]
  exact haul_avg hg (ht hf) (haul_rev hs hg (ht (hf.revF hs)))

omit [ProfileTheory] in
lemma toll_guard (s : Stage) (p : ℝ) {q} (hq : q ≤ localToll s) :
    p - toll s ≤ p - q - localToll s := by
  have h : localToll s + localToll s ≤ toll s := by xpay s.weight_pos []
  rw [sub_sub]
  exact sub_le_sub_left ((add_le_add_left hq _).trans h) _

section
variable [ArcTheory] [IntegrationTheory] [PlaneTheory] [GenericTheory] [ElemTheory]
  [FourierTheory]

lemma unite [ReedRows] (hs : s.Valid) (r : Split.Pairing s) {x y}
    (hl : Teeth true s o d d' r.lo x)
    (hh : Teeth false s o d d' r.hi y) :
    ∃ op, TugSpec s o d d' op := by
  let a := r.rhythm
  let b (i) : MF →ₗ[KC] MF := LinearMap.id - a i
  have pb {i f p} (hf : TugIn s d i f) (hp : Price p f) : Price (p-r.lo) (b i f) :=
    (hp.mono (sub_le_self _ r.pos)).sub (r.rhythm_price hf.reg.lifts hp _)
  refine ⟨_, tug_finish hs (op := fun G i f => x G i (a i f) + y G i (b i f)) ?_ ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro G hg
      refine ⟨?_, ?_, ?_⟩
      · intro i f g hf hk
        obtain ⟨af,bf⟩ := r.rhythm_ok hf
        obtain ⟨ak,bk⟩ := r.rhythm_ok hk
        rw [map_add, map_add, (hl.plain hg).add af ak,
          (hh.plain hg).add (f := b i f) (g := b i g) bf bk, add_add_add_comm]
      · intro i f c hf
        obtain ⟨af,bf⟩ := r.rhythm_ok hf
        rw [map_smul, map_smul, (hl.plain hg).smul c af, (hh.plain hg).smul (f := b i f) c bf, smul_add]
      · intro D T _ U i f p hi hf hok hp
        exact Rows.radd
          ((hl.plain hg).rows hi (r.rhythm_rows hi hf)
            (fun d hd => (r.rhythm_ok (hok d hd)).1)
            (fun d hd => r.rhythm_price (hok d hd).reg.lifts (hp d hd) _))
          ((hh.plain hg).rows hi (hf.rsub (r.rhythm_rows hi hf))
            (fun d hd => (r.rhythm_ok (hok d hd)).2)
            (fun d hd => pb (hok d hd) (hp d hd)))
    · intro G i f p hg hf hp
      obtain ⟨af,bf⟩ := r.rhythm_ok hf
      exact ((hl.price hg af (r.rhythm_price hf.reg.lifts hp _)).add
        (hh.price hg bf (pb hf hp))).mono (toll_guard s _ r.cost)
    · intro G H i f p δ hg hk he hf hp
      obtain ⟨af,bf⟩ := r.rhythm_ok hf
      rw [add_sub_add_comm]
      exact ((hl.lip hg hk he af (r.rhythm_price hf.reg.lifts hp _)).add
        (hh.lip hg hk he bf (pb hf hp))).mono (by rw [sub_add_eq_add_sub]; exact toll_guard s _ r.cost)
  · intro G i f hg hf
    obtain ⟨af,bf⟩ := r.rhythm_ok hf
    obtain ⟨hx,nx,rx,lx⟩ := hl.solves hg af
    obtain ⟨hy,ny,ry,ly⟩ := hh.solves hg bf
    refine ⟨hx.add hy, nx.add ny, ?_, ?_⟩
    · intro t w hw hr
      have hl := r.rhythm_fine hf hr
      exact (rx _ _ hw hl).add (ry _ _ hw (hr.sub hl))
    · intro X hX
      change surface _ _ (x _ _ _ + y _ _ (f - r.rhythm i f)) _ = _
      unfold surface at *
      rw [(valid hg).field.L_add hx.reg hy.reg, keepOff_add, Pi.add_apply, lx hX, ly hX,
        ← Pi.add_apply, ← keepOff_add, add_sub_cancel]

lemma tug_spec [Jaw] [Ell] [ReedRows] (hs : s.Valid) (ho : Sign o) (e : Ease s d d') :
    TugSpec s o d d' (tug s o d d') := by
  obtain ⟨r,h1,h2⟩ := Split.pairing hs e
  obtain ⟨_,hl⟩ := (Jaw.low hs).teeth ho e (h1.trans_le r.order) h2
  obtain ⟨_,hh⟩ := (Ell.high hs).teeth ho e h1 (r.order.trans_lt h2)
  exact Classical.epsilon_spec (unite hs r hl hh)

end

/-! ### Inserting the needle -/

lemma face (hg : Calm s G) : Face (pen s G) :=
  ⟨(valid hg).reg, (valid hg).sym, (valid hg).neg, (valid hg).det, gaussian hg⟩

lemma pen_uniform (hs : s.Valid) (hg : Calm s G) : UniformZ s.bandN (pen s G).g := by
  have h := (hs.fieldStage.coat hg.timber).sleeve
  exact ⟨h.lifts, Shell.hol_still h.hol h.still le_rfl (by xpay s.weight_pos [])⟩

omit [ProfileTheory] in
lemma pen_price {A : Type} [Prices A] [SMul K A] [PriceSMul K A] {p : ℝ}
    {f : K4 → Matrix (Fin 4) (Fin 4) A} (hf : Price p f) (s : Stage) :
    Price (p-s.fy 2) (penF s.α f) := by
  have h0 := exactPrice_alpha s
  have h := h0.price.mono (shrink_pos s).le
  have h2 : Price 0 (s.α^2) := by rw [pow_two, ← add_zero (0:ℝ)]; exact h.mul h
  have hw (i) : Price 0 (dilWeight s.α i) := by
    fin_cases i
    · exact h
    · exact h2
    · exact h
    · exact .one
  intro X i j
  exact ((((hw i).mul (hw j)).div (h0.pow 2).low).smul (hf (dil s.α X) i j)).mono (by
    rw [sub_eq_add_neg p, add_comm p]
    exact add_le_add_left (by xpay s.weight_pos []) _)

theorem marked (hs : s.Valid) (hg : Calm s G) (x) :
    Marked (pen s G) (s.fy 2) x :=
  ⟨fun X _ => by rw [← zero_sub]; exact pen_price hg.timber.g_price s X,
    fun X _ => ((pen_uniform hs hg).mono' (by xpay s.weight_pos [])).hol X⟩

variable [Edge]

theorem tracks (hg : Calm s G) : TrackRules (pen s G) :=
  Edge.generic (valid hg) (gaussian hg)

lemma mid_add (hg : Calm s G) (hx : Reg x) (hy : Reg y) :
    mid s G i (x+y) = mid s G i x + mid s G i y :=
  (tracks hg).add _ _ hx hy

lemma mid_sub (hg : Calm s G) (hx : Reg x) (hy : Reg y) :
    mid s G i (x-y) = mid s G i x - mid s G i y :=
  eq_sub_of_add_eq (by rw [← mid_add hg (hx.sub hy) hy, sub_add_cancel])

lemma mid_smul (hg : Calm s G) (hx : Reg x) (c : KC) :
    mid s G i (c • x) = c • mid s G i x :=
  (tracks hg).smul _ _ _ hx

lemma mid_bar (hg : Calm s G) (hx : Reg x) :
    mid s G i (bar x) = conjR (mid s G (-i) x) := by
  unfold mid
  conv_lhs => rw [← neg_neg i, lab_neg]
  exact (tracks hg).conjugate _ _ hx

lemma mid_rev (hg : Calm s G) (hx : Reg x) (hf : Flo (lab s (-i)) x) :
    mid s G i (revF x) = revR (mid s G (-i) x) := by
  unfold mid
  conv_lhs => rw [← neg_neg i, lab_neg]
  exact (tracks hg).rev (reversible hg) hx hf _

lemma mid_avg (hg : Calm s G) (hx : Reg x) (hy : Reg y) :
    mid s G i (avg x y) = avg (mid s G i x) (mid s G i y) := by
  rw [avg, mid_smul hg (hx.add hy), mid_add hg hx hy, avg]

/-- Each side separately, specifying also the free part. -/
structure Stitch (s : Stage) (G : Rest) (i : Beat) (o : K) (v : Ribbon) (x : MF) : Prop where
  sl : Sleeve s (5*s.w) i x
  straight : Straight s x
  filmy : Filmy s x
  quiet : ∀ X ∈ verge s o, (pen s G).L x X = 0
  pin : pins s i (mid s G i x) = 0
  free : keep s i (mid s G i x) = v

/-- Both sides with a prescribed jump. -/
def Piece (s : Stage) (G : Rest) (i : Beat) (v : Ribbon) (a : K → MF) : Prop :=
  ∃ w : K → Ribbon, (∀ o, Sign o → Stitch s G i o (w o) (a o)) ∧ w 1 - w (-1) = v

variable {a b : K → MF} {v : Ribbon}

lemma piece_bar (hg : Calm s G) (h : Piece s G (-i) (conjR v) a) :
    Piece s G i v (fun o => bar (a o)) := by
  obtain ⟨w,h,p⟩ := h
  refine ⟨fun o => conjR (w o), fun o ho => ?_, by rw [← conjR_sub, p, conjR_conjR]⟩
  obtain ⟨hx,hst,hf,hq,hp,he⟩ := h o ho
  refine ⟨by simpa only [neg_neg] using hx.bar, hst.bar, hf.bar, ?_, ?_, ?_⟩
  · intro X hX
    rw [(valid hg).field.L_bar hx.reg]
    ext j k : 1
    rw [bar_apply, hq X hX, Matrix.zero_apply, map_zero]
  · rw [mid_bar hg hx.reg, pins_conjR, ← pins_neg_beat, hp, conjR_zero]
  · rw [mid_bar hg hx.reg, keep_conjR, ← keep_neg_beat, he]

lemma piece_rev (hs : s.Valid) (hg : Calm s G) (h : Piece s G (-i) (revR v) a) :
    Piece s G i v (fun o => revF (a o)) := by
  obtain ⟨w,h,p⟩ := h
  refine ⟨fun o => revR (w o), fun o ho => ?_, by rw [← revR_sub, p, revR_revR]⟩
  obtain ⟨hx,hst,hf,hq,hp,he⟩ := h o ho
  refine ⟨by simpa only [neg_neg] using hx.revF hs, hst.revF hs, hf.revF hs, ?_, ?_, ?_⟩
  · intro X hX
    rw [(valid hg).field.L_rev (reversible hg) hx.reg hst.sym]
    ext j k : 1
    rw [revF_apply, hq _ (rev_verge hs hX), Matrix.zero_apply, smul_zero]
  · rw [mid_rev hg hx.reg hx.flo, pins_revR, ← pins_neg_beat, hp, revR_zero]
  · rw [mid_rev hg hx.reg hx.flo, keep_revR, ← keep_neg_beat, he]

lemma piece_avg (hg : Calm s G) (h : Piece s G i v a) (k : Piece s G i v b) :
    Piece s G i v (fun o => avg (a o) (b o)) := by
  obtain ⟨w,h,p⟩ := h
  obtain ⟨w',k,q⟩ := k
  refine ⟨fun o => avg (w o) (w' o), fun o ho => ?_, by rw [← avg_sub, p, q, avg_self]⟩
  obtain ⟨hx,hst,hf,hq,hp,he⟩ := h o ho
  obtain ⟨hy,kst,kf,kq,kp,ke⟩ := k o ho
  refine ⟨(hx.add hy).const_smul _, (hst.add kst).const_smul _, (hf.add kf).const_smul _,
    ?_, ?_, ?_⟩
  · intro X hX
    rw [L_avg hg hx.reg hy.reg, avg, Pi.smul_apply, Pi.add_apply, hq X hX, kq X hX,
      add_zero, smul_zero]
  · rw [mid_avg hg hx.reg hy.reg, avg, pins_smul, pins_add, hp, kp, add_zero, smul_zero]
  · rw [mid_avg hg hx.reg hy.reg, avg, keep_smul, keep_add, he, ke]
    rfl

lemma needle_finish [ReedRows] (hs : s.Valid)
    {op : K → Rest → Beat → Ribbon → MF}
    (h : ∀ {o : K}, Sign o → Raw s (NeedleIn s) (op o))
    (hh : ∀ {G i v}, Calm s G → NeedleIn s i v → Piece s G i v (fun o => op o G i v)) :
    ∃ op, NeedleSpec s op := by
  let k (o) := finish (NeedleIn s) conjR revR (op o)
  have hp {G i v} (hg : Calm s G) (hv : NeedleIn s i v) :
      Piece s G i v (fun o => k o G i v) := by
    have hb {j w} (hw : NeedleIn s j w) :
        Piece s G j w (fun o => turn conjR bar (op o) G j w) :=
      piece_avg hg (hh hg hw) (piece_bar hg (hh hg hw.conjR))
    simp only [k, finish_eq hv]
    exact piece_avg hg (hb hv) (piece_rev hs hg (hb hv.revR))
  refine ⟨k, fun ho => (h ho).finish_tools (safe_needle s), ?_, ?_⟩
  · intro G i v hg hv o ho
    obtain ⟨_, h, _⟩ := hp hg hv
    have hf := h o ho
    exact ⟨hf.sl,hf.straight,hf.filmy,hf.quiet,hf.pin⟩
  · intro G i v hg hv
    obtain ⟨_, h, p⟩ := hp hg hv
    rw [(h _ (.inl rfl)).free, (h _ (.inr rfl)).free]
    exact p

variable [Surface]

omit [Edge] in
theorem mid_lip (hs : s.Valid) (hg : Calm s G) {p δ} (hk : Calm s H) (he : ClosePilot G H δ)
    (hx : Reg x) (hr : Around s.bandN 0 x) (hp : Price p x) :
    Price (p+δ - localToll s) (mid s G i x - mid s H i x) := by
  have h : Price (δ - s.fy 2) ((pen s G).g - (pen s H).g) := by
    change Price _ (penF _ _ - penF _ _)
    rw [← penF_sub]
    exact pen_price he.1 s
  exact (((Surface.momentum (face hg)).lip hx (by xpay s.weight_pos []) (marked hs hg 0)
    (fun _ he => (hr _ he).mono (disc_anti (by xpay s.weight_pos []))) (fun _ _ => hp _)
    (face hk) (marked hs hk 0) (fun _ _ => h _)).2 (lab s i)).mono (by
      rw [← add_sub_assoc p δ, sub_sub]
      exact sub_le_sub_left (by xpay s.weight_pos []) _)

omit [Surface] [ProfileTheory] in
theorem mid_price (hs : s.Valid) (hg : Calm s G) {p}
    (hx : Band s i x) (hi : Tick s i) (hp : Price p x) :
    Price (p - localToll s) (mid s G i x) :=
  let r := Edge.mid hs hg
  (r.price hx.reg (r.around hi hx) (fun _ _ => hp _)).mono
    (sub_le_sub_left (by xpay s.weight_pos []) _)

omit [Surface] [Edge] [ProfileTheory] in
lemma budget (s : Stage) :
    fee s ≤ localToll s ∧ 8 * localToll s ≤ toll s := by
  constructor <;> xpay s.weight_pos []

abbrev Brush := Rest → Beat → Ribbon → MF

structure BrushOk (s : Stage) (b : Brush) : Prop extends WarpSpec s b where
  lip_small {G H i v p δ} : Calm s G → Calm s H →
    WarpIn s i v → ClosePilot G H δ → Price p v →
    Price (p+δ - localToll s) (b G i v - b H i v)

def tab (s : Stage) (p : Brush) (G : Rest) (i : Beat) (v : Ribbon) :=
  pins s i (mid s G i (p G i v))

def flick (s : Stage) (p b : Brush) (G : Rest) (i : Beat) (v : Ribbon) :=
  p G i v - b G i (tab s p G i v)

section
variable {p : K → Brush} (hp : Patch s p)
include hp

omit [Surface] [ProfileTheory] in
theorem tab_ok (hs : s.Valid) (hg : Calm s G) (ho : Sign o) (hv : NeedleIn s i v) :
    WarpIn s i (tab s (p o) G i v) :=
  let r := Edge.mid hs hg
  let hx := (hp.solves ho hg hv).1.toBand
  ⟨hv.tick,(r.pad hv.tick hx.flo hx.reg (r.around hv.tick hx)).pins s i,pins_pins ..⟩

omit [Surface] [ProfileTheory] in
lemma tab_price (hs : s.Valid) (hg : Calm s G) (ho : Sign o) (hv : NeedleIn s i v)
    {q} (hq : Price q v) :
    Price (q - 3 * localToll s - localToll s) (tab s (p o) G i v) :=
  price_pins s i (mid_price hs hg (hp.solves ho hg hv).1.toBand hv.tick (hp.price ho hg hv hq))

lemma tab_lip (hs : s.Valid) (hg : Calm s G) (hk : Calm s H) (ho : Sign o) (hv : NeedleIn s i v)
    {δ q} (he : ClosePilot G H δ) (hq : Price q v) :
    Price (q+δ - 3 * localToll s - localToll s)
      (tab s (p o) G i v - tab s (p o) H i v) := by
  have hx := (hp.solves ho hg hv).1.toBand
  have hy := (hp.solves ho hk hv).1.toBand
  rw [tab, tab, ← pins_sub]
  refine price_pins _ _ ?_
  rw [← sub_add_sub_cancel _ (mid s H i (p o G i v)), ← mid_sub hk hx.reg hy.reg]
  have h := mid_lip hs hg hk he hx.reg ((Edge.mid hs hg).around hv.tick hx)
    (hp.price ho hg hv hq) (i := i)
  rw [sub_add_eq_add_sub] at h
  exact h.add (mid_price hs hk (hx.sub hy) hv.tick (hp.lip ho hg hk he hv hq))

variable {b : Brush} (hb : BrushOk s b)
include hb

omit [Surface] in
lemma flick_plain (hs : s.Valid) (hg : Calm s G) (ho : Sign o) :
    Plain (NeedleIn s) (flick s (p o) b G) := by
  have x := hp.plain ho hg
  have y := hb.linear hg
  have ht := fun {i v} (h : NeedleIn s i v) => tab_ok hp hs hg ho h
  unfold tab at ht
  have hr := fun {i v} (h : NeedleIn s i v) => (hp.solves ho hg h).1.reg
  refine ⟨?_, ?_, ?_⟩
  · intro i f g hf hk
    unfold flick tab
    rw [x.add hf hk, mid_add hg (hr hf) (hr hk), pins_add,
      sub_add_sub_comm, ← y.add (ht hf) (ht hk)]
  · intro i f c hf
    unfold flick tab
    rw [x.smul c hf, mid_smul hg (hr hf), pins_smul, smul_sub, ← y.smul c (ht hf)]
  · intro D T _ U i f q hi hf hok hq
    have hx := x.rows hi hf hok hq
    have ha (d) (hd : d ∈ U) := (Edge.mid hs hg).around (hok d hd).tick
      (hp.solves ho hg (hok d hd)).1.toBand
    have hm := (tracks hg).rows (hi.post (lab_lifts s)) (.const _) hx ha
    exact hx.rsub (y.rows hi (hm.pins s hi) fun d hd => .inl (ht (hok d hd)))

lemma flick_raw (hs : s.Valid) (ho : Sign o) : Raw s (NeedleIn s) (flick s (p o) b) := by
  obtain ⟨h1,h2⟩ := budget s
  have hp0 := localToll_pos s
  refine ⟨fun hg => flick_plain hp hb hs hg ho, ?_, ?_⟩
  · intro G i v q hg hv hq
    have h := (hb.linear hg).price (tab_ok hp hs hg ho hv) (tab_price hp hs hg ho hv hq)
    exact ((hp.price ho hg hv hq).mono (by linarith)).sub (h.mono (by linarith))
  · intro G H i v q δ hg hk he hv hq
    have hx := tab_ok hp hs hg ho hv
    have hy := tab_ok hp hs hk ho hv
    unfold flick
    rw [sub_sub_sub_comm]
    refine ((hp.lip ho hg hk he hv hq).mono (by linarith)).sub ?_
    rw [← sub_add_sub_cancel _ (b H i (tab s (p o) G i v))]
    refine ((hb.lip_small hg hk hx he (tab_price hp hs hg ho hv hq)).mono (by linarith)).add ?_
    have h := hb.linear hk
    have e := h.add (hx.sub hy) hy
    rw [sub_add_cancel] at e
    rw [e, add_sub_cancel_right]
    exact (h.price (hx.sub hy) (tab_lip hp hs hg hk ho hv he hq)).mono (by linarith)

omit [Surface] in
lemma flick_solved (hs : s.Valid) (hg : Calm s G) (ho : Sign o) (hv : NeedleIn s i v) :
    let x := flick s (p o) b G i v
    Stitch s G i o (keep s i (mid s G i x)) x := by
  obtain ⟨hx,nx,fx,lx⟩ := hp.solves ho hg hv
  obtain ⟨hy,ny,fy,-,ly,hpin⟩ := hb.solves hg (tab_ok hp hs hg ho hv)
  refine ⟨hx.sub (hy.sleeve (by xpay [])), nx.sub ny, fx.sub fy, ?_, ?_, rfl⟩
  · intro X hX
    rw [flick, (valid hg).field.L_sub hx.reg hy.reg, ly, sub_zero, lx X hX]
  · rw [flick, mid_sub hg hx.reg hy.reg, pins_sub, hpin, tab, sub_self]

omit [Surface] in
lemma flick_piece [Test] [ArcTheory] [IntegrationTheory] [PlaneTheory] (hs : s.Valid)
    (hg : Calm s G) (hv : NeedleIn s i v) :
    Piece s G i v (fun o => flick s (p o) b G i v) := by
  refine ⟨_, fun o ho => flick_solved hp hb hs hg ho hv, ?_⟩
  have sp : Sign (1 : K) := .inl rfl
  have sm : Sign (-1 : K) := .inr rfl
  have hx := (hp.solves sp hg hv).1.reg
  have hy := (hp.solves sm hg hv).1.reg
  have ht : TestIn s i v := ⟨hv.pad,hv.free,hv.tick,hv.static⟩
  have t := Test.rules hs hg
  have e : sight s i (mid s G i (p 1 G i v) - mid s G i (p (-1) G i v)) = v := by
    rw [← mid_sub hg hx hy]
    have hl : mid s G i (p 1 G i v - p (-1) G i v) = mid s G i (test s G i v) := by
      refine (tracks hg).local_eq _ (hx.sub hy) (t.band ht).reg (p := 0) fun X hX => ?_
      refine hp.seam hg hv X ?_
      rw [sub_zero] at hX
      obtain ⟨p,hp,h⟩ := hX
      have ha := (((price_lane hs).mpr h).high hp).abs_lt_mon
      rw [mon_zero] at ha
      exact le_trans ha.le (by norm_num)
    rw [hl,t.trace ht]
  have et : tab s (p 1) G i v = tab s (p (-1)) G i v := by
    have h := congrArg (pins s i) e
    rw [pins_sight,pins_sub] at h
    exact sub_eq_zero.mp (h.trans (by rw [← hv.free,pins_keep]))
  have hu := (hb.solves hg (tab_ok hp hs hg sm hv)).1.reg
  have hk := congrArg (keep s i) e
  rw [keep_sight,hv.free] at hk
  rw [← keep_sub,flick,flick,et,mid_sub hg hx hu,mid_sub hg hy hu,sub_sub_sub_cancel_right]
  exact hk

end

end Mend

open Mend

theorem sew [ProfileTheory] [ArcTheory] [IntegrationTheory] [GenericTheory] [ElemTheory]
    [PlaneTheory] [FourierTheory]
    [Edge] [Surface] [Kick] [Test] [Jaw] [Ell] [ReedRows] : Sew where
  tug_spec := Mend.tug_spec
  needle_spec := by
    intro _ _ _ _ s hs
    obtain ⟨b, hb, h⟩ := Kick.warp hs
    have k : BrushOk s b := ⟨hb,h⟩
    obtain ⟨p,hp⟩ := Ell.patch hs
    exact Classical.epsilon_spec (needle_finish hs (op := fun o => flick s (p o) b)
      (flick_raw hp k hs) (flick_piece hp k hs))

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.J.Soft.sew

end

/-! ## Prescribing rows -/

open ZoomCalc
open scoped Matrix ComplexConjugate ZoomCalc.Tablet FastAdd

variable [Zoom]

namespace Bell

variable {G H : Rest} {p w : ℝ} {X : K4} {h k : MF}

theorem hol_L_of {A : Type} [Arcs A] {U : Set A} {f : A → K4}
    (hg : G.Valid) (hb : Hol (fun a => G.base (f a)) U)
    (hh : Hol (fun a => jet4 h (f a)) U) :
    Hol (fun a => G.L h (f a)) U := by
  refine hol_pi_iff.mpr fun i => hol_pi_iff.mpr fun j => ?_
  simp_rw [hg.expand_L]
  exact Hol.sum fun a _ => ((Invoice.kernel_L a i j).recipe.hol.comp hb
    (fun _ _ => trivial)).mul (hh.apply a)

theorem hol_jet [ArcTheory] (hh : Hol h (disc w X)) :
    Hol (jet4 h) (disc w X) :=
  hol_pi_iff.mpr (jet4_induction (fun f => Hol f _)
    (fun i j => (hh.apply i).apply j)
    (fun hu _ => hu.hol_difZ_const (.disc ..) _))

section
variable [TransferTheory] [FilterTheory] {D T : Type} [Reps D T] {U : Set D}

lemma rows_D {h : D → K4 → KC}
    (hu : ∀ d ∈ U, ∀ X, Hol (h d) (disc w X))
    (hl : Rows h U) (i) : Rows (fun d => Cal.D i (h d)) U :=
  LiftsOn.difZ_family (r := w) (f := fun t : D × K4 => h t.1) (a := Prod.snd) (U := U ×ˢ Set.univ)
    (hl.evalOn LiftsOn.id.fst.fst LiftsOn.id.snd (fun _ ht => ht.1.1))
    (fun _ ht => hu _ ht.1 _) LiftsOn.id.snd (.const _)

variable [ArcTheory]

lemma rows_jet {h : D → MF} (hu : ∀ d ∈ U, UniformZ w (h d))
    (hl : Rows h U) : Rows (fun d => jet4 (h d)) U := by
  have h0 i j : Rows (fun d X => h d X i j) U := hl.entry i j
  have e i j d (hd : d ∈ U) X : Hol (fun Y => h d Y i j) (disc w X) :=
    (((hu d hd).hol X).apply i).apply j
  have h1 i j k := rows_D (e i j) (h0 i j) k
  refine LiftsOn.pi fun a => ?_
  cases a with
  | v i j => exact h0 i j
  | d k i j => exact h1 i j k
  | dd k l i j =>
    exact rows_D (fun d hd X => (e i j d hd X).hol_difZ_const (.disc ..) _) (h1 i j l) k

lemma rows_L [ProfileTheory] {h : D → MF}
    (hg : G.Valid) (hu : ∀ d ∈ U, UniformZ w (h d)) (hl : Rows h U) :
    Rows (fun d => G.L (h d)) U := by
  have hb : Lifts G.base := LiftsOn.pi fun i => (hg.fieldLive.reg_base i).lifts
  refine LiftsOn.matrix fun i j => ?_
  simp_rw [Function.uncurry, hg.expand_L]
  exact LiftsOn.sum fun a _ => ((Invoice.kernel_L a i j).recipe.lifts.comp
    (hb.comp LiftsOn.id.snd (fun _ _ => trivial)) (fun _ _ => trivial)).mul
      ((rows_jet hu hl).apply a)

end

/-- Working background, `w` width, `e` coarse cost. -/
structure StageCost (G : Rest) (w e : ℝ) : Prop where
  valid : G.Valid
  uniform : UniformZ w G.g
  price : Price (-e) G.g
  lam : Price (-e) G.lam
  pos : 0 ≤ w
  mono : w ≤ e

variable {e : ℝ}

namespace StageCost

lemma costAt (g : StageCost G w e) (X) : G.CostAt w e X :=
  ⟨g.uniform.hol X, fun Y _ => g.price Y, g.lam⟩

lemma gc_price (g : StageCost G w e) : Price (-e) G.gc :=
  fun X i j => ((g.price X).entry i j).ofK

lemma nonneg (g : StageCost G w e) : 0 ≤ e := g.pos.trans g.mono

variable [ProfileTheory]

lemma gc (g : StageCost G w e) : UniformZ w G.gc := by
  simpa only [max_self] using (g.valid.coat g.uniform).field.gc.uniform

lemma base (g : StageCost G w e) : UniformZ w G.base := by
  simpa only [max_self] using (g.valid.coat g.uniform).field.base.uniform

lemma base_price (g : StageCost G w e) : Price (-3*e) G.base :=
  fun X => (g.valid.fieldCost.price_base g.pos g.nonneg (g.costAt X)).mono
    (by linarith only [g.mono])

lemma Lc_price (g : StageCost G w e) (X a i j) :
    Price (-102*e) (Invoice.Lc a (G.base X) i j) :=
  ((Invoice.kernel_L a i j).recipe.price (by linarith only [g.nonneg]) (g.base_price X)).mono
    (by norm_num; linarith)

variable [ArcTheory]

lemma hol_L (g : StageCost G w e) (hh : Hol h (disc w X)) :
    Hol (G.L h) (disc w X) :=
  hol_L_of g.valid (g.base.hol _) (hol_jet hh)

lemma price_L (g : StageCost G w e) (hh : Hol h (disc w X))
    (hp : ∀ Y ∈ disc w X, Price p (h Y)) :
    Price (p - 104*e) (G.L h X) := by
  intro i j
  rw [g.valid.expand_L]
  exact Price.sum fun a _ =>
    ((g.Lc_price X a i j).mul (price_jet4 g.pos hh hp a)).mono
      (by linarith only [g.mono])

lemma hol_row (g : StageCost G w e) (hh : Hol h (disc w X)) :
    Hol (row G h) (disc w X) :=
  hol_pi_iff.mpr fun _ => (Hol.const 2).mul
    ((((g.hol_L hh).mul (g.gc.hol _)).apply 2).apply _)

lemma price_row (g : StageCost G w e) (hh : Hol h (disc w X))
    (hp : ∀ Y ∈ disc w X, Price p (h Y)) :
    Price (p - 105*e) (row G h X) :=
  fun j => ((Price.ofNat 2).mul
    (((g.price_L hh hp).mul (g.gc_price X)).entry 2 j)).mono (by linarith only)

end StageCost

section
variable [ProfileTheory]

lemma reg_row (g : G.Valid) (hh : Reg h) : Reg (row G h) :=
  .pi fun j => (Reg.const _).mul (((g.field.reg_L hh).mul g.field.reg_gc).entry 2 j)

lemma flo_row (g : G.Valid) (hh : Reg h) {l} (hl : Flo l h) :
    Flo l (row G h) := by
  intro X y u k hk
  funext j
  unfold row
  rw [g.field.flo_L hh hl X y u k hk, g.field.still_gc X y u k hk, smul_mul_assoc,
    Matrix.smul_apply, Pi.smul_apply, mul_smul_comm]

lemma rows_tune [TransferTheory] [FilterTheory] [ArcTheory]
    (g : G.Valid) {D T : Type} [Reps D T] {U : Set D} {h : D → MF}
    (hu : ∀ d ∈ U, UniformZ w (h d)) (hl : Rows h U) (x) :
    Rows (fun d => tuneRow G x (h d)) U := by
  have l : Rows (fun d => row G (h d)) U := .pi fun j =>
    (LiftsOn.const _).mul (((rows_L g hu hl).mul
      (LiftsOn.id.snd.post g.field.reg_gc.lifts)).entry 2 j)
  exact l.rcomp (liftsOn_section (.const _) (.snd .id))

lemma row_add (g : G.Valid) (hh : Reg h) (hk : Reg k) :
    row G (h+k) = row G h + row G k := by
  funext X j
  simp only [row, g.field.L_add hh hk, Pi.add_apply, add_mul, Matrix.add_apply, mul_add]

lemma row_sub (g : G.Valid) (hh : Reg h) (hk : Reg k) :
    row G (h-k) = row G h - row G k := by
  funext X j
  simp only [row, g.field.L_sub hh hk, Pi.sub_apply, sub_mul, Matrix.sub_apply, mul_sub]

lemma row_smul (g : G.Valid) (hh : Reg h) (c : KC) :
    row G (c • h) = c • row G h := by
  funext X j
  simp only [row, g.field.L_smul hh, Pi.smul_apply, smul_mul_assoc, Matrix.smul_apply,
    mul_smul_comm]

lemma tune_add (g : G.Valid) (hh : Reg h) (hk : Reg k) (x) :
    tuneRow G x (h+k) = tuneRow G x h + tuneRow G x k :=
  funext fun _ => congrFun (row_add g hh hk) _

lemma tune_smul (g : G.Valid) (hh : Reg h) (x) (c : KC) :
    tuneRow G x (c • h) = c • tuneRow G x h :=
  funext fun _ => congrFun (row_smul g hh c) _

end

lemma flo_twist {A : Type} [SMul KC A] {l} {f : K4 → A} (hf : Flo l f)
    (x u k) (hk : IntK k) :
    f (section4 x (u + 2*K.pi*k)) = KC.wave (l.ell*k) • f (section4 x u) := by
  rw [show section4 x (u + 2*K.pi*k) = section4 x u + shift4 0 0 k by
    funext j; fin_cases j <;> simp [section4, shift4], hf _ _ _ _ hk]
  congr 1
  unfold ph KC.wave
  congr 1
  ring

section
variable {l : Label} {q : ℝ}

lemma slip (hl : Price q l) {Y} (hy : Price w (X-Y)) :
    Price (q+w) (l.carrier X - l.carrier Y) := by
  apply Price.phase_sub
  rw [add_sub_add_comm, add_sub_add_comm (l.b * _), ← mul_sub, ← mul_sub, ← mul_sub]
  exact ((hl.1.1.mul (hy 0)).add (hl.1.2.mul (hy 1))).add (hl.2.mul (hy 3))

variable [ProfileTheory] [ElemTheory] [ArcTheory]

lemma row_slip (g : StageCost G w e) (hh : Reg h)
    (hf : Hol h (disc w X)) (hp : Price p h) (hz : Price (-w) l) (hl : Price q l) :
    Price (q+p - 105*e)
      (l.carrier X • row G h X - row G (fun Y => l.carrier Y • h Y) X) := by
  rw [← Pi.smul_apply, ← row_smul g.valid hh, ← Pi.sub_apply,
    ← row_sub g.valid (hh.const_smul _) (l.reg_carrier.smul hh)]
  apply g.price_row
  · exact ((Hol.const (l.carrier X)).smul' hf).sub ((l.flo_carrier.hol_disc (X := X)
      (Label.hol_slice_carrier hz.2 ..) hz.1.1 hz.1.2).smul' hf)
  · intro Y hy
    rw [Pi.sub_apply, Pi.smul_apply, ← sub_smul]
    have t : Price w (X-Y) := by simpa only [neg_sub] using (mem_disc.mp hy).price.neg
    exact ((slip hl t).smul (hp Y)).mono (by linarith only [g.pos])

variable [IntegrationTheory] [GenericTheory] [Surface]

lemma slow_price (g : StageCost G w e) (hg : G.Gaussian)
    {x r} (hv : ∀ X, X 2 ∈ disc r x → G.Vacuum X)
    (hh : Reg h) (hs : SymF h) (hf : Flo l h)
    (hux : ∀ u, Hol h (disc w (section4 x u))) (hp : Price p h)
    (hz : Price (-w) l) (hl : Price q l) {j} (hj : j = 0 ∨ j = 1) :
    Price (q+p - 105*e) (coeff l.ell (fun u => tuneRow G x h u j) 0) := by
  let k : MF := fun Y => (-l).carrier Y • h Y
  have hr : Reg k := (-l).reg_carrier.smul hh
  have hb := (Surface.torque g.valid hg).toric_mean hr (hs.smul _)
    (Flo.still (neg_add_cancel l ▸ (-l).flo_carrier.smul hf)) hv j hj
  let a (X : K4) := (-l).carrier X * row G h X j
  have hc : coeff l.ell (fun u => tuneRow G x h u j) 0 = mean fun u => a (section4 x u) := by
    apply congrArg mean
    funext u
    rw [show harmonic 0 u = 1 from ite_eq_left rfl, one_smul]
    dsimp only [a]
    rw [Label.carrier_section]
    rfl
  rw [hc, ← sub_zero (mean _), ← hb, ← mean_sub]
  refine price_mean ?_ (fun u => (row_slip g hh (hux u) hp hz.neg hl.neg).apply j)
  exact (liftsOn_section (.const _) .id).post
    (((-l).reg_carrier.mul ((reg_row g.valid hh).apply j)).sub ((reg_row g.valid hr).apply j)).lifts

end

variable [Request] [Design] [Forecast] {s : Stage} {i : Beat} {x : K}

lemma ell_price_lab (hs : s.Valid) {q : ℝ} (he : Price q (lab s i).ell) :
    Price q (lab s i) := by
  refine ⟨⟨?_,show Price q (lab s i).q from by rw [lab_q]; exact .zero⟩,he⟩
  have hd := hs.frame.drift
  have ht : s.τ ≠ 0 := hd.τ_pos.ne'
  have hp : Price (-(s.fy s.geom)+q) (s.sound i) := by
    simpa only [lab_ell, inv_mul_cancel_left₀ ht] using
      (show Price (-(s.fy s.geom)) s.τ⁻¹ from hd.τ_inv_price).mul he
  have hc : Price (-(s.fy s.geom)) s.ct := hd.ct_price
  change Price q (lab s i).b
  rw [lab_b]
  refine ((exactPrice_alpha s).price.mul (hc.mul hp)).mono ?_
  rw [← add_assoc, ← add_assoc]
  exact le_add_of_nonneg_left (by xpay s.weight_pos [])

variable [ProfileTheory]

lemma cost (hs : s.Valid) (hg : Calm s G) : StageCost (pen s G) s.bandN (s.fy 2) where
  valid := Mend.valid hg
  uniform := Mend.pen_uniform hs hg
  price := by
    rw [← zero_sub]; exact Mend.pen_price hg.timber.g_price s
  lam := (((exactPrice_alpha s).price.pow 2).mul hg.timber.lam_price).mono
    (by norm_num; xpay s.weight_pos [])
  pos := (bandN_pos s).le
  mono := by xpay s.weight_pos []

lemma vacuum (hg : Calm s G) (hx : X ∈ gap s (0.01*s.w)) : (pen s G).Vacuum X :=
  (hg.timber.valid.fieldLive.pen_vacuum (alpha_pos s).ne' X).mpr (hg.vacuum_gap hx)

omit [ProfileTheory] in
abbrev Near (s : Stage) (x : K) := Price (s.fy (0.01*s.w)) (s.α * x)

lemma vacuum_disc (hg : Calm s G) (hx : Near s x) (X : K4)
    (hy : X 2 ∈ disc (s.fy (0.01*s.w)-shrink s) x) :
    (pen s G).Vacuum X :=
  vacuum hg (mem_gap.mpr (by
    simpa only [sub_add_cancel] using
      (mem_disc.mp hy).price.add ((price_alpha_mul s).mp hx)))

variable [Surface] [ElemTheory] [ArcTheory]

lemma tune_good (hs : s.Valid) (hg : Calm s G) (hx : Near s x)
    (hi : Tick s i) (hh : Reg h) (hy : SymF h)
    (hf : Flo (lab s i) h) (hu : Hums s x h) :
    TuneIn s s.bandN i (tuneRow (pen s G) x h) where
  tick := hi
  uniform := by
    have g := cost hs hg
    have l := hi.price hs
    refine ⟨(liftsOn_section (.const x) .id).post (reg_row g.valid hh).lifts, fun u => ?_⟩
    have hx : Hol h (disc s.bandN (section4 x u)) :=
      hf.hol_disc (hu u) l.1.1 l.1.2
    exact (hol_slice_of_disc (g.hol_row hx)).comp (f := fun y => (x,y)) (.pair (.const x) .id)
      (fun _ hz => ⟨mem_disc_self,hz⟩)
  twist := flo_twist (flo_row (Mend.valid hg) hh hf) x
  mean_zero := by
    rintro rfl
    rw [lab_zero] at hf
    exact (Surface.torque (Mend.valid hg) (Mend.gaussian hg)).toric_mean hh hy hf.still
      (vacuum_disc hg hx)

variable [IntegrationTheory] [GenericTheory]

lemma tune_pays (hs : s.Valid) (hg : Calm s G) (hx : Near s x)
    (hi : Tick s i) (hh : Reg h) (hy : SymF h)
    (hf : Flo (lab s i) h) (hu : Hums s x h) (hp : Price p h) :
    Pays s i (p - localToll s) (tuneRow (pen s G) x h) := by
  have g := cost hs hg
  have l := hi.price hs
  have hz (u) : Hol h (disc s.bandN (section4 x u)) :=
    hf.hol_disc (hu u) l.1.1 l.1.2
  have ht : 105*s.fy 2 ≤ localToll s := by xpay s.weight_pos []
  refine ⟨fun u => (g.price_row (hz u) (fun Y _ => hp Y)).mono (by linarith only [ht]),
    fun _ _ j hj => ?_⟩
  by_cases he : (lab s i).ell = 0
  · rw [he, inv_zero, zero_smul]
    exact .zero
  obtain ⟨q,hq⟩ := exists_exact he
  exact (hq.inv.price.smul (slow_price g (Mend.gaussian hg) (vacuum_disc hg hx) hh hy hf hz hp l
    (ell_price_lab hs hq.price) hj)).mono (by linarith only [ht])

end Bell

namespace Rails
open Bell

lemma lift_plain {ok : Beat → Song → Prop} {op} (h : Plain ok op)
    {D T : Type} [Reps D T] {U : Set D} {i : D → Beat} {a : D → Song}
    (hi : LiftsOn i U) (ha : Rows a U) (hl : ∀ d ∈ U, ok (i d) (a d))
    (hf : ∀ d ∈ U, Reed.echoes (a d)) : Rows (fun d => op (i d) (a d)) U := by
  have he := Reed.film_song ha hf
  apply LiftsOn.glue (fun (n : ℕ) t => High (-(n:ℝ)) (a t.1))
  · exact fun n => (he.high _).comp (.fst .id) fun _ ht => ht.1
  · exact fun _ ht => he.cover _ ht.1
  · intro n
    exact (h.rows (U := {d ∈ U | High (-(n:ℝ)) (a d)})
      (hi.mono fun _ ht => ht.1) (ha.mono fun _ ht => ⟨ht.1.1,ht.2⟩)
      (fun _ ht => hl _ ht.1) (fun _ ht => ht.2.price)).mono
        fun _ ht => ⟨⟨ht.1.1,ht.2⟩,ht.1.2⟩

variable [Request] [Design] [Forecast] {s : Stage} {G : Rest}
  {i : Beat} {d d' w p : ℝ} {x : K} {a b : Song} {h k : MF}

lemma echoes (ha : TuneIn s w i a) : Reed.echoes a :=
  ⟨_,ha.twist⟩

lemma tune_sub (ha : TuneIn s w i a) (hb : TuneIn s w i b) : TuneIn s w i (a-b) where
  tick := ha.tick
  uniform := ⟨ha.uniform.lifts.sub hb.uniform.lifts,
    fun x => (ha.uniform.hol x).sub (hb.uniform.hol x)⟩
  twist u k hk := by rw [Pi.sub_apply, ha.twist u k hk, hb.twist u k hk, Pi.sub_apply, smul_sub]
  mean_zero e j hj := by
    simp_rw [Pi.sub_apply]
    rw [mean_sub, ha.mean_zero e j hj, hb.mean_zero e j hj, sub_self]

lemma pays_sub (ha : Pays s i p a) (hb : Pays s i p b) : Pays s i p (a-b) where
  price := ha.price.sub hb.price
  slow e ne j hj := by
    change Price _ (_ • coeff _ ((fun u => a u j) - (fun u => b u j)) 0)
    rw [coeff_sub, Pi.sub_apply, smul_sub]
    exact (ha.slow e ne j hj).sub (hb.slow e ne j hj)

lemma pays_mono (ha : Pays s i p a) {q} (he : q ≤ p) : Pays s i q a :=
  ⟨ha.price.mono he, fun e ne j hj => (ha.slow e ne j hj).mono he⟩

variable [ProfileTheory]

lemma join (hg : Calm s G) (ha : Climb s G x d d' i a h) (hb : Climb s G x d d' i b k) :
    Climb s G x d d' i (a+b) (h+k) where
  profile := ha.profile.add hb.profile
  shell := ha.shell.shell.add hb.shell.shell
  support := (Function.support_add h k).trans (Set.union_subset ha.support hb.support)
  normal := ha.normal.add hb.normal
  surface X hx := by
    unfold surface
    rw [(Mend.valid hg).field.L_add ha.profile.reg hb.profile.reg, keepOff_add]
    change surface s G h X + surface s G k X = 0
    rw [ha.surface X hx, hb.surface X hx, add_zero]
  tune := by rw [tune_add (Mend.valid hg) ha.profile.reg hb.profile.reg, ha.tune, hb.tune]

structure Winch (s : Stage) (G : Rest) (d d' : ℝ) (op : Beat → Song → MF) : Prop
    extends Plain (TuneIn s s.bandN) op where
  solves {i : Beat} {a : Song} : TuneIn s s.bandN i a → Climb s G 0 d d' i a (op i a)
  price {i : Beat} {a : Song} {p : ℝ} : TuneIn s s.bandN i a → Pays s i p a →
    Price (p - 1.5 * localToll s) (op i a)

lemma winch [GenericTheory] [IntegrationTheory] [ElemTheory] [FourierTheory] [Jaw] [Ell]
    (hs : s.Valid) (hg : Calm s G) (he : Ease s d d') :
    ∃ op, Winch s G d d' op := by
  obtain ⟨r,lo,hi⟩ := Split.pairing hs he
  obtain ⟨l,hl⟩ := (Jaw.low hs).rung hg he (lo.trans_le r.order) hi
  obtain ⟨h,hh⟩ := (Ell.high hs).rung hg he lo (lt_of_le_of_lt r.order hi)
  refine ⟨fun i a => l i (r.melody i a) + h i (a - r.melody i a),
    ⟨?_,?_,?_⟩,?_,?_⟩
  · intro i a b ha hb
    have ⟨al,ah⟩ := r.melody_ok ha
    have ⟨bl,bh⟩ := r.melody_ok hb
    rw [map_add, add_sub_add_comm, hl.add al bl, hh.add ah bh, add_add_add_comm]
  · intro i a c ha
    have ⟨al,ah⟩ := r.melody_ok ha
    rw [map_smul, ← smul_sub, hl.smul c al, hh.smul c ah, smul_add]

  · intro D T _ U i f p hi hf ho _
    have ok d hd := r.melody_ok (ho d hd)
    have m := r.melody_rows hi hf
    exact (lift_plain hl.toPlain hi m (fun d hd => (ok d hd).1)
      (fun d hd => echoes (ok d hd).1.toTuneIn)).add
      (lift_plain hh.toPlain hi (a := fun d => f d - r.melody (i d) (f d))
        (hf.sub m) (fun d hd => (ok d hd).2)
        (fun d hd => echoes (ok d hd).2.toTuneIn))
  · intro i a ha
    have ⟨al,ah⟩ := r.melody_ok ha
    simpa only [add_sub_cancel] using join hg (hl.solves al) (hh.solves ah)
  · intro i a p ha hp
    have ⟨al,ah⟩ := r.melody_ok ha
    have ⟨pl,ph⟩ := r.melody_pays ha.uniform.lifts hp
    have h : s.bandN ≤ 0.5 * localToll s := by xpay s.weight_pos []
    exact ((hl.price al pl).add (hh.price ah ph)).mono (by linarith only [h, r.width])

omit [ProfileTheory] [Request] [Design] [Forecast] in
lemma slab (r : ℝ) : Slab {x | Price r x} where
  zero := (Price.zero : Price r (0 : K))
  disc x hx := ⟨r, fun _ hy => by
    simpa only [Set.mem_ofPred_eq, sub_add_cancel] using (mem_disc.mp hy).price.add hx⟩
  star x hx a ha ha' := by
    change Price r (a*x)
    have hp : Price 0 a := (Price.one.of_abs_le (by rwa [abs_of_nonneg ha, abs_one]))
    simpa only [zero_add] using hp.mul hx

def Sparse (a : Song) := ∀ u j, j ≠ 2 → a u j = 0

variable [Surface]

lemma shift (hg : Calm s G) (he : 0.01*s.w ≤ d) (hx : Price (s.fy d) (s.α * x))
    (ha : Climb s G 0 d d' i a h) (u j) (hj : j ≠ 2 ∨ Sparse a) :
    tuneRow (pen s G) x h u j = a u j := by
  have g := Mend.valid hg
  have hf := flo_row g ha.profile.reg ha.profile.flo
  have h0 : Sparse a → ∀ Y, Y 2 = 0 → ∀ k, k ≠ 2 → row (pen s G) h Y k = 0 := by
    intro h Y hY k hk
    rw [hf.from_section Y, hY, Pi.smul_apply]
    rw [←ha.tune] at h
    exact smul_eq_zero_of_right _ (h _ k hk)

  have e := (Surface.row (Mend.face hg)).translate (slab (s.fy d - shrink s))
    (fun _ hy => vacuum hg (gap_anti he (mem_gap.mpr hy)))
    ha.profile.reg ha.normal.sym (fun _ hy => ha.surface _ (mem_gap.mpr hy))
    (section4 x u) ((price_alpha_mul s).mp hx) j (hj.imp_right h0)
  rw [show Function.update (section4 x u) 2 0 = section4 0 u by
    funext i; fin_cases i <;> simp [section4]] at e
  rw [←ha.tune]
  exact e

variable [ElemTheory] [ArcTheory]

omit [ProfileTheory] [Surface] [ArcTheory] in
lemma uniform (ha : Climb s G x d d' i a h) (hs : s.Valid) (hi : Tick s i) :
    UniformZ s.bandN h :=
  have l := hi.price hs
  ⟨ha.profile.reg.lifts, fun _ => ha.profile.flo.hol_disc (ha.shell.hums _ _) l.1.1 l.1.2⟩

variable [GenericTheory] [IntegrationTheory] [TransferTheory] [FilterTheory]

lemma raise (hs : s.Valid) (hg : Calm s G) (he : 0.01*s.w ≤ d)
    (hx : Price (s.fy d) (s.α * x))
    {f} (hf : Winch s G d d' f) :
    ∃ op, ClimbSpec s G x d d' op := by
  have g := Mend.valid hg
  have hn : Near s x := hx.mono ((fy_strict s).monotone he)
  let cut (i a) := a - tuneRow (pen s G) x (f i a)
  have ok {i a} (ha : TuneIn s s.bandN i a) : TuneIn s s.bandN i (cut i a) :=
    have z := hf.solves ha
    tune_sub ha (tune_good hs hg hn ha.tick z.profile.reg z.normal.sym z.profile.flo
      (z.shell.hums x))
  refine ⟨fun i a => f i a + f i (cut i a), ⟨?_,?_,?_⟩,?_,?_⟩
  · intro i a b ha hb
    have ce : cut i (a+b) = cut i a + cut i b := by
      unfold cut
      rw [hf.add ha hb, tune_add g (hf.solves ha).profile.reg (hf.solves hb).profile.reg,
        add_sub_add_comm]
    rw [ce, hf.add ha hb, hf.add (ok ha) (ok hb), add_add_add_comm]
  · intro i a c ha
    have ce : cut i (c • a) = c • cut i a := by
      unfold cut
      rw [hf.smul c ha, tune_smul g (hf.solves ha).profile.reg, smul_sub]
    rw [ce, hf.smul c ha, hf.smul c (ok ha), smul_add]
  · intro D T _ U i a p hi ha ho hp
    have hl := hf.rows hi ha ho hp
    have hc : Rows (fun d => cut (i d) (a d)) U :=
      ha.sub (rows_tune g
        (fun d hd => uniform (hf.solves (ho d hd)) hs (ho d hd).tick) hl x)
    exact hl.add (lift_plain hf.toPlain hi hc (fun _ hd => ok (ho _ hd))
      (fun _ hd => echoes (ok (ho _ hd))))
  · intro i a ha
    have za := hf.solves ha
    have zb := hf.solves (ok ha)
    have hc : Sparse (cut i a) :=
      fun u j hj => sub_eq_zero.mpr (shift hg he hx za u j (.inl hj)).symm
    have e : tuneRow (pen s G) x (f i (cut i a)) = cut i a :=
      funext fun u => funext fun j => shift hg he hx zb u j (.inr hc)
    refine {join hg za zb with tune := ?_}
    rw [tune_add g za.profile.reg zb.profile.reg, e]
    exact add_sub_cancel ..
  · intro i a p ha hp
    have z := hf.solves ha
    have h := hf.price ha hp
    have h0 := localToll_pos s
    have ht := tune_pays hs hg hn ha.tick z.profile.reg z.normal.sym z.profile.flo
      (z.shell.hums x) h
    have h' := hf.price (ok ha) (pays_sub (pays_mono hp (by linarith only [h0])) ht)
    exact (h.mono (by linarith only [h0])).add (h'.mono (by linarith only))

end Rails

omit [Zoom] in
theorem ladder [ProfileTheory] [ArcTheory] [IntegrationTheory] [GenericTheory] [ElemTheory]
    [TransferTheory] [FilterTheory] [FourierTheory]
    [Surface] [Jaw] [Ell] : Ladder where
  climb := by
    intro _ _ _ _ s G x d d' hs hg he hx
    obtain ⟨_,hf⟩ := Rails.winch hs hg he
    exact Rails.raise hs hg (le_trans (by xpay []) (he.outer.trans he.widen.le)) hx hf
  pays := by
    intro _ _ _ _ s G x i h p hs hg hx hi hh hy hf hu hp
    have hn : Bell.Near s x := hx.mono (by xpay s.weight_pos [])
    exact ⟨Bell.tune_good hs hg hn hi hh hy hf hu,
      Bell.tune_pays hs hg hn hi hh hy hf hu hp⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.J.Soft.ladder

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Soft
