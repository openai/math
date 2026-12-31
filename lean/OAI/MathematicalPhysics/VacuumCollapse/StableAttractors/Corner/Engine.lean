module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner.Stage
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner.Coda
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner.CornerPinion
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner.Interface

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Price

/-!
# Seeding a face and the local solvers

The engine for [V] K3. Uniform estimates for the three internal
algorithms of `Drive`; see `sound` at the end. Each works on either face.

* `Seed`. Start a new row from previous columns (or vice versa). Interfaces
  for transferring single terms (`Lit`) and summing them (`Kindle`).
* `SpinLab`. Phase correction. Also sets up the method for all the solves:
  `Margin` (triangularity), the indicial `Gear`, `forge` (rapid remainder).
* `WaveLab`. Mean and amplitude correction. Interfaces for their respective
  support conditions (`Hazy`, `Prism`), sources in `MistLab`, `Flare`.
-/

open ER Veil Focus Focus.Rows Filter Topology
open scoped Accelerate
attribute [local instance] branchFinite

variable {h : Hub} {K : Scale} {f g : Face} {n m : ℕ} {z : Tick} {i : Tone}
  {c : ℋ Coil} {u v : ℋ W} {l : Front} {B : Branch} {e : ℝ} {x : Pt}

/-! ## Seeding -/

namespace Hub

/-- On one of the caps by edge label. -/
def spark (h : Hub) (e : ℝ) (x : Pt) : Prop :=
  ∃ B, edge B x ∈ h.cap e

theorem spark_iff (hx : x ∈ h.cone) :
    h.spark e x ↔ |x 0 - h.t| ≤ e ∧ h.angles e x := by
  simp only [spark, cap_edge _ hx, angles_ap, exists_and_left]

/-- Off both caps by edge label ⟹ off both ray beams (label dynamic),
at least at small enough radius. -/
theorem Good.drizzle (hh : h.Good) (hx : x ∈ h.cone) (p : ¬h.spark e x) :
    ∀ᶠ s in Face.outer.tip, dilate s x ∈ h.fog e := by
  have q (B : Branch) : edge B x ∉ h.cap e := fun w => p ⟨_, w⟩
  filter_upwards [Face.far_ev hx, eventually_all.mpr fun B =>
    (hh.label_tendsto B hx).eventually ((h.cap_closed e).isOpen_compl.mem_nhds (q B))]
    with s hs bad
  exact ⟨hs, fun ⟨B, w⟩ => bad B w⟩

variable {e' : ℝ}

theorem widen_cap {y : Pt} (p : Label x) (q : y ∈ h.cap e) (d : dist x y < (e' - e)/2) :
    x ∈ h.cap e' := by
  rw [dist_eq_norm] at d
  have l := len_le_double (x-y)
  refine ⟨p, ?_, ?_⟩
  · have := abs_apply_le_len (x-y) 0
    rw [Pi.sub_apply] at this
    price! [q.2.1]
  · have := len_add_le (X.tail x - X.tail y) (X.tail y - h.d)
    rw [sub_add_sub_cancel, ← X.tail_sub] at this
    price! [X.len_tail_le (x-y), q.2.2]

/-- Dynamic label uniformly near edge label at small radius, so we
also have the implication on slightly widening supports. -/
theorem Good.widen (hh : h.Good) (he : e < e') :
    ∃ δ > 0, ∀ x ∈ h.punct, rad x ≤ δ → h.spark e x → h.ray e' x := by
  have wide (B : Branch) :
      ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ x ∈ h.punct, rad x ≤ δ →
        edge B x ∈ h.cap e → h.label B x ∈ h.cap e' := by
    obtain ⟨c, cp, q⟩ := hh.label_near B ((e' - e)/2) (by price)
    exact ((eventually_lt_nhds cp).filter_mono nhdsWithin_le_nhds).mono fun δ d x hx l p =>
      widen_cap (hh.label_unit B hx).2 p (q x hx (l.trans_lt d))
  obtain ⟨δ, p, w⟩ := ((eventually_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))).and
    (eventually_all.mpr wide)).exists
  exact ⟨δ, p, fun x hx d ⟨B, e⟩ => ⟨B, w B x hx d e⟩⟩

end Hub

/-! Support of expansion terms, common to both faces. -/

def Front.halo (l : Front) (h : Hub) (e : ℝ) (x : Pt) : Prop := match l with
  | .sing .. => |x 0 - h.t| ≤ e
  | .chi .. => True
  | .amp .. => h.spark e x

theorem Front.halo_dilate {s : ℝ} (hs : 0 < s) :
    l.halo h e (dilate s x) = l.halo h e x := by
  cases l <;> simp only [halo, dilate_time, Hub.spark, edge_dilate _ hs]

/-- Joint harmonic/sector support of a term. -/
def Glint (h : Hub) (e : ℝ) (f : Face) (l : Front) (k : ℤ) (w : W) :=
  ∀ x, w x ≠ 0 → x ∈ h.cone ∧ (Strand.front f l).used k ∧ l.halo h e x

variable {k : ℤ} {w : W}

theorem Glint.zero : Glint h e f l k 0 := fun _ p => (p rfl).elim

theorem Glint.pull (p : Glint h e f l k w) {s : ℝ} (hs : 0 < s) (a : ℝ) :
    Glint h e g l k (fun x => a • w (dilate s x)) := by
  intro x nz
  obtain ⟨r, q, t⟩ := p (dilate s x) (fun eq => nz (by simp only [eq, smul_zero]))
  rw [Hub.dilate_cone hs] at r
  rw [Front.halo_dilate hs] at t
  exact ⟨r, by cases l <;> exact q, t⟩

theorem Glint.realize {t : ℕ → W} (p : ∀ j, Glint h e f l k (t j)) (q : ℝ) :
    Glint h e f l k (realize h f n q t) := by
  intro x nz; by_contra r
  exact nz (realize_zero fun j => not_ne_iff.mp fun s => r (p j x s))

theorem EndAt.idle (p : Plain h f n w) (q : Set.EqOn w 0 (f.idle h e))
    (hx : x ∈ h.away e) : EndAt h f n x w := by
  apply ray p hx.1
  filter_upwards [Face.far_ev hx.1] with s hs
  exact q ⟨Face.far_sub hs, by rw [dilate_time]; exact hx.2⟩

theorem Imprint.halo (p : Imprint h K f l n u) (hh : h.Good) (he : h.b < e) :
    Ev (∀ x ∈ h.cone, ¬l.halo h e x → EndAt h f n x u) := by
  cases l with
  | chi => exact Ev.all (fun _ _ s => (s trivial).elim)
  | sing =>
    evt [p.ph.plain, p.hole (.sing he)] with t q
    exact fun x hx s => .idle t q ⟨hx, lt_of_not_ge s⟩
  | amp => cases f with
    | outer =>
      evt [p.ph.plain, p.hole (.fog he)] with t q
      exact fun x hx s => .ray t hx ((hh.drizzle hx s).mono fun _ hf => q hf)
    | inner =>
      evt [p.ph.plain, p.hole (.idle he), p.dark .amp he] with t q d
      intro x hx s
      rcases not_and_or.mp (mt (Hub.spark_iff hx).mpr s) with z | z
      · exact .idle t q ⟨hx, lt_of_not_ge z⟩
      · exact d x ⟨hx, z⟩

/-- Allowed expansion term with supports (common notion for both faces). -/
structure Lit (h : Hub) (K : Scale) (f : Face) (l : Front) (n m : ℕ) (k : ℤ)
    (u : ℋ W) : Prop where
  allowed : Allowed K.g h f n m u
  glint {e : ℝ} : h.b < e → Ev (Glint h e f l k u)

theorem Lit.zero : Lit h K f l n m k 0 := ⟨.zero, fun _ => Ev.all Glint.zero⟩

theorem Stamp.lit (p : Stamp h K f l i u) (hh : h.Good) (m : ℕ) :
    Lit h K f l i.n m i.k (term h f i.n u m) where
  allowed := p.ph.allowed m
  glint he := by
    evt [p.ph.plain, p.halo hh he, evIf (fun s => p.pin (.mute s))] with t q mute
    intro x nz
    have hx : x ∈ h.cone := by_contra fun hx => nz (t.term_out hx)
    refine ⟨hx, ?_, by_contra fun s => nz (q x hx s m)⟩
    by_contra s
    apply nz; rw [← t.term_congr (mute s), term_zero]; rfl

variable {δ : Bool} {R : Span}

theorem Layout.lit (p : Layout h K R c) (hh : h.Good) (hn : R.has f ⟨n, δ⟩) :
    Lit h K f l n m k (term h f n (cell n k δ (c (.front f l))) m) := by
  rcases scheduled n k δ with ⟨i, rfl, rfl, rfl⟩ | bad
  · simpa only [cell_self] using (p.stamps f i hn l).lit hh m
  · simp only [cell_nil bad, term_zero]
    exact .zero

/-- Seed plan — summing for a single coefficient. -/
structure Kindle (h : Hub) (K : Scale) (f : Face) (l : Front) (n : ℕ) (k : ℤ)
    (t : ℋ (ℕ → W)) : Prop extends Plan K.g h f n t where
  glints {e : ℝ} : h.b < e → Ev (∀ j, Glint h e f l k (t j))

/-- Borel summation. Force thresholds at least `log k` to keep actual
support microscopic, which allows us to use `widen`. -/
def closeTerms (h : Hub) (k : ℝ) (f : Face) (n : ℕ) :=
  realize h f n (Real.log k)

namespace Kindle

variable {t : ℋ (ℕ → W)}

theorem actual (p : Kindle h K f l n k t) (he : h.b < e) :
    Ev (Glint h e f l k (closeTerms h K.val f n t)) :=
  (p.glints he).mono fun s => .realize s _

theorem close (p : Kindle h K f l n k t) (hh : h.Good) :
    Series K.g h f n (closeTerms h K.val f n t) t :=
  p.series hh (log_dom K)

theorem imprint (p : Kindle h K f l n k t) (hh : h.Good) :
    Imprint h K f l n (closeTerms h K.val f n t) where
  ph := (p.close hh).ph
  dark b he := by
    cases b
    evt [(p.close hh).terms, p.glints he] with ts q
    intro x hx j; rw [ts]
    by_contra nz
    exact hx.2 ((Hub.spark_iff hx.1).mp (q j x nz).2.2).2
  hole r := by
    cases r with
    | sing he =>
      evt [p.actual he] with q
      intro x hx; by_contra nz
      exact hx.2.not_ge (q x nz).2.2
    | skirt he =>
      evt [p.localized hh he] with q
      intro x hx; by_contra nz
      exact hx.2.not_ge (q x hx.1 nz)
    | idle he =>
      evt [p.actual he] with q
      intro x hx; by_contra nz
      obtain ⟨xc, _, lit⟩ := q x nz
      exact hx.2.not_ge ((Hub.spark_iff xc).mp lit).1
    | fog he =>
      obtain ⟨d, hd, hd'⟩ := exists_between he
      obtain ⟨δ, δp, w⟩ := hh.widen hd'
      evt [p.actual hd, p.localized hh δp] with q loc
      intro x hx; by_contra nz
      exact hx.2 (w x hx.1 (loc x hx.1 nz) (q x nz).2.2)

theorem stamp (p : Kindle h K f l i.n i.k t) (hh : h.Good) (hn : 0 < i.n) :
    Stamp h K f l i (closeTerms h K.val f i.n t) := by
  refine .high hn (p.imprint hh) fun s => ?_
  obtain ⟨e, he⟩ := exists_gt h.b
  evt [p.actual he] with q
  intro x _; by_contra nz
  exact s (q x nz).2.1

private theorem assemble {N : ℕ} (hz : Ev (∀ j, N < j → t j = 0))
    (P : ℕ → W → Prop) (zero : ∀ j, P j 0) (hp : ∀ j, Ev (P j (t j))) :
    Ev (∀ j, P j (t j)) := by
  evt [hz, gather_set (Set.finite_Iic N) (fun j _ => hp j)] with tail low
  intro j
  rcases le_or_gt j N with l | l
  · exact low j l
  · rw [tail j l]; exact zero j

theorem finite (ht : ∀ j, Lit h K f l n j k (t j)) (N : ℕ)
    (hz : Ev (∀ j, N < j → t j = 0)) :
    Kindle h K f l n k t where
  allowed j := (ht j).allowed
  full := assemble hz (StdAllowed h f n) (fun _ => .zero) (fun j => (ht j).allowed.full)
  glints he := assemble hz (fun _ => Glint h _ f l k) (fun _ => .zero) (fun j => (ht j).glint he)

end Kindle

/-! Transferring terms to the other face. Despite a factor `a^(m-n)` as a
function of unscaled coordinates, this costs just a subpower. -/

namespace Face

def zoom (f : Face) (a : ℝ) : ℝ := match f with
  | .outer => (a^4)⁻¹
  | .inner => a^4

variable {a : ℝ}

theorem zoom_pos (ha : 0 < a) : 0 < f.zoom a := by cases f <;> unfold zoom <;> positivity

theorem zoom_ratio (ha : 0 < a) :
    f.zoom a ^ (-f.power n m) = a ^ m / a ^ n := by
  rw [← Real.rpow_natCast, ← Real.rpow_natCast a n, ← Real.rpow_sub ha]
  cases f <;> simp only [zoom, power, slope]
  · rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast_mul ha.le, ← Real.rpow_neg ha.le]
    congr 1; price
  · rw [← Real.rpow_natCast_mul ha.le]
    congr 1; price

theorem zoom_log (K : Scale) (f : Face) :
    K.g.Dom (Real.log (f.zoom (stepSize K.val))) 1 := by
  have eq [Cur] : Real.log (stepSize K.val ^ 4) = -Real.log K.val := by
    rw [Real.log_pow, stepSize, Real.log_rpow (K.pos)]
    price
  cases f
  · exact (log_dom K).congr (Ev.all (by intro _; rw [zoom, Real.log_inv, eq, neg_neg]))
  · exact (log_dom K).neg.congr (Ev.all eq.symm)

/-- Bring across to `f` a term from the other face, using dilation
compensated by the homogeneous degree. -/
def ferry (f : Face) (a : ℝ) (n m : ℕ) (w : W) : W :=
  fun x => f.zoom a ^ (-f.power n m) • w (dilate (f.zoom a) x)

theorem ferry_outer (ha : 0 < a) (w : W) :
    a^n • outer.ferry a n m w (dilate (a^4) x) = a^m • w x := by
  have d : a^4 ≠ 0 := by positivity
  rw [ferry, smul_smul, zoom_ratio ha, zoom, ← dilate_mul, inv_mul_cancel₀ d, dilate_one,
    mul_div_cancel₀ _ (by positivity)]

theorem ferry_inner (ha : 0 < a) (w : W) :
    a^n • inner.ferry a n m w x = a^m • w (dilate (a^4) x) := by
  rw [ferry, smul_smul, zoom_ratio ha, zoom, mul_div_cancel₀ _ (by positivity)]

theorem ferry_zero : f.ferry a n m 0 = 0 := by funext; simp [ferry]

end Face

theorem Lit.ferry (p : Lit h K f.other l m n k u) :
    Lit h K f l n m k (f.ferry (stepSize K.val) n m u) := by
  have q : Allowed K.g h f n m u := by cases f <;> exact p.allowed.swap
  refine ⟨⟨q.logs.scale _ (Ev.all (Face.zoom_pos (step_pos K))) (f.zoom_log K),
    fun s => ?_⟩, fun he => ?_⟩
  · evt [q.parity s] with h
    rw [h, Face.ferry_zero]
  · evt [p.glint he] with h
    exact h.pull (Face.zoom_pos (step_pos K)) _

namespace Seed

/-- Transfer every available term for the new row (or new column). -/
def stack (h : Hub) (k : ℝ) (f : Face) (c : Coil) (l : Front) (i : Tone) (m : ℕ) : W := by
  classical
  exact if (pre f i.tick).has f.other ⟨m, i.δ⟩ then
    f.ferry (stepSize k) i.n m
      (term h f.other m (cell m i.k i.δ (c (.front f.other l))) i.n)
  else 0

/-- Reset to Borel realization of the transferred terms. -/
def seed (h : Hub) (k : ℝ) (f : Face) (c : Coil) : Edit :=
  fun l i => closeTerms h k f i.n (stack h k f c l i) - coef i (c (.front f l))

theorem plan (p : Input h K f z c) (hi : i.tick = z) (l : Front) :
    Kindle h K f l i.n i.k (stack h K.val f c l i) := by
  subst z
  refine .finite ?_ i.n (Ev.all ?_)
  · intro m
    by_cases hm : (pre f i.tick).has f.other ⟨m, i.δ⟩
    · simp only [stack, ite_eq_left hm]
      exact (p.lit p.good hm).ferry
    · simp only [stack, ite_eq_right hm]
      exact .zero
  · intro _ m lt
    have q : ¬(pre f i.tick).has f.other ⟨m, i.δ⟩ :=
      fun hm => lt.not_ge (post_le (pre_post hm)).1
    simp only [stack, ite_eq_right q]

def plant (h : Hub) (k : ℝ) (f : Face) (z : Tick) (c : Coil) :=
  c.editFace z f (seed h k f c)

theorem hit {c : Coil} {k : ℝ} (hi : i.tick = z) :
    coef i (plant h k f z c (.front f l)) = closeTerms h k f i.n (stack h k f c l i) := by
  rw [plant, editFace_hit hi, seed, add_sub_cancel]

theorem untouched {c : Coil} {s : ℝ} :
    plant h s f z c (.front f.other l) = c (.front f.other l) :=
  Rows.ext fun _ => by cases f <;> simp [plant, editFace_fr, Face.other]

theorem was (p : Input h K f z c) :
    Layout h K (pre f z) (plant h K.val f z c) := p.toLayout.congr editFace_pre

theorem stamps (p : Input h K f z c) (hi : (post f z).has g i.tick) :
    Stamps h K g i (plant h K.val f z c) := by
  rcases post_cases hi with pre | ⟨rfl, eq⟩
  · exact (was p).stamps _ _ pre
  · intro l
    simp only [hit eq]
    exact (plan p eq l).stamp p.good (tone_high p.pos eq)

theorem plain (p : Input h K f z c) (hn : (post f z).has g ⟨n, δ⟩) (k : ℤ) (l : Front) :
    Ev (Plain h g n (cell n k δ (plant h K.val f z c (.front g l)))) :=
  (stamps_cell (z := ⟨n, δ⟩) (fun _ e => stamps p (e.symm ▸ hn)) k l).plain

/-- At a pair of orders involving the new tick, the term is just the
ferried one. Even at unscheduled harmonics: its counterpart is zero
using degree or parity. -/
theorem importTerm (p : Input h K f z c) (hn : (⟨n, δ⟩ : Tick) = z)
    (hm : (pre f z).has f.other ⟨m, δ⟩) (k : ℤ) (l : Front) :
    Ev (term h f n (cell n k δ (plant h K.val f z c (.front f l))) m =
      f.ferry (stepSize K.val) n m
        (term h f.other m (cell m k δ (plant h K.val f z c (.front f.other l))) n)) := by
  rcases scheduled n k δ with ⟨i, rfl, rfl, rfl⟩ | bad
  · change i.tick = z at hn
    subst z
    evt [((plan p (i := i) rfl l).close p.good).terms] with ts
    rw [untouched, cell_self, hit rfl, ts, stack, ite_eq_left hm]
  · subst z
    evt [plain p (pre_post hm) k l] with q
    have le : m ≤ n := (post_le (pre_post hm)).1
    rw [cell_nil bad, term_bad q le bad, term_zero, Face.ferry_zero]
    rfl

theorem stage (p : Input h K f z c) :
    Stage h K f z (c.editFace z f (seed h K.val f c)) := by
  refine p.stage ?_ editFace_pre
  change Layout h K _ (plant h K.val f z c)
  refine ⟨?_, fun _ _ => stamps p, ?_⟩
  · intro i hi
    rcases post_cases hi with t|⟨rfl, e⟩
    · exact (was p).bg i t
    refine (p.base rfl i e).congr ?_ ?_ <;>
      exact fun _ => Ev.all (by intro _ x _; simp only [plant, editFace_bg])
  · intro n m δ hn hm k l
    rcases post_cases hn with pn | ⟨rfl, eq⟩
    · rcases post_cases hm with pm | ⟨rfl, eq⟩
      · exact (was p).seam n m δ pn pm k l
      · evt [plain p hn k l, plain p hm k l, importTerm p eq pn k l] with a b t
        refine ⟨a, b, fun x => ?_⟩
        rw [t]
        exact (Face.ferry_inner (step_pos K) _).symm
    · have pm : (pre .outer z).has .inner ⟨m, δ⟩ := hm
      evt [plain p hn k l, plain p hm k l, importTerm p eq pm k l] with a b t
      refine ⟨a, b, fun x => ?_⟩
      rw [t]
      exact Face.ferry_outer (step_pos K) _

end Seed

/-! ## The local solvers on either face

`Gear.solve` performs the indicial recurrence and Borel summation; it will
be used directly for the mean component. For amplitude and phase we also
have exact solvers for the rapidly decaying remainder.
-/

/-- Starts at power zero (and on inner face better). -/
structure Margin (h : Hub) (K : Scale) (f : Face) (u : ℋ W) : Prop where
  ph : PH K.g h f 0 u
  none : f = .inner → Ev (term h f 0 u 0 = 0)

namespace Stage
variable (p : Stage h K f z c)
include p

/-- The key triangularity. An equation already solved on the previous
opposite ticks is solved here through all matched terms, even at this tick upon
which we are still working. Thus its source here starts with a margin. -/
theorem margin (hi : i.tick = z) (r : Read)
    (zero : ∀ j : Tone, (pre f z).has f.other j.tick →
      Ev (Blank h f.other j.n (coef j (c.read h f.other r)))) :
    Margin h K f (coef i (c.read h f r)) := by
  have t (m) (b : (pre f z).has f.other ⟨m, i.δ⟩) :=
    p.pulled p.good r (at_post hi) (pre_post b) fun j e => zero j (e.symm ▸ b)
  have a := (p.here.read p.good r i hi.le).early_series p.good <|
    gather_set (Set.finite_Iio i.n) fun m lt => t m (pre_low (by
      rw [← hi]
      exact lt_of_le_not_ge ⟨le_of_lt lt, le_rfl⟩ (fun b => (not_le_of_gt lt) b.1)))
  refine ⟨a.ph, ?_⟩
  rintro rfl
  evt [a.terms, t i.n hi.le] with e u
  simp [e, u]

theorem marginE (hi : i.tick = z) (B : Branch) :
    Margin h K f (coef i (c.read h f (.eik B))) :=
  p.margin hi _ fun j s => (p.eik _ j s).blank p.good (p.cast (pre_post s)) B

theorem marginW (hi : i.tick = z) (l : IdS) :
    Margin h K f (coef i (c.read h f (.wave l))) :=
  p.margin hi _ fun j s => (p.wave _ j s).blank p.good (p.cast (pre_post s))
    (fun j t => p.eik _ j ((pre f z).down s t.le)) l

end Stage

theorem Margin.early (q : Margin h K .inner u) (hh : h.Good) (n : ℕ) :
    Ev (∀ j ≤ n, term h .inner n u j = 0) := by
  evt [q.ph.plain, q.none rfl] with p a
  intro j l
  rw [p.term_later hh, delay]
  rcases l.lt_or_eq with t | rfl
  · exact ite_eq_left t
  · simp [a]

/-- On the inner face, at inactive times, not just terms solved through the
corner: the actual wave residual vanishes. See the `inactive` theorem for
the polynomial argument. -/
theorem Stage.inactive (p : Stage h K .inner z c) (hi : i.tick = z) (he : h.b < e) :
    Ev (∀ l, Vanishes (Idle h e) (c.read h .inner (.wave l)) i) := by
  evt [p.here.sharp, p.here.active he, p.solvedBefore,
    Ev.forall_finite.mpr fun l => (p.marginW hi l).early p.good i.n] with s t u a
  exact Corner.inactive p.good s t u hi a

variable {ι : Type} {L : Gear ι} {a b : ℋ (ι → W)}

/-- A margin componentwise. -/
def Packed (h : Hub) (K : Scale) (f : Face) (a : ℋ (ι → W)) :=
  ∀ j, Margin h K f (a j)

theorem Packed.ph (p : Packed h K f a) (j : ι) : PH K.g h f 0 (a j) := (p j).ph

theorem Packed.plain [_root_.Finite ι] (p : Packed h K f a) :
    Ev (∀ j, Plain h f 0 (a j)) := Ev.forall_finite.mpr fun j => (p.ph j).plain

theorem Gear.Valid.packed [_root_.Finite ι] (v : L.Valid h f) (p : Packed h K f a)
    {q : ℋ ℝ} (hq : K.g.Dom q 1) :
    Packed h K f (L.solve h f a q) := by
  intro j
  refine ⟨(v.series p.ph hq j).ph, fun e => ?_⟩
  evt [p.plain, Ev.forall_finite.mpr fun j => (p j).none e] with t z
  exact v.first t q z j

/-- The error is flat; on the outer face it's zero. -/
def Hit (h : Hub) (f : Face) (w : W) := match f with
  | .outer => Set.EqOn w 0 h.punct
  | .inner => Rapid ordinary h .inner w

theorem Hit.route {w' : W} (p : Hit h .inner w) (hh : h.Good)
    (q : Plain h .inner n w') (hx : x ∈ h.cone)
    (e : ∀ᶠ s in Face.inner.tip, w' (dilate s x) = w (dilate s x)) :
    EndAt h .inner n x w' := by
  have t := (Rapid.series p hh n).std
  exact q.end_reroute t.plain hx e (Blank.at t.term_eq x)

theorem Hit.far {w' : W} (p : Hit h f w) (hh : h.Good) (q : Plain h f n w')
    (e : Set.EqOn w' w (f.far h)) :
    Win h f n w' := by
  cases f with
  | outer => exact e.trans p
  | inner => exact blank_of_cone q fun x hx =>
      p.route hh q hx ((Face.far_ev hx).mono fun _ hy => e hy)

namespace Gear

abbrev Rescue (ι : Type) := (ι → W) → (ι → W)

/-- Follow the indicial solve with a rescue on the outer face. -/
def forge (L : Gear ι) (R : Rescue ι) (h : Hub) (f : Face) (a : ι → W) : ι → W :=
  let b := L.solve h f a 0
  match f with
  | .inner => b
  | .outer => b - R (a + L.op b)

/-- Right inverse on rapids. `exact` may use smoothness from `rapid`. -/
structure Right (h : Hub) (K : Scale) (L : Gear ι) (R : Rescue ι) : Prop where
  rapid {a : ℋ (ι → W)} : (∀ j, Rapid K.g h .outer (a j)) →
    ∀ j, Rapid K.g h .outer (R a j)
  exact {a : ι → W} : (∀ j, Rapid ordinary h .outer (a j)) →
    (∀ j, COn ⊤ (R a j) h.punct) → ∀ j, Set.EqOn (L.op (R a) j) (a j) h.punct

/-- Corrector with the terms from the indicial recurrence, retaining the margin. -/
structure Fix (h : Hub) (K : Scale) (f : Face) (L : Gear ι) (a b : ℋ (ι → W)) : Prop where
  packed : Packed h K f b
  hit (j : ι) : Ev (Hit h f (a j + L.op b j))
  terms (j : ι) : Ev (term h f 0 (b j) = L.update h f a j)

theorem Valid.forge [_root_.Finite ι] {R : Rescue ι} (v : L.Valid h f)
    (r : f = .outer → Right h K L R) (p : Packed h K f a) :
    Fix h K f L a (L.forge R h f a) := by
  have hq : K.g.Dom (0 : ℋ ℝ) 1 := Gauge.Dom.const 0
  cases f with
  | inner =>
    exact ⟨v.packed p hq, fun j => (v.rapid p.ph hq j).classic,
      fun j => (v.series p.ph hq j).terms⟩
  | outer =>
    have right := r rfl
    -- b = indicial solution, g = remaining error, R g the rescue.
    let b : ℋ (ι → W) := L.solve h .outer a 0
    let g : ℋ (ι → W) := a + L.op b
    have hg (j : ι) : Rapid K.g h .outer (g j) := v.rapid p.ph hq j
    have hd := right.rapid hg
    have hb (j : ι) : Series K.g h .outer 0 ((b - R g) j) (L.update h .outer a j) := by
      simpa only [sub_zero] using! (v.series p.ph hq j).sub (hd j)
    refine ⟨(fun j => ⟨(hb j).ph, by rintro ⟨⟩⟩), (fun j => ?_), fun j => (hb j).terms⟩
    evt [Ev.forall_finite.mpr (fun j => (hg j).classic), (v.packed p hq).plain,
      Ev.forall_finite.mpr (fun j => (hd j).ph.plain)] with rapid s t
    intro x hx
    change a j x + L.op (b - R g) j x = 0
    rw [v.sub s t j hx, Pi.sub_apply, right.exact rapid (fun l => (t l).smooth) j hx]
    rw [← add_sub_assoc]; exact sub_self _

end Gear

/-- All terms vanish on the given sector. -/
def Veiled (h : Hub) (f : Face) (s : Set Pt) (a : ι → W) :=
  ∀ j x, x ∈ s → EndAt h f 0 x (a j)

variable {s : Set Pt}

theorem Veiled.eq {a : ι → W} (p : Veiled h f s a) (j : ι) (m : ℕ) :
    Set.EqOn (term h f 0 (a j) m) 0 s := fun x hx => p j x hx m

namespace Gear

theorem Valid.veiled [_root_.Finite ι] (v : L.Valid h f) (p : Packed h K f a)
    (q : Fix h K f L a b) (hs : L.r.Sector h s) (t : Ev (Veiled h f s a)) :
    Ev (Veiled h f s b) := by
  evt [p.plain, Ev.forall_finite.mpr q.terms, t] with x ts vld
  intro j y hy m
  rw [ts]
  exact v.sector_update x hs (fun i k _ => vld.eq i k) j hy

/-- On an indicial sector, term silence implies actual silence for the
uncorrected solver. -/
theorem Valid.silence [_root_.Finite ι] (v : L.Valid h f) (p : Packed h K f a)
    (hs : L.r.Sector h s) (t : Ev (Veiled h f s a)) (q : ℋ ℝ) :
    Ev (∀ x, (x ∈ h.cone → x ∈ s) → ∀ j, L.solve h f a q j x = 0) := by
  evt [p.plain, t] with y vld
  exact fun _ hx j => v.sector y q hs vld.eq j hx

end Gear

theorem skips.result {a b : Sheet} (p : skips s i a b w) :
    Set.EqOn (coef i b) (coef i a + w) s := by
  intro x hx
  rw [Pi.add_apply, ← p hx, Pi.sub_apply, add_sub_cancel]

/-! ## Phase -/

namespace SpinLab

def swift (h : Hub) (B : Branch) : Gear.Rescue Unit :=
  fun a j => answerPhase h B (a j)

theorem right_phase (hh : h.Good) (B : Branch) :
    Gear.Right h K (pGear h .outer B) (swift h B) where
  rapid p j := hh.rapid_phase B (p j)
  exact p s j x hx := hh.phase_inj B hx
    (hh.phaseFlow B (s j) x hx) (hh.flow_phase B (p j) hx)

def curl (h : Hub) (f : Face) (B : Branch) (w : W) : W :=
  (pGear h f B).forge (swift h B) h f (fun _ => w) ()

theorem eikonal (hh : h.Good) (B : Branch) (p : Margin h K f u) :
    Margin h K f (curl h f B u) ∧
    Ev (Hit h f (u + f.phaseOp h B (curl h f B u))) := by
  have q := (hh.pValid f B).forge (R := swift h B) (a := fun _ => u)
    (by rintro rfl; exact right_phase hh B) (fun _ => p)
  exact ⟨q.packed (), q.hit ()⟩

/-- Correction to phase via margin of eikonal. Uses the mean harmonic only:
the eikonal coefficients at other harmonics are automatically zero. -/
def phase (h : Hub) (f : Face) (c : Coil) : PhaseEdit :=
  fun B i => if i.k = 0 then curl h f B (coef i (c.eik h f B)) else 0

theorem graft (p : Stage h K f z c) : Graft h K f z (rephaseEdit (phase h f c)) := by
  intro i hi l
  cases l with
  | sing | amp => exact .zero
  | chi B =>
    by_cases hk : i.k = 0
    · simp only [rephaseEdit, phase, ite_eq_left hk]
      have m := (eikonal p.good B (p.marginE hi B)).1
      exact ⟨.used hk (.chi m.ph), m.none⟩
    · simp only [rephaseEdit, phase, ite_eq_right hk]
      exact .zero

theorem turned (p : Stage h K f z c) : Turned h K f z (adjust c z f (phase h f c)) := by
  have q := p.edit (graft p)
  refine ⟨q, fun i hi B => ?_⟩
  have reg := (q.read p.good (at_post hi) (.eik B)).plain
  by_cases hk : i.k = 0
  · evt [reg, (eikonal p.good B (p.marginE hi B)).2, p.move_edit (graft p)] with s hit t
    apply hit.far p.good s
    apply skips.result
    apply t.phase hi hk editFace_keep (fun l => editFace_skips hi (.sing l))
    exact (editFace_skips hi (.chi B)).congr
      (fun x _ => by simp only [rephaseEdit, phase, ite_eq_left hk]; rfl)
  · evt [reg, q.here.sharp] with t s
    exact .vanish t (s.ehush p.good B i hi.le hk)

end SpinLab

/-! ## Mean equation

We use a localized singular correction so that even the
values of its realized outer Borel series and all derivatives vanish
at macroscopic radius. -/

def mellow (h : Hub) (k : ℝ) (f : Face) (a : Ten W) : Ten W :=
  (mGear h f).solve h f a (Real.log k)

/-- Source localized to duty times (for terms): enough to preserve the
localization (for actual correction). -/
structure Hazy (h : Hub) (K : Scale) (f : Face) (a : ℋ (Ten W)) : Prop where
  packed : Packed h K f a
  away {e : ℝ} : h.b < e → Ev (Veiled h f (h.away e) a)

variable {src : ℋ (Ten W)}

theorem Hazy.twig (p : Hazy h K f src) (hh : h.Good) (hk : i.k = 0) (l : IdS) :
    Twig h K f i (.sing l) (mellow h K.val f src l) := by
  have v := hh.mValid f
  have q := v.packed p.packed (log_dom K) l
  refine ⟨.used hk ⟨q.ph, ?_, by rintro e ⟨⟩⟩, q.none⟩
  intro S r
  cases r with
  | sing he =>
    evt [v.silence p.packed (h.away_sector _ _) (p.away he) (Real.log K.val)] with van
    exact fun x hx => van x (fun xc => ⟨xc, hx.2⟩) l
  | skirt he =>
    evt [(v.series p.packed.ph (log_dom K) l).plan.localized hh he] with loc
    intro x hx; by_contra nz
    exact hx.2.not_ge (loc x hx.1 nz)

theorem Hazy.solved (p : Hazy h K f src) (hh : h.Good) (l : IdS) :
    Rapid K.g h f (src l + f.meanOp h (mellow h K.val f src) l) :=
  (hh.mValid f).rapid p.packed.ph (log_dom K) l

def Blackout (s : Set Pt) (a : Ten W) := ∀ j, Set.EqOn (a j) 0 s

/-! ### Quiet residual

In forming the singular mean correction on the outer face we set
aside the portion of the residual which would survive even absent
amplitude and singular mean altogether. After dividing by the
scaling factor, this portion is already regular across the axis.
To see that, evaluate on the quiet fields via the lab formula.
-/

namespace MistLab

def calm (c : Coil) : Coil
  | .bg l => c (.bg l)
  | .front f (.chi B) => c (.front f (.chi B))
  | _ => 0

theorem smooth {c : Coil} (p : Bare h .outer z c) :
    OuterSmooth h (calm c) z where
  bg l i s x hx := Ev.const_iff.mp (p.bg l i s).cOn x hx.1
  field l i s := by
    cases l with
    | sing | amp => exact fun _ _ => contDiffAt_const
    | chi B => exact (p.front (.chi B) i s).smooth

/-- Auxiliary pencil: amplitude zero, no phase or `period` dependence at all.
Agrees in wave output with the lab pencil when amplitude is zero. -/
def dry (π : Ports Sheet) (g : Ten Sheet) : Pencil Sheet :=
  pencil Focus.sdiff 0 0 0 π g 0 0

theorem wave_zero (π : Ports Sheet) (g : Ten Sheet) (φ : Sheet) :
    (outer π g φ 0).wave = (dry π g).wave := by
  have d (s) : Focus.sdiff s 0 = 0 := by ext; simp [Focus.sdiff, pd]
  exact clear_pencil d 0

variable {G : Gauge}

def silky (G : Gauge) (s : Set Pt) (z : Tick) : PolyRel Cur Sheet ℚ where
  rel _ a _ := Silk G s z (@a)
  zero _ := fun _ _ => .zero
  rat q i _ := by
    simp only [alg_rat, Face.const, coef_C]
    split
    · exact .fixed _
    · exact .zero
  add a b i hi := (a i hi).add (b i hi)
  mul a b i hi := by
    simp only [coef_mul]
    apply Regular.sum
    intro p hp
    have m := Tone.mem_splits.mp hp
    exact (a _ (m.le_left.trans hi)).mul (b _ (m.le_right.trans hi))

theorem dry_silk {π : ℋ (Ports Sheet)} {g : ℋ (Ten Sheet)}
    (p : ∀ l, Silk G s z (π l)) (q : ∀ l, Silk G s z (g l)) (l : IdS) :
    Silk G s z ((dry π g).wave l) := by
  let R := silky G s z
  have w := pencil.polyrel R (fun _ => Focus.sdiff) 0
    (fun j => fun r i hi => (r i hi).pd j)
    (fun _ => 0) 0 (fun _ => R.zero _) (fun _ => 0) 0 (fun _ => R.zero _)
    _ 0 (R.zero _) (@π) 0 p (@g) 0 q _ 0 (fun _ => R.zero _) _ 0 (fun _ => R.zero _)
  exact Pencil.wave.polyrel R _ _ w l

theorem lab_regular (hh : h.Good) : Regular G h.dom h.ax.lab :=
  .inside h.dom_sub h.compact_diamond fun _ => hh.lab_reg

theorem home_regular (hh : h.Good) : Regular G (h.ax.lab '' h.dom) (h.home 0) := by
  have cont : ContinuousOn h.ax.lab h.stone :=
    fun _ hx => (hh.lab_reg hx).continuousAt.continuousWithinAt
  apply Regular.inside (Set.image_mono h.dom_sub) (h.compact_diamond.image_of_continuousOn cont)
  rintro _ ⟨x, hx, rfl⟩
  unfold Hub.home
  simpa only [sub_zero] using (hh.ax_lab (diamond_time hx)).localize_reg

/-- The quiet residual in lab variables is regular, by direct evaluation
on regular fields. -/
theorem press (p : Cast h K .outer z c) (hh : h.Good) (l : IdS) :
    Silk K.g (h.ax.lab '' h.dom) z (((calm c).labPen h 0 none).wave l) := by
  have ok : Ev (Set.MapsTo (h.home 0) (h.ax.lab '' h.dom) h.dom) :=
    Ev.all (by
      rintro _ _ ⟨x, hx, rfl⟩
      have e := hh.home_lab hx 0
      rw [add_zero] at e; rw [e]; exact hx)
  have a (d : Coil) : (calm d).labA h 0 = 0 := by
    ext; simp [Coil.labA, Coil.amp, calm]
  simp only [Coil.labPen, a, wave_zero]
  apply dry_silk
  · intro j i hi
    exact ((p.bg i hi).regular (.port j)).comp (home_regular hh) ok
  · intro j i hi
    change Regular _ _ (fun x => coef i (c (.bg (.bulk j)) + 0 : Sheet) (h.home 0 x))
    simp only [add_zero]
    exact ((p.bg i hi).regular (.bulk j)).comp (home_regular hh) ok

/-- Radius squared times a regular function. -/
def Square (h : Hub) (K : Scale) (u : ℋ W) :=
  ∃ v : ℋ W, Regular K.g h.dom v ∧ Ev (∀ x ∈ h.punct, u x = rad x ^ 2 • v x)

theorem square (p : Cast h K .outer z c) (hh : h.Good) (hi : i.tick ≤ z) (l : IdS) :
    Square h K (coef i ((calm c).outerWave h l)) := by
  refine ⟨_, (press p hh l i hi).comp (lab_regular hh) (Ev.all fun hx => ⟨_, hx, rfl⟩), ?_⟩
  evt [p.fabric.bare] with q
  intro x hx
  rw [(smooth q).wave hh hi hx 0, add_zero]

theorem Square.ph (p : Square h K u) (hh : h.Good) : PH K.g h .outer 0 u := by
  obtain ⟨v, q, e⟩ := p
  have r := Series.radial (G := K.g) (f := .outer) (n := 0) (j := 8)
    hh 2 (by norm_num [Face.power, Face.slope]) rfl
  refine (r.ph.mul (q.outer hh).ph hh).congr ?_
  evt [e]; intro x hx
  simp only [e x hx, Pi.mul_apply, Face.radius, Real.rpow_two, Complex.real_smul]

theorem Square.of_rapid (q : Rapid K.g h .outer u) (hh : h.Good) :
    Square h K u := by
  refine ⟨_, ((q.divRadius hh).divRadius hh).regular hh, Ev.all ?_⟩
  intro _ x hx
  rw [(extend_germ hx.2 _).self_of_nhds]
  simp only [Face.radius, smul_smul, ← mul_inv, sq, mul_inv_cancel₀ (mul_ne_zero hx.2.ne' hx.2.ne'),
    one_smul]

theorem Square.plus {w : ℋ W} (p : Square h K u) (q : Square h K v)
    (e : Ev (Set.EqOn w (u + v) h.punct)) :
    Square h K w := by
  obtain ⟨a, p, s⟩ := p
  obtain ⟨b, q, t⟩ := q
  refine ⟨_, p.add q, ?_⟩
  evt [e, s, t]; intro x hx
  rw [e hx, Pi.add_apply, s x hx, t x hx, Pi.add_apply, smul_add]

/-- The part of the residual to be absorbed by the localized mean correction. -/
def load (h : Hub) (f : Face) (c : Coil) (i : Tone) : Ten W :=
  fun l => match f with
    | .inner => coef i (c.read h .inner (.wave l))
    | .outer => coef i (c.outerWave h l) - coef i ((calm c).outerWave h l)

def cold (h : Hub) (e : ℝ) := h.fog e ∩ Face.outer.idle h e

theorem open_cold (hh : h.Good) : IsOpen (cold h e) :=
  hh.open_fog.inter (h.open_punct.inter (isOpen_lt continuous_const
    (continuous_abs.comp ((continuous_apply 0).sub continuous_const))))

theorem cold_ev (hh : h.Good) (hx : x ∈ h.away e) :
    ∀ᶠ s in Face.outer.tip, dilate s x ∈ cold h e :=
  (hh.drizzle hx.1 (fun t => hx.2.not_ge ((Hub.spark_iff hx.1).mp t).1)).mono fun _ f =>
    ⟨f, f.1, by rw [dilate_time]; exact hx.2⟩

/-- In an inactive slab off the beams one has exactly the quiet
equation, by locality. -/
theorem chill (p : Cast h K .outer z c) (hh : h.Good) (hi : i.tick ≤ z)
    (he : h.b < e) :
    Ev (Blackout (cold h e) (load h .outer c i)) := by
  have q : Ev (∀ l : Front, Same (cold h e) z (c (.front .outer l)) (calm c (.front .outer l))) :=
    Ev.forall_finite.mpr fun l => gather (fun j hj => by
      cases l with
      | chi => exact Ev.all (fun _ => rfl)
      | amp l =>
        evt [(p.stamps j hj (.amp l)).hole (.fog he)] with t
        exact fun _ hx => t hx.1
      | sing l =>
        evt [(p.stamps j hj (.sing l)).hole (.sing he)] with t
        exact fun _ hx => t hx.2)
  evt [q]
  intro l x hx
  exact sub_eq_zero.mpr
    (same_read (h := h) (f := .outer) (c := c) (d := calm c)
      (open_cold hh) (fun _ => .refl) q (.wave l) i hi hx)

theorem pack_load (p : Stage h K f z c) (hi : i.tick = z) :
    Packed h K f (load h f c i) := by
  cases f with
  | inner => exact p.marginW hi
  | outer =>
    intro l
    have q := square p.here p.good hi.le l
    exact ⟨(p.marginW hi l).ph.sub (q.ph p.good), by rintro ⟨⟩⟩

theorem hazy (p : Stage h K f z c) (hi : i.tick = z) :
    Hazy h K f (load h f c i) where
  packed := pack_load p hi
  away he := by
    cases f with
    | inner =>
      evt [(pack_load p hi).plain, p.inactive hi he] with t q
      exact fun l _ hx => .idle (t l) (fun x => q l x) hx
    | outer =>
      evt [(pack_load p hi).plain, chill p.here p.good hi.le he] with t q
      exact fun l _ hx => .ray (t l) hx.1 ((cold_ev p.good hx).mono fun _ hc => q l hc)

end MistLab

/-! ## Oscillatory equation

Handle one beam at a time. The source is
projected using the phase aperture cutoff, so on the outer face, in
particular, it is supported on the appropriate rays. One issue is
maintaining the support constraint for the *solution*, since Borel
realization alone would introduce wings beyond the rays. Besides the
indicial solve on sectors, we exploit that out there the solution of
the exact equation is transported and flat at the vertex. -/

/-- Source localized to a single beam. Terms supported by edge labels;
on outer face also actual field supported by dynamic labels. -/
structure Prism (h : Hub) (K : Scale) (f : Face) (B : Branch)
    (a : ℋ (Ten W)) : Prop where
  packed : Packed h K f a
  shadow {e : ℝ} : h.b < e → f = .outer → Ev (Blackout (h.shadow B e) a)
  edge {e : ℝ} : h.b < e → Ev (Veiled h f (h.off B e) a)

/-- Single-beam amplitude correction. -/
def bend (h : Hub) (f : Face) (B : Branch) (k : ℤ) (a : Ten W) : Ten W :=
  (aGear h f B k).forge (answerAmp h B k) h f a

theorem right_amp (hh : h.Good) (B : Branch) (hk : k ≠ 0) :
    Gear.Right h K (aGear h .outer B k) (answerAmp h B k) where
  rapid p := hh.rapid_amp B p k
  exact p s j x hx := hh.amp_inj B hk hx
    (hh.ampFlow B hk s x hx) (hh.flow_amp B p k hx) j

variable {C : Branch}

theorem Hub.Good.shadow_beam (hh : h.Good) (ne : B ≠ C) :
    Face.outer.beam h C ⊆ h.shadow B (1/4) := by
  intro x hx
  refine ⟨hx.1, fun q => ne (hh.same (x := x) ?_ ?_)⟩
  · price [hh.small_ap hx.1 q]
  · price [hx.2]

theorem Hub.Good.off_beam (hh : h.Good) (ne : B ≠ C) :
    Face.inner.beam h C ⊆ h.off B (1/4) := by
  intro x hx
  have xc : x ∈ h.cone := ⟨hx.1.1, zero_lt_one.trans hx.1.2⟩
  refine ⟨xc, fun q => ne (hh.same (x := x) ?_ ?_)⟩
  · price [((Hub.cap_edge _ xc).mp q).2]
  · price [hx.2]

namespace Prism

theorem fix (p : Prism h K f B src) (hh : h.Good) (hk : k ≠ 0) :
    Gear.Fix h K f (aGear h f B k) src (bend h f B k src) :=
  (hh.aValid _ B hk).forge (by rintro rfl; exact right_amp hh B hk) p.packed

theorem solved (p : Prism h K f B src) (hh : h.Good) (hk : k ≠ 0) (j : IdS) :
    Ev (Hit h f (src j + f.ampOp h B k (bend h f B k src) j)) := (p.fix hh hk).hit j

theorem veiled (p : Prism h K f B src) (hh : h.Good) (hk : k ≠ 0) (he : h.b < e) :
    Ev (Veiled h f (h.off B e) (bend h f B k src)) :=
  (hh.aValid _ B hk).veiled p.packed (p.fix hh hk)
    (h.off_sector ..) (p.edge he)

/-- Exact support: uniqueness for the homogeneous transport along a
forbidden ray, using term vanishing at the limit label. -/
theorem shaded (p : Prism h K .outer B src) (hh : h.Good) (hk : k ≠ 0)
    (he : h.b < e) :
    Ev (Blackout (h.shadow B e) (bend h .outer B k src)) := by
  evt [(p.fix hh hk).packed.plain, p.veiled hh hk he, p.shadow he rfl,
    Ev.forall_finite.mpr (p.solved hh hk)] with t v b eq
  intro j x hx
  refine hh.unique_amp B t v.eq ?_ hx.1 hx.2 j
  intro y hy c
  refine (hh.ampFlow B hk (fun l => (t l).smooth) y hy).zero (fun l => ?_)
  simpa only [Pi.add_apply, b l ⟨hy, c⟩, Pi.zero_apply, zero_add] using eq l hy

theorem silent (p : Prism h K .inner B src) (hh : h.Good) (hk : k ≠ 0)
    (he : h.b < e) :
    Ev (∀ x, (x ∈ h.cone → x ∈ h.off B e) → ∀ j, bend h .inner B k src j x = 0) :=
  (hh.aValid _ B hk).silence p.packed (h.off_sector ..) (p.edge he) 0

theorem other (p : Prism h K f B src) (hh : h.Good) (hk : k ≠ 0) (ne : B ≠ C) :
    Ev (Blackout (f.beam h C) (bend h f B k src)) := by
  cases f with
  | outer =>
    evt [p.shaded hh hk hh.room] with t
    exact fun j _ hx => t j (hh.shadow_beam ne hx)
  | inner =>
    evt [p.silent hh hk hh.room] with t
    exact fun j x hx => t x (fun _ => hh.off_beam ne hx) j

theorem twig (p : Prism h K f B src) (hh : h.Good) (hk : i.k ≠ 0) (l : IdS) :
    Twig h K f i (.amp l) (bend h f B i.k src l) := by
  have q := (p.fix hh hk).packed l
  refine ⟨.used hk ⟨q.ph, ?_, ?_⟩, q.none⟩
  · intro S r
    cases r with
    | fog he =>
      evt [p.shaded hh hk he] with t
      exact (t l).mono Hub.fog_sub_shadow
    | idle he =>
      evt [p.silent hh hk he] with t
      intro x hx
      refine t x (fun xc => ⟨xc, fun hc => ?_⟩) l
      exact hx.2.not_ge ((Hub.cap_edge _ xc).mp hc).1
  · intro e _ he
    evt [p.veiled hh hk he] with t
    intro x hx
    refine t l x ⟨hx.1, fun hc => hx.2 ?_⟩
    exact Hub.angles_ap.mpr ⟨_, ((Hub.cap_edge _ hx.1).mp hc).2⟩

end Prism

/-! ### Partitioning the nonzero harmonics

We use the same aperture cutoff as in forming the equation. We get
the required beam supports because geometry separates the labels.
-/

theorem EndAt.earlier (p : EndAt h f n x w) (q : Plain h f 0 w)
    (hh : h.Good) : EndAt h f 0 x w := by
  intro j
  simpa [q.term_later hh n, delay] using p (j + n)

theorem Margin.times (p : Margin h K f u) (q : PH K.g h f 0 v)
    (hh : h.Good) : Margin h K f (u * v) := by
  refine ⟨p.ph.mul q hh, fun e => ?_⟩
  evt [p.ph.plain, q.plain, p.none e] with a b z
  change term _ _ (0+0) _ _ = _
  rw [a.term_mul b hh]
  simp [convolve, z]

namespace Flare

def window (h : Hub) (f : Face) : Branch → W
  | .incoming => fun x => f.cut h x
  | .outgoing => fun x => 1 - (f.cut h x : ℂ)

variable {G : Gauge}

theorem window_ph (hh : h.Good) (B : Branch) : PH G h f 0 (window h f B) := by
  cases B
  · exact (Series.cut hh).ph
  · exact (Series.const hh 0 (Gauge.Dom.const (1 : ℂ))).ph.sub (Series.cut hh).ph

theorem select (hh : h.Good) (B : Branch) (hx : x ∈ f.beam h C) :
    window h f B x = if B = C then 1 else 0 := by
  cases B <;> cases C <;> simp [window, Face.beam_cut hh hx]

/-- Wave residual before splitting into beams. -/
abbrev pulse (h : Hub) (f : Face) (c : Coil) (i : Tone) (l : IdS) : W :=
  coef i (c.read h f (.wave l))

/-- One-beam input. -/
def lens (h : Hub) (f : Face) (c : Coil) (i : Tone) (B : Branch) : Ten W :=
  fun l => pulse h f c i l * window h f B

theorem on {c : Coil} (hh : h.Good) (l : IdS) :
    Set.EqOn (pulse h f c i l) (lens h f c i B l) (f.beam h B) :=
  fun _ hx => by rw [lens, Pi.mul_apply, select hh _ hx, ite_eq_left rfl, mul_one]

theorem cap_min (q : x ∈ h.cap (min e (1/4))) : x ∈ h.cap e :=
  ⟨q.1, q.2.1.trans (min_le_left ..), q.2.2.trans (min_le_left ..)⟩

theorem imprint (p : Stage h K f z c) (hi : i.tick = z) (hk : i.k ≠ 0) (l : IdS) :
    Imprint h K f (.amp l) i.n (pulse h f c i l) where
  ph := p.read p.good (at_post hi) (.wave l)
  hole r := by
    cases r with
    | fog he =>
      evt [p.here.sharp, p.here.mist he] with t m
      exact fun x hx => m.read p.good t (.wave l) i hi.le hk x hx
    | idle he =>
      evt [p.inactive hi he] with q
      exact fun x hx => q l x hx
  dark b he := by
    cases b
    evt [p.here.sharp, p.here.dim he] with t m
    exact (m.read p.good t (.wave l)).van i hi.le hk

theorem shadow (p : Stage h K .outer z c) (hi : i.tick = z)
    (hk : i.k ≠ 0) (he : h.b < e) :
    Ev (Blackout (h.shadow B e) (lens h .outer c i B)) := by
  evt [Ev.forall_finite.mpr fun l =>
    (imprint p hi hk l).hole (.fog (lt_min he p.good.room))] with q
  intro l x hx
  rw [lens, Pi.mul_apply]
  by_cases r : h.ray (min e (1/4)) x
  · obtain ⟨C, hc⟩ := r
    have ne : B ≠ C := fun eq => hx.2 (eq.symm ▸ cap_min hc)
    have b := p.good.beam_of_label (min_le_right ..) hx.1 hc
    rw [select p.good _ b, ite_eq_right ne, mul_zero]; rfl
  · rw [q l ⟨hx.1, r⟩]; simp

theorem edge (p : Stage h K f z c) (hi : i.tick = z) (hk : i.k ≠ 0) (he : h.b < e) :
    Ev (Veiled h f (h.off B e) (lens h f c i B)) := by
  let d := min e (1/4)
  have hd : h.b < d := lt_min he p.good.room
  have src : Packed h K f (pulse h f c i) := p.marginW hi
  evt [Ev.forall_finite.mpr (fun l => (imprint p hi hk l).halo p.good hd), src.plain,
    (window_ph (G := K.g) (f := f) p.good B).plain] with t s w
  intro l x hx
  by_cases q : h.spark d x
  · obtain ⟨C, hc⟩ := q
    have ne : B ≠ C := fun eq => hx.2 (eq.symm ▸ cap_min hc)
    refine EndAt.mul_right (.ray w hx.1 ?_) (s l) w p.good
    have ap := ((Hub.cap_edge C hx.1).mp hc).2
    filter_upwards [Face.eventually_beam (min_le_right ..) hx.1 ap] with a b
    rw [select p.good _ b, ite_eq_right ne]
  · exact (t l x hx.1 q).earlier (s l) p.good |>.mul (s l) w p.good

theorem prism (p : Stage h K f z c) (hi : i.tick = z)
    (hk : i.k ≠ 0) (B : Branch) :
    Prism h K f B (lens h f c i B) where
  packed l := (p.marginW hi l).times (window_ph p.good B) p.good
  shadow he := by rintro rfl; exact shadow p hi hk he
  edge he := edge p hi hk he

end Flare

/-- Decompose by beams. For a residual with amplitude supports it's
enough to check the equation on each beam separately. -/
theorem Imprint.win {l : IdS} (p : Imprint h K f (.amp l) n u) (hh : h.Good)
    (tails : ℋ (Branch → W)) (hit : ∀ B, Ev (Hit h f (tails B)))
    (eq : ∀ B, Ev (Set.EqOn u (tails B) (f.beam h B))) :
    Ev (Win h f n u) := by
  cases f with
  | outer =>
    evt [p.hole (.fog hh.room), Ev.forall_finite.mpr eq,
      Ev.forall_finite.mpr hit] with t r w
    intro x hx
    rcases Mist.cover hh le_rfl hx with d | ⟨B, beam⟩
    · exact t d
    · exact (r B beam).trans (w B hx)
  | inner =>
    evt [p.dark .amp hh.room, Ev.forall_finite.mpr eq,
      Ev.forall_finite.mpr hit, p.ph.plain] with t r w q
    refine blank_of_cone q (fun x hx => ?_)
    rcases Dim.cover le_rfl hx with d | ⟨B, e⟩
    · exact t x d
    · exact (w B).route hh q hx (e.mono fun _ beam => r B beam)

theorem Twig.add (p : Twig h K f i l u) (q : Twig h K f i l v) :
    Twig h K f i l (u + v) where
  mark := p.mark.add q.mark
  mute k := by
    evt [p.mute k, q.mute k] with x y
    intro z hz; simp [x hz, y hz]
  none e := by
    evt [p.mark.ph.plain, q.mark.ph.plain, p.none e, q.none e] with a b x y
    rw [a.term_add b, Pi.add_apply, x, y, add_zero]

/-! ## Combining mean and oscillatory solvers -/

namespace WaveLab

open Flare MistLab

def bass (h : Hub) (k : ℝ) (f : Face) (c : Coil) (i : Tone) : Ten W :=
  mellow h k f (load h f c i)

def treble (h : Hub) (f : Face) (c : Coil) (i : Tone) (B : Branch) : Ten W :=
  bend h f B i.k (lens h f c i B)

/-- The two solvers can be applied independently at their respective
harmonics (triangularity of response). For amplitudes, on each beam we
see only that branch of the correction, and this covers thanks to the
support constraints (`Imprint.win`). -/
def wave (h : Hub) (k : ℝ) (f : Face) (c : Coil) : Edit
  | .chi .. => 0
  | .sing l => fun i => if i.k = 0 then bass h k f c i l else 0
  | .amp l => fun i => if i.k = 0 then 0 else
      treble h f c i .incoming l + treble h f c i .outgoing l

def after (h : Hub) (k : ℝ) (f : Face) (z : Tick) (c : Coil) :=
  c.editFace z f (wave h k f c)

theorem graft (p : Stage h K f z c) : Graft h K f z (wave h K.val f c) := by
  intro i hi l
  cases l with
  | chi => exact .zero
  | sing l =>
    by_cases hk : i.k = 0
    · simp only [wave, ite_eq_left hk]
      exact (hazy p hi).twig p.good hk l
    · simp only [wave, ite_eq_right hk]; exact .zero
  | amp l =>
    by_cases hk : i.k = 0
    · simp only [wave, ite_eq_left hk]; exact .zero
    · simp only [wave, ite_eq_right hk]
      have q (B : Branch) := (prism p hi hk B).twig p.good hk l
      exact (q _).add (q _)

theorem play (p : Stage h K f z c) :
    Stage h K f z (after h K.val f z c) :=
  p.edit (graft p)

theorem low (p : Stage h K f z c) (hi : i.tick = z) (hk : i.k = 0) (l : IdS) :
    Ev (Set.EqOn (pulse h f (after h K.val f z c) i l)
      (pulse h f c i l + f.meanOp h (bass h K.val f c i) l) (f.zone h)) := by
  evt [p.move_edit (graft p)] with t
  apply skips.result
  apply t.mean hi hk editFace_keep
  intro j
  exact (editFace_skips hi (.sing j)).congr (fun _ _ => by simp only [wave, ite_eq_left hk])

theorem regular (p : Stage h K .outer z c) :
    Coil.RegularMean h K (after h K.val .outer z c) z := by
  intro i hi hk l
  refine (square p.here p.good hi.le l).plus
    (.of_rapid ((hazy p hi).solved p.good l) p.good) ?_
  evt [low p hi hk l] with eq
  intro x hx
  refine (eq hx).trans ?_
  rw [load, ← add_assoc, add_sub_cancel]
  rfl

theorem high (p : Stage h K f z c) (hi : i.tick = z) (hk : i.k ≠ 0) (l : IdS) :
    Ev (Win h f i.n (pulse h f (after h K.val f z c) i l)) := by
  refine (imprint (play p) hi hk l).win p.good
    (fun B => lens h f c i B l + f.ampOp h B i.k (treble h f c i B) l)
    (fun B => (prism p hi hk B).solved p.good hk l) ?_
  have cross (B C : Branch) (ne : B ≠ C) :
      Ev (Blackout (f.beam h C) (treble h f c i B)) :=
    (prism p hi hk B).other p.good hk ne
  intro B
  evt [p.move_edit (graft p), cross .incoming .outgoing (by decide),
    cross .outgoing .incoming (by decide)] with t miss hit
  have amps (l : IdS) :
      skips (f.beam h B) i (c.amp f l) ((after h K.val f z c).amp f l) (treble h f c i B l) := by
    refine (editFace_skips hi (.amp l)).congr (fun x hx => ?_)
    simp only [wave, ite_eq_right hk, Pi.add_apply]
    cases B
    · rw [hit l hx, Pi.zero_apply, add_zero]
    · rw [miss l hx, Pi.zero_apply, zero_add]
  exact (t.fast hi hk amps l).result.trans (fun _ hx => congrArg₂ (· + ·) (on p.good l hx) rfl)

theorem scored (p : Stage h K f z c) :
    Scored h K f z (after h K.val f z c) where
  toStage := play p
  regular := by rintro rfl; exact regular p
  score i hi need l := by
    by_cases hk : i.k = 0
    · have e : f = .inner := need.resolve_left (not_not.mpr hk)
      subst f
      have rapid := ((hazy p hi).solved p.good l).congr
        ((low p hi hk l).mono fun t => t.symm)
      exact (rapid.series p.good i.n).terms
    · exact high p hi hk l

end WaveLab

/-- Uniform algorithm. The editors act per tone; only application
of their output through `editFace` depends explicitly on the tick. -/
def engine (h : Hub) (k : ℝ) : Drive where
  seed := Seed.seed h k
  wave := WaveLab.wave h k
  phase := SpinLab.phase h

theorem sound (h : Hub) (K : Scale) (z : Tick) : Sound h K z (engine h K.val) where
  seed := Seed.stage
  wave := WaveLab.scored
  phase := SpinLab.turned

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner
