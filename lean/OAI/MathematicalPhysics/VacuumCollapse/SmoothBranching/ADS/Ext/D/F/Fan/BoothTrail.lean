module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Fan.SetUp.BoothWindow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Spring
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.XPay
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Logic.Linear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZMove

/-!
# Echo interface and tape calculus

This is part of ADS demit (final splitting). We work directly
at the level of zoom fields (scalar threads with parameters).
The tape test is one way to encode the allowed interactions of
oscillations; here we prove closure properties and apply this
to the slate and studio abstractions.

* Wireless: Echo and cue observations needed (the motion analysis
  itself is separate).
* Trail.stable: linear stability, including integral and limit
  operations. Trail.mul: the convolution is checked upon choosing
  a common sheet for the two factors (their letters can then be
  merged, themes adding exactly); the incidence at a sample point
  holds throughout the probe box.
* Trail.translate, Trail.width: perturb spacetime, or take a
  sufficiently narrow width in all variables. Pull back to active
  coordinates and use phase variation at that scale.
* OK.film_sound: generic tape rule for the studio's track. Two
  applications:
  - Raw linearized density: by using a dummy degree, can deal even
    with hard-sector fields that have no more room for letter mergers.
  - Actual tape for final splitting (`reel`), graded by price
    monomials/degrees.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Fan

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc T.Glide E.Place Pict
open scoped Matrix Classical ComplexConjugate

variable [Zoom] [Request] [Design] [Forecast]

namespace SetUp

/-- One movement on the scalar tape. -/
def soundBack (e : Sky → (K4 → KC) → K4 → KC) (f : Thread) : Thread :=
  fun z => e (Pict.sky z.1) (fun X => f (z.1, X)) z.2

/-- Echo test and pregenerated signals seen by the tape. -/
structure Wireless (p : SetUp) : Prop where
  flat {f} : f ∈ p.s.air.cue → ∀ {n : Spot}, p.Shelf n.q →
    (∀ a, f a (p.t.b.pocketChart n.q) = f 0 (p.t.b.pocketChart n.q)) ∧
    Hol (fun m : Spot => f 0 (p.t.b.pocketChart m.q)) (p.cone n)
  recv {e A f} : e ∈ p.s.air.move → p.Trail A f → Lifts (soundBack e f) →
    p.Trail A (soundBack e f)

end SetUp

class EchoTheory [Request] [Design] [Forecast] [Block] : Prop where
  radio [Zoom] {p : SetUp} : p.OK → p.Wireless

namespace SetUp
open scoped XPay

variable {p : SetUp} {n m : Spot} {f g : Thread}
variable {A B D : p.Badge}

open Set

/-- Parameters of a color orbit; the missing axial sky component
is set by `strum`. -/
def string (p : SetUp) (n : Spot) : Spot :=
  (p.shift n, n.2.1, p.t.b.pocketChart n.q)

def strum (m : Spot) (ζ : K) : Key Feed × K4 :=
  (Pict.key m.1 ![m.τ, ζ, m.v], m.q)

def listen (p : SetUp) (f : Thread) (n : Spot) : Card.Ink :=
  fun ζ => f (strum (p.string n) ζ)

theorem color_eq : p.color f = fun j n => Card.coeff (p.listen f n) j := rfl

omit [Request] [Design] [Forecast] in
theorem lifts_key {X R} [Reps X R] {r : X → KV 2} {a : X → Sky} {s}
    (hr : LiftsOn r s) (ha : LiftsOn a s) :
    LiftsOn (fun x => Pict.key (r x) (a x)) s :=
  LiftsOn.pi fun i => by
    cases i with
    | inl i => exact ha.apply i
    | inr i => exact hr.apply i

omit [Request] [Design] [Forecast] in
theorem lifts_strum : Lifts (Function.uncurry strum) := by
  have h : Lifts (Prod.fst : Spot × K → _) := LiftsOn.id.fst
  refine .pair (lifts_key h.fst (.pi ?_)) h.snd.snd
  intro i
  fin_cases i
  · exact h.snd.fst.apply 0
  · exact LiftsOn.id.snd
  · exact h.snd.fst.apply 1

theorem OK.chart_also (h : p.OK) (s : p.Shelf n.q) (e : p.Also n m) :
    p.t.b.pocketChart m.q = p.t.b.pocketChart n.q := by
  have s' := h.shelf_pocket (h.shelf_also s e)
  refine (h.regular.chart_eq (q := p.t.b.pocket m.q)
    (r := p.t.b.pocket n.q) s' (h.shelf_pocket s)).2 ?_
  rcases e with ⟨i, v, _, ev, rfl⟩
  simpa [Deck, Ann.pocket, Pi.single_apply, add_div,
    mul_div_cancel_left₀ _ h.regular.a.pos.ne', turn_zero] using ev

namespace Trail

theorem listen_also (t : p.Trail A f) (h : p.OK) (s : p.Shelf n.q)
    (e : p.Also n m) :
    p.listen f m = p.listen f n := by
  have ex := h.chart_also s e
  rcases e with ⟨i, v, ei, ev, rfl⟩
  funext ζ
  unfold listen strum string
  dsimp only [Spot.τ, Spot.v, Spot.q]
  rw [ex]
  simpa only [add_sub_cancel] using!
    t.period s ![n.τ, ζ, n.v] (p.shift n) (h.shift_deck n ei ev)

theorem color_also (t : p.Trail A f) (h : p.OK) (s : p.Shelf n.q)
    (e : p.Also n m) (j) :
    p.color f j m = p.color f j n := by simp only [color_eq, t.listen_also h s e]

theorem regular (t : p.Trail A f) (h : p.OK) (s : p.Shelf n.q) :
    Card.Regular (p.listen f n) where
  turn ζ z ez := by
    have e : ![n.τ, ζ+z, n.v] = ![(0:K), z, 0] + ![n.τ, ζ, n.v] :=
      funext fun i => by fin_cases i <;> simp [add_comm]
    change f (Pict.key _ ![n.τ, _, n.v], _) = _
    rw [e]
    exact t.beat s (h.beat_turn ez) _ _
  lifts := (LiftsOn.pair (.const (p.string n)) .id).post (lifts_strum.post t.lifts)

theorem mono (t : p.Trail A f) (sub : A ⊆ B) : p.Trail B f :=
  {t with allowed := fun s i nz => let ⟨a, m, k⟩ := t.allowed s i nz; ⟨a, sub m, k⟩}

/-! ### Stability of the tape -/

open Hull

section
variable [HullTheory] [ArcTheory] [IntegrationTheory]

theorem of_hull {P} {F : Unit → Thread} (h : Hull P F)
    (H : ∀ g, P g → Good g → p.Trail A (g ())) :
    p.Trail A (F ()) where
  lifts := h.lifts ()
  period s a r i := by
    intro e
    exact (h.elim (stable_eqAt () _ () _) fun g hg l =>
      ⟨l, (H g hg l).period s a r e⟩).2
  beat s b e r a := (h.elim (stable_eqAt () _ () _) fun g hg l =>
    ⟨l, (H g hg l).beat s e r a⟩).2
  outer s o a r r' := (h.elim (stable_eqAt () _ () _) fun g hg l =>
    ⟨l, (H g hg l).outer s o a r r'⟩).2
  allowed {n j} s i nz := by
    by_contra ne
    exact nz (h.mapElim (stable_zeroAt () (p.string n))
      (Card.normal_coeff lifts_strum j) fun g hg l =>
      ⟨(Card.normal_coeff lifts_strum j).good l,
        not_ne_iff.mp fun nz => ne ((H g hg l).allowed s i nz)⟩).2
  hol {n a} s l γ e m :=
    (h.mapElim (Card.stable_arc_test () (fun t => p.string (γ t))
      (fun t => KC.wave (-p.sound a (γ t)))) (Card.normal_coeff lifts_strum a.ax)
      fun g hg u => ⟨(Card.normal_coeff lifts_strum a.ax).good u, (H g hg u).hol s l e m⟩).2

theorem stable (A : p.Badge) :
    Stable (fun g : Unit → Thread => p.Trail A (g ())) :=
  (Hull.stable (P := fun g : Unit → Thread => p.Trail A (g ()))).congr fun _ =>
    ⟨fun h => of_hull h fun _ t _ => t, fun t => mem t (fun _ => t.lifts)⟩

theorem zero : p.Trail A 0 := (stable A).zero

theorem add (t : p.Trail A f) (u : p.Trail A g) : p.Trail A (f+g) :=
  (stable A).add (f := fun _ => f) (g := fun _ => g) t u

theorem sub (t : p.Trail A f) (u : p.Trail A g) : p.Trail A (f-g) :=
  (stable A).sub (f := fun _ => f) (g := fun _ => g) t u

theorem smul (t : p.Trail A f) (z : KC) : p.Trail A (z • f) :=
  (stable A).smul (f := fun _ => f) z t

theorem closed (h : ∀ r, ∃ g, p.Trail A g ∧ Price r (f-g)) :
    p.Trail A f := by
  apply (stable A).approx (f := fun _ => f)
  intro _ r _
  obtain ⟨g, t, ne⟩ := h r
  exact ⟨fun _ => g, t, fun _ _ x _ => by rw [← neg_sub]; exact (ne.apply x).neg⟩

end

end Trail

variable {j : K} {a : p.S.Letter}

theorem OK.index (h : p.OK) (a : p.S.Letter) : IntK a.ax := by
  cases a
  · exact IntK.zero
  · exact (h.carrier _).index

theorem OK.ax_price (h : p.OK) (a : p.S.Letter) :
    Price (-1.03 * fast p.t.y) a.ax := by
  cases a with
  | zero => exact Price.zero
  | ink c =>
    exact (h.carrier c).ax_price.mono
      (mul_le_mul_of_nonpos_left (slow_le p c) (by norm_num))

@[simp] theorem sound_zero (p : SetUp) (n) : p.sound 0 n = 0 := rfl

theorem Allowed.also (u : p.Allowed A n j) (e : p.Also n m) :
    p.Allowed A m j :=
  let ⟨a, g, x, l⟩ := allowed_iff.mp u
  allowed_iff.mpr ⟨a, g, x, l.also e⟩

theorem Allowed.move (u : p.Allowed A n j) (h : p.OK)
    (s : p.Shelf n.q) (d : m ∈ p.cone n) : p.Allowed A m j :=
  let ⟨a, g, x, l⟩ := allowed_iff.mp u
  allowed_iff.mpr ⟨a, g, x, h.on_move s l d⟩

theorem View.allowed (v : p.View n) (u : p.Allowed A n j) :
    ∃ a ∈ A, a.ax = j ∧ p.here n a :=
  let ⟨a, g, x, l⟩ := allowed_iff.mp u; ⟨a, g, x, v l⟩

theorem Allowed.zero (z : (0 : p.S.Letter) ∈ A) : p.Allowed A n 0 :=
  allowed_iff.mpr ⟨0, z, rfl, .here trivial⟩

theorem Rule.merge (r : p.Rule A B D) (h : p.OK) (s : p.Shelf n.q)
    {b} (ga : a ∈ A) (gb : b ∈ B) (la : p.here n a) (lb : p.here n b) :
    ∃ c ∈ D, p.here n c ∧ Stage.Merge p.t.y a b c :=
  r (h.band (shelf_star.mpr s)) ga gb la lb

theorem Allowed.add (u : p.Allowed A n j) {k} (w : p.Allowed B n k)
    (h : p.OK) (s : p.Shelf n.q) (r : p.Rule A B D) :
    p.Allowed D n (j+k) := by
  obtain ⟨_, e, v⟩ := h.view s
  obtain ⟨_, ga, rfl, la⟩ := v.allowed (u.also e)
  obtain ⟨_, gb, rfl, lb⟩ := v.allowed (w.also e)
  obtain ⟨c, t, l, m⟩ := r.merge h (h.shelf_also s e) ga gb la lb
  exact allowed_iff.mpr ⟨c, t, m.ax, _, e, l⟩

namespace Trail

theorem member (t : p.Trail A f) (h : p.OK) (s : p.Shelf n.q)
    (l : p.On n a) (nz : p.color f a.ax n ≠ 0) : a ∈ A :=
  let ⟨_, m, x, r⟩ := allowed_iff.mp (t.allowed s (h.index a) nz)
  h.on_unique s r l x ▸ m

theorem grid (t : p.Trail A f) (h : p.OK) (s : p.Shelf n.q) :
    GridSupportZ (Card.coeff (p.listen f n)) := by
  refine ⟨-1.03 * fast p.t.y, fun j i nz => ?_⟩
  obtain ⟨a, _, rfl, _⟩ := t.allowed s (cartInt_k.mp i) nz
  exact h.ax_price a

theorem conv [FourierTheory] (t : p.Trail A f) (u : p.Trail B g)
    (h : p.OK) (s : p.Shelf n.q) (i : IntK j) :
    p.color (f*g) j n =
      ∫ᶻ k, p.color f k n * p.color g (j-k) n ∂gridZ :=
  (t.regular h s).coeff_mul (u.regular h s) (t.grid h s) i

variable [ArcTheory] [ElemTheory]

theorem cone_allowed (t : p.Trail A f) (h : p.OK) (s : p.Shelf n.q)
    (d : m ∈ p.cone n) (i : IntK j) (nz : p.color f j m ≠ 0) :
    p.Allowed A n j := by
  have s' := h.cone_shelf s d
  exact (t.allowed s' i nz).move h s' (by rw [h.cone_move d]; exact boxAt_self)

private theorem hol_pair (t : p.Trail A f) (u : p.Trail B g)
    (h : p.OK) (r : p.Rule A B D) (s : p.Shelf n.q) (l : p.here n a)
    {k} (i : IntK j) (i' : IntK k) (jk : j+k=a.ax) :
    Hol (fun m => KC.wave (-p.sound a m) * (p.color f j m * p.color g k m))
      (p.cone n) := by
  by_cases z : ∀ m ∈ p.cone n, p.color f j m * p.color g k m = 0
  · exact (Hol.const 0).congr fun m d => by dsimp only; rw [z m d, mul_zero]
  push Not at z
  obtain ⟨_, d, nz⟩ := z
  obtain ⟨nf, ng⟩ := mul_ne_zero_iff.mp nz

  -- Find one common sheet; there we can add permitted themes.
  obtain ⟨_, e, vw⟩ := h.view s
  obtain ⟨b, gb, rfl, lb⟩ := vw.allowed ((t.cone_allowed h s d i nf).also e)
  obtain ⟨c, gc, rfl, lc⟩ := vw.allowed ((u.cone_allowed h s d i' ng).also e)
  have s' := h.shelf_also s e
  obtain ⟨_, _, la, w⟩ := r.merge h s' gb gc lb lc
  obtain rfl := h.on_unique s ⟨_, e, la⟩ (.here l) (w.ax.trans jk)
  rcases e with ⟨u', v, eu, ev, rfl⟩
  have hd : Hol (fun m => p.deck m u' v) (p.cone n) :=
    .pair (Hol.id.fst.add (.const _)) (.pair Hol.id.snd.fst
      (Hol.id.snd.snd.add (.const _)))
  refine (((t.hol s' lb).mul (u.hol s' lc)).comp hd
    (fun _ d' => h.cone_deck d' ev)).congr fun m d' => ?_
  have sm := h.cone_shelf s d'
  have em : p.Also m (p.deck m u' v) := .deck eu ev
  have wm := h.sound_also sm (h.here_move s l d') em
    (h.here_move s' la (h.cone_deck d' ev))
  dsimp only [strip]
  rw [t.color_also h sm em, u.color_also h sm em, mul_mul_mul_comm,
    ← KC.wave_add, ← wm]
  simp only [sound, w.theme, Pi.add_apply, neg_add]

theorem mul [FourierTheory] [IntegrationTheory] (t : p.Trail A f) (u : p.Trail B g)
    (h : p.OK) (r : p.Rule A B D) : p.Trail D (f*g) where
  lifts := t.lifts.mul u.lifts
  period s a r _ i := congrArg₂ (· * ·) (t.period s a r i) (u.period s a r i)
  beat s _ z r a := congrArg₂ (· * ·) (t.beat s z r a) (u.beat s z r a)
  outer s o a r r' := congrArg₂ (· * ·) (t.outer s o a r r') (u.outer s o a r r')
  allowed s i nz := by
    by_contra ne
    rw [t.conv u h s i] at nz
    refine nz ((integralZ_congr' (g := fun _ => 0) ?_).trans (integralZ_zero _))
    intro k ik
    have k' := cartInt_k.mp ik
    by_contra n
    obtain ⟨a, b⟩ := mul_ne_zero_iff.mp n
    have x := (t.allowed s k' a).add (u.allowed s (i.sub k') b) h s r
    rw [add_sub_cancel] at x
    exact ne x
  hol {n a} s l := by
    let G m j := p.color f j m * p.color g (a.ax-j) m
    let w m := KC.wave (-p.sound a m)
    have i := h.index a
    refine (hol_integralZ (f := fun m j => w m * G m j) (μ := gridZ) ?_ ?_).congr ?_
    · intro j ij
      exact t.hol_pair u h r s l (cartInt_k.mp ij) (i.sub (cartInt_k.mp ij))
        (add_sub_cancel ..)
    · intro m d
      have sm := h.cone_shelf s d
      apply LiftsOn.integrable_gridZ
      · exact .mul (.const _) (.mul ((t.regular h sm).lifts_coeff.mono (subset_univ _))
          ((LiftsOn.sub (.const a.ax) .id).post (u.regular h sm).lifts_coeff))
      · obtain ⟨q, b⟩ := t.grid h sm
        exact ⟨q, fun j ij nz => b j ij
          (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp nz).2).1⟩
    · intro m d
      dsimp only [strip]
      rw [t.conv u h (h.cone_shelf s d) i]
      exact (map_integralZ gridZ (G m) (LinearMap.mul K KC (w m))).symm

end Trail

theorem OK.sound_neg (h : p.OK) (a n) : p.sound (-a) n = -p.sound a n := by
  simp only [sound, h.book.theme_neg, Pi.neg_apply]

theorem On.neg (l : p.On n a) (h : p.OK) : p.On n (-a) := by
  rcases l with ⟨_, e, l⟩
  exact ⟨_, e, h.book.here_neg l⟩

theorem color_conj (p : SetUp) (f : Thread) (j n) :
    p.color (fun z => conj (f z)) j n = conj (p.color f (-j) n) :=
  Card.coeff_conj (p.listen f n) j

theorem Trail.conj (t : p.Trail A f) (h : p.OK)
    (d : ∀ a ∈ A, -a ∈ B) : p.Trail B (fun z => conj (f z)) where
  lifts := t.lifts.conj
  period s a r _ i := congrArg _ (t.period s a r i)
  beat s _ i r a := congrArg _ (t.beat s i r a)
  outer s o a r r' := congrArg _ (t.outer s o a r r')
  allowed s i nz := by
    rw [color_conj, map_ne_zero_iff _ (starRingEnd KC).injective] at nz
    obtain ⟨a, m, x, l⟩ := allowed_iff.mp (t.allowed s i.neg nz)
    exact allowed_iff.mpr
      ⟨-a, d _ m, by rw [h.book.ax_neg, x, neg_neg], l.neg h⟩
  hol s l :=
    ((t.hol s (h.book.here_neg l)).linear (starLinearEquiv K (A := KC)).toLinearMap).congr
      fun _ _ => by
        change conj (_ * _) = _ * _
        rw [color_conj, map_mul, KC.conj_wave, h.sound_neg, neg_neg, h.book.ax_neg]

/-- No axial sky variation; use only zero letter. -/
theorem trail_still [FourierTheory] [ArcTheory] [ElemTheory] (h : p.OK)
    (lf : Lifts f) (z : (0 : p.S.Letter) ∈ A)
    (period : ∀ {q}, p.Shelf q → ∀ a r, ∀ {u}, CartInt u →
      f (Pict.key (r+u) a, p.t.b.pocketChart q) = f (Pict.key r a, p.t.b.pocketChart q))
    (beat : ∀ {q}, p.Shelf q → ∀ {b}, p.scene.beat b → ∀ r a,
      f (Pict.key r (b+a), p.t.b.pocketChart q) = f (Pict.key r a, p.t.b.pocketChart q))
    (outer : ∀ {q}, p.Shelf q → ¬ p.Porch q → ∀ a r r',
      f (Pict.key r a, p.t.b.pocketChart q) = f (Pict.key r' a, p.t.b.pocketChart q))
    {g : Spot → KC} (e : ∀ {n : Spot}, p.Shelf n.q → ∀ ζ, p.listen f n ζ = g n)
    (hol : ∀ {n : Spot}, p.Shelf n.q → Hol g (p.cone n)) : p.Trail A f := by
  have E {n : Spot} (s : p.Shelf n.q) {j} (i : IntK j) :
      p.color f j n = if j = 0 then g n else 0 := by
    simp only [color_eq, funext (e s), Card.coeff_const _ i]
  refine ⟨lf, period, beat, outer, ?_, ?_⟩
  · intro _ j s i nz
    rw [E s i] at nz
    by_cases jz : j=0
    · exact jz.symm ▸ Allowed.zero z
    · exact (nz (ite_eq_right jz)).elim
  · intro n a s _
    by_cases az : a=0
    · subst a
      exact (hol s).congr fun _ d => by
        rw [strip, E (h.cone_shelf s d) (h.index _)]; simp
    · exact (Hol.const 0).congr fun _ d => by
        rw [strip, E (h.cone_shelf s d) (h.index _),
          ite_eq_right (mt h.book.zero.mp az), mul_zero]

section
variable [FourierTheory] [ArcTheory] [ElemTheory]

theorem trail_flat (h : p.OK) (lf : Lifts f) (z : (0 : p.S.Letter) ∈ A)
    {g : K4 → KC} (e : ∀ {q}, p.Shelf q → ∀ k, f (k, p.t.b.pocketChart q) = g q)
    (hol : ∀ {n : Spot}, p.Shelf n.q → Hol (fun m : Spot => g m.q) (p.cone n)) :
    p.Trail A f :=
  trail_still h lf z (fun s _ _ _ _ => by rw [e s, e s])
    (fun s _ _ _ _ => by rw [e s, e s]) (fun s _ _ _ _ => by rw [e s, e s])
    (fun s _ => e s _) hol

theorem Trail.const (h : p.OK) (z : (0 : p.S.Letter) ∈ A) (c : KC) :
    p.Trail A (fun _ => c) :=
  trail_flat h (.const _) z (g := fun _ => c) (fun _ _ => rfl) (fun _ => .const _)

end

/-! ### Reading the tape -/

section
variable {X : Type} [Arcs X] {U : Set X}

omit [Request] [Design] [Forecast] in
theorem wave_hol [ElemTheory] {g : X → K} (hg : Hol g U) {c}
    (k : ∀ x ∈ U, Price 0 (g x - c)) : Hol (fun x => KC.wave (g x)) U :=
  fun _ e d => (hg e d).wave fun _ i => by
    rw [← sub_sub_sub_cancel_right _ _ c]
    exact (k _ (d i)).sub (k _ (d zero_mem_delta))

omit [Request] [Design] [Forecast] in
theorem phase_hol [ElemTheory] {g : X → K} (hg : Hol g U) {c}
    (k : ∀ x ∈ U, Price 0 (g x - c)) : Hol (fun x => KC.phase (g x)) U :=
  fun _ e d => (hg e d).phase fun _ i => by
    rw [← sub_sub_sub_cancel_right _ _ c]
    exact (k _ (d i)).sub (k _ (d zero_mem_delta))

omit [Request] [Design] [Forecast] in
theorem regular_shift {b : Card.Ink} (l : Card.Regular b) (w : K) :
    Card.Regular (fun ζ => b (ζ+w)) where
  lifts := (LiftsOn.id.add (.const _)).post l.lifts
  turn ζ _ t := by rw [add_right_comm, l.turn _ t]

omit [Request] [Design] [Forecast] in
theorem coeff_shift [FourierTheory] {b : Card.Ink} (l : Card.Regular b) (w : K)
    (i : IntK j) :
    Card.coeff (fun ζ => b (ζ+w)) j = KC.phase (j*w) * Card.coeff b j := by
  have e := fourierCoeffZ_translate l.lifts_beat l.periodic (w/(2*K.pi)) (cartInt_k.mpr i)
  have nz := (mul_pos zero_lt_two K.pi_pos).ne'
  simp only [Card.beat, mul_add, waveZ, pairZ_k, KC.wave, smul_eq_mul, mul_div_cancel₀ _ nz] at e
  rw [mul_left_comm (2*K.pi) j, mul_div_cancel₀ _ nz] at e
  exact e

theorem Trail.listen_hol [ArcTheory] [ElemTheory] [FourierTheory]
    (t : p.Trail A f) (h : p.OK) (s : p.Shelf n.q) (v : p.View n)
    {N : X → Spot} (hn : Hol N U) (m : MapsTo N U (p.cone n))
    (fee : ∀ a ∈ A, p.here n a →
      ∀ x ∈ U, Price 0 (p.sound a (N x) - p.sound a n))
    {w : X → K} (hw : Hol w U) {ζ}
    (dw : ∀ x ∈ U, High (20*p.t.f) (w x - ζ)) :
    Hol (fun x => p.listen f (N x) (w x)) U := by
  have b x (d : x ∈ U) := t.regular h (h.cone_shelf s (m d))
  refine ((Card.hol_iff_coeff (fun x d => regular_shift (b x d) (w x))).2 ?_ 0).congr
    (fun x _ => by dsimp only; rw [zero_add])
  intro j i
  suffices e : Hol (fun x => KC.phase (j*w x) * p.color f j (N x)) U from
    e.congr fun x d => (coeff_shift (b x d) (w x) i).symm
  by_cases u : p.Allowed A n j
  · obtain ⟨a, g, rfl, l⟩ := v.allowed u
    apply Hol.mul
    · refine phase_hol ((Hol.const _).mul hw) (c := a.ax * ζ) fun x d => ?_
      rw [← mul_sub]
      exact ((h.ax_price a).mul (dw _ d).price).mono (by xpay p.t.y.pos [])
    · have w := wave_hol ((h.hol_sound s l).comp hn m) (fee a g l)
      exact (w.mul ((t.hol s l).comp hn m)).congr fun _ _ => by
        dsimp only [strip]
        rw [← mul_assoc, ← KC.wave_add, add_neg_cancel, KC.wave_zero, one_mul]
  · refine (Hol.const 0).congr fun x d => ?_
    have z := not_ne_iff.mp fun nz => u (t.cone_allowed h s (m d) i nz)
    dsimp only; rw [z, mul_zero]

end

/-! ## Perturbation of positions -/

section
variable (p)

/-- Position specified by passive clocks. -/
def pose (r tv : KV 2) (q : K4) : Spot :=
  (r+p.clock (starPoint p.t.b q (tv 0)), tv, q)

@[simp] theorem pose_q (r tv q) : (p.pose r tv q).q = q := rfl

@[simp] theorem pose_shift (r tv q) : p.shift (p.pose r tv q) = r :=
  add_sub_cancel_right ..

@[simp] theorem pose_eta (n : Spot) : p.pose (p.shift n) n.2.1 n.q = n :=
  Prod.ext (sub_add_cancel ..) rfl

theorem listen_pose (f r tv q ζ) :
    p.listen f (p.pose r tv q) ζ = f (Pict.key r ![tv 0, ζ, tv 1], p.t.b.pocketChart q) := by
  unfold listen strum string
  dsimp only
  rw [pose_shift]
  rfl

theorem orbit_pose (f r tv q j i l) :
    orbit f (tv 0) (tv 1) r j (p.t.b.pocketChart q) i l =
      p.color (entry f i l) j (p.pose r tv q) := by
  simp only [color_eq, Card.coeff, listen_pose]; rfl

theorem orbit_color (f) (n : Spot) (j i l) :
    orbit f n.τ n.v (p.shift n) j (p.t.b.pocketChart n.q) i l =
      p.color (entry f i l) j n := rfl

/-- With a displacement `d` in Cartesian coordinates. -/
def tune (r tv : KV 2) (q d : K4) : Spot :=
  p.pose r tv (Geo.Spring.patch p.t.b (q, d))

@[simp] theorem tune_shift (r tv q d) : p.shift (p.tune r tv q d) = r :=
  pose_shift ..

end

variable {q d : K4} {r tv : KV 2}

namespace OK

variable (h : p.OK)
include h

theorem hol_pose {X : Type} [Arcs X] {U : Set X} {r tv : X → KV 2} {q : X → K4}
    (s : p.Shelf n.q) (hr : Hol r U) (ht : Hol tv U) (hq : Hol q U)
    (m : MapsTo (fun x => p.pose (r x) (tv x) (q x)) U (p.cone n)) :
    Hol (fun x => p.pose (r x) (tv x) (q x)) U :=
  .pair (hr.add ((h.hol_clock (p.starPt n)).comp
    ((p.hol_star univ).comp (hr.pair (ht.pair hq)) (mapsTo_univ _ _))
    (fun _ d => (h.boxAt_star (h.bandFee_lo s) (m d)).mono (by xpay p.t.y.pos []))))
    (ht.pair hq)

theorem cone_point (s : p.Shelf n.q) (e : m ∈ p.cone n) :
    m.q ∈ disc (100*p.t.w) n.q := by
  refine high_pi_iff.mpr fun i => (e.2.2 i).mono ?_
  fin_cases i
  case «2» => exact le_add_of_le_of_nonneg ((h.bandFee_lo s).trans' (by xpay p.t.y.pos [])) p.width_pos.le
  case «3» => change _ ≤ p.t.db + width p.t.y; xpay p.t.y.pos []
  all_goals change _ ≤ time p.t.y; xpay p.t.y.pos []

theorem shallow (s : p.Shelf q) : High p.t.w (q 2) :=
  (h.clock_shallow s).mono (by xpay p.t.y.pos [])

variable [ArcTheory]

theorem hol_chart (q) (s : p.Shelf q) :
    Hol p.t.b.pocketChart (disc (3*p.t.w) q) :=
  (Geo.Spring.chart h.regular).hol _ (h.shelf_pocket s)

theorem cone_chart (s : p.Shelf n.q) :
    Hol (fun m : Spot => p.t.b.pocketChart m.q) (p.cone n) :=
  (h.hol_chart _ s).comp Hol.id.snd.snd
    (fun _ e => High.mono (h.cone_point s e) (by xpay p.t.y.pos []))

theorem hol_patch (q) (s : p.Shelf q) :
    Hol (Geo.Spring.patch p.t.b)
      (disc (100*p.t.w) q ×ˢ disc (100*p.t.w) 0) :=
  ((Geo.Spring.patch_rate h.regular).hol (q, 0) ⟨h.shelf_pocket s, rfl⟩).mono
    (fun _ e => (High.pair e.1 e.2).mono (by xpay p.t.y.pos []))

theorem tiny_patch (s : p.Shelf q) (hd : High p.t.F75 d) :
    p.t.b.pocketChart (Geo.Spring.patch p.t.b (q, d)) = p.t.b.pocketChart q + d ∧
      High (20*p.t.f) (Geo.Spring.patch p.t.b (q, d)-q) := by
  have a := Geo.Spring.patch_lifts h.regular (h.shallow s) hd (by xpay p.t.y.pos [])
  exact ⟨a.2.1, a.2.2.mono (by xpay p.t.y.pos [])⟩

theorem tune_tiny (s : p.Shelf n.q) (hd : High p.t.F75 d)
    (dr : High p.t.F75 (r-p.shift n)) (dt : High p.t.F75 (tv-n.2.1)) :
    p.Tiny n (p.tune r tv n.q d) :=
  ⟨(h.tiny_patch s hd).2, dt.mono (by xpay p.t.y.pos []),
    by rw [tune_shift]; exact dr.mono (by xpay p.t.y.pos [])⟩

theorem tune_listen (s : p.Shelf q) (hd : High p.t.F75 d) (f r tv ζ) :
    p.listen f (p.tune r tv q d) ζ =
    f (Pict.key r ![tv 0, ζ, tv 1], p.t.b.pocketChart q+d) := by
  rw [tune, listen_pose, (h.tiny_patch s hd).1]

end OK

/-! ### Translation -/

variable [ArcTheory] [ElemTheory]

theorem OK.shelf_patch (h : p.OK) (s : p.Shelf q) (hd : High p.t.F75 d) :
    p.Shelf (Geo.Spring.patch p.t.b (q, d)) ∧
    (p.Porch (Geo.Spring.patch p.t.b (q, d)) ↔ p.Porch q) := by
  let n : Spot := (0, 0, q)
  have e := h.tiny_cone s (h.tune_tiny (n := n) s hd
    (show High _ (p.shift n-p.shift n) by rw [sub_self]; exact .zero)
    (show High _ (n.2.1-n.2.1) by rw [sub_self]; exact .zero))
  have e' : n ∈ p.cone (p.tune (p.shift n) n.2.1 n.q d) :=
    by rw [h.cone_move e]; exact boxAt_self
  exact ⟨h.cone_shelf (n := n) s e, boxAt_porch e', boxAt_porch e⟩

theorem Trail.translate (t : p.Trail A f) (h : p.OK) (hd : High p.t.F75 d) :
    p.Trail A (fun z => f (z.1, z.2+d)) := by
  let N (n : Spot) := p.tune (p.shift n) n.2.1 n.q d
  have tiny {n : Spot} (s : p.Shelf n.q) : p.Tiny n (N n) :=
    h.tune_tiny s hd (by rw [sub_self]; exact .zero) (by rw [sub_self]; exact .zero)
  have E {n : Spot} (s : p.Shelf n.q) (j) :
      p.color (fun z => f (z.1, z.2+d)) j n = p.color f j (N n) :=
    congrArg (fun g => Card.coeff g j)
      (funext fun ζ => (h.tune_listen s hd f (p.shift n) n.2.1 ζ).symm)
  constructor
  · exact (LiftsOn.pair LiftsOn.id.fst (.add LiftsOn.id.snd (.const d))).post t.lifts
  · intro _ s a r _ i
    rw [← (h.tiny_patch s hd).1]
    exact t.period (h.shelf_patch s hd).1 _ _ i
  · intro _ s _ b r a
    rw [← (h.tiny_patch s hd).1]
    exact t.beat (h.shelf_patch s hd).1 b _ _
  · intro _ s o a r r'
    rw [← (h.tiny_patch s hd).1]
    exact t.outer (h.shelf_patch s hd).1 (mt (h.shelf_patch s hd).2.mp o) _ _ _
  · intro n j s i nz
    rw [E s] at nz
    exact t.cone_allowed h s (h.tiny_cone s (tiny s)) i nz
  · intro n a s l
    have m : MapsTo N (p.cone n) (p.cone n) := by
      intro x e
      have sx := h.cone_shelf s e
      rw [← h.cone_move e]
      exact h.tiny_cone sx (tiny sx)
    have hd' : d ∈ disc (100*p.t.w) 0 := by
      change High _ (d-0); rw [sub_zero]
      exact hd.mono (by xpay p.t.y.pos [])
    have hn : Hol N (p.cone n) :=
      h.hol_pose s (h.cone_shift_hol s) Hol.id.snd.fst
        ((h.hol_patch _ s).comp (Hol.id.snd.snd.pair (.const d))
          (fun _ e => ⟨h.cone_point s e, hd'⟩)) m
    -- Not controlling either oscillation at cost zero: only their difference phase.
    have w := h.hol_sound s l
    have b := wave_hol ((w.comp hn m).sub w) (c := 0) fun x e => by
      have sx := h.cone_shelf s e
      rw [sub_zero]
      exact (h.tiny_sound sx (h.here_move s l e) (tiny sx)).price
    exact (b.mul ((t.hol s l).comp hn m)).congr fun x e => by
      dsimp only [strip]
      rw [E (h.cone_shelf s e), ← mul_assoc, ← KC.wave_add,
        show p.sound a (N x)-p.sound a x + -p.sound a (N x) = -p.sound a x by abel]

/-! ### Reading through the Cartesian width -/

variable [FourierTheory]

namespace Trail

theorem hol_move (t : p.Trail A f) (h : p.OK) (s : p.Shelf n.q) (v : p.View n)
    {X : Type} [Arcs X] {U : Set X} {r tv : X → KV 2} {d : X → K4} {w : X → K}
    (hr : Hol r U) (ht : Hol tv U) (hw : Hol w U) (hd : Hol d U) {ζ}
    (dr : ∀ x ∈ U, High p.t.F75 (r x-p.shift n))
    (dt : ∀ x ∈ U, High p.t.F75 (tv x-n.2.1))
    (dw : ∀ x ∈ U, High p.t.F75 (w x-ζ)) (dd : ∀ x ∈ U, High p.t.F75 (d x)) :
    Hol (fun x => f (Pict.key (r x) ![tv x 0, w x, tv x 1],
      p.t.b.pocketChart n.q + d x)) U := by
  let N x := p.tune (r x) (tv x) n.q (d x)
  have tiny x (e : x ∈ U) : p.Tiny n (N x) :=
    h.tune_tiny s (dd _ e) (dr _ e) (dt _ e)
  have m : MapsTo N U (p.cone n) := fun x e => h.tiny_cone s (tiny x e)
  have hn : Hol N U := by
    refine h.hol_pose s hr ht ((h.hol_patch _ s).comp ((Hol.const n.q).pair hd) ?_) m
    intro x e
    refine ⟨mem_disc_self, show High _ (d x-0) from ?_⟩
    rw [sub_zero]
    exact (dd _ e).mono (by xpay p.t.y.pos [])
  refine (t.listen_hol h s v hn m
    (fun a _ l x e => (h.tiny_sound s l (tiny x e)).price) hw
    (fun x e => (dw x e).mono (by xpay p.t.y.pos []))).congr fun x e => ?_
  exact h.tune_listen s (dd x e) ..

theorem width (t : p.Trail A f) (h : p.OK) (s : p.Shelf q) (k) :
    Hol f (disc p.t.F75 (k, p.t.b.pocketChart q)) := by
  let ζ := k (.inl 1)
  let tv (k : Key Feed) : KV 2 := ![k (.inl 0), k (.inl 2)]
  let n := p.pose (pass k) (tv k) q
  -- Take a better deck for reading; u is an integral shift on passives.
  obtain ⟨m, e, v⟩ := h.view (n := n) s
  let u := p.shift m - pass k
  have i : CartInt u := by
    rcases e with ⟨_, _, di, dv, rfl⟩
    have z := h.shift_deck n di dv
    rwa [show p.shift n = pass k from pose_shift ..] at z
  have ex : p.t.b.pocketChart m.q = p.t.b.pocketChart q := h.chart_also s e
  have et : m.2.1 = tv k := by rcases e with ⟨_, _, _, _, rfl⟩; rfl
  let U := disc p.t.F75 (k, p.t.b.pocketChart q)
  have g : Hol Prod.fst U := Hol.id.fst
  have hr : Hol (fun x => pass x.1) U := hol_pi_iff.mpr fun i => g.apply (.inr i)
  have ht : Hol (fun x => tv x.1) U := by
    apply hol_pi_iff.mpr; intro i; fin_cases i
    · exact g.apply (.inl 0)
    · exact g.apply (.inl 2)
  refine (t.hol_move h (h.shelf_also s e) v (hr.add (.const u)) ht (g.apply (.inl 1))
    (Hol.id.snd.sub (.const (p.t.b.pocketChart q))) (ζ := ζ) ?_ ?_
    (fun _ d => (High.fst d).apply (.inl 1)) (fun _ d => High.snd d)).congr ?_
  · intro x d
    dsimp only [u]
    rw [show pass x.1 + (p.shift m - pass k) - p.shift m = pass x.1 - pass k by abel]
    exact high_pi_iff.mpr fun j => (High.fst d).apply (.inr j)
  · intro x d
    rw [et]
    apply high_pi_iff.mpr; intro i; fin_cases i
    · exact (High.fst d).apply (.inl 0)
    · exact (High.fst d).apply (.inl 2)
  · intro x d
    have a : ![tv x.1 0, x.1 (.inl 1), tv x.1 1] = sky x.1 :=
      funext fun i => by fin_cases i <;> rfl
    have dx : High p.t.F75 (x.2-p.t.b.pocketChart q) := d |> High.snd
    have b := h.shelf_patch s dx
    dsimp only
    rw [ex, a, ← (h.tiny_patch s dx).1, t.period b.1 _ _ i, key_eta,
      (h.tiny_patch s dx).1, add_sub_cancel]

end Trail

end SetUp

/-! ## Interfacing to the track -/

namespace SetUp

variable {p : SetUp} {σ : Type}

theorem OK.clear (h : p.OK) : p.s.air.Clear (lens (τ := Feed)) :=
  h.mint.clear lens_mild

def film (p : SetUp) (A : MI σ → p.Badge) : Pict.Cloth σ Feed :=
  fun d f => p.Trail (A d) (f ())

theorem OK.film_sound [ArcTheory] [ElemTheory] [IntegrationTheory]
    [FourierTheory] [HullTheory] (h : p.OK) (w : p.Wireless)
    {A : MI σ → p.Badge} {D} (down : MI.Down D) (z : (0 : p.S.Letter) ∈ A 0)
    (m : ∀ d e, d+e ∈ D → p.Rule (A d) (A e) (A (d+e))) :
    p.s.air.Sound lens D (p.film A) where
  down := down
  stable _ := Trail.stable _
  one := Trail.const h z _
  mul x a b := Trail.mul a b h (m _ _ x)
  signal {f} c :=
    trail_flat h (h.clear.1 f c ()) z
      (g := fun q => f 0 (p.t.b.pocketChart q))
      (fun {q} s _ => (w.flat c (n := (0, 0, q)) s).1 _) (fun s => (w.flat c s).2)
  echo {E d f} c _ a := w.recv c a
    (((h.clear.2 E c).good (f := f) (fun _ => Trail.lifts a)) ())
  translate := ⟨p.t.F75+1, fun _ a _ dx => Trail.translate a h (dx.high (by linarith))⟩

/-- Unrestrict the tape outside a downset. -/
def relax (D : Set (MI σ)) (P : Pict.Cloth σ Feed) : Pict.Cloth σ Feed :=
  fun d f => Hull.Good f ∧ (d ∈ D → P d f)

theorem OK.relax_sound [HullTheory] (h : p.OK)
    {D D' : Set (MI σ)} {P : Pict.Cloth σ Feed} (s : p.s.air.Sound lens D P)
    (down : MI.Down D') :
    p.s.air.Sound lens D' (relax D P) where
  down := down
  stable {d} _ := by
    by_cases x : d ∈ D
    · exact (s.stable x).congr fun _ =>
        ⟨fun a => ⟨(s.stable x).good a, fun _ => a⟩, fun a => a.2 x⟩
    · exact Hull.stable_good.congr fun _ =>
        ⟨fun a => ⟨a, fun e => (x e).elim⟩, And.left⟩
  one := ⟨fun _ => LiftsOn.const _, fun _ => s.one⟩
  mul _ a b := ⟨fun i => (a.1 i).mul (b.1 i), fun x =>
    s.mul x (a.2 (s.down.mem x le_self_add)) (b.2 (s.down.mem x le_add_self))⟩
  signal c := ⟨h.clear.1 _ c, fun _ => s.signal c⟩
  echo c _ a := ⟨(h.clear.2 _ c).good a.1, fun x => s.echo c x (a.2 x)⟩
  translate :=
    let ⟨_, e⟩ := s.translate
    ⟨_, fun _ a _ dx =>
      ⟨fun i => (LiftsOn.id.fst.pair (LiftsOn.id.snd.add (.const _))).post (a.1 i),
        fun x => e x (a.2 x) _ dx⟩⟩

theorem rule_zero_left (p : SetUp) (A) : p.Rule {0} A A := by
  rintro _ _ _ _ a b (rfl : a = 0) m _ l
  refine ⟨b, m, l, ?_, ?_, ?_, ?_, b.tx, ?_, ?_, ?_⟩ <;> simp

theorem rule_zero_right (p : SetUp) (A) : p.Rule A {0} A := by
  rintro _ _ _ _ a b m (rfl : b = 0) l _
  refine ⟨a, m, l, ?_, ?_, ?_, ?_, a.tx, ?_, ?_, ?_⟩ <;> simp

variable [ArcTheory] [ElemTheory] [IntegrationTheory] [FourierTheory] [HullTheory]

theorem OK.single_deck (h : p.OK) (w : p.Wireless) :
    ∃ P : Pict.Cloth (p.s.Tag Unit) Feed, p.s.Deck lens P ∧
      ∀ f, Taped P (MI.basis (.inl ())) f ↔ p.Uses Set.univ f := by
  let A (d : MI (p.s.Tag Unit)) : p.Badge := if d=0 then {0} else Set.univ
  let D : Set (MI (p.s.Tag Unit)) := {d | d.size ≤ 1}
  have s : p.s.air.Sound lens D (p.film A) := by
    refine h.film_sound w (MI.down_size _) (by simp [A]) ?_
    intro d e l
    change (d+e).size ≤ 1 at l
    rw [MI.size_add] at l
    have o : d.size=0 ∨ e.size=0 := by omega
    simp only [MI.size_eq_zero] at o
    have z : A 0 = {0} := ite_eq_left rfl
    rcases o with rfl | rfl
    · rw [zero_add, z]; exact p.rule_zero_left _
    · rw [add_zero, z]; exact p.rule_zero_right _
  let P := relax D (p.film A)
  have atom i f : P (MI.basis i) f ↔ p.Trail Set.univ (f ()) := by
    have x : MI.basis i ∈ D := (MI.size_basis i).le
    unfold P relax film
    rw [show A (MI.basis i) = _ from ite_eq_right (MI.basis_ne_zero i)]
    exact ⟨fun a => a.2 x, fun t => ⟨fun _ => t.lifts, fun _ => t⟩⟩
  exact ⟨P, ⟨lens_mild, h.relax_sound s p.s.down_domain,
    fun _ => (atom _ 1).mpr (Trail.const h (Set.mem_univ _) 1)⟩,
    fun _ => forall_congr' fun _ => forall_congr' fun _ => atom _ _⟩

/-- Linearized density on the tape. We use one synthetic degree
to capture a single increment (any sector) and evaluate on that
degree. -/
theorem OK.uses_lin [RawTheory] (h : p.OK) (w : p.Wireless) {f : Braid}
    (t : p.Uses Set.univ f) (uf : Width p.t.F75 f) (b : ∃ q, Price q f)
    (sy : Symm f) (sn : Sync p.scene f) :
    p.Uses Set.univ (lin p.s f) ∧ Symm (lin p.s f) ∧ Sync p.scene (lin p.s f) := by
  obtain ⟨P, s, atom⟩ := h.single_deck w
  let i : p.s.Tag Unit := .inl ()
  let e := MI.basis i
  have ne : e ≠ 0 := MI.basis_ne_zero i
  let g (d : MI (p.s.Tag Unit)) : Braid :=
    if d=0 then venue p.s else if d=e then f else 0
  have gz : g 0 = venue p.s := ite_eq_left rfl
  have ge : g e = f := by simp [g, ne]
  have u d : Width p.s.room (g d) := by
    unfold g
    split
    · exact h.mint.venue_joint s.mild ()
    split
    · exact uf.mono (h.lawful.room .fan)
    · exact .zero
  have pr d : ∃ q, Price q (g d) := by
    unfold g
    split
    · exact ⟨_, fun _ _ => (h.mint.venue_background _ _).price⟩
    split
    · exact b
    · exact ⟨0, .zero⟩
  have basis (j : p.s.Tag Unit) : MI.basis j ∈ p.s.domain Unit :=
    (MI.size_basis j).le.trans h.mint.cap_pos
  let r : p.s.Scene Unit Unit (Lens Feed) :=
    ⟨fun a => ⟨lens a, ⟨fun d => g d a.2⟩, 0⟩⟩
  -- Certify this synthetic input, including presence on tape: for the
  -- first-order degree use univ (even f was not restricted by badge).
  have script : r.Script lens P := {
    fine := {
      head a := congrFun gz a.2
      g_uniform _ _ := u _
      f_uniform _ _ := UniformZ.zero
      g_bounded {d} _ :=
        let ⟨q, pg⟩ := pr d
        ⟨q, fun a => pg.apply a.2⟩
      f_bounded _ := ⟨0, fun _ => Price.zero⟩ }
    sky _ := rfl
    g {d} x := by
      change Taped P d (g d)
      unfold g
      split
      · subst d
        exact fun i j => s.sound.signal (h.mint.venue_cue i j)
      split
      · subst d
        exact (atom _).mpr t
      exact fun _ _ => (s.sound.stable x).zero
    f _ := (s.sound.stable (basis _)).zero }
  -- Identify the output there (no other tags), using bare density.
  obtain ⟨_, R⟩ := h.mint.thin s
  have out := R.bare script (d := e) ⟨basis i, p.s.keep_basis i⟩
  have eq (a : Studio.Seat Unit (Lens Feed)) :
      (r a).bare e = lin p.s f a.2 := by
    have eg (d) : (r a).meter d = inert (g d a.2) := rfl
    have bg : ∀ z, Logic.Background p.s.w ((r a).meter 0 z) := by
      rw [eg, gz]
      exact fun _ => h.mint.venue_background _ _
    rw [Studio.Take.bare_apply, Logic.dens_basis i bg (by rw [eg]; exact Clocks.free_inert _),
      eg, eg, gz, ge]
    rfl
  rw [show (fun a => (r a).bare e) = _ from funext eq] at out
  have ek k : lin p.s f k = (r ((), k)).bare e := (eq ((), k)).symm
  -- Symmetry and rotation compatibility go through the studio as well.
  have gs d : Symm (g d) ∧ Sync p.scene (g d) := by
    unfold g
    split
    · exact ⟨fun _ _ => (h.mint.venue_background _ _).symmetric,
        ⟨fun _ a b => (h.lawful.rotates a b).venue,
          fun hb _ b => (h.lawful.repeats hb b).venue.trans (Rotate.Iso.pull_ident _)⟩⟩
    split
    · exact ⟨sy, sn⟩
    exact ⟨.zero, .zero⟩
  have fine k := script.fine.at_seat ((), k)
  refine ⟨(atom _).mp out, ?_, ?_, ?_⟩
  · intro k
    rw [ek]
    exact (h.mint.symm (fine k) (fun {d} _ => (gs d).1 k)).bare (basis i)
  · intro x a b
    rw [ek, ek]
    exact ((h.lawful.rotates a b).resp (fine (Pict.key x (still a + b)))
      (fine (Pict.key x b)) rfl rfl
      ⟨fun {d} _ => (gs d).2.turn x a b, fun _ _ => rfl⟩).bare (basis i)
  · intro a m x y
    exact congrArg₂ (Raw.L p.s.Λ)
      ((h.lawful.repeats m y).venue.trans (Rotate.Iso.pull_ident _)) (sn.beat m x y)

/-- The actual slate's tape. -/
def reel (p : SetUp) : p.Cloth := p.film p.badge

abbrev production (p : SetUp) := p.slate p.reel

theorem OK.reel_deck (h : p.OK) (w : p.Wireless) :
    p.s.Deck lens p.reel where
  mild := lens_mild
  sound := h.film_sound w p.s.down_domain (zero_badge _) (fun _ _ => h.badge_rule)
  wave {i} _ := Trail.const h (p.stamp_badge i) 1

end SetUp

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Fan
