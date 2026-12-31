module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Desk.Drift
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Desk.Energy
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Desk.Tag
import OAI.NumberTheory.Langlands.Mean.Mass

/-!
# Retention through reveal

A station at a given post uses its raster centered there.
Faces and tags are retained after adding, lifting or
extending the alphabet, and for signals in the revealed
symbol, through sending to a fresh post.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

variable {lens : Unit} [Observer lens]

namespace Desk

open Filter
open scoped Topology

set_option autoImplicit false

open scoped ENNReal RealInnerProductSpace
variable [VerticalSystem] {V : Venue} {L M : Type} [Finite L] [Finite M]

open Thin NumberField MeasureTheory

/-- Raster at baseline. -/
def plate (A : Stack V L) : Raster V L := fun σ => A σ 0

/-- Center about clock. -/
def focus (A : Stack V L) (c : Clock) := (plate A).vert (-c.read)

lemma focus_mono {A B : Stack V L} (h : A ≤ B) (c) : focus A c ≤ focus B c :=
  fun _ => Pad.vert_mono (h _ 0) _

lemma focus_lift (A : Stack V L) (c d) :
    focus (liftBy d A) (c+d) = focus A c := by
  funext σ
  simp [focus,Raster.vert,plate,liftBy, Pad.vert_vert]

lemma focus_both (A : Stack V L) (B : Stack V M) (c) :
    focus (stacksBoth A B) c =
    (focus A c).pull Prod.fst ⊔ (focus B c).pull Prod.snd := by
  funext σ
  simp [focus,Raster.vert,plate,stacksBoth,Pad.both,Raster.pull,Pad.vert_pull]

/-- Record raster at one displacement from station. -/
def stream (b : Post) (x : Code L) (d : ℝ) : Raster V L :=
  fun σ => b.send x σ d

lemma stream_eq (b : Post) (x : Code L) (d : ℝ) :
    stream (V := V) b x d =
      (dot (V.ap.site (d • b.pole.axis)) x).vert b.clock.read := by
  funext σ
  simp [stream,Post.send,axis,Post.time,Raster.vert,dot,still,vert_record,Apt.site,higher,
    add_comm,mul_comm]


variable {A : Stack V L} {b : Post} {x : Code L} {w : View V} {n : ℕ}

lemma on_iff (d) :
    w.On (focus A b.clock) b.pole x d ↔ w.Free (plate A) (stream b x d) := by
  rw [stream_eq]; exact (View.covers_vert_iff ..).symm

lemma Pin.home (p : Pin A b x) : w.Home (focus A b.clock) x := by
  have := (on_iff (A := A) (w := w) 0).mpr (w.free (fun _ => p _ 0))
  simp [View.On] at this
  exact this

lemma Pin.silent (p : Pin A b x) :
    w.Silent (focus (reveal A b x n) b.clock) b.pole x := by
  intro d hd
  apply (on_iff ..).mpr
  apply w.free_of_eventually
  filter_upwards [(Scale.tendsto_coord n).eventually (eventually_ge_atTop d)] with σ hσ
  rw [plate,reveal_eq]
  exact b.interpolate x σ hd hσ ((p _ _).trans le_sup_left) le_sup_right

lemma focus_append (A : Stack V L) (b : Post) (P : Payload V L) (n : ℕ) :
    focus (append A b P n) b.clock =
      focus A b.clock ⊔ (fun σ => P (σ n)) := by
  funext σ
  simp [focus,Raster.vert,plate,append,attach,deliver,Pad.vert_vert]


variable [Nonempty L] [Nonempty M]

/-- Transmission of spectral constraints, on data contained in x.
(Quantifies the hypothesis over all views before concluding in
the particular view being studied.) -/
structure Keeps (s : Raster V L) (u : Raster V M) (f : M → L) (x : Code L) : Prop where
  face {a v y} : y ≤ x → (∀ w : View V, w.Face s a v y) →
    ∀ w : View V, w.Face u a v (y.pull f)
  tag {P o l r m y} : info y ≤ x → (∀ w : View V, w.Tag s P o l r m y) →
    ∀ w : View V, w.Tag u P o l r m (y ∘ f)

namespace Keeps
variable {s : Raster V L} {u : Raster V M} {f : M → L}

lemma mono (h : Keeps s u f x) {y} (k : y ≤ x) : Keeps s u f y :=
  ⟨fun hy => h.face (hy.trans k),fun hy => h.tag (hy.trans k)⟩

lemma typed (h : Keeps s u f x) {o C y} (k : y ≤ x)
    (hy : ∀ w : View V, w.Typed s o C y) (w : View V) :
    w.Typed u o C (y.pull f) :=
  fun d => h.face k (fun w => hy w d) w


lemma comp {N : Type} [Finite N] [Nonempty N] {t : Raster V N} {g : N → M}
    (h : Keeps s u f x) (k : Keeps u t g (x.pull f)) :
    Keeps s t (f ∘ g) x := by
  constructor
  · intro _ _ _ le a
    exact k.face (Code.pull_mono le f) (h.face le a)
  · intro _ _ _ _ _ _ le a
    exact k.tag (Code.pull_mono le f) (h.tag le a)

lemma along [SaveAPI] (le : s.pull f ≤ᶠ[through] u) : Keeps s u f x :=
  ⟨fun _ h w => (h w).along f (w.free_of_eventually le),fun _ h w => (h w).along f (w.free_of_eventually le)⟩

lemma more [SaveAPI] {t} (le : s ≤ t) : Keeps s t id x :=
  ⟨fun _ h w => (h w).more (w.free le),fun _ h w => (h w).more (w.free le)⟩

end Keeps

private def land (A : Stack V L) (b : Post) (x : Code L) (σ : Scale) (t : ℝ) :=
  ((focus A b.clock) σ ⊔ axis x t).vert (-t)

omit [Nonempty L] in
private lemma land_eq :
    focus (reveal A b x n) (b.next n).clock =
      fun σ => land A b x σ (b.pole.sign * σ n) := by
  funext σ
  simp [land,focus,Raster.vert,plate,reveal_eq,Post.send,Post.time,Post.next,
    Pad.vert_vert,vert_axis]

  rw [add_comm]

lemma keeps_next [SaveAPI] (hf : Fresh A b n) :
    Keeps (focus A b.clock) (focus (reveal A b x n) (b.next n).clock) id x := by
  let S σ d := land A b x σ (b.pole.sign*d)
  have dry : Scale.Uses n S := by
    intro σ δ k
    simp [S,land,focus,plate,Raster.vert,hf.stack k,hf.time k]
  let s := focus A b.clock
  let t (r) := s ⊔ still (axis x r)
  have free (w : View V) (r) : w.Free (t r) s := w.free le_sup_left
  have home (w : View V) (r) : w.Home ((t r).vert fun _ => -r) x := by
    apply w.free
    intro σ
    rw [Raster.vert, show t r σ = s σ ⊔ axis x r from rfl,
        Pad.vert_sup,vert_axis, add_neg_cancel]
    exact le_sup_right
  constructor
  · intro a v y le h w r hr
    rw [land_eq]
    apply w.thaw n dry
    intro z d
    have k := ((h z).more (free z (b.pole.sign*d))).move _
      ((home z (b.pole.sign*d)).mono le)
    exact k r hr
  · intro P o l r m y le h w
    have k : w.Home (focus (reveal A b x n) (b.next n).clock) (info y) :=
      (pin_next.home).mono le
    rw [land_eq] at k ⊢
    apply View.tag_thaw dry k
    intro z d
    exact ((h z).more (free z (b.pole.sign*d))).move _
      ((home z (b.pole.sign*d)).mono le)



end Desk

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

/-!
# Warm views

If a view has bounded through deficit, cold drift of ready actors
also holds locally in that view. Thus the price of copying actors
is at least the indicated energy there, letting spectral estimates
bound their energy. In particular, zero energy if quiet.

-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

variable {lens : Unit} [Observer lens]

namespace Desk

open Filter
open scoped Topology

set_option autoImplicit false

variable [VerticalSystem] {V : Venue} {L : Type} [Finite L]

def Warm (A : Stack V L) (w : DView V) :=
  ∃ K : ℝ, ∀ᶠ σ in through, (A σ 0).rate - (A σ 0).heat w.p (w.i σ) ≤ K

variable {C A : Stack V L} {w : DView V} {p : Nat.Primes}

lemma Budget.pick {c} (h : Budget A c) {S : Set (V.B.sample p)}
    (hp : 0 < (V.B.mean p).mass S) :
    ∃ i : Scale → V.B.sample p, Warm A ⟨p,i⟩ ∧ (∀ σ, i σ ∈ S) := by
  let m := (V.B.mean p).mass S
  have get (a : Pad V L) (ha : a.Nice) :
      ∃ i ∈ S, a.rate - a.heat p i ≤ (a.loss p+1)/m := by
    by_contra! k
    have bad : a.avg p ≤ (a.rate - (a.loss p+1)/m)*m + a.rate * (1-m) :=
      (V.B.mean p).le_mass (ha.bounded p)
        (fun i hi => by linarith [k i hi]) (fun i _ => ha.heat_le ..)
    rw [sub_mul, div_mul_cancel₀ _ (show m ≠ 0 from hp.ne'), Pad.loss] at bad
    linarith
  choose i ix ig using fun σ => get _ (h.sound.base σ)
  obtain ⟨k,hk⟩ := h.loss p
  exact ⟨i, ⟨(k+1)/m, hk.mono fun σ hs => (ig σ).trans
    (div_le_div_of_nonneg_right (by linarith) hp.le)⟩, ix⟩


lemma Budget.warm {c} (h : Budget A c) (p) :
    ∃ i, Warm A (DView.mk p i) :=
  (h.pick (p := p) (S := Set.univ) (by simp)).imp fun _ h => h.1

variable {R : Cast L} {D : Drift L}

lemma Live.warm (h : Live C A R) (k : Warm A w) (he : D.cast = R) (r) :
    Tendsto (fun σ => (walk C D σ r).heat w.p (w.i σ) -
      (A σ 0).heat w.p (w.i σ)) through (𝓝 (r * D.slope)) := by
  obtain ⟨K,hK⟩ := k
  simp_rw [← h.start he]
  apply tends_signed through (fun σ r => (walk C D σ r).heat w.p (w.i σ)) _ K
  · intro r ε hp
    filter_upwards [hK, Reaches.of_tendsto (h.tends D he r).neg ε hp] with σ hs hh
    rw [h.start he]
    linarith [(h.core.walk D σ r).heat_le w.p (w.i σ)]
  · exact fun t x y ht => .of_forall fun _ =>
      (arc_walk C D _ t x y).heat_bound ht (h.core.walk ..) (h.core.walk ..) (h.core.walk ..) _ _


variable {a : Actor L} {c d : ℝ}

/-- Direct copy bill at one actor. -/
lemma Ready.bill (h : Ready A (a ::ₘ R)) (k : Warm A w)
    (cov : w.view.Covers (focus A a.b.clock) (dot (V.ap.site (d • a.b.pole.axis)) a.x) c) :
    d * a.e ≤ c := by
  have p : w.view.Covers (plate A) (stream a.b a.x d) c := by
    rw [stream_eq,w.view.covers_vert_iff]
    exact cov
  obtain ⟨C,h⟩ := h
  let D : Drift L := (a,1) ::ₘ Drift.still R
  have lo : (fun σ => walk C D σ d) ≤ plate A ⊔ stream a.b a.x d := by
    intro σ
    dsimp only [D]
    rw [← single_eq,single,Pi.sup_apply,plate,← h.single_start,single]
    exact sup_le_sup le_sup_left le_rfl
  have q := (p.keep.mono le_rfl lo).heat (w := w) h.sound.base (fun _ => h.core.walk ..)
  have t := h.warm k (D := D) (by simp [D]) d
  have sl : D.slope = a.e := by simp [D]
  rw [sl] at t
  apply neg_le_neg_iff.mp
  exact q.le (by simpa [plate] using t.neg)


lemma Ready.nonneg [Nonempty L] (h : Ready A (a ::ₘ R)) : 0 ≤ a.e :=
  h.energy ▸ h.pin.energy_nonneg h.sound

lemma Ready.zero [Nonempty L] (h : Ready A (a ::ₘ R)) (k : Warm A w)
    (q : w.view.Quiet (focus A a.b.clock) a.b.pole a.x) : a.e = 0 := by
  obtain ⟨d,hd,cov⟩ := q.short
  exact le_antisymm (nonpos_of_mul_nonpos_right (h.bill k cov) hd) h.nonneg

lemma Ready.exhaust [Nonempty L] (h : Ready A (a ::ₘ R)) (k : Budget A c)
    (p : Nat.Primes)
    (q : ∀ i, (View.mk p i).Quiet (focus A a.b.clock) a.b.pole a.x) : a.e = 0 := by
  obtain ⟨i,ki⟩ := k.warm p
  exact h.zero ki (q _)

lemma Ready.back (h : Ready A (a ::ₘ R)) (w : View V) :
    w.Silent (focus A a.b.clock) a.b.pole.rev a.x := by
  intro d hd
  rw [Pole.rev_axis,smul_neg, ← neg_smul]
  exact (on_iff ..).mpr (w.free_of_eventually (h.behind _ (neg_nonpos.mpr hd)))


/-- Local price of any collection containing prescribed copies at given
displacements for the actors. -/
lemma Ready.charge (h : Ready A R) (k : Warm A w) (he : D.cast = R)
    (s : Raster V L) (hs : plate A ≤ s)
    (cp : ∀ b r, (b,r) ∈ D → stream b.b b.x r ≤ s)
    (ε) (hp : 0 < ε) :
    ∀ᶠ σ in through, (((A σ 0).heat w.p (w.i σ) + D.slope - ε : ℝ) : EReal) ≤
      (w.view.showAt s σ).val.price := by
  obtain ⟨C,h⟩ := h
  filter_upwards [Reaches.of_tendsto (h.warm k he 1) _ hp] with σ hσ
  have le : walk C D σ 1 ≤ s σ := by
    refine sup_le ((h.le σ 0).trans (hs σ)) (Multiset.sup_le.mpr ?_)
    intro t ht
    obtain ⟨⟨b,r⟩,hm,rfl⟩ := Multiset.mem_map.mp ht
    rw [mark,one_mul]
    exact cp b r hm σ
  refine le_trans ?_ (Probe.price_mono (Pad.pack_mono le w.p (w.i σ)))
  rw [(h.core.walk ..).sample_eq,EReal.coe_le_coe_iff]
  linarith



end Desk

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
