module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal.Hue
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Certified

/-!
# Colors of a leaf

An exact criterion for `Writes`, using cell colors in all sectors.
This also lets us pass to spectra of joint implementations.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal

open Filter NumberField Thin Desk
open scoped Topology

set_option autoImplicit false

variable {lens : Unit} [Observer lens]
variable [VerticalSystem] {V : Venue}


open scoped ENNReal
variable {p : Nat.Primes} {L M X : Type} [Finite L] [Finite M] [Finite X]

/-- Fixed embedding (including color, for P). -/
def Frozen (P : Palette) (A : Set (V.B.sample p)) (e : P.F →+* Cp p) :=
  ∀ i : V.cross.sample p, i.2.1 ∈ A → P.emb V.cross p i = e

lemma Frozen.sight {P : Palette} {A : Set (V.B.sample p)} {e : P.F →+* Cp p}
    (h : Frozen P A e) {i : Sight V p} (hi : i.Through A) :
    i.view.emb P = e := by
  obtain ⟨σ,eq,g⟩ := ((i.view.emb_eventually P).and hi).exists
  exact eq.symm.trans (h _ g)

lemma exists_frozen (P : Palette) (i : Sight V p) :
    ∃ A, Frozen P A (i.view.emb P) ∧ i.Through A := by
  refine ⟨{j | P.emb V.B p j = i.view.emb P},fun _ g => g, ?_⟩
  exact i.view.emb_eventually P


/-- Leaf color expression at a fixed sector, testing type of the indicator
representation(s) of x and the colored tag of y ∘ x. -/
def Enamel (l : Leaf) (s : Raster V L) (A : Set (V.B.sample p)) (e : l.P.F →+* Cp p)
    (x : L → X) (y : X → 𝓞 l.P.F) :=
  (∀ j, Wall s A V.ap x ((l.C.edge j).vec l.o)) ∧
    Bright s A V.ap x (Reading.arith e l.m y) (inside l.o l.a l.b)

variable {l : Leaf} {s : Raster V L} {A : Set (V.B.sample p)} {e : l.P.F →+* Cp p}
variable {x : L → X} {y : X → 𝓞 l.P.F}

lemma Retains.enamel [ProfileAPI] {t : Raster V M} {f : M → L} {c : Code L}
    (h : Retains s t f c) (hx : info x ≤ c) (p : Enamel l s A e x y) :
    Enamel l t A e (x ∘ f) y :=
  ⟨fun j => h.wall hx (p.1 j), h.bright (Reading.valid_branch ..) hx p.2⟩

variable [SaveAPI] [Nonempty L]

lemma bright_band_iff {P : Palette} {e : P.F →+* Cp p} {y : X → 𝓞 P.F}
    {o : Pole} {m : ℕ} {a b : ℝ} (ha : Frozen P A e)
    (hx : ∀ i : Sight V p, i.Through A → i.view.Home s (info x)) :
    Bright s A V.ap x (Reading.arith e m y) (inside o a b) ↔
      ∀ i : Sight V p, i.Through A → i.view.Tag s P o a b m (y ∘ x) := by
  have off : 0 ∉ inside o a b := fun h => inside_ne h rfl
  have hr : (Reading.arith e m y).Valid := Reading.valid_branch ..
  have same (i : Sight V p) (hi : i.Through A) (q) :
      i.view.depth s (i.view.beam P m) (y ∘ x) q =
        (i.view.spectrum s).profile V.ap 0 x (Reading.arith e m y) q := by
    rw [← ha.sight hi]
    exact i.view.depth_comp s _ (hx i hi) y q
  rw [bright_iff_sight hr (open_inside o a b) off hx]
  constructor
  · intro h i hi
    have home := (hx i hi).comp y
    refine ⟨home, fun q g d => ⟨home,?_⟩⟩
    rw [same i hi, h i hi q g]
    exact le_top
  · intro h i hi q g
    rw [← same i hi]
    refine ENNReal.eq_top_of_forall_nnreal_le fun d => ?_
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ((h i hi).deep g d).bound

/-- Two colors of a leaf: exact sight criterion. -/
lemma enamel_iff (ha : Frozen l.P A e)
    (hx : ∀ i : Sight V p, i.Through A → i.view.Home s (info x)) :
    Enamel l s A e x y ↔
      ∀ i : Sight V p, i.Through A →
        i.view.Typed s l.o l.C (info x) ∧ i.view.Tag s l.P l.o l.a l.b l.m (y ∘ x) := by
  rw [Enamel, bright_band_iff ha hx]
  simp only [wall_iff_sight hx]
  exact ⟨fun h i hi => ⟨fun j => h.1 j i hi, h.2 i hi⟩,
    fun h => ⟨fun j i hi => (h i hi).1 j, fun i hi => (h i hi).2⟩⟩

/-- Exact packet colors when sight paths are covered by sectors.
No common neighborhood needed; one sector choice per sight. -/
lemma writes_iff_enamel (R : ∀ p, Set (V.B.sample p) → (l.P.F →+* Cp p) → Prop)
    (frozen : ∀ p A e, R p A e → Frozen l.P A e)
    (cover : ∀ p (i : Sight V p), ∃ A e, R p A e ∧ i.Through A)
    (hx : ∀ w : View V, w.Home s (info x)) (eq : info (y ∘ x) = info x) :
    l.Writes s (y ∘ x) ↔
      l.P.Box (y ∘ x) l.N ∧ ∀ p A e, R p A e → Enamel l s A e x y := by
  constructor
  · intro h
    refine ⟨h.box,fun p A e g => (enamel_iff (frozen p A e g) (fun _ _ => hx _)).mpr ?_⟩
    exact fun i _ => ⟨eq ▸ h.typed i.view,h.tag i.view⟩
  · rintro ⟨box,c⟩
    have got (w : View V) :
        w.Typed s l.o l.C (info x) ∧ w.Tag s l.P l.o l.a l.b l.m (y ∘ x) := by
      obtain ⟨A,e,g,hi⟩ := cover w.p w.i
      exact (enamel_iff (frozen _ A e g) (fun _ _ => hx _)).mp (c _ A e g) w.i hi
    refine ⟨box,fun w => ?_,fun w => (got w).2⟩
    rw [eq]; exact (got w).1

lemma writes_iff_frozen (hx : ∀ w : View V, w.Home s (info x)) (eq : info (y ∘ x) = info x) :
    l.Writes s (y ∘ x) ↔
      l.P.Box (y ∘ x) l.N ∧ ∀ p A e,
        Frozen (p := p) l.P A e → Enamel l s A e x y := by
  refine writes_iff_enamel _ (fun _ _ _ => id) ?_ hx eq
  intro p i
  obtain ⟨A,h,g⟩ := exists_frozen l.P i
  exact ⟨A,_,h,g⟩

variable [Nonempty M] {t : Raster V M} {f : M → L}

/-- Preserving colors preserves the leaf test. -/
lemma Retains.writes {c : Code L} {z}
    (h : Retains s t f c) (hold : ∀ w : View V, w.Home t (c.pull f))
    (le : info z ≤ c) (hw : l.Writes s z) : l.Writes t (z ∘ f) := by
  let x := Set.rangeFactorization z
  let y : Set.range z → _ := Subtype.val
  have eq : info (y ∘ x) = info x :=
    le_antisymm (fun _ _ g => congrArg y g) (fun _ _ => Subtype.ext)
  have hw' : l.Writes s (y ∘ x) := hw
  obtain ⟨b,k⟩ := (writes_iff_frozen (fun w => (hw.tag w).home.range) eq).mp hw'
  have hx : info x ≤ c := eq.ge.trans le
  change l.Writes t (y ∘ (x ∘ f))
  refine (writes_iff_frozen (fun w => (hold w).mono (Code.pull_mono hx f))
    (congrArg (Code.pull · f) eq)).mpr ?_
  refine ⟨fun j => (b j).imp (fun _ g a => g (f a)),fun p A e g => h.enamel hx (k p A e g)⟩

lemma Mirrors.writes {z}
    (h : Mirrors s t f) (hw : l.Writes s z)
    (hold : ∀ᶠ σ in through, axis (info (z ∘ f)) 0 ≤ t σ) :
    l.Writes t (z ∘ f) :=
  (h.retains (y := info z) hold).writes (fun w => w.free_of_eventually hold) le_rfl hw

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal
