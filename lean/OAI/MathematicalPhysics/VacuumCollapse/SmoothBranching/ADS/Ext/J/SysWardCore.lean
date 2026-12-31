module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Studio.Sync
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Field

/-!
# Ward currents of restored fields

Here we mean the boundary currents in the variational/Ward
identities. We need them for a *system with waves*, varied
in a passive parameter. Compare ADS `jbelt` (junction recovery),
`demit` (emission recovery), and the high order collar
conservation argument. None of the recovery zones, station
parameters, etc., are needed at this level.

Contract `WardTool`, at the end of the file. For a working WKB
studio and a fine scene with mild sky dependence (`Ward.Valid`),
one gets:

* action and boundary currents with joint width (`Wide`);
* the same grammar transfers, prices (charging for a fixed
  number of derivatives/products), wave premium for the
  strictly restored part, and comparison properties as for
  restored densities;
* the `collar` law: through transaction count 45, the current
  vanishes where the tape is unvaried and the footprint
  guarantee applies. This uses first-order dependence on the
  variation; **either** a varied jet **or** its prefactor can
  be handled with the low-count WKB grammar. In the latter
  case the variation can be brought outside, and the footprint
  of the *mean* suffices;
* the evaluated Ward law in `Actual`. The variation of the
  action is the pairing of the **effective** density with
  the variation of the **slow** metric, plus divergence of
  the current, up to a high error controlled by the price of
  the **restored** density and the truncation. Also, the
  evaluated bare part of the current can be identified with
  the ordinary boundary term of the slow metric, to
  truncation accuracy.

Prices and comparisons can be tested seat by seat (through
all translates along the passive variable). We take a simple
linear wage as hypothesis in the evaluation result, so that
the truncation accuracy is manifest; it can be used even when
an application simultaneously runs with other budgets for
keeping track of coefficients.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc D D.Studio
open scoped Classical ComplexConjugate

namespace Ward

variable [Zoom] {s : Studio} {σ β ρ : Type}

/-! ## Passive variations -/

/-- Translation in one spectator. -/
def shift (i : ρ) (j : Seat β ρ) (t : K) : Seat β ρ :=
  (j.1, j.2 + Pi.single i t)

@[simp] theorem shift_zero (i : ρ) (j : Seat β ρ) : shift i j 0 = j := by
  simp [shift]

theorem shift_add (i : ρ) (j : Seat β ρ) (t u : K) :
    shift i (shift i j t) u = shift i j (t+u) := by
  rw [shift, shift, shift, Pi.single_add]
  exact congrArg (fun a => (j.1,a)) (add_assoc ..)

def dot (i : ρ) (j : Seat β ρ) {A : Type} [Sub A] [SMul K A] [Prices A]
    (f : Seat β ρ → A) : A :=
  difZ (fun t => f (shift i j t)) 0 1

variable (r : s.Scene σ β ρ) (i : ρ) (j : Seat β ρ)

def shifted (u : K) : s.Scene σ β ρ :=
  ⟨fun x => r (shift i x u)⟩

@[simp] theorem shifted_apply (u : K) : shifted r i u j = r (shift i j u) := rfl

/-! ## Action and boundary currents

`lagr` and `theta` below follow `Logic.dens`: same polynomials
and partial jets, same inverse metric and volume constructions.
-/

abbrev Vec := Fin 4 → KC
abbrev VF := K4 → Vec

variable [Finite σ]

open Logic (Scalar Meter point volume pack upper dxMeter)

section General

variable {α : Type} {ι : α → Type}

def dMeter (p : K → Meter σ ι) : Meter σ ι :=
  ⟨fun d z => Matrix.of fun a b => difZ (fun t => p t d z a b) 0 1⟩

/-- Formal Lagrangian. -/
@[no_expose] def lagr (Λ : KC) (g : Meter σ ι) : Series σ (Scalar ι) :=
  ⟨fun d z =>
    EE.lagr (Series.C Λ) (point (volume g) z) (pack (upper g) z)
      (fun k => pack (dxMeter k g) z)
      (fun k l => pack (dxMeter k (dxMeter l g)) z) d⟩

theorem lagr_point (Λ : KC) (g : Meter σ ι) (z) :
    point (lagr Λ g) z =
      EE.lagr (Series.C Λ) (point (volume g) z) (pack (upper g) z)
        (fun k => pack (dxMeter k g) z)
        (fun k l => pack (dxMeter k (dxMeter l g)) z) :=
  by rfl

/-- Formal boundary term. The derivative on the spacetime jet
is written $δ∂g$, rather than $∂δg$. -/
@[no_expose] def theta (p : K → Meter σ ι) (m : Fin 4) : Series σ (Scalar ι) :=
  ⟨fun d z =>
    EE.boundary (point (volume (p 0)) z) (pack (upper (p 0)) z)
      (fun k => pack (dxMeter k (p 0)) z)
      (pack (dMeter p) z)
      (fun k => pack (dMeter (fun t => dxMeter k (p t))) z) m d⟩

theorem theta_point (p : K → Meter σ ι) (m : Fin 4) (z) :
    point (theta p m) z =
      EE.boundary (point (volume (p 0)) z) (pack (upper (p 0)) z)
        (fun k => pack (dxMeter k (p 0)) z)
        (pack (dMeter p) z)
        (fun k => pack (dMeter (fun t => dxMeter k (p t))) z) m :=
  by rfl

variable [Finite α] [LinearOrder α] [∀ a, Finite (ι a)]

def mean (f : Scalar ι) (x : K4) : KC :=
  Clocks.before Set.univ f (0,x)

def current (p : K → Meter σ ι) : Series σ VF :=
  ⟨fun d x m => mean (theta p m d) x⟩

end General

/-- Clock-mean Lagrangian, with waves restored. -/
def act (t : s.Take σ) : Series (s.Tag σ) (K4 → KC) :=
  ⟨fun d => mean (lagr s.Λ t.h d)⟩

/-- Current, with waves restored. -/
def B : Series (s.Tag σ) VF :=
  current (fun u => (r (shift i j u)).h)

/-- Current of the bare metric (different from `Take.bare`, a density). -/
def bare : Series (s.Tag σ) VF :=
  current (fun u => (r (shift i j u)).meter)

/-- Restored correction. -/
def bonus : Series (s.Tag σ) VF :=
  B r i j - bare r i j

theorem bonus_apply (d) : bonus r i j d = B r i j d - bare r i j d := rfl

section
variable {β' ρ' : Type} {r i j} {r' : s.Scene σ β' ρ'} {i' : ρ'} {j' : Seat β' ρ'}
  (h : ∀ t, r (shift i j t) = r' (shift i' j' t))
include h

theorem B_congr : B r i j = B r' i' j' := by
  unfold B
  simp_rw [h]

theorem bare_congr : bare r i j = bare r' i' j' := by
  unfold bare
  simp_rw [h]

theorem bonus_congr : bonus r i j = bonus r' i' j' := by
  rw [bonus, B_congr h, bare_congr h]; rfl

end

/-- Price quote (including the zero degree). -/
def quote (s : Studio) (p : MI (s.Tag σ) → ℝ) (d : MI (s.Tag σ)) : ℝ :=
  (if d = 0 then 0 else p d + s.fee) - 1000*s.w

omit [Finite σ] in
@[simp] theorem quote_zero (s : Studio) (p : MI (s.Tag σ) → ℝ) :
    quote s p 0 = -(1000*s.w) := by simp [quote]

omit [Finite σ] in
theorem quote_of_ne (p : MI (s.Tag σ) → ℝ) {d} (hd : d ≠ 0) :
    quote s p d = p d + s.fee - 1000*s.w := by simp [quote, hd]

/-- Vector transform for orthogonal motions. -/
def pull (e : Rotate.Iso) (f : VF) : VF :=
  fun x => e.mc.transpose.mulVec (f (e.pos x))

variable [Finite ρ]

/-! ## Footprints for a collar -/

section
variable (π : Seat β ρ → Sky) (P : Tape (s.Tag σ) β ρ) (d : MI (s.Tag σ)) (x : K4)

/-- At $x$, all fields on the tape are insensitive to the variation
up through degree $d$. -/
def Cold : Prop :=
  ∀ ⦃e⦄, e ≤ d → ∀ t, ∀ ⦃f⦄, P e f →
    f j.1 (j.2,x) = f (shift i j t).1 ((shift i j t).2,x)

/-- The insensitivity also passes to the WKB grammar, at degrees with
small number of transactions. -/
def Lock : Prop :=
  ∀ ⦃e⦄, e ≤ d → s.count s.txn e ≤ 22 →
    ∀ t, ∃ G, s.Record π P {e' | e' ≤ e} G ∧
      ∀ ⦃f⦄, G.sliced e f → ∀ θ, f j (θ,x) = f (shift i j t) (θ,x)

variable {i j π P d x}

/-- Usual lock acquisition, when the variation keeps the sky fixed. -/
theorem Cold.lock (hc : Cold i j P d x)
    (deck : s.Deck π P) (hd : d.size ≤ s.cap) (frozen : s.Frozen)
    (he : ∀ t, π j = π (shift i j t)) :
    Lock i j π P d x := by
  intro e hed hs t
  obtain ⟨_,hr,hh⟩ := frozen.box deck (s.down_domain.mem hd hed) hs
  exact ⟨_, hr, hh (he t) _ (hc hed t)⟩

end

/-! ## Conclusions at a degree -/

def ShiftPaid (p : MI (s.Tag σ) → ℝ) : Prop :=
  ∀ u, (r (shift i j u)).Paid p

variable (d : MI (s.Tag σ))

structure Wide : Prop where
  act (b) : UniformZ s.w (fun z : Perch ρ => act (r (b,z.1)) d z.2)
  B (i b) : UniformZ s.w (fun z : Perch ρ => B r i (b,z.1) d z.2)
  bare (i b) : UniformZ s.w (fun z : Perch ρ => bare r i (b,z.1) d z.2)
  bonus (i b) : UniformZ s.w (fun z : Perch ρ => bonus r i (b,z.1) d z.2)

structure OnTape (P : Tape (s.Tag σ) β ρ) : Prop where
  B (m) : P d (fun b z => B r i (b,z.1) d z.2 m)
  bare (m) : P d (fun b z => bare r i (b,z.1) d z.2 m)
  bonus (m) : P d (fun b z => bonus r i (b,z.1) d z.2 m)

structure Vanish (x : K4) : Prop where
  B : B r i j d x = 0
  bare : bare r i j d x = 0
  bonus : bonus r i j d x = 0

structure Receipt (p : MI (s.Tag σ) → ℝ) : Prop where
  act : Price (quote s p d) (act (r j) d)
  B : Price (quote s p d) (B r i j d)
  bare : Price (quote s p d) (bare r i j d)
  bonus {v} : s.Premium p v → Price (quote s p d + v) (bonus r i j d)

section
variable {β' ρ' : Type} (r' : s.Scene σ β' ρ') (i' : ρ') (j' : Seat β' ρ')

structure Mirror : Prop where
  act (x) : conj (act (r j) d x) = act (r' j') (s.flip d) x
  B (x m) : conj (B r i j d x m) = B r' i' j' (s.flip d) x m
  bare (x m) : conj (bare r i j d x m) = bare r' i' j' (s.flip d) x m
  bonus (x m) : conj (bonus r i j d x m) = bonus r' i' j' (s.flip d) x m

structure Cov (e : Rotate.Iso) : Prop where
  act (x) : act (r j) d x = act (r' j') d (e.pos x)
  B : B r i j d = pull e (B r' i' j' d)
  bare : bare r i j d = pull e (bare r' i' j' d)
  bonus : bonus r i j d = pull e (bonus r' i' j' d)

structure Diff (p : MI (s.Tag σ) → ℝ) (e : ℝ) : Prop where
  act : Price (quote s p d + e) (act (r j) d - act (r' j') d)
  B : Price (quote s p d + e) (B r i j d - B r' i' j' d)
  bare : Price (quote s p d + e) (bare r i j d - bare r' i' j' d)
  bonus {v} : s.Premium p v → Price (quote s p d + v + e)
    (bonus r i j d - bonus r' i' j' d)

end

/-! ## Actual Ward law -/

def gDot (x : K4) : KM :=
  dot i j (fun k => (r k).g0 x)

def actDot (x : K4) : KC :=
  dot i j (fun k => (act (r k)).eval s.cap x)

def tail (s : Studio) (w : ℝ) : ℝ := w * (s.cap + 1)

structure Actual (w : ℝ) : Prop where
  bare (i : ρ) (j : Seat β ρ) : Price (tail s w) ((bare r i j).eval s.cap -
    EE.Spot.boundary (Raw.vol (r j).g0) (r j).g0 (gDot r i j))
  ward {v} (hv : s.Premium (fun d : MI (s.Tag σ) => w * d.size) v)
      (i : ρ) (j : Seat β ρ) {x p} (he : ∀ θ, Price p ((r j).E (θ,x))) :
    Price (min (tail s w) (p + w + v))
      (actDot r i j x - EE.pair ((r j).F x) (gDot r i j x)
        - EE.Spot.div ((B r i j).eval s.cap) x)

end Ward

namespace Ward

/-! ## Contract -/

variable [Zoom] {s : Studio} {σ β ρ : Type} [Finite σ] [Finite ρ] (r : s.Scene σ β ρ)

/-- Comparisons between scenes. -/
structure Compare {β' ρ' : Type} (r' : s.Scene σ β' ρ') : Prop where
  mirror {i j i' j' d} :
    (∀ u, (r (shift i j u)).Pair (r' (shift i' j' u))) →
    d.size ≤ s.cap → Mirror r i j d r' i' j'
  cov {i j i' j' e d} :
    (∀ u, s.Sync (r (shift i j u)).sky (r' (shift i' j' u)).sky e) →
    (∀ u, (r (shift i j u)).Cov (r' (shift i' j' u)) e) →
    (∀ u, s.Symm (r' (shift i' j' u)).g) →
    d.size ≤ s.cap → Cov r i j d r' i' j' e
  lip {i j i' j' p e d} :
    ShiftPaid r i j p → ShiftPaid r' i' j' p →
    (∀ u, (r (shift i j u)).Shift (r' (shift i' j' u)) p e) →
    d.size ≤ s.cap → Diff r i j d r' i' j' p e

structure Valid : Prop where
  works : s.Works
  fine : r.Fine
  mild : Mild (fun j => (r j).sky)

variable {r} in
theorem Valid.of_script (ws : s.Works) {π P}
    (deck : s.Deck π P) (hr : r.Script π P) : Valid r where
  works := ws
  fine := hr.fine
  mild := by rw [funext hr.sky]; exact deck.mild

open Filter

/-- Ward laws for a valid scene. -/
structure Law : Prop where
  wide {d} : d.size ≤ s.cap → Wide r d
  price {i j p} : ShiftPaid r i j p → ∀ {d}, d.size ≤ s.cap → Receipt r i j d p
  compare {β' ρ' : Type} [Finite ρ'] {r' : s.Scene σ β' ρ'} : Valid r' → Compare r r'
  constant {i j} : (∀ t, r (shift i j t) = r j) → ∀ d x, Vanish r i j d x
  no_restore {i j d x} (hd : d.size ≤ s.cap)
      (eq : ∀ t, ∀ ⦃e⦄, e ≤ d → ∀ θ,
        freeze ((r (shift i j t)).h e) θ =ᶠ[Cal.hood x] (r (shift i j t)).g e) :
    bonus r i j d x = 0
  no_wave {d} : d.size ≤ s.cap → s.count s.wave d = 0 → ∀ i j, bonus r i j d = 0
  tape_act {π P} : s.Recordable → s.Deck π P → r.Script π P →
    ∀ {d}, d ∈ s.thin σ → P d (fun b z => act (r (b,z.1)) d z.2)
  tape {π P i} : s.Recordable → s.Deck π P → (∀ u, (shifted r i u).Script π P) →
    ∀ {d}, d ∈ s.thin σ → OnTape r i d P
  collar {π P} : s.Recordable → s.Deck π P → r.Script π P →
    ∀ {i j d x}, d ∈ s.thin σ → s.count s.txn d ≤ 45 →
    Cold i j P d x → Lock i j π P d x → Vanish r i j d x
  actual {w : ℝ} : 0 ≤ w → (∀ j, s.Symm (r j).g) →
    (∀ j, (r j).Paid (fun d => w * d.size)) → Actual r w

end Ward

/-- Ward law on all valid scenes. -/
class WardTool : Prop where
  law [Zoom] {s : Studio} {σ β ρ : Type} [Finite σ] [Finite ρ] {r : s.Scene σ β ρ} :
    Ward.Valid r → Ward.Law r

namespace Ward.Valid
export WardTool (law)
end Ward.Valid

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J
