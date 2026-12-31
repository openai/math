module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Master.Request
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthProfile
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Master.Disc
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Gate.ScatterGain
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHigher

/-!
# Central blueprint contract

We specify exactly how we will use the pre-tuning design. A `Machine`
comes with central return and supply operators. `Reliable` asks:
* layout build;
* the operators are regular; their outputs can be derived using
  actual gates of this layout according to central row rules, with
  the indicated delays;
* at the chosen seed the return is infinitesimally close to fixing
  the seed and kills Schwartz first variations up to infinitesimals;
  moreover its linearization has a smoothing property. These
  statements are robust in a sense made precise below.

No tuning or post-tuning data. The layout will be taken from an epsilon
choice satisfying this contract.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Master

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ep (K)
open scoped Accelerate FastAdditive

/-- Positive-frequency TT amplitude. -/
abbrev Signal := X 3 → Amp

/-- Bank space, used at cut sockets. -/
abbrev Sheet := Socket → Signal

def Pure (f : Signal) := ∀ y, f y .neg = 0
def PureAll (x : Sheet) := ∀ s, Pure (x s)

/-- Weight. -/
def wgt {E : Type} [Norm E] (n : ℕ) (x : E) : ℝ := (1 + ‖x‖)^n

theorem wgt_pos {E : Type} [NormedAddCommGroup E] (n : ℕ) (x : E) : 0 < wgt n x :=
  pow_pos (by positivity) _

/-- Weighted Cᵐ discs. -/
def Xm (m : ℕ) : Disc Signal where
  le f a := 0 ≤ a ∧ (∀ y, CAt m f y) ∧
    ∀ y w, w.length ≤ m → wgt (4+m) y * ‖pds w f y‖ ≤ a
  zero := by
    refine ⟨le_rfl, fun _ => contDiffAt_const, fun y w _ => ?_⟩
    change _ * ‖pds w (fun _ => (0 : Amp)) y‖ ≤ 0
    rw [pds_zero, norm_zero, mul_zero]
  nonneg h := h.1
  mono h h' := ⟨h.1.trans h', h.2.1, fun y w hw => (h.2.2 y w hw).trans h'⟩
  add := by
    rintro f g a b ⟨ha, hf, hf'⟩ ⟨hb, hg, hg'⟩
    refine ⟨add_nonneg ha hb, fun y => (hf y).add (hg y), fun y w hw => ?_⟩
    have hwn : (w.length : ℕ∞) ≤ m := by exact_mod_cast hw
    change _ * ‖pds w (fun z => f z + g z) y‖ ≤ _
    rw [pds_add w ((hf y).lower hwn) ((hg y).lower hwn)]
    apply le_trans (mul_le_mul_of_nonneg_left (norm_add_le ..) (wgt_pos ..).le)
    rw [mul_add]
    exact add_le_add (hf' y w hw) (hg' y w hw)
  smul := by
    rintro f a ⟨ha, hf, hf'⟩ c
    let L := c • ContinuousLinearMap.id ℝ Amp
    refine ⟨mul_nonneg (abs_nonneg _) ha, fun y => (hf y).clm L, fun y w hw => ?_⟩
    change _ * ‖pds w (fun z => L (f z)) y‖ ≤ _
    rw [pds_clm L w ((hf y).lower (by exact_mod_cast hw))]
    change _ * ‖c • pds w f y‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hf' y w hw) (abs_nonneg _)

abbrev Xall (m : ℕ) : Disc Sheet := (Xm m).pi _

/-- Limited for all Schwartz seminorms; equivalently limited in Xₘ
for all m (`Norm`). -/
def Schwartz (f : ℋ Signal) := ordinary.Rapid f 1
def SchwartzAll (x : ℋ Sheet) := ∀ s : ℋ Socket, Schwartz (x s)

/-- Equal in the limit at limited labels. -/
def Agrees (f g : ℋ Signal) :=
  ∀ y : ℋ (X 3), ordinary.Dom y 1 → Cv (f y - g y) 0

def AgreesAll (x y : ℋ Sheet) := ∀ s : ℋ Socket, Agrees (x s) (y s)

/-- Central machine. Both operators (`loop` for the return, `send`
for the final output) take fundamental TT amplitudes at cut sockets.
Their outputs are also fundamental TT amplitudes; `loop` outputs to
all cut sockets simultaneously. Delays measured in epochs. -/
structure Machine where
  board : Layout
  seed : Sheet
  loop : Op Sheet Sheet
  send : Op Sheet Signal
  lag : ℤ
  sendLag : ℤ

instance : Inhabited Machine :=
  ⟨⟨0, 0, .linear 0, .linear 0, 0, 0⟩⟩

variable [Epoch]

/-- Keys for this outgoing wire. -/
def keys (g : Gate) (b : Addr) : Finset Addr :=
  g.recipe.keys.filter fun k => (g.recipe.row k).out = b

/-- Central step through receipt. -/
def applyStep [Cur] (g : Gate) (b : Addr) (u : Addr → Signal) : Signal :=
  ∑ k ∈ keys g b, g.gain k • g.central k u

/-- Extra licence for central steps that we actually need in the loop. -/
structure Rated (g : ℋ Gate) (b : ℋ Addr) : Prop where
  step {d : ℝ} (hd : 0 ≤ d) (u : ℋ (Addr → Signal))
      (h : ∀ i : ℋ Addr, Ev (i ∈ g.ins) → K.Rapid d 0 (u i)) :
    K.Rapid d 0 (applyStep g b u)
  gain (k : ℋ Addr) (_ : Ev (k ∈ keys g b)) : K.Bd 0 (g.gain k)
  price : Ev (∀ a ∈ g.ins,
    (g.sends b).price / 3 + Ep.b / 10 ≤ (g.consumes a).price)

/-- A derivation that the cut inputs `x` (at a common epoch)
give this signal at this lag. -/
inductive Emits (l : ℋ Layout) (x : ℋ Sheet) : ℋ Socket → ℋ ℤ → ℋ Signal → Prop where
  | gate (g : ℋ Gate) (b : ℋ Addr) (i : ℋ ℤ) (u : ℋ (Addr → Signal))
      (mem : Ev (g ∈ l))
      (link : Ev (b ∈ g.links))
      (rated : Rated g b)
      (cut : ∀ a : ℋ Addr, Ev (a ∈ g.ins ∧ (g.consumes a).cut) →
        Ev (i = 0 ∧ u a = x (g.consumes a)))
      (join : ∀ a : ℋ Addr, Ev (a ∈ g.ins ∧ (g.consumes a).cut = false) →
        Emits @l @x (g.consumes a) i (u a)) :
      Emits @l @x (g.sends b) (i + g.shift b) (applyStep g b u)
  | congr {s s' : ℋ Socket} {i i' : ℋ ℤ} {f f' : ℋ Signal}
      (h : Emits @l @x s i f) (eq : Ev (s = s' ∧ i = i' ∧ f = f')) :
      Emits @l @x s' i' f'

/-- Active slots of the return. -/
def Active (l : Layout) (s : Socket) := s ∈ l.gives ∧ s.cut ∧ s.zone = .bank

/-- Central master bank specification. -/
structure Reliable (r : ℋ Addr) (s : ℋ Socket) (target : ℋ (X 3 → ℂ)) (m : ℋ Machine) :
    Prop where
  build : Build .bank r 0 {s} depth m.board
  returns (x : ℋ Sheet) (_ : (Xall 0).O x 1) (s' : ℋ Socket)
      (_ : Ev (Active m.board s')) : Emits m.board x s' m.lag (m.loop.f x s')
  sends (x : ℋ Sheet) (_ : (Xall 0).O x 1) : Emits m.board x s m.sendLag (m.send.f x)
  off : Ev (∀ s', ¬ Active m.board s' → ∀ x, m.loop.f x s' = 0)
  lag : Ev (0 ≤ m.lag)

  loop_reg (j : ℕ) : Op.Regular (Xall j) (Xall j) m.loop
  send_reg (j : ℕ) : Op.Regular (Xall j) (Xm j) m.send
  loop_pure : Ev (∀ x, PureAll x →
    PureAll (m.loop.f x) ∧ ∀ v, PureAll v → PureAll (m.loop.d x v))
  send_pure : Ev (∀ x, PureAll x → Pure (m.send.f x))
  seed : SchwartzAll m.seed
  seed_pure : Ev (PureAll m.seed)

  reset : AgreesAll (m.loop.f m.seed) m.seed
  aim (y : ℋ (X 3)) (_ : ordinary.Dom y 1) :
    Cv (m.send.f m.seed y .pos - target y) 0
  kills (x v : ℋ Sheet) (_ : SchwartzAll x) (_ : AgreesAll x m.seed)
      (_ : SchwartzAll v) : AgreesAll (m.loop.d x v) 0
  smooth (x v : ℋ Sheet) (_ : SchwartzAll x) (_ : (Xall 0).O v 1) :
    SchwartzAll (m.loop.d x v)

abbrev Blueprint := Addr → Socket → (X 3 → ℂ) → Machine

def Builds (M : ℋ Blueprint) : Prop :=
  ∀ (r : ℋ Addr) (s : ℋ Socket) (t : ℋ (X 3 → ℂ)), Valid s t → Reliable r s t (M r s t)

def selected : ℋ Blueprint := @Classical.epsilon (ℋ Blueprint) _ Builds

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Master
