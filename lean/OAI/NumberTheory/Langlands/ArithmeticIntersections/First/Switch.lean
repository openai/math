module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Script
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Machine
public import OAI.NumberTheory.Langlands.Screen
public import OAI.NumberTheory.Langlands.RealizationPalette
public import OAI.NumberTheory.Langlands.AR.Room.Prism

/-!
# Switching from a pure prime-power tape

For the purpose of the local deformations we expose the operation on
arbitrary (valid) shells and compatibility with actual strips.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First

open EN OrdFrame Digit Lab

variable {o : OrdFrame} {T : PlaceTower} {B : Base}

/-- A register at the port of a pairing. Each sector has a room and a
way of marking first scores by local sky states. -/
structure Frame (M : Machine o T) (N : Sky o.kit B.R) (k : ℕ) (m : o.Axes) (W : o.Width) where
  room (v : FinPlace (T.K k)) :
    (M.ar k).Room (M.shift k) v (tape (T.K k) m W)
  mark (v : FinPlace (T.K k)) (f : Score (M.Slab (T.K k) m W)) :
    State (N.loc ((B.pal _).place v)) (vecLab (T.K k) m W).lab

variable {M : Machine o T} {N : Sky o.kit B.R} {k : ℕ} {m : o.Axes} {W : o.Width}
  {C : GField → ℝ}

variable (S : Sky.Screen B N (narrow o T C))
  (F : Frame M N k m W)
  (p : Nat.Primes) (D : o.Width)

local notation "Dlab" => ALab.lab (vecLab (T.K k) m D)
local notation "Xlab" => ALab.lab (vecLab (T.K k) m W)
local notation "Sh" => OShell p (vec (T.K k) m D)
local notation "Geom" => o.digit p (vecRep (T.K k) m D)
local notation "Sector" => AbovePrime (T.K k) p

structure Switch where
  -- A single gate (with zero padding).
  state : Sh → State (N.loc (B.prime p)) Xlab
  σ : Gate ((Dlab).prod Xlab) ((Xlab).prod Dlab)
  padded {x} : (Geom).valid x →
    push σ (S.sample (p := p) ⟨vecRep (T.K k) m D,x⟩ ⊗ₑ 0) = state x ⊗ₑ 0
  state_std : state (Geom).std = 0
  reg {x} : (Geom).valid x → N.reg (state x)
  eval (e : (B.prime p).Eval) {x y} : (Geom).valid x → (Geom).valid y →
    dist (N.eval e (state x)) (N.eval e (state y)) ^ 2 = (Geom).dSq x y

  -- Sectorwise interpretation in first tape rooms.
  pull (v : Sector) : Sh → F.room v.1
  pull_std (v) : pull v (Geom).std = 0
  pull_mono (v) {x y} : (Geom).valid x → (Geom).valid y → (Geom).gap x y = 0 →
    pull v y ≤ pull v x
  pull_inf (v) {x y} : (Geom).valid x → (Geom).valid y →
    pull v (x ⊓ y) = pull v x ⊔ pull v y
  pull_dist (v) {x y} : (Geom).valid x → (Geom).valid y →
    d₂ (pull v x) (pull v y)^2 = (Geom).dSq x y
  rectangle (v : Sector) {f : Profile (T.K k).G} {t H : ℝ} :
    f.Step → 0 ≤ t → f.mass + t ≤ W.w → 0 ≤ H →
    Precise D (slotIdeal (through T le_rfl v) f (ticks p t) H) →
      (Geom).valid (slotV (through T le_rfl v) m D f (ticks p t) H) ∧
      pull v (slotV (through T le_rfl v) m D f (ticks p t) H) =
        (F.room v.1).prism.strip 0 H (M.slot _ m W f ⊔ M.index _ m W (Finsupp.single p t))

  -- Sectorwise recognition of a marked state.
  marked (v : Sector) {x f} :
    (Geom).valid x → Score.Bounded f → 0 ≤ f →
    pull v x = (F.room v.1).prism.send f →
      N.res _ (state x) = F.mark v.1 f

def Frame.Switches : Prop :=
  ∀ (p : Nat.Primes) (D : o.Width), D.Pure p → D.w = W.w → Nonempty (Switch S F p D)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.First
