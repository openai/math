module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mixed
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Bath
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Rail
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Spin
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PureWire.Duration
import OAI.NumberTheory.Langlands.WireSys.WireLevel
import OAI.NumberTheory.Langlands.WireSys.Orthogonal

/-!
# Binary recovery step

We need a screen carrying two independent embeddings which satisfy
interchange. We send both along a channel; within-side identities
of flags are preserved, as is the mixed interchange on four-generator
cones by quietness.
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

open Elim

variable {I : Type} {c : Clock I} {O : Arith}
  {s : Screen O} {k d : Hub O} {F : Frame c O.B} {h : F.Ground}
  {n : ℕ}

private theorem mass (c : Clock I) (a : Star n) : (a.wire c).mass = 1 := by
  induction a with
  | skip _ ih => exact ih
  | one _ => exact c.mass_bit
  | cons _ _ ih => simp [Star.wire, ih]

namespace Rail

variable {P : Bases s} {T : Channel s P d} {r t : Rail h T k}
  (it : Interchange h r.i t.i)

local notation "G" => F.field k
local notation "H" => F.field d
local notation "v" => h.field k
local notation "w" => h.field d

include it

private theorem test (p : Kite c)
    {x : (G).Flag p.X} {x'} {y : (G).Flag p.Y} {y'}
    (hx : r.On x x') (hy : t.On y y') :
    p.Test w x' y' := by
  let f a b := r.i.pushF (p.left v x a) + t.i.pushF (p.right v y b)
  let g a b := p.left w x' a + p.right w y' b
  have q a b : s.W.Quiet (f a b) := it.quiet p x y hx.center hy.center a b
  have lead a b : T.leads (f a b) (g a b) :=
    T.add (hx.left p a).leads (hy.right p b).leads (q a b)
  intro a b a' b'
  change g a b + g a' b' = g (a+a') (b+b')
  have eq : f a b + f a' b' = f (a+a') (b+b') := by
    simp only [f, Kite.left_add, Kite.right_add, r.i.pushF_add, t.i.pushF_add]
    exact it p x x y y a a' b b'
  exact T.unique (T.add (lead ..) (lead ..) (eq.symm ▸ q _ _)) (eq.symm ▸ lead ..)

private theorem cons {x : (G).Flag c.bit}
    {y : Fin n → (G).Flag c.bit} (z : Fin (n+1) → (H).Flag c.bit)
    (hx : r.On x (z 0)) (hy : ∀ i, t.On (y i) (z i.succ))
    (m : MotionLaw (v).toLaw y) :
    MotionLaw (w).toLaw z := by
  have law : MotionLaw (w).toLaw (z ∘ Fin.succ) := motionLaw hy m
  intro a
  cases a with
  | skip b => exact law b
  | one a => exact motion_scale _ _ _ a.coe_nonneg
  | cons a b =>
    let p : Kite c := ⟨_,_,_,Control.add c,b.gate c,c.mass_bit,c.mass_bit,mass c b⟩
    exact (p.movement w _ _ (test it p (hx.scale a.coe_nonneg)
      (star (f' := z ∘ Fin.succ) hy b))).trans
        (congrArg₂ (· + ·) (motion_scale _ _ _ a.coe_nonneg) (law b))

private theorem recover (p : HasRecovery (F.stage k) (n+1)) :
    HasRecovery (F.stage d) (n+2) := by
  obtain ⟨_,x,rec',clr⟩ := p
  choose y yg yc hy using fun i => t.transport (rec'.gaussian i) (clr i)
  obtain ⟨b,bg,bc,hb⟩ := r.transport (rec'.gaussian 0) (clr 0)
  let z : Fin (n+2) → Assignment H := Fin.cons b y
  refine ⟨h.stage d, z, recovered_of_motion w ?_ (cons it _ hb ?_ rec'.motionLaw), ?_⟩
  · intro i; cases i using Fin.cases
    · exact bg
    · simpa [z] using yg _
  · intro i; simpa [z] using hy i
  · intro i; cases i using Fin.cases
    · exact bc
    · simpa [z] using yc _

end Rail

public structure Twin (h : F.Ground) (k : Hub O) (s : Screen O) where
  i : k.wire.Emb s.W
  j : k.wire.Emb s.W
  litL {A} {p : k.wire.pred A} : k.Light p → s.Lit (i p)
  litR {A} {p : k.wire.pred A} : k.Light p → s.Lit (j p)
  indep {A B} (p : k.wire.pred A) (q : k.wire.pred B) :
    s.W.discrepancy (i p) (j q) = 0
  interchange : Interchange h i j

namespace Twin

variable (t : Twin h k s)

private inductive Seed : ∀ {A}, s.W.pred A → Prop
  | L {A} {p : k.wire.pred A} : Smooth A → k.Light p → Seed (t.i p)
  | R {A} {p : k.wire.pred A} : Smooth A → k.Light p → Seed (t.j p)

private theorem valid : Valid (Seed t) where
  smooth := by intro _ _ hp; cases hp <;> assumption
  lit := by
    intro _ _ hp
    cases hp with
    | L _ p => exact t.litL p
    | R _ p => exact t.litR p
  flat := by
    intro _ _ hp
    cases hp with
    | L => exact t.i.semiflat _
    | R => exact t.j.semiflat _
  independent := by
    intro _ _ _ _ hp hq
    cases hp <;> cases hq
    · rw [t.i.discrepancy_app]
      exact k.wire.independent_iff_discrepancy.mp inferInstance _ _
    · exact t.indep ..
    · rw [s.W.discrepancy_comm, t.indep]
    · rw [t.j.discrepancy_app]
      exact k.wire.independent_iff_discrepancy.mp inferInstance _ _

include t in
public theorem proceeds {Z : Zone O} (channels : Channels Z)
    (hs : Z s.toHub) (p : HasRecovery (F.stage k) (n+1)) :
    Proceeds Z F (n+2) := by
  obtain ⟨d,showing,⟨T⟩⟩ := channels hs t.valid
  let r : Rail h T k := ⟨t.i,Seed.L⟩
  let u : Rail h T k := ⟨t.j,Seed.R⟩
  exact ⟨d,showing,Rail.recover (r := r) (t := u) t.interchange p⟩

end Twin
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements
