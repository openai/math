module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Twins
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Rushes.Rush

/-!
# Responses with twirled aliases

Paired strengthening. In addition to the conclusions of `LagAPI` and
`RushAPI`, activation at virtual sector `v` is obtained at the
compatible actual sector `u`, by possibly changing the state to a
twin. Twin independent of the test (sectors, duration etc.)!
Not asserting a lag echo estimate etc. for the twins.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

open EN ArithmeticIntersections Meters LatticeModifications Compression

def Compatible (P : PlaceTower) {E : GField} {p : Nat.Primes} (σ : Gal(E/ℚ))
    (u v : AbovePrime E p) : Prop :=
  ∀ a, P.cast E v a = P.cast E u (σ⁻¹ a)

def Activated {B : Base} {N : Sky finiteKit B.R} (mtr : Meter B N) (w : ℝ)
    {ι : Type} [Fintype ι] [DecidableEq ι] {M : Lab finiteKit}
    (m : Msg ι Unit M) (x : State N.gen M) (Λ : Period ι)
    {E : GField} {p : Nat.Primes} (u : AbovePrime E p) (path : ℝ → Fr p.val ι) : Prop :=
  ∀ {R ε H : ℝ}, Netting Λ path R → m.Peels R ε H → 0 ≤ ε →
  ∀ {ω : (B.prime p).Eval}, B.sector p ω E.toLField = u.val →
    ∀ {t δ : ℝ}, 0 ≤ t → 0 ≤ δ →
    ∀ env : Traj.Env p ι, env.Λ = Λ →
      Fr.Bounds env.g env.b path t →
        cost m env.dest t (env.point (mtr p ω) path t) ≤ δ * t * w →
          dist (N.fiberSun ω (dilate t x)) (played (mtr p ω) m Λ path t)
            ≤ leeway ι M ε δ * t * √w

structure Parallax (B : Base) (N : Sky finiteKit B.R) (E : GField)
    (P : PlaceTower) (mtr : Meter B N) (hor : Region N) (w : ℝ)
    (twin : Gal(E/ℚ) → Duple N.gen) : Prop where
  lag {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] {M : Lab finiteKit}
      {F : Set (Scene ι E κ)} (hf : Fleet F) {m : Msg ι Unit M} (hm : m.Valid) :
    ∃ x, Response N E P mtr hor w F m x ∧
      ∀ s ∈ F, ∀ σ, ∃ y, hor _ y ∧ twin σ _ (x s) y ∧
        ∀ {p : Nat.Primes} {u v : AbovePrime E p}, Compatible P σ u v → s.Good v →
          Activated mtr w m y s.Λ u (s.path P v)
  rush {ι : Type} [Fintype ι] [DecidableEq ι] {M : Lab finiteKit}
      {F : Celluloid ι E} (hf : F.Valid) {m : Msg ι Unit M} (hm : m.Valid) :
    ∃ x : Gal(E/ℚ) → State N.gen M,
      ∀ σ, hor _ (x σ) ∧ twin σ _ (x 1) (x σ) ∧
        ∀ {p : Nat.Primes} {u v : AbovePrime E p}, Compatible P σ u v → F.Good v →
          ∀ l : P.Lens E v, Activated mtr w m (x σ) F.Λ u (F.path l)

open Arith

class Reprise : Prop where
  produce [HaveSun] {B : Base} [B.Valid] {T : PlaceTower} {s : Mixed.Spindle B.R}
      {d : Mixed.Flow B s} {N : Sky finiteKit B.R} {G : GLift N}
      {M : Sky.Screen B N (Physical.script T)} :
      s.Valid B.pal Set.univ 1 → d.Good T → G.Good →
      ∀ {w}, 0 < w → M.Valid Set.univ Physical.rate w →
        Marking.Joint (d.marking T ⊔ M.mark G Physical.stencil) →
          ∀ E, (∃ n, E = T.K n) →
            ∀ {hor : Region N}, Horizontal B N E hor →
              ∀ {twin}, Twins B N E twin →
                Parallax B N E T (meter M) hor w twin

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse
