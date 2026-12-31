module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.LagAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Coil
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.ScenePath

/-!
# Short multiplexing: output interface

The bases used on different intervals need not agree. We assume,
however, that each row separately can be taken as a row of some
Galois-permuted Lines data.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

open Digit LatticeModifications FieldSetup Matrix.GeneralLinearGroup


structure FilmStrip (ι : Type) [Fintype ι] [DecidableEq ι] (E : GField) where
  Λ : Period ι
  lo : ℝ
  hi : ℝ
  lines : ℝ → ι → Lines ι E
  C : ℝ → GL ι E
  power : ℝ → ι → ℕ

namespace FilmStrip
variable {ι : Type} [Fintype ι] [DecidableEq ι] {E : GField} (F : FilmStrip ι E)

def strip : Set ℝ := Set.Ioc F.lo F.hi

structure Valid : Prop where
  lines_step : StepOn F.lines F.strip
  C_step : StepOn F.C F.strip
  power_step : StepOn F.power F.strip
  row (u) : u ∈ F.strip → ∀ i j, F.C u i j = (F.lines u i).coeff i j

variable {P : PlaceTower} {p : Nat.Primes} {v : AbovePrime E p}

structure Good (v : AbovePrime E p) : Prop where
  unram : v.val.ramIdx ℚ = 1
  lat : Period.lat (F.Λ.fin p.val) = Period.lat 1
  span : F.hi ≤ F.lo + logP p.val
  C (u) : u ∈ F.strip → Same (map (algebraMap _ v.val.Comp) (F.C u)) 1
  lines (u) : u ∈ F.strip → ∀ i, Same ((F.lines u i).loc v) 1

open Classical in
def frame (l : P.Lens E v) (u : ℝ) : Fr p.val ι :=
  if u ∈ F.strip then
    (map l.fr.toRingHom (map (algebraMap _ _) (F.C u)))⁻¹ *
      gdiag (fun i => (Coil.beta p).z ^ F.power u i)
  else 1

def path (l : P.Lens E v) (u : ℝ) : Fr p.val ι :=
  let n := after p.val F.lo u
  Coil.twist p n (F.frame l (u + n * logP p.val))

end FilmStrip

open EN ArithmeticIntersections Meters Compression

structure FilmAPI (B : Base) (N : Sky finiteKit B.R) (E : GField)
    (P : PlaceTower) (mtr : Meter B N) (hor : Region N) (w : ℝ) : Prop where
  response {ι : Type} [Fintype ι] [DecidableEq ι] {M : Lab finiteKit}
      {F : FilmStrip ι E} (hf : F.Valid) {m : Msg ι Unit M} (hm : m.Valid) :
    ∃ x : State N.gen M, hor _ x ∧
      ∀ {p : Nat.Primes} {v : AbovePrime E p} (l : P.Lens E v), F.Good v →
      ∀ {R ε H : ℝ}, Netting F.Λ (F.path l) R → m.Peels R ε H → 0 ≤ ε →
      ∀ {ω : (B.prime p).Eval}, B.sector p ω E.toLField = v.val →
      ∀ {t δ : ℝ}, 0 ≤ t → 0 ≤ δ →
      ∀ env : Traj.Env p ι, env.Λ = F.Λ →
        Fr.Bounds env.g env.b (F.path l) t →
        cost m env.dest t (env.point (mtr p ω) (F.path l) t) ≤ δ * t * w →
          dist (N.fiberSun ω (dilate t x)) (played (mtr p ω) m F.Λ (F.path l) t)
            ≤ leeway ι M ε δ * t * √w

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse
