module
public import OAI.NumberTheory.BSD.RADCOM.C14.Drum.External
public import OAI.NumberTheory.BSD.RADCOM.C14.Drum.Lifting

/-! # Tape comparison, service signature -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C14.Drum
open Sheet Coh Filter

/-- Round up to a multiple of `d`. -/
def rises (d t : ℝ) : ℝ := ⌈t/d⌉ * d

/-- Scores relative to `a`, rounded down to multiples of `d`. -/
def grain {α : Type*} (F : ℝ → α) (d a : ℝ) : ℝ → α :=
  fun t => F (a + rises d t)

variable {W : Coh} [W.Here] (D : Drum W)

/-- Probe with large added score `N`. -/
def beam (F : ℝ → Thread W) (d N : ℝ) : W.G.Back.Cut :=
  D.tape.last d N (D.early (bump F N) N)

def ray (F : ℝ → Thread W) (d a : ℝ) : W.G.Back.Cut :=
  Classical.epsilon fun X => ∀ᶠ N in atTop, D.beam (grain F d a) d N = X

/-- Tape comparison, λ. -/
def wave (F : ℝ → Thread W) (d : ℝ) : W.G.Back.NFlag :=
  (W.H (D.T d)).flag (D.ray F d)

/-- Compare along a register arrow. -/
def Sends (F G : ℝ → Thread W) (k : W.C.Back.Arr) : Prop :=
  ∀ s B w, ((W.H (D.S B w)).id * W.Harr k).map (F s B w) ≤ G s B w

structure WaveProps (d : ℝ) : Prop where
  test {F} : D.Song F → W.TestF (D.T d) (D.wave F d)
  mean {F} : D.Song F → (D.wave F d).mean = D.mean F
  mono {F G} : D.Song F → D.Song G → F ≤ G → D.wave F d ≤ D.wave G d
  shift {F} : D.Song F → ∀ c, D.wave (bump F c) d = (D.wave F d).shift c
  nn {F} : D.Bright F → (D.wave F d).cut 0 = (W.H (D.T d)).full
  flood {F} : D.Bright F → D.Flood F d (D.wave F d)
  cylinder {F} : D.Song F → ∀ {A}, W.Register A →
    (D.extend A).wave (cyl F A) d = (D.wave F d).rr (W.H A)
  natural {A B F G k} : W.Register A → W.Register B →
    k :ₒ A.back ⟶ B.back →
    (D.extend A).Song F → (D.extend B).Song G → D.Sends F G k →
    ∀ s, ((W.H (D.T d)).id * W.Harr k).map (((D.extend A).wave F d).cut s) ≤
      ((D.extend B).wave G d).cut s

class TapeComparison : Prop where
  props {W : Coh} [W.Here] {D : Drum W} (h : D.Good) {d} (hd : 0 < d) : D.WaveProps d

theorem Good.optic [TapeComparison] {D : Drum W} (h : D.Good) {d} (hd : 0 < d) :
    D.WaveProps d :=
  TapeComparison.props h hd

end OAI.NumberTheory.BSD.RADCOM.C14.Drum
