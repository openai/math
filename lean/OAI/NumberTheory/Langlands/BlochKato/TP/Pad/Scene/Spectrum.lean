module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Pad.Scene

/-!
# Transfer the spectrum
-/

@[expose] public section
noncomputable section

open Filter
open scoped Topology
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Pad

variable {P : Type} [AddCommGroup P] [Lattice P] [Module ℝ P]

namespace Scene
variable {A : Chart P} {w : Widths} {l : Script P} (S : Scene A w l)

def c (a : ℝ) (x : S.R) : S.R := S.T.map (fun i => (S.X i).B.cut a) x

theorem rep_c (a : ℝ) (x : S.R) :
    ∀ᶠ ω in S.T.env, S.rep (S.c a x) ω = (S.src ω).B.cut a (S.rep x ω) :=
  S.T.rep_map (Eventually.of_forall fun i => (S.X i).B.equiv_cut _ a) x

def ch (a : ℝ) : S.R →+ S.R where
  toFun := S.c a
  map_zero' := S.eq (by
    filter_upwards [S.rep_c a 0, S.zero] with _ h e
    rw [h, e, map_zero])
  map_add' x y := S.eq (by
    filter_upwards [S.rep_c a x, S.rep_c a y, S.rep_c a (x+y),
      S.add x y, S.add (S.c a x) (S.c a y)] with _ hx hy h h' e
    rw [h, h', map_add, e, hx, hy])

theorem rep_ch (a : ℝ) (x : S.R) :
    ∀ᶠ ω in S.T.env, S.rep (S.ch a x) ω = (S.src ω).B.cut a (S.rep x ω) :=
  S.rep_c a x

def spectrum : Spectrum S.R where
  cut := S.ch
  cut_nonpos {a} ha x := S.eq (by
    filter_upwards [S.rep_ch a x, S.zero] with _ h e
    rw [h, Spectrum.cut_nonpos _ ha, e])
  cut_cut a b x := S.eq (by
    filter_upwards [S.rep_ch b x, S.rep_ch a (S.ch b x), S.rep_ch (min a b) x] with _ h e f
    rw [e, h, Spectrum.cut_cut, f])
  cut_one {a} ha := S.eq (by
    filter_upwards [S.rep_ch a 1, S.one] with _ h e
    rw [h, e, Spectrum.cut_one _ ha])
  mul_below_pos {a b x y} ha hb hx hy := S.eq (by
    filter_upwards [S.rep_ch a x, S.rep_ch b y, S.rep_ch (a+b) (x*y), S.mul x y]
      with ω h1 h2 h3 h4
    rw [h3, h4]
    rw [hx] at h1
    rw [hy] at h2
    exact Spectrum.mul_below_pos _ ha hb h1.symm h2.symm)
  mul_above_nonneg {a b x y} ha hb hx hy := S.eq (by
    filter_upwards [S.rep_ch a x, S.rep_ch b y, S.rep_ch (a+b) (x*y), S.mul x y, S.zero]
      with ω h1 h2 h3 h4 h5
    rw [h3, h4, h5]
    rw [hx, h5] at h1
    rw [hy, h5] at h2
    exact Spectrum.mul_above_nonneg _ ha hb h1.symm h2.symm)

theorem cut (a : ℝ) (x : S.R) :
    ∀ᶠ ω in S.T.env, S.rep (S.spectrum.cut a x) ω = (S.src ω).B.cut a (S.rep x ω) :=
  S.rep_ch a x

instance : S.spectrum.Resonates S.E where
  equiv_one := S.T.smul_one S.input
  equiv_mul := S.T.smul_mul S.input
  equiv_cut a := S.T.equivar_map (Eventually.of_forall fun i => (S.X i).B.equiv_cut _ a)

theorem slice (I : Band) (x : S.R) :
    ∀ᶠ ω in S.T.env, S.rep (S.spectrum.slice I x) ω = (S.src ω).B.slice I (S.rep x ω) := by
  simp only [Spectrum.slice, AddMonoidHom.sub_apply]
  filter_upwards [S.cut I.hi x, S.cut I.lo x, S.sub (S.spectrum.cut I.hi x)
    (S.spectrum.cut I.lo x)] with _ h h' e
  rw [e, h, h']

theorem part {I : Band} {x : S.R} :
    x ∈ S.spectrum.part I ↔ ∀ᶠ ω in S.T.env, S.rep x ω ∈ (S.src ω).B.part I := by
  change S.spectrum.slice I x = x ↔ ∀ᶠ ω in S.T.env,
    (S.src ω).B.slice I (S.rep x ω) = S.rep x ω
  have h := S.slice I x
  constructor
  · intro hx
    rw [hx] at h
    exact h.mono fun _ => Eq.symm
  · exact fun hx => S.eq ((h.and hx).mono fun _ p => p.1.trans p.2)

end Scene

end OAI.NumberTheory.Langlands.BlochKato.TP.Pad
