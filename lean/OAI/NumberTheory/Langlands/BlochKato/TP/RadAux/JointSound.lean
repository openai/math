module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Shape.Sound
public import OAI.NumberTheory.Langlands.BlochKato.TP.Joint
public import Mathlib.RingTheory.Nilpotent.Defs
import OAI.NumberTheory.Langlands.BlochKato.TP.Shape.SoundOps
import OAI.NumberTheory.Langlands.BlochKato.TP.RadAux.Protect
import OAI.NumberTheory.Langlands.BlochKato.TP.RadAux.ScaleTri

/-!
# Joint calibration via protected level intersections
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

namespace RadAux

private theorem size_tri {E : Point} {M : Type} [AddCommGroup M] [Module E.R M]
    {X Y X' Y' : ℝ → AddSubgroup M}
    (hx : Chain E X) (hy : Chain E Y)
    (hx' : Chain E X') (hy' : Chain E Y')
    (h : ∀ i j, E.size (X i ⊓ Y j) = E.size (X' i ⊓ Y' j))
    (t : ℝ) :
    E.size (tri X Y t) = E.size (tri X' Y' t) := by
  have g (i j) : 1 * E.dime (X i ⊓ Y j) = 1 * E.dime (X' i ⊓ Y' j) := by
    simp only [Point.dime, h]
  have q := scale_tri (t := t) hx hy hx' hy' zero_le_one zero_le_one g
  rw [one_mul, one_mul] at q
  rw [(hx.tri_tidy hy t).size_ofReal, (hx'.tri_tidy hy' t).size_ofReal, q]

end RadAux

namespace RadAux

variable {R U : Type} [CommRing R] [AddCommGroup U] [Lattice U] [Module ℝ U]
variable {B : Budget R U} {E : Point} [Module E.R R]
variable [IsOrderedAddMonoid U] [PosSMulMono ℝ U]
variable {S : Type} [AddCommGroup S] [Lattice S] [Module ℝ S]
variable [IsOrderedAddMonoid S] [PosSMulMono ℝ S]

variable [B.toSpectrum.Resonates E] [B.FiniteLength E] [IsReduced R]
variable (hr : B.Radial E)
variable {X Y : Shape B (S × ℝ)} (hx : X.Sound E) (hy : Y.Sound E)


variable {I : Band} (hi : I.Pos) (p : U) (u : S) (n : ℕ) (hn : 0 < n)
include hx

include hi

private theorem pair_level (i : ℝ) :
    B.PowerPair E I n hn (X.level I p (u,i))
      (X.level (I.stretch n hn) (n • p) (n • u,n*i)) := by
  have eq : n • (u,i) = (n • u,n*i) := by rw [← nsmul_eq_mul]; rfl
  simpa only [Shape.strip, smul_zero, zero_add, hx.family_const, eq] using
    protect hx hi 0 p 0 (u,i) n hn

omit [B.toSpectrum.Resonates E] [IsReduced R] in
private theorem chain {f : ℝ → ℝ} (hf : Monotone f) :
    Chain E (fun i => X.level I p (u, f i)) where
  tidy _ := hx.tidy hi ..
  anti _ _ e := hx.mono le_rfl le_rfl ⟨le_rfl,hf e⟩

include hr hy hn

private theorem size_joint (t : ℝ) :
    E.size ((X.joint Y).level (I.stretch n hn) (n • p) (n • (u,t))) =
      E.size ((X.joint Y).level I p (u,t)) := by
  have eq : n • (u,t) = (n • u,n*t) := by rw [← nsmul_eq_mul]; rfl
  have np := Nat.cast_pos (α := ℝ) |>.mpr hn
  rw [eq, Shape.joint_level, Shape.joint_level, ← tri_scale _ _ np]
  have m : Monotone (fun i : ℝ => n * i) := fun _ _ e => mul_le_mul_of_nonneg_left e np.le
  refine size_tri (chain hx (hi.stretch ..) _ _ m) (chain hy (hi.stretch ..) _ _ m)
    (chain hx hi _ _ monotone_id) (chain hy hi _ _ monotone_id) ?_ t
  intro i j
  exact ((pair_level hx hi p u n hn i).inf (pair_level hy hi p u n hn j)).size_eq hr hi

omit hi hn

theorem joint : (X.joint Y).Sound E where
  toRegular := hx.toRegular.joint hy.toRegular (hx.zip hy)
  calibrated hi _ _ _ hn := size_joint hr hx hy hi _ _ _ hn _
  compact I p t := compact_tri (B.stone E)
    (fun _ => hx.compact I p _) (fun _ => hy.compact I p _) t.2

end RadAux
end OAI.NumberTheory.Langlands.BlochKato.TP
