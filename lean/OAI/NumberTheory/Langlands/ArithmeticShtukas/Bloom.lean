module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sprig
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Recording.Sustain
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Twig.TwigMove

/-! A sprig blooms both on samples and at residual points. -/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas
open scoped Ac
open FundamentalCurve Recording Filter

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [T.ProductLaws]
variable {L : T.Lock} {D : WireSys B.R.N} [D.Complete] {p : ℕ} [Fact p.Prime]
variable {X Q Y : B.R.N}

lemma ge_jingle (a b : L.unary.Flag Y) (t : ℝ) :
    (jingle L a b).ge t = L.axis false (a.ge t) ⊔ L.axis true (b.ge t) := by
  simp [jingle]

variable (r : Recording L D p)

lemma Recording.echo_jingle (a b : L.unary.Flag Y) :
    ∀ᶠ z in residual _, r.duo.flag (jingle L a b) z = r.still.flag a ⊔ (r.swing z).flag b := by
  apply (r.duo.cut Y).score2_eq
  intro u
  filter_upwards [(r.duo.cut _).sup (L.axis false (a.ge u)) (L.axis true (b.ge u)),
    r.quiet (a.ge u), r.loud (b.ge u)] with z he h₁ h₂
  unfold WireSys.Echo.rep at h₁ h₂
  rw [ge_jingle, he, h₁, h₂]
  simp

variable {f : Mor (X ⊗ₒ Q) Y} {lo hi v ε : ℝ}
variable {a b : L.unary.Flag Y} {g : (L.prod Bool).Flag (X ⊗ₒ Q)}
variable {x : (L.prod Bool).Flag X}
variable (h : Sprig L f lo hi v ε a b g x)
include h


lemma Sprig.bloom :
    ∀ᶠ z in residual _, Twig D f lo hi v ε (r.still.flag a ⊔ (r.swing z).flag b)
      (r.duo.flag g z) (r.duo.flag x z) := by
  filter_upwards [h.twig.echo r.duo, r.echo_jingle a b] with z hz he
  rwa [← he]

lemma Sprig.drop {n} {d} (hd : r.Drop n d) :
    Twig D f lo hi v ε (r.still.flag a ⊔ (r.swing (lagPt p n)).flag b) (d.flag g) (d.flag x) := by
  have joint (u : ℝ) :
      d.sp ((jingle L a b).ge u) = r.still (a.ge u ⊔ L.shift (r.F ^ n) (b.ge u)) := by
    symm
    apply eq_of_le_of_rk_ge
    · rw [ge_jingle, r.still.app_sup, ← hd.1 (a.ge u), ← hd.2 (b.ge u)]
      exact sup_le (d.mono le_sup_left) (d.mono le_sup_right)
    · rw [d.rk_sp, r.still.rk_app, h.flat.joint]
  have flag : r.still.flag a ⊔ (r.swing (lagPt p n)).flag b = d.flag (jingle L a b) := by
    ext t
    rw [d.ge_flag, joint, r.still.app_sup]
    simp [lagPt, r.sample]
  rw [flag]
  apply h.twig.spec d
  intro u hu
  rw [joint, ← r.still.app_pre, r.still.rk_app]
  exact h.flat.pull _ _ hu

end OAI.NumberTheory.Langlands.ArithmeticShtukas
