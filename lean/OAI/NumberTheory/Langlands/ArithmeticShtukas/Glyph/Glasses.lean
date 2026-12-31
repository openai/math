module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Glyph.Stencil
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Glyph.Tangent
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Glyph.Token
import OAI.NumberTheory.Langlands.DG.Exact
import OAI.NumberTheory.Langlands.Price.Display
import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Seat

public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Glyph

open _root_.CategoryTheory UpperHalfPlane ArithmeticGeometry.Langlands.Slot LatticeModifications Sweep Replay DG
open Laureate Galley Supply


/-! ## Lens law via angle bounds; activation -/

theorem Sharp.lucid {d : ℕ} {X} (h : Sharp d X) : Lucid d X where
  eval := h.exact
  bound := h.bound
  lens G le :=
    { integral := h.integral
      split := fun x y => h.split x y
      exact := fun _ => h.exact _
      mass := fun _ _ => h.mass _ (G.gap_im _).ge
      low := by
        intro n p V hv
        apply X.Q.low_mono (h.low _ (le_refl _) hv)
        have b := G.left (Nat.zero_le n) (x := G.label n) (by linarith)
        change _ * (1 - angle I (G.label n)) < _ at b
        have b' : (d:ℝ) * _ < _ := reduced le (by norm_num) b
        linarith
      ge := by
        intro n j lt p V hv t htt
        refine h.ge _ (G.gap_im _).ge hv ?_
        obtain _|j := j
        · omega
        have b := G.right (n := j) (x := G.label n) (by
          have : n ≤ j := Nat.le_of_lt_succ lt
          suffices (G.label j : ℝ) ≤ G.label n by linarith
          rw [G.label_cast,G.label_cast]
          gcongr)
        have b' : (d:ℝ) * _ < _ := reduced le (by norm_num) b
        linarith }
where
  reduced {d n : ℕ} {x a : ℝ} (le : d ≤ n) (pos : 0 < a)
      (h : (n:ℝ) * x < a) : (d:ℝ) * x < a := by
    rcases le_total x 0 with hx|hx
    · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hx).trans_lt pos
    · exact (mul_le_mul_of_nonneg_right (by exact_mod_cast le) hx).trans_lt h


private theorem cancel {C D E : TriCat.{0}} {P : Price C} {Q : Price D} {R : Price E}
    {m : C ⥤ D} {h : D ⥤ E} (exact : TriCat.Exact m)
    (a : Q.Display R h) (b : P.Display R (m ⋙ h)) :
    P.Display Q m :=
  ⟨exact,fun X => (a.charge _).symm.trans (b.charge X),
    fun _ _ v => a.high_iff.mp (b.high v), fun _ _ v => a.low_iff.mp (b.low v)⟩

open Probe

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}} {ι J : Type}
  {U : UFrame ι} {V : UFrame J} [Serre.Available.{0}]
  {x : Brine K S U} {y : Brine K S V}
  {z : Galley.Bow x} {w : Galley.Bow y} {F : Face} {L : Galley.Layout S}
  {r : Derby z w F L}
variable {g : SSP.Gate x.W y.W} {base : J → ι} {core : S.Region} {Λ : Type}
  {p : SSP.Prize Λ g base core}


variable [Db.Law] {E : Type} {d : ℕ} {e : E → ℕ}
  {c : Crown p r (Sum.elim (Probe.one d) e)}
  {f : Hall.Leg r.pier (turret p (Sum.elim (Probe.one d) e)).toPier}


theorem glows [PricingAPI] [Recording.HasReadPerm.{0}]
    {cp : Currency p} (shine : c.Shines) (fit : (c.pass f).Fits)
    (tan : Tangent cp f) (color : Colored cp c)
    (ha : (typeface c f).Fonted)
    (s : Stroke S) {H : Form c.cup} {b : Binder H} (hb : b.Embossed) (sol : b.Solvent) :
    Glows c f s H b where
  shines := shine
  fits := fit
  luminous := luminous hb sol shine.clear shine.tuned ha s
  color := (color_sharp f color).lucid
  mono := (mono_sharp c tan).lucid
  driven _ le := drives_of_color color le
  auth := authorized
  hub m i t :=
    cancel m.exact (hb.left t) ((shine.clear.plain t).of_iso i.some.symm)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Glyph
