module
public import OAI.NumberTheory.EllipticRank.XTR.Play.Late
public import OAI.NumberTheory.EllipticRank.XTR.Play.Line
public import OAI.NumberTheory.EllipticRank.XTR.Play.Span

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Player
open NSA Growth ScaleSeq HX Lab
set_option synthInstance.maxSize 4096

variable {G : Scale} [Deep G] {κ : HX.Sig G} {C : HX G κ} {E : Lab C}
variable {Ω : NSA.Obj.{0}} [HFinite Ω] [Testable Ω] [Nonempty Ω]
variable {V : C.Obj} {pos : 0 < V.dim}
open Gain

namespace Deck

/-- Prefix tester for step i, with exchangeability from i onward. -/
structure Predict (d : Deck (room Ω pos)) (i : Bank) (Z : (room Ω pos).Ray) : Prop where
  cal : d.bay.Cal Z
  moves (k) (ge : hval i ≤ hval k) :
    ∃ a, Z.pull a ≈ᵣ[peak G] Z ∧ d.Spot a (ipair live i) (ipair live k)

variable {d : Deck (room Ω pos)}

/-- Program prefix before step i satisfies Predict even after
a tame bend, by active exchangeability. -/
theorem Plays.predict (p : d.Plays) (m : d.Free) (i q s)
    {c : Curve G} (t : c.Tame (peak G)) :
    d.Predict i ((d.path live q s (hval i)).bend c) := by
  have w := d.path_wave live q s (hval i)
  refine ⟨w.beam.fst.bendZ t w.fst,?_⟩
  intro k ge
  obtain ⟨a,h⟩ := m (switch k i)
  refine ⟨a,?_, by simpa using h k⟩
  rw [Ray.bend_pull]
  apply Ray.Near.bendZ t (w.fst.pull _) w.fst
  apply p.hold _ _ _ (by standardize; omega)
  intro j lt
  have jki : j ≠ k ∧ j ≠ i := by standardize with lt ge; omega
  simpa [switch_other jki.1 jki.2] using h j

theorem Plays.model (p : d.Plays) (m : d.Free) (g v s i)
    {c : Curve G} (t : c.Tame (peak G)) :
    d.Predict i ((d.line g v s (hval i)).bend c) := by
  let r := (g*cool).curve G
  let b : Curve G :=
    ⟨fun x => c (r x),c.mono.comp r.mono,fun _ h => c.mod (r.mod h),by legal⟩
  have bt : b.Tame (peak G) := fun _ h => t ((g*cool).tame h)
  set R := d.path live (linear v) s (hval i)
  have : ((g*cool).on R).bend c = R.bend b := by
    pilot (room Ω pos); intro w; stage (R w) (R w); intros; rfl
  rw [Deck.line,this]
  exact p.predict m _ _ _ bt

variable {f : Fuel} {i : Bank} {Z : (room Ω pos).Ray}

theorem Late.X_j {d : Deck E} (l : d.Late f) (u s) :
    (d.X u s).Mild (jGoal G) := by rtrop only [l.mild u s]

theorem Late.W_j {d : Deck E} (l : d.Late f) (u s) :
    (d.Wind u s).Mild (jGoal G) := by
  rtrop only [d.wind_energy u s,l.mild u s]

/-- In pairing with tester, replace current item by active-bank
average (`prefix_avg` then pairing formula). -/
theorem Predict.avgX (h : d.Predict i Z) (l : d.Late f)
    (n : (hval i : ℝˢ) ≼ₐ[Q 505000000] 1)
    (z : Z.Mild (jGoal G)) (s) :
    (d.X (ipair live i) s).pair Z =ₐ[jGoal G] (d.M live s).pair Z := by
  have eq : (d.X (ipair live i) s).pair Z =ₐ[jGoal G]
      ravg (fun k => (d.X (ipair live k) s).pair Z) := by
    apply prefix_avg _ _ _ n
    · intro k ge
      obtain ⟨a,y,b⟩ := h.moves k ge
      rw [← Ray.pull_pair a]
      rtrop only [(b.X s).pair y (pull_mild (d.X_beam ..).fst.mild _) (pull_mild h.cal.mild _)]
    · legal
    · intro k; trop only [(d.X (ipair live k) s).cs Z,l.X_j (ipair live k) s,z]
  rtrop only [eq,l.plays.M_pair live s h.cal]

theorem Predict.avgWind (h : d.Predict i Z) (l : d.Late f)
    (n : (hval i : ℝˢ) ≼ₐ[Q 505000000] 1)
    (z : Z.Mild (jGoal G)) (s) :
    (d.Wind (ipair live i) s).pair Z =ₐ[jGoal G] (d.Vane live s).pair Z := by
  have eq : (d.Wind (ipair live i) s).pair Z =ₐ[jGoal G]
      ravg (fun k => (d.Wind (ipair live k) s).pair Z) := by
    apply prefix_avg _ _ _ n
    · intro k ge
      obtain ⟨a,y,b⟩ := h.moves k ge
      rw [← Ray.pull_pair a]
      rtrop only [(b.Wind s).pair y (pull_mild (d.Wind_beam ..).fst.mild _) (pull_mild h.cal.mild _)]
    · legal
    · intro k; trop only [(d.Wind (ipair live k) s).cs Z,l.W_j (ipair live k) s,z]
  rtrop only [eq,l.plays.V_pair live s h.cal]

/-- First moment prediction: zero through J. -/
theorem Predict.first (h : d.Predict i Z) (l : d.Late f)
    (n : (hval i : ℝˢ) ≼ₐ[Q 505000000] 1)
    (z : Z.Mild (jGoal G)) (s) :
    (d.X (ipair live i) s).pair Z =ₐ[jGoal G] 0 := by
  have e := (l.mean s).pair_l z
  rw [Ray.zero_pair] at e; trop only [e,h.avgX l n z s]

/-- Response of clipped square (without sign). -/
def sqTap (d : Deck E) (u : Pairing) (s : Bit) (Y : E.Ray) :=
  G.res' (sign s) (by unfold sign; split <;> trop) * d.tap u s Y

/-- Second moment (clipped) prediction through accuracy:
use Vane as for avgX, linear correction negligible by first
(and tap flips between signs). -/
theorem Predict.second (h : d.Predict i Z) (l : d.Late f)
    (n : (hval i : ℝˢ) ≼ₐ[Q 505000000] 1)
    (p : Pale Z) (s) :
    d.sqTap (ipair live i) s Z =ₐ[aim G] G.res f.val * Z.tr := by
  have z : Z.Mild (jGoal G) := by trop [p.value]
  have e := l.vane.pair_l (show Z.Mild (aim G) by trop [p.value])
  rw [show (f.constant _).pair Z = G.res' f.val (by trop) * Z.tr by
    unfold Fuel.constant; pilot (room Ω pos); intro w; stage (Z w) (Z w); intros; ring] at e
  have u : d.tap (ipair live i) plus Z =ₐ[aim G] G.res f.val * Z.tr := by
    unfold tap
    xrtrop only [e,h.avgWind l n z plus,h.first l n z plus]
  have op := d.tap_flip (ipair live i) plus h.cal
  rw [rev_plus] at op
  unfold sqTap; rcases signs s with rfl|rfl <;>
    xrtrop only [u,op,sign_plus,sign_minus]

end Deck
end OAI.NumberTheory.RankCircuits.XTR.Player
