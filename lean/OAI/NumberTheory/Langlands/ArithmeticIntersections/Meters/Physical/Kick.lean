module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Touch
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Physical.PostalTests

/-!
# Postal activation criterion
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog] {stockN : Counts} [StackBook stockN]

open Lab _root_.Filter Measurements Selection Lantern Stack _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Rack Photo Epoch Digit Drawer
open scoped SG _root_.Topology NNReal
open BX

namespace Physical

variable {T : PlaceTower} {p : Nat.Primes} {A B : Lab finiteKit}
variable {E : Finset Nat.Primes} {sch : Story.Schedule}

variable {u : Basis} {d : DialWeight u.single}
variable {l : Look T u.U p} {t : PosReal}

open Card
variable [VerticalSystem] (v : Preview (album d T).tailor l t)

def Like (f : lanternFilter p) (α β : Card p A) :=
  Curved f α β 0 ∨ ∀ᶠ j in f, ∀ᶠ s in haze.f, α j s = β j s

lemma Postal.sub {v : Preview (album d T).tailor l t} {w} {x} {α β : Card p A} (h : Postal v w x α)
    (hb : Thin u β) (e : Like l.f α β) : Postal v w x β := by
  rcases e with e|e
  · exact h.like hb e
  refine ⟨hb,h.printed.like (hb.soft _) (touch _ (h.thin.soft _) (hb.soft _) l.sky ?_)⟩
  exact e.mono fun _ j => j.mono fun _ s _ => echo_congr _ s

/-- To activate: change the sample and the destination card at cost zero;
then check the cost of the battery directly. -/
def Kick (u : Basis) (f : lanternFilter p) (D : ALab finiteKit)
    (U : DShell p D) (z : A → D) (goal : Card p A) (q : ℝ) :=
  ∃ (α : Card p D.lab) (β : Card p A), Thin u α ∧ Thin u β ∧
    Curved f (sample ⟨D,U⟩) α 0 ∧ Like f goal β ∧
    Curved f (((Card.warm p A 0).pair α).push (back A D z)) (β.pair (Card.warm p _ q))
      (q^2 * rate D.lab)

structure Kicks (u : Basis) (l : Look T u.U p) : Prop where
  cat (x : Reading) (h : ℝ≥0) (D : ALab finiteKit) [PPower p D]
    (r : D →+ DepthRing p (x.b*h)) (z : x.lab → D)
    {n} (s : x.F ≤ T.K n) (e : AbovePrime (T.K n) p) (q : ℝ) :
    (Condition.sector _ e.1).holds l.v → 0 < h → x.Match (branchEmb T s e) h r z → h ≤ q →
    Kick u l.f D (catalyst x.a x.b h r) z (negative p x h) q
  act (L : Lab finiteKit) (z : L → ZMod p) (x h q : ℝ) :
    2 ≤ Nat.card L → Function.Injective z → 0 < h → h ≤ q →
    Kick u l.f (primeLab p) (pulse p x (rate L) h) z (Card.warm p L h) q


variable [PacketAPI] [Digit.RowAPI] [PeriodAPI]

open Postal

lemma Kick.fire (w) {D : ALab finiteKit} {U : DShell p D}
    {z : A → D} {β : Card p A} {q} (k : Kick u l.f D U z β q) {y} (hy : Postal v w y β) :
    let P := play v w
    v.dist _ (P.push (back A D z)
      (P.tens (P.anchor A 0) (P.sample ⟨D,U⟩))) (P.tens y (P.anchor D.lab q)) ^ 2 =
    t.val * (w.val * (q^2 * rate D.lab)) := by
  obtain ⟨a,b,ha,hb,h,g,e⟩ := k
  exact (((anchor v w _ _).prod ((Postal.model v w ⟨D,U⟩).like ha h)).push _).score
    ((hy.sub hb g).prod (anchor v w _ _)) e

variable [ReadingGlow]

lemma perform (k : Kicks u l) (w) {e} {x y : (script T).T p A} {r}
    (h : Test T e x y r) (he : e.holds l.v) :
    v.dist _ ((play v w).eval x) ((play v w).eval y) ^ 2 = t.val * (w.val * r) := by
  cases h with
  | cat x h D a z s b q hh hm hq =>
    exact (k.cat x h D a z s b q he hh hm hq).fire v w (negate v w x h)
  | act L z x h q hL hz hh hq =>
    exact (k.act L z x h q hL hz hh hq).fire v w (anchor v w L h)

  | @dist D _ U V hu hv =>
    exact (Postal.model v w ⟨D,U⟩).score (Postal.model v w ⟨D,V⟩)
      ((match_sample hu).curved (V := V) (match_sample (U := V) hv) l)
  | @direct D D' _ _ U V hu hv =>
    let : PPower p (D.prod D') := inferInstanceAs (PPower p (D × D'))
    exact (Postal.model v w ⟨D.prod D',Digit.direct U V⟩).score
      ((Postal.model v w ⟨D,U⟩).prod (Postal.model v w ⟨D',V⟩))
      ((match_direct hu hv).eq (IsShellOn.direct hu hv) l)
  | @project D D' _ f U hu =>
    let : PPower p D' := PPower.of_surjective f.toAddMonoidHom f.surjective
    exact (Postal.model v w ⟨D',Digit.project (f : D →+ D') U⟩).score
      ((Postal.model v w ⟨D,U⟩).push (isoGate f))
      ((match_project hu f).eq (IsShellOn.project hu f.surjective) l)

lemma trials (k : ∀ ⦃p⦄ (l : Look T u.U p), Kicks u l) : (album d T).Trials T E := by
  intro p _ l t v A e x y r h he
  cases h with
  | term w h =>
    erw [Play.eval_multi,Play.eval_multi]
    exact perform v (k l) w h he
  | sample i h =>
    exact join v h (Postal.model v _ i) (Postal.model v _ i) (Postal.model v _ i)
  | shot i z h =>
    exact join v h (negate v _ i z) (negate v _ i z) (negate v _ i z)

end Physical
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
