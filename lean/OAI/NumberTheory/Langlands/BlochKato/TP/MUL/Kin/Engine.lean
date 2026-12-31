module

public import OAI.NumberTheory.Langlands.BlochKato.TP.MUL.Manifest
public import OAI.NumberTheory.Langlands.BlochKato.TP.MUL.Kin.Tells
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Budget
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Snip
import OAI.NumberTheory.Langlands.BlochKato.TP.MUL.Kin.Cutoff
import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Read

/-!
From available stock to a guided fleet.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.MUL

namespace Kin

open Studio Pixel Studio.Fabric Filter Scale

variable {I : Batch} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {Λ : Type} [Ring Λ] {F : Fabric Λ (HD I K)} {a : Dust F}

set_option backward.isDefEq.respectTransparency.types false in
structure Engine (a : Dust F) where
  hall : Hall a.X
  raw : F.HBasicWeft
  goods {x y : ℕ} {p q : HP I K} :
    x ≠ y → 0 ≤ p → 0 ≤ q → a.Good {mark x p, mark y q}
  rates : Rates K
  splash : SplashAPI rates
  chorus : ChorusAPI rates
  S : Finset (Place ℚ)
  l : LieQuotient K
  tax : Taxed l S
  coef : Aqp I →+* a.X.Op a.X ∅ 0
  m : Mask a.X
  ok : m.OK
  pay : m.Pays coef
  w : Writer F
  declares : w.Declares rates m
  voices : w.Resonates rates a

namespace Engine

variable (G : Engine a)

abbrev Work (a : Dust F) := a.X.Op a.X

variable {x y : ℕ} {E : HS I K} {r : HD I K} {α : TimeGroup K → ℝ}

/-- The operator/declared gears at a valid entry for a cash sample. -/
lemma entry {p : Entry I K} (v : p.Valid G.rates) {f : Hue I K}
    (cash : Cash f) (read : p.brush.Reads f) :
    ∃ o : Work a {p.wall} p.fee,
      G.m.Gear f p.x p.y p.edge o ∧
      ∀ f', p.brush.Reads f' →
        (∀ᶠ n in uf.f, p.brush.sample f n = p.brush.sample f' n) →
        G.m.Gear f' p.x p.y p.edge o := by
  let z : Aqp p.brush.teeth := ⟨_, rowQP_iff.mp (v.2.sample @cash)⟩
  obtain ⟨_, o, _, g⟩ := G.declares p v le_rfl (Round.floor_round z)
  exact ⟨o, g f ⟨read, .of_forall fun _ _ => rfl⟩, fun f' r' s =>
    g f' ⟨r', s.mono fun _ h => congrFun h⟩⟩

lemma wall (u : Letter G.l α) (e : Envoy G.S x y E r) :
    ∃ o : Work a {seam x y E} r, G.m.Gear (fun _ _ => α) x y E o ∧
      ∃ b : Brush I K, ∃ side fee, b.Etches G.rates E side fee ∧
        b.Reads (fun _ _ => α) ∧
        ∀ f, b.Reads f →
          (∀ᶠ n in uf.f, b.sample (fun _ _ => α) n = b.sample f n) →
          G.m.Gear f x y E o := by
  obtain ⟨side, fee, h, rfl⟩ := e.budget G.tax
  obtain ⟨b, etch, s⟩ := G.splash.wall (α := fun _ : Unit => α) h (fun _ => u)
  obtain ⟨o, g, r⟩ := G.entry (p := ⟨b, x, y, E, side, fee⟩)
    (f := fun _ _ => α) ⟨e.ne, etch⟩ u.cash (s ())
  exact ⟨o, g, b, side, fee, etch, s (), r⟩

open Classical in
def fleet : Fleet a.X where
  move α x y E r :=
    if h : Letter G.l α ∧ Envoy G.S x y E r then (G.wall h.1 h.2).choose else 0

lemma guides : G.m.Guides G.l G.S G.fleet := by
  intro α x y E r u e
  dsimp only [fleet]
  rw [dite_eq_left (And.intro u e)]
  exact (G.wall u e).choose_spec.1

lemma tells (u : Letter G.l α) (e : Envoy G.S x y E r) :
    Tells G.m x y (fun _ _ => α) (G.fleet.move α x y E r) :=
  G.hall.tells e.ne e.nonneg e.short (G.guides u e)

lemma change (u : Letter G.l α) (e : Envoy G.S x y E r) {f}
    (h : ∀ (b : Brush I K) side fee, b.Etches G.rates E side fee →
      b.Reads (fun _ _ => α) → b.Reads f ∧
        (∀ᶠ n in uf.f, b.sample (fun _ _ => α) n = b.sample f n)) :
    Tells G.m x y f (G.fleet.move α x y E r) := by
  dsimp only [fleet]
  rw [dite_eq_left (And.intro u e)]
  obtain ⟨b, _, _, etch, read, k⟩ := (G.wall u e).choose_spec.2
  obtain ⟨s, t⟩ := h b _ _ etch read
  exact G.hall.tells e.ne e.nonneg e.short (k f s t)

/-! ### Changing labels -/

lemma flip (u : Letter G.l α) (e : Envoy G.S x y E r)
    (h : a.X.Covers {seam y x (turn E)} {seam x y E}) :
    (G.fleet.move α y x (turn E) r).restrict h =
      G.fleet.move (fun z => α z⁻¹) x y E r :=
  (((G.tells u e.turn).restrict h).flip G.ok).eq
    (G.tells u.inv e) G.hall u.inv.cash (.one e.ne e.nonneg e.short)

lemma const (e : Envoy G.S x y E r) (v : ℝ) :
    G.fleet.move (fun _ => v) x y E r =
      ((G.coef (Aqp.const I v)).cut (Set.empty_subset _)).pay e.fee_nonneg := by
  have u := Letter.const G.l v
  exact (G.tells u e).eq
    (((Tells.coef G.pay e.ne (Aqp.const I v)).restrict
      (a.X.covers_subset (Set.empty_subset _))).pay e.fee_nonneg)
    G.hall u.cash (.one e.ne e.nonneg e.short)

lemma one (e : Envoy G.S x y E r) :
    G.fleet.move (fun _ => 1) x y E r = (1 : Work a _ 0).pay e.fee_nonneg := by
  rw [const _ e, map_one, map_one, Op.cut, Op.restrict_one]

lemma zero (e : Envoy G.S x y E r) :
    G.fleet.move (fun _ => 0) x y E r = 0 := by
  rw [const _ e, map_zero, map_zero, Op.cut, Op.restrict_zero, Op.pay_zero]

lemma replace (e : Envoy G.S x y E r) (u : Letter G.l α)
    {β} (v : Letter G.l β)
    (eq : ∀ᶠ n in uf.f, ∀ i z, 0 < reps E n i z → α z = β z) :
    G.fleet.move α x y E r = G.fleet.move β x y E r := by
  have c := G.change u e (f := fun _ _ => β) fun _ _ _ etch read =>
    read.change etch (eq.mono fun _ h i => ⟨v.continuous, h i⟩)
  exact c.eq (G.tells v e) G.hall v.cash (.one e.ne e.nonneg e.short)

lemma snip : a.X.Snip G.S := by
  intro x y E r e b c h
  obtain ⟨α, u, left, right⟩ := cutoff G.l b c h
  refine ⟨G.fleet.move α x y E r, fun P nn le k => ?_⟩
  have p := e.mono nn le
  rw [((G.tells u e).restrict k).eq (G.tells u p) G.hall u.cash
    (.one p.ne p.nonneg p.short)]
  constructor
  · intro s
    exact (G.replace p u (Letter.const G.l 1)
      (s.mono fun _ s i z m => left z (s i z m))).trans (G.one p)
  · intro s
    exact (G.replace p u (Letter.const G.l 0)
      (s.mono fun _ s i z m => right z (s i z m))).trans (G.zero p)

end Engine

end Kin
end OAI.NumberTheory.Langlands.BlochKato.TP.MUL
