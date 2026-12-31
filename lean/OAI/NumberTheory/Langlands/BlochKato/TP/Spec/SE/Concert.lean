module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE.Buy
public import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE.Music

/-!
# Regularity charge and contact setup

Obtain a Sky for the operator phase. From here the inputs and denominator
signals are fixed, and persist to the final phase with good order, frequency
and survival in the sense needed for a trial.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE


open NNReal MeasureTheory

variable {ι : Type} {μ : Measure (Mom ι)} {Y : Sky ι} {a : ℝ} {e : Aspect}

private abbrev pages [Finite ι] : Fintype (Page ι) :=
  letI : Finite (Page ι) := Finite.of_injective Page.ray
    (by rintro ⟨_,_⟩ ⟨_,_⟩ rfl; rfl)
  Fintype.ofFinite _

/-- Regularity on all pages, modulo strictly positive order. -/
private theorem buy_reg [Fintype ι] (hc : Climate μ) (ha : 0 < a)
    (e : Aspect) {x : Y.R} {b : ℝ} (hb : Y.Bound home radial b x) (h : Y.Tick 2 0 x)
    {ε : ℝ} (he : 0 < ε) :
    Buy μ a Y ε (fun s =>
      s.Z.Tick s.c 0 (s.f x) → s.Z.Reg s.c e (s.f x)) := by
  let := pages (ι := ι)
  suffices Buy μ a Y ε (fun s => ∀ p j,
      ∃ t y, s.Z.Bound p (normal e j) t y ∧ s.Z.Nul s.c (s.f x - y)) from
    this.imp (fun _ hg ht => ⟨ht,hg⟩)
  refine Buy.tiny (fun p _ he' => Buy.tiny ?_ he') he
  intro j η hη
  obtain ⟨r,hr⟩ := exists_gt (max b 2)
  obtain ⟨hr,hr'⟩ := max_lt_iff.mp hr
  have br : Y.Edge p radial r x := hb.edge hr
  rcases j with ⟨_|i,d⟩
  · refine (Buy.free ?_).relax hη.le
    intro s
    have nul : s.Z.Nul s.c (s.f x - s.f x) := by rw [sub_self]; exact .zero
    cases d
    · exact ⟨_,_, (s.Z.positive ..).bound, nul⟩
    · exact ⟨_,_, (s.moves.edge br).bound, nul⟩
  obtain ⟨M, ht⟩ := hc.side e
  obtain ⟨t, ht'⟩ := exists_gt (max 1 (M*r^2 / η))
  obtain ⟨ht₁, ht₂⟩ := max_lt_iff.mp ht'
  have tp : 0 < t := by linarith
  have buy := Buy.tail ht ha (by linarith) (br.slice (-side e (i,d)) (-t))
    (Y.slice_lo ..) tp
    (l := -1) (h := 1) ((h.slice ..).better (by norm_num))
    (by norm_num) (by linarith)
  refine (buy.imp ?_).relax ?_
  · intro s hs
    refine ⟨_, _, (s.Z.slice_lo p (side e (i,d)) t (s.f x)).bound, ?_⟩
    rw [s.moves.slice, Sky.slice_flip] at hs
    exact hs.better (by norm_num)
  · rw [div_le_iff₀ (by positivity), mul_comm η, ← div_le_iff₀ hη]
    exact ht₂.le.trans (by nlinarith)

variable [Fintype ι] {N : ℕ} {δ : ℝ} {σ κ : Type} {P : σ → Rect ι}

/-- Required nonvanishing in final phase. -/
def Alive (Y : Sky ι) (c : ℝ≥0) (N : ℕ) (t : Option ι → Y.R) (x : σ → Y.R) : Prop :=
  ∀ K, let d := common t K N; ∃ i, ¬ Y.better c 0 (d * (d * x i))

/-- The input budget is available for upcoming purchases, subject to strict inequality.
After purchases we still have good inputs and signals. -/
def Funds (μ : Measure (Mom ι)) (a : ℝ) (Y : Sky ι) (e : Aspect) (N : ℕ) (δ : ℝ)
    (P : σ → Rect ι) (t : Option ι → Y.R) (x : σ → Y.R) (budget : ℝ) : Prop :=
  ∀ ⦃R : Future Y → Prop⦄ ⦃b⦄, Buy μ a Y b R → b < budget →
    ∃ s : Future Y, R s ∧
      Motion s.Z s.c e N δ (s.f ∘ t) P (s.f ∘ x) ∧
      Alive s.Z s.c N (s.f ∘ t) (s.f ∘ x)

namespace Layout

variable [Fintype κ] {t : Tranches κ P} {l : Layout t e N δ}

private theorem funds (hc : Climate μ) (ha : 0 < a) (x : κ → Y.R)
    (hx : ∀ i, (l.s i).In (x i)) (h : ∀ i, Y.Tick 2 0 (x i)) {budget : ℝ}
    (pay : ∀ (τ : Type) [Fintype τ] (job : τ → Y.Charge a),
      (∑ j, (job j).cost μ) < budget →
      ∃ (Z : Sky ι) (r : Y.R →+* Z.R),
        Sky.Moves r ∧
        (∀ j, r (job j).x ∈ Z.v 1 (job j).high) ∧
        ∃ i, ¬Z.better 1 0 (r (x i))) :
    Funds μ a Y e N δ P (l.string x) (l.input x) budget := by
  intro R b buy hb
  obtain ⟨ε,he,he'⟩ := exists_between (show 0 < (budget-b)/2 by linarith)
  have b₁ := Buy.tiny (fun i _ => buy_reg hc ha e (hx i).high.bound (h i)) he
  have b₂ := Buy.tiny (fun j _ => buy_reg hc ha e (string_bound hx j)
    ((motion hx h).plant.tick j)) he
  obtain ⟨τ,inst,job,hjob,hwin⟩ := buy.add (b₁.add b₂)
  obtain ⟨Z,r,hr,wins,hn⟩ := pay τ job (hjob.trans_lt (by linarith))
  let x' := r ∘ x
  have hx' : ∀ i, (l.s i).In (x' i) := fun i j => hr.edge (hx i j)
  obtain ⟨c,hc',tx,hx₀⟩ := Sky.balance x' (fun i => ⟨_, (hx' i).high⟩) hn
    (fun i => hr.tick (h i))
  have mot := motion hx' tx
  let s : Future Y := ⟨Z,r,hr,c,hc'.1⟩
  obtain ⟨hs,r₁,r₂⟩ := hwin s (fun j => (Sky.tick_neg.mpr (wins j)).tilt hc'.1)
  have rx : ∀ i, Z.Reg c e (x' i) := fun i => r₁ i (tx i)
  have hs' : s.f ∘ l.string x = l.string x' := funext (l.string_map hr x)
  have hi' : s.f ∘ l.input x = l.input x' := funext (l.input_map r x)
  have rt : ∀ j, Z.Reg c e (l.string x' j) := by
    intro j
    have k := mot.plant.tick j
    rw [← hs'] at k ⊢
    exact r₂ j k
  refine ⟨s, hs, ?_⟩
  rw [hs',hi']
  exact ⟨mot, survives hx' rx rt hx₀⟩

/-- Contact through to the operator stage, with denominator and input signals. -/
theorem concert (l : Layout t e N δ)
    {A : Type} [Ring A] (hc : Climate μ) (contact : Contact μ A)
    {Atom : Type} [Finite Atom] (g : Atom → AddMonoidAlgebra A (Exp ι))
    (pay : Atom → ℝ)
    (hcomm : ∀ u w, Commute (g u) (g w))
    (hpay : ∀ u, ∀ m ∈ (g u).coeff.support, m ≠ 0 ∧
      pay u ≤ (∑ i, (m i : ℝ)) * (-(δ/N)))
    {b : ℝ} (hb : 0 < b) :
    ∃ (a : ℝ) (Y : Sky ι) (u : Option ι → Y.R) (x : σ → Y.R) (G : Atom → Y.R),
      0 < a ∧ a ≤ b ∧ Motion Y 2 e N δ u P x ∧
      (∀ i, G i ∈ Y.v 0 (pay i)) ∧
      (∀ p, Poly.expand g p = 0 → sub u G p = 0) ∧
      Funds μ a Y e N δ P u x (∑ i, packetMass μ e (t.q i)) := by
  obtain ⟨d,hd,hd'⟩ := lower_pos (fun i => (l.s i).lo_pos)
  let a := min d b
  have ha : 0 < a := lt_min hd hb
  have mass i : (l.s i).plot.mass μ a = packetMass μ e (t.q i) :=
    hc.scaling _ _ (l.s i).pos ((min_le_left ..).trans (hd' i).le)
  obtain ⟨X,z,hz,hz',setup⟩ := contact a ha κ (fun i => (l.s i).plot)
    (fun _ => capped_block ..) 1 (by norm_num)
  have box i : (l.s i).In (z i) := (Sky.has_tests ..).mp (hz i)
  have val i := Sky.tick_zero.mpr (hz' i)
  obtain ⟨Y,f,G,hf,hG,eq,win⟩ := setup (l.string z) _ (away box)
    (better box val) Atom g pay hcomm hpay
  have box' i : (l.s i).In ((f ∘ z) i) := fun j => hf.edge (box i j)
  have val' i := hf.tick (val i)
  rw [show f ∘ l.string z = l.string (f ∘ z) from funext (l.string_map hf z)] at eq
  refine ⟨a,Y,_,_,G,ha,min_le_right .., motion box' val',hG,eq,
    funds hc ha _ box' val' ?_⟩
  intro τ inst job hjob
  apply win
  simpa [mass, Sky.Charge.cost, show (2:ℝ)-1=1 by norm_num] using hjob

end Layout
end OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE
