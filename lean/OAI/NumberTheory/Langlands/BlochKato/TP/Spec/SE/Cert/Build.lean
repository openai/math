module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE.Jobs
public import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE.Concert

/-!
# Building a trial

Begin with tranches for input packets, a dial, a stage certificate, and the
contact property. Arrange the denominators. Insert operators, buy the jobs,
and in addition pay to vanish on output boxes for terms.

Final scalar condition is simply the budget.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE


open NNReal MeasureTheory

namespace Cert

variable {ι T : Type} [Fintype ι] {B : T → Band ι} {wide : Set T}
    {K C L N : ℕ} {δ : ℝ} {A Atom : Type} [Ring A]
    (c : Cert B wide K C L N δ A Atom)

variable {X Y : Sky ι} {s : ℝ≥0} {p : Dial}
    {u : Option ι → X.R} {G : Extras Atom wide → X.R}

variable {σ : Type} {x : σ → X.R} {P : σ → Rect ι} {M : ℝ} {E : Set (Word T)}

def trial (s : ℝ≥0) (p : Dial) (M : ℝ) (u : Option ι → X.R)
    (G : Extras Atom wide → X.R) (x : σ → X.R) :
    Trial ι T σ where
  X := X
  e := p.e
  c := s
  η := p.η
  M := M
  β := p.β L
  d := common u K N
  letter := c.writeLetter p u G
  input i := common u K N * x i

private theorem map_trial (w : Term T σ) (z : Future X)
    (s : ℝ≥0) (p : Dial) (M : ℝ) (u : Option ι → X.R)
    (G : Extras Atom wide → X.R) (x : σ → X.R) :
    z.f ((c.trial s p M u G x).numer w) =
      (c.trial z.c p M (z.f ∘ u) (z.f ∘ G) (z.f ∘ x)).numer w := by
  have hd := map_common z.f (u := u) (v := z.f ∘ u) (fun _ => rfl) K N
  exact map_term z.f (z.moves.slice home radial) hd (c.writeLetter_map z.moves p u G)
    (fun i => show z.f (_ * x i) = common (z.f ∘ u) K N * z.f (x i) by rw [map_mul,hd]) w

namespace Active

variable {c}

theorem fits (r : c.Active X s p u G)
    (mot : Motion X s p.e N δ u P x)
    (alive : Alive X s N u x)
    (tight : M*p.η ≤ 1) (gain : (M+1)*p.β L ≤ p.d)
    (works : ∀ q ∈ E, c.Works q)
    (guard : ∀ j, c.Guard X s p G j) :
    (c.trial s p M u G x).Fits K B E P := by
  have den j := (r.plant.bound_common r.tune.N_pos r.tune.tol.le K j).mono
    (add_le_add le_rfl r.tune.shift)
  have tick := r.plant.tick_common K
  exact {
    η_pos := r.tune.eta
    tight := tight
    β_pos := r.tune.β_pos
    d_tick := tick
    letter_tick := r.tick
    input_tick := fun i => tick.t_mul (mot.tick i)
    d_box := den
    letter_box := r.bound
    input_box := fun i j => ((den j).mul (mot.bound i j)).mono (by
      change _ ≤ shifted K (P i) 1 j + p.η
      rw [shifted, one_smul, edges_shift, Pi.add_apply, walls]
      linarith)
    equation := fun q hq => r.works (r.clean guard) gain (works q hq)
    survives := alive K }

private theorem affordable (r : c.Active X s p u G)
    (mot : Motion X s p.e N δ u P x) (M : ℝ) (w : Term T σ) :
    X.Tick s (w.weight * p.β L) ((c.trial s p M u G x).numer w) :=
  (X.time s).term (fun _ {_ _} h => h.slice ..)
    ((r.plant.tick_common K).mono r.tune.β_pos.le) r.tick
    (fun i => ((r.plant.tick_common K).t_mul (mot.tick i)).mono r.tune.β_pos.le) w

theorem purchase (r : c.Active X 2 p u G)
    (mot : Motion X 2 p.e N δ u P x)
    {Q q : Rect ι} {w : Term T σ}
    (hw : ∀ j, walls q j = shifted K Q w.weight j + M*p.η)
    (gain : (M+1)*p.β L ≤ p.d) (cheap : w.weight * p.β L < p.d)
    (μ : Measure (Mom ι)) {a : ℝ} (ha : a ≤ q.lo) :
    Buy μ a X (packetMass μ p.e q + 2*p.d * μ.real (block p.e (walls q)).inside)
      (fun z =>
        (c.trial z.c p M (z.f ∘ u) (z.f ∘ G) (z.f ∘ x)).Hits K Q w) := by
  let y := X.select home (normal p.e) (walls q) ((c.trial 2 p M u G x).numer w)
  have away : X.away y :=
    (X.select_mem home (normal p.e) (walls q) _ (none,false)).away (neg_lt_zero.mpr q.pos)
  have has : X.has (block p.e (walls q)) y := X.screen_has _ _ _
  have low : X.better 2 (-p.d) y :=
    ((r.affordable mot M w).screen ..).better (by linarith)
  rw [← packet_fee ha]
  refine (Buy.charge _ (capped_block ..) has away low
    (h := p.d) (by linarith [r.tune.d]) (by rw [show p.d - -p.d = 2*p.d by ring])).imp ?_
  intro z hz
  unfold y Sky.select at hz
  erw [z.moves.screen, c.map_trial, funext hw] at hz
  exact hz.mono (show _ ≤ (-M)*p.β L by linarith [r.tune.β_pos])

end Active

variable [Finite wide] [Finite Atom] {κ τ : Type} [Fintype κ] [Fintype τ]
    {μ : Measure (Mom ι)} {H : ℝ} {t : Tranches κ P}
    {Q q : τ → Rect ι} {w : τ → Term T σ}

/-- Trial construction. -/
theorem build
    (hc : Climate μ) (contact : Contact μ A)
    (layout : Layout t p.e N δ)
    (tune : p.Tuned B wide K C L N δ)
    (tight : M*p.η ≤ 1) (gain : (M+1)*p.β L ≤ p.d)
    (cheap : ∀ i, (w i).weight * p.β L < p.d)
    (hw : ∀ i j, walls (q i) j = shifted K (Q i) (w i).weight j + M*p.η)
    (ht : Temperate μ p.e H)
    (budget :
      p.cost ι wide L H + 2*p.d*(∑ i, μ.real (block p.e (walls (q i))).inside) <
        (∑ i, packetMass μ p.e (t.q i)) - ∑ i, packetMass μ p.e (q i))
    (works : ∀ w ∈ E, c.Works w) :
    ∃ z : Trial ι T σ, z.M = M ∧ z.Fits K B E P ∧
      ∀ i, z.Hits K (Q i) (w i) := by
  obtain ⟨b,hb,hb'⟩ := lower_pos (fun i => (q i).pos)
  obtain ⟨a,Y,u,x,G,ha,ha',mot,hG,eq,funds⟩ :=
    layout.concert hc contact c.g _ c.commute (c.pricing tune) hb
  have r : c.Active Y 2 p u G := ⟨tune,mot.plant,hG,eq⟩
  have buy := (r.jobs ht ha).add (Buy.sum (fun i =>
    r.purchase mot (hw i) gain (cheap i) μ (ha'.trans (hb' i).le)))
  obtain ⟨z,⟨guard,hits⟩,mot',alive⟩ := funds buy (by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    linarith only [budget])
  have r' := r.map z.moves mot'.plant
  exact ⟨_,rfl,r'.fits mot' alive tight gain works guard,hits⟩

end Cert
end OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE
