module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Turn.Fan
public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.TorqueAPI

/-!
# Running the test system on finite stages

All fixed twist requests work eventually, uniformly over stage placements.
Produces the stage signature for the Actor assembly.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch

namespace Turn

open Filter MPoly Twist
open scoped Topology

open Join

variable {μ : Type}

def move {n : ℕ} (k : Placement μ n) (p : Base μ) : Base μ :=
  (p.1, locate n k p.2)

lemma move_add {n : ℕ} (k : Placement μ n) (p q : Base μ) :
    move k (p+q) = move k p + q :=
  Prod.ext rfl (add_right_comm p.2 q.2 _)

lemma move_inf {n : ℕ} (k : Placement μ n) (p q : Base μ) :
    move k (p ⊓ q) = move k p ⊓ move k q :=
  Prod.ext rfl (locate_inf _ _ _ _)

/-! Always enough room on an entire mesh family. -/

lemma pad_add (t t' : Tw μ) : pad (t+t') = pad t + pad t' := by
  unfold pad
  rw [← fee_add, bill_add]
  rw [show rise (t+t') = rise t + rise t' from funext fun _ => bill_add ..]

lemma pad_mono {f : Poly μ} (hf : Good f) {x r : ℚ} (hx : 0 ≤ x) (hr : x ≤ r) :
    pad (atom f x) ≤ pad (atom f r) := by
  have hr' : (x : ℝ) ≤ r := by exact_mod_cast hr
  apply fee_mono
  · rw [bill_atom _ hf hx,bill_atom _ hf (hx.trans hr)]
    exact mul_le_mul_of_nonneg_right hr' ((h_nonneg f).trans (le_premium f))
  · intro i
    rw [rise,rise,bill_atom _ hf hx,bill_atom _ hf (hx.trans hr)]
    exact mul_le_mul_of_nonneg_right hr' (width_nonneg f i)

lemma chargeCell_le (w : Weights) (f g : Poly μ) {x y r : ℚ}
    (hx : 0 ≤ x) (hy : y ≤ r) :
    chargeCell w f g r x y ≤ chargeCell w f g r 0 r := by
  have hy' : (y : ℝ) ≤ r := by exact_mod_cast hy
  have h : (y : ℝ)-x ≤ (r : ℝ)-(0:ℚ) :=
    sub_le_sub hy' (by exact_mod_cast hx)
  exact fee_mono
    (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right hy' w.k_nonneg))
      (mul_le_mul_of_nonneg_right h (le_max_of_le_left (h_nonneg f))))
    (fun i => mul_le_mul_of_nonneg_right h (le_max_of_le_left (width_nonneg f i)))

lemma eval_fan {L : Type} [CompleteLattice L] (n : ℕ) (f : ℕ → Term μ)
    (b : Base μ × Tw μ → L) :
    (Term.fan n f).eval b = ⨆ i : Fin n, (f i).eval b := by
  induction n with
  | zero => exact le_antisymm bot_le (iSup_le fun i => Fin.elim0 i)
  | succ n ih =>
    rw [Term.fan,Term.eval,ih]
    refine le_antisymm (sup_le (iSup_le fun i => ?_) ?_) (iSup_le fun i => ?_)
    · exact le_iSup_of_le i.castSucc le_rfl
    · exact le_iSup_of_le (Fin.last n) le_rfl
    · rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp i.isLt) with h|h
      · exact le_sup_of_le_left (le_iSup_of_le (⟨i,h⟩ : Fin n) le_rfl)
      · rw [h]; exact le_sup_right

end Turn

namespace Strokes

open Turn Filter MPoly Twist Join

variable {I : Type} {U : Filter I} {N : I → ℕ} {m : I → Pin}
  {μ : Type} {A : Anch}
  {L : I → Type} [∀ i, CompleteLattice (L i)] [∀ i, Ranked (L i)] [∀ i, CutOK (L i)]
  {w : ∀ i, WPin A → L i} {u : I → Ultrafilter ℕ} {C : ∀ i, Cartridge μ (L i)}
  {K : ∀ i, A → L i}
  (S : Strokes U N m A w u C K)

def fielding (_ : Strokes U N m A w u C K) (i : I) : Fielding μ (L i) :=
  ⟨u i, m i, high μ (N i), (bandVol (total μ (N i)))⁻¹, C i⟩

def baseCut (i : I) (c : Context A μ) : L i :=
  (S.fielding i).cut (c.1.1,c.2) 0 ⊓ K i c.1.2

def placed (i : I) (k : Placement μ (N i)) (pt : Base μ × Tw μ) : L i :=
  (S.fielding i).cut (move k pt.1) pt.2

include S

lemma pinHigh (p : Pin) : ∀ᶠ i in U, p < m i := by
  have h : 0 < Pin.H := Pin.H_nonneg.lt_of_ne fun e => by
    have := Pin.width_H
    simp [← e] at this
  have hp : p < p + Pin.H := lt_add_of_pos_right p h
  exact (S.pin.eventually (eventually_ge_atTop _)).mono fun i => hp.trans_le

variable [Finite μ]

lemma fits (p : Base μ) (t : Tw μ) :
    ∀ᶠ i in U, ∀ k : Placement μ (N i), (S.fielding i).fits (move k p) t := by
  filter_upwards [S.pinHigh (p+pad t).1, S.marker.eventually
    (eventually_inside (p+pad t).2)] with i hm hi k
  rw [Fielding.fits,Fit, ← move_add]
  exact ⟨hm.le,(hi k).le_total⟩

lemma meshFits (p : Base μ) (t : Tw μ) (a : Weights)
    {f g : Poly μ} (hf : Good f) (hg : Good g) (r : ℚ) :
    ∀ᶠ i in U, ∀ k : Placement μ (N i), MeshFits (S.fielding i) (move k p) t a f g r := by
  filter_upwards [S.fits (p + chargeCell a f g r 0 r) (t + (atom f r + atom g r))]
    with i h k x y hx hxy hy
  specialize h k
  rw [move_add] at h
  refine le_trans (add_le_add (add_le_add le_rfl (chargeCell_le a f g hx hy)) ?_) h
  rw [marks]
  simp only [pad_add]
  exact add_le_add le_rfl (add_le_add (pad_mono hf hx (hxy.trans hy))
    (pad_mono hg (sub_nonneg.mpr hy) (sub_le_self _ (hx.trans hxy))))

variable [Nonempty μ] [SourcesAPI]

lemma works : ∀ᶠ i in U, (S.fielding i).Works := by
  filter_upwards [S.free,S.tells,S.marker.eventually (eventually_gt_atTop 0)] with i hu ht hn
  exact ⟨hu, inv_nonneg.mpr (bandVol_total_pos μ hn).le, ht, SourcesAPI.get hu⟩

variable [SceneAPI]

lemma obey {s t : Term μ} (req : Req s t) :
    ∀ᶠ i in U, ∀ k, s.eval (S.placed i k) ≤ t.eval (S.placed i k) := by
  cases req with
  | @mono p q hpq t =>
    filter_upwards [S.works, S.fits p t, S.fits q t] with i h h₁ h₂ k
    exact h.mono (h₁ k) (h₂ k) ⟨hpq.1,add_le_add hpq.2 le_rfl⟩
  | meet p q t =>
    filter_upwards [S.works, S.fits p t, S.fits q t] with i h h₁ h₂ k
    simp only [Term.eval,placed,move_inf]
    exact (h.inf (h₁ k) (h₂ k)).ge
  | @drop p t f r hf hr =>
    filter_upwards [S.works, S.fits p (t + atom f r), S.fits (p + charge f r) t] with i h h₁ h₂ k
    simp only [Term.eval,placed,move_add] at h₂ ⊢
    exact h.drop hf hr (h₁ k) (h₂ k)
  | @add p t f r s hf hr hs =>
    filter_upwards [S.works, S.fits p (t + atom f (r+s)), S.fits p (t + (atom f r + atom f s))]
      with i h h₁ h₂ k
    exact h.rewriteTwist (h₁ k) (h₂ k) (h.sources.add hf hr hs)
  | @mul p t f g r hf hg hr =>
    filter_upwards [S.works, S.fits p (t + atom (f*g) r), S.fits p (t + (atom f r + atom g r))]
      with i h h₁ h₂ k
    exact h.rewriteTwist (h₁ k) (h₂ k) (h.sources.mul hf hg hr)
  | @scalar p t a r ha hn hr =>
    filter_upwards [S.works, S.fits p (t + atom (MvPolynomial.C a) r),
      S.fits (p + spot ((r:ℝ) • Pin.log a)) t] with i h h₁ h₂ k
    simp only [Term.eval,placed,move_add] at h₂ ⊢
    exact h.unweave (h₁ k) (h₂ k) (h.sources.scalar _ ha hn hr)
  | @marker p t j r hr =>
    filter_upwards [S.works, S.fits p (t + atom (MvPolynomial.X j) r),
      S.fits (p + point j r) t] with i h h₁ h₂ k
    simp only [Term.eval,placed,move_add] at h₂ ⊢
    exact h.unweave (h₁ k) (h₂ k) (h.sources.marker _ _ hr)
  | @edge j c hc f hf hn r d hr hd p q len same =>
    filter_upwards [S.works, S.fits p (atom f r),
      S.fits q (atom (MvPolynomial.X j - MvPolynomial.C c) d)] with i h h₁ h₂ k
    refine h.edge j hc hf hn hr hd ?_ ?_ (h₁ k) (h₂ k)
    · exact (locate_sum (N i) k p.2 j).trans len
    · simp [move, locate, same]
  | ribbon p t hu hv hd hk =>
    refine Eventually.of_forall fun i k => ?_
    rw [Term.eval, eval_fan, eval_fan]
    exact (S.fielding i).ribbon (move k p) t hu hv hd hk
  | @mesh p t w f g hf hg hn r hr s =>
    filter_upwards [S.works,S.fits p (t + atom (f+g) r),S.meshFits p t w hf hg r]
      with i h hi hout k
    simp only [eval_fan,cell,Term.eval,placed,move_add]
    exact h.mesh _ _ _ hf hg hn hr (hi k) (hout k) s

lemma stage : StageLooks U N μ A (fun _ => rk) w := by
  refine ⟨S.baseCut, S.placed, ?_⟩
  constructor
  · intro p
    filter_upwards [S.works,S.pinHigh p.1,S.wire p] with i h hp hw
    rw [hw]
    exact congrArg (· ⊓ K i p.2) (h.pin hp)
  · intro p
    filter_upwards [S.works,S.pinHigh p.1,S.tellsAt p.2] with i h hp ha b hb
    have fit : (S.fielding i).fits (p.1,b) 0 := fit_zero.mpr ⟨hp.le,hb.le_total⟩
    exact h.anchor fit p.2 ha
  · intro p q
    filter_upwards [S.works,S.pinHigh p.1,S.pinHigh q.1,S.meet p.2 q.2] with i h hp hq hm b c hb hc
    have fit : (S.fielding i).fits (p.1,b) 0 := fit_zero.mpr ⟨hp.le,hb.le_total⟩
    have fit' : (S.fielding i).fits (q.1,c) 0 := fit_zero.mpr ⟨hq.le,hc.le_total⟩
    change (S.fielding i).cut ((p.1,b) ⊓ (q.1,c)) 0 ⊓ K i (p.2 ⊓ q.2) = _
    rw [h.inf fit fit', hm, inf_inf_inf_comm]
    rfl
  · intro p
    filter_upwards [S.top] with i ht k
    change _ = (S.fielding i).cut (move k p) 0 ⊓ K i ⊤
    rw [ht, inf_top_eq]
    rfl
  · intro p t
    filter_upwards [S.works,S.fits p t,S.top] with i h hp ht k
    change _ ≤ (S.fielding i).cut (move k (p + cost t)) 0 ⊓ K i ⊤
    rw [ht, inf_top_eq,move_add]
    exact h.paid (hp k)
  · intro p t a
    filter_upwards [S.works,S.fits p t,S.tellsAt a] with i h hp ha k
    change rk ((S.fielding i).cut (move k p) t ⊓
      ((S.fielding i).cut (move k (p + cost t)) 0 ⊓ K i a)) = _
    rw [move_add,← inf_assoc,inf_eq_left.mpr (h.paid (hp k)), ← vol_here k (p.attach a)]
    exact h.anchor (hp k) a ha
  · exact S.obey

omit S in
theorem torque : TorqueAPI where
  stage S := stage S

end Strokes
end OAI.NumberTheory.Langlands.BlochKato.TP.Torch
