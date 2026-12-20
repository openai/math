module
public import OAI.NumberTheory.HeckeWeil.T.Comparison
public import OAI.NumberTheory.HeckeWeil.T.Basic
public import OAI.NumberTheory.HeckeWeil.T.FeeAPI

/-!
# Hub band with row fees
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.Transcendence Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis (soft)
open scoped Classical

variable {K R D : Type} [Field K] [Finite R] [Finite D]

open Gen

variable {C : Tariff K} {r : ℝ} {g h : Gen K R}

namespace Price

variable (P : Price Site C) (r)

/-- Price with row fees. -/
def band (g : Gen K R) (a : Site) (w : R → ℝ) : WithBot ℝ :=
  P.score (g.place r a) (pairScore w g.s) g.tensor

omit [Field K] [Finite R] in
lemma sc_band (g : Gen K R) (a : Site) (w : R → ℝ) :
    (g.place r a).Score (pairScore w g.s) :=
  .add (.site a (fun _ _ h => congrArg w (h.1 rfl))) (Ctx.sc_place ..)

lemma hub_band (g : Gen K R) (J : ℝ) :
    P.hubPrice r g J = P.band r g (hub J) 0 := by
  unfold band hubPrice; congr 1; ext; simp [pairScore]

lemma fee_band (g : Gen K R) (J : ℝ) (w : R → ℝ) :
    P.feeReal r g J w = (P.band r g (hub J) w).unbotD 0 := rfl

lemma hub_fee (g : Gen K R) (J : ℝ) : P.hubReal r g J = P.feeReal r g J 0 := by
  rw [hubReal, hub_band, fee_band]

lemma fee_coe (hg : g.tensor ≠ 0) (J : ℝ) (w : R → ℝ) :
    ↑(P.feeReal r g J w) = P.band r g (hub J) w :=
  P.coe_sc (Ctx.sep_place ..) _ hg

lemma hub_coe (hg : g.tensor ≠ 0) (J : ℝ) :
    ↑(P.hubReal r g J) = P.hubPrice r g J := by
  rw [hub_fee, fee_coe r P hg, hub_band]

lemma band_dist (g : Gen K R) (w : R → ℝ) (a b : Site) :
    P.band r g b w ≤ P.band r g a w + ↑(dist a b * Real.log (Nat.card R)) :=
  ((P.flux_atom a b).prod_right _).score (sc_band ..) _

lemma band_wire [Fintype R] (x : Plane) (a : Site) (w : R → ℝ) :
    P.band r (wire K R x) a w = soft (dist a (cloud r x) + C.c) (fun i => ↑(w i)) := by
  have h := P.ghz_score (Finset.insert_nonempty a ({cloud r x} : Finset Site)) w (fun _ => 1)
  rw [width_pair] at h
  simp only [Tariff.scalar_one, zero_add] at h
  rw [← h]; symm
  refine P.sc_embed (fun i => (i, i)) (fun _ _ e => congrArg Prod.fst e) ?_ ?_ ?_ ?_
  · intro b i j
    constructor
    · intro h
      refine ⟨fun e => h (by simp [e]), ?_⟩
      rintro _ e rfl
      exact h (by simp [← e])
    · rintro ⟨h, k⟩ hb
      rcases Finset.mem_insert.mp hb with e | e
      · exact h e
      · exact k x (Finset.mem_singleton.mp e).symm rfl
  · simp [pairScore, Gen.wire]
  · simp [tensor, Gen.wire]
  · rintro ⟨i, j⟩ h
    replace h : i = j := by simpa [tensor, Gen.wire, Matrix.one_apply] using h
    exact ⟨i, Prod.ext rfl h⟩

lemma hub_wire (x : Plane) (J : ℝ) :
    P.hubReal r (wire K R x) J = (dist (hub J) (cloud r x) + C.c) * Real.log (Nat.card R) := by
  let := Fintype.ofFinite R
  rw [hubReal, hub_band, band_wire]
  cases isEmpty_or_nonempty R
  · simp
  · simp only [Pi.zero_apply, OAI.NumberTheory.ExtendedRiemannHypothesis.soft_const, WithBot.coe_zero, zero_add, Nat.card_eq_fintype_card]
    rfl

lemma band_prod (g : Gen K R) (h : Gen K D) (a : Site) (w : R → ℝ) (v : D → ℝ) :
    P.band r (g.prod h) a (pairScore w v) = P.band r g a w + P.band r h a v := by
  rw [band, band, band, ← P.sc_prod (sc_band ..) (sc_band ..)]
  refine P.sc_iso (Equiv.prodProdProdComm ..) ?_ ?_ (fun _ => rfl)
  · intro x i j
    constructor
    · rintro ⟨h, k⟩
      exact ⟨⟨fun e => congrArg (fun z : R × D => z.1) (h e), fun _ e => (k _ e).1⟩,
        ⟨fun e => congrArg (fun z : R × D => z.2) (h e), fun _ e => (k _ e).2⟩⟩
    · rintro ⟨⟨h, k⟩, ⟨p, q⟩⟩
      exact ⟨fun e => Prod.ext (h e) (p e), fun _ e => ⟨k _ e, q _ e⟩⟩
  · intro i; exact add_add_add_comm ..

lemma fee_product {h : Gen K D} (hg : g.tensor ≠ 0) (hh : h.tensor ≠ 0)
    (J : ℝ) (w : R → ℝ) (v : D → ℝ) :
    P.feeReal r (g.prod h) J (pairScore w v) = P.feeReal r g J w + P.feeReal r h J v := by
  rw [fee_band, band_prod, ← P.fee_coe r hg, ← P.fee_coe r hh, ← WithBot.coe_add]; rfl

lemma hub_product {h : Gen K D} (hg : g.tensor ≠ 0) (hh : h.tensor ≠ 0) (J : ℝ) :
    P.hubReal r (g.prod h) J = P.hubReal r g J + P.hubReal r h J := by
  rw [hub_fee, hub_fee, hub_fee, ← P.fee_product r hg hh]; congr 1; ext; simp [pairScore]

lemma band_shift (g : Gen K R) (a : Site) (w : R → ℝ) (c : ℝ) :
    P.band r (g.shift c) a w = P.band r g a w + ↑c :=
  P.sc_shift (sc_band r (g.shift c) a w) (sc_band r g a w) _ (fun _ _ => (add_assoc ..).symm)

lemma band_add (g : Gen K R) (a : Site) (w : R → ℝ) (c : ℝ) :
    P.band r g a (fun i => w i + c) = P.band r g a w + ↑c :=
  P.sc_shift (sc_band ..) (sc_band ..) _ (fun _ _ => add_right_comm ..)

lemma fee_plus (hg : g.tensor ≠ 0) (J : ℝ) (w : R → ℝ) (c : ℝ) :
    P.feeReal r (g.shift c) J w = P.feeReal r g J w + c := by
  rw [fee_band, band_shift, ← P.fee_coe r hg, ← WithBot.coe_add]; rfl

lemma hub_shift (hg : g.tensor ≠ 0) (J c : ℝ) :
    P.hubReal r (g.shift c) J = P.hubReal r g J + c := by
  rw [hub_fee, hub_fee, fee_plus r P hg]

lemma band_rows (g : Gen K R) (e : D ≃ R) (a : Site) (w : R → ℝ) :
    P.band r (g.rows e) a (w ∘ e) = P.band r g a w := by
  refine P.sc_iso (e.prodCongr (.refl _)) ?_ (fun _ => rfl) (fun _ => rfl)
  intro x i j
  exact and_congr (imp_congr_right fun _ => e.apply_eq_iff_eq.symm) Iff.rfl

lemma band_iso {e} (he : Iso g h e) (a : Site) (w : R → ℝ) :
    P.band r g a w = P.band r h a w := by
  refine P.sc_iso ((Equiv.refl _).prodCongr e) ?_ ?_ (fun i => he.tensor ..)
  · simp [place, he.rel]
  · simp [pairScore, he.s]

lemma hub_subsingleton [Subsingleton R] (g : Gen K R) (i : R) (J : ℝ) :
    P.hubReal r g J = P.scoreReal (g.view.map (cloud r)) g.s (g.T i) := by
  refine congrArg (WithBot.unbotD 0)
    (P.sc_iso ⟨Prod.snd, Prod.mk i, ?_, fun _ => rfl⟩ ?_ (fun _ => rfl) ?_)
  · exact fun _ => Prod.ext (Subsingleton.elim ..) rfl
  · exact fun _ _ _ => and_iff_right (fun _ => Subsingleton.elim ..)
  · rintro ⟨j, x⟩; rw [Subsingleton.elim j i]; rfl

lemma hub_empty [IsEmpty R] (g : Gen K R) (J : ℝ) : P.hubReal r g J = 0 := by
  unfold hubReal hubPrice
  rw [Subsingleton.elim g.tensor 0, P.sc_zero]; rfl

end Price

end OAI.NumberTheory.HeckeWeil.T
