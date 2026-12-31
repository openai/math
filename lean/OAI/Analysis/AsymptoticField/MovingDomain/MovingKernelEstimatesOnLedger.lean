module

public import OAI.Analysis.AsymptoticField.MovingDomain.KernelBoundsOnDiscs
import OAI.Analysis.AsymptoticField.MovingDomain.CompositionBounds
import OAI.Analysis.AsymptoticField.MatrixCD
import OAI.Analysis.AsymptoticField.Derivative


open OAI.Analysis.AsymptoticField.SmoothRepresentative
open OAI.Analysis.AsymptoticField.SpatialIntegral
open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis

noncomputable section
namespace AsymptoticField.MovingDomain

open AsymptoticField Set
open scoped FastCol Matrix Matrix.Norms.Elementwise

variable [Scale]

@[expose] public section
namespace Ledger

/-- Assumptions to pay on `L` for operators of gain order `m`.
The actual workspace `D` can extend further in time than `L.dom`:
only slices where we estimate need to match. -/
structure Passage (L : Ledger AsymptoticVector3) (D : Set (𝓡 × AsymptoticVector3))
    (Y : 𝓡 × AsymptoticVector3 → AsymptoticVector3) (m : ℕ) (G : ℝ) : Prop where
  ok : L.OK
  travel : Travel D Y
  fibre_eq : ∀ ⦃p⦄, p ∈ L.dom → fibre L.dom p.1 = fibre D p.1
  det : ∀ p ∈ L.dom, 1 ≤ ‖(frame Y p).det‖
  slip : L.Slip Y
  nonneg : 0 ≤ G
  gain : ∀ ⦃t x y⦄, (t, x) ∈ L.dom → (t, y) ∈ L.dom → ‖Y (t, x) - Y (t, y)‖ ^ m ≤ G

theorem Passage.sub {L D Y m G} (h : Passage L D Y m G) : L.dom ⊆ D :=
  fun p hp => show p.2 ∈ fibre D p.1 from h.fibre_eq hp ▸ hp

end Ledger
end

-- Uniform assumptions across private development.
variable {E : Type} {E₀ : ℕ → Type} [Model E E₀] [NormedAddCommGroup E] [NormedSpace 𝓡 E]
  [ModelVectorSpace E E₀] [ColFD E]
variable {F : Type} {F₀ : ℕ → Type} [Model F F₀] [NormedAddCommGroup F] [NormedSpace 𝓡 F]
  [ModelVectorSpace F F₀] [ColFD F]
variable {m : ℕ} {T : (AsymptoticVector3 → E) → AsymptoticVector3 → F}

variable {G A B H P Z : ℝ} {Ω : Set AsymptoticVector3} {x y : AsymptoticVector3}

namespace PassageProof

/-! ## Parameterized families

A sheet S over parameter space. Placements, source and response
live on S.dom × Ω. We test prices only in the parameter variable,
uniformly in the label. Temporal rays will be a special case.
-/

section

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  [ModelVectorSpace X X₀] [ColFD X]

/-- Geometry hypotheses for pricing a plain pull on S.
They also have crucial stability under small Lipschitz perturbations. -/
structure Deck (S : Sheet X) (Ω : Set AsymptoticVector3)
    (Y : X × AsymptoticVector3 → AsymptoticVector3) (m : ℕ) (G : ℝ) : Prop where
  travel : Travel (S.dom ×ˢ Ω) Y
  det : ∀ p ∈ S.dom ×ˢ Ω, 1 ≤ ‖(frame Y p).det‖
  keel : ∀ {t a}, Ray S t a → ∀ {x}, x ∈ Ω → ∀ {y}, y ∈ Ω →
    Keel (fun s => Y (t + s • a, x) - Y (t + s • a, y))
  nonneg : 0 ≤ G
  gain : ∀ {t}, t ∈ S.dom → ∀ {x}, x ∈ Ω → ∀ {y}, y ∈ Ω →
    ‖Y (t, x) - Y (t, y)‖ ^ m ≤ G

def Price (S : Sheet X) (Ω : Set AsymptoticVector3) (f : X × AsymptoticVector3 → E) (A : ℝ) :=
  ∀ x ∈ Ω, LineExtensionBound S (fun t => f (t, x)) A

structure Lip (S : Sheet X) (Ω : Set AsymptoticVector3)
    (Y w : X × AsymptoticVector3 → AsymptoticVector3) (H : ℝ) : Prop where
  nonneg : 0 ≤ H
  fare : ∀ {t a}, Ray S t a → ∀ {x}, x ∈ Ω → ∀ {y}, y ∈ Ω →
    Fare (fun s => w (t + s • a, x) - w (t + s • a, y))
      (H * ‖Y (t, x) - Y (t, y)‖)

variable {S : Sheet X} {Y w v : X × AsymptoticVector3 → AsymptoticVector3}
  {f : X × AsymptoticVector3 → E} {t : X}

omit [ColFD E] in
theorem price_pull (hT : CargoOp m T) (hy : Deck S Ω Y m G)
    (hf : Lading S.dom (S.dom ×ˢ Ω) f) (hp : Price S Ω f A) :
    Price S Ω (pullOp T (S.dom ×ˢ Ω) Y f) (A * G) := by
  intro x hx
  refine LineExtensionBound.mk' (mul_nonneg (hp x hx).nonneg hy.nonneg)
    ((COp.reg_pullOp hT.op hy.travel hf).ni.comp
      (NearlyInternalOn.id.prod (.const x)) (fun _ ht => ⟨ht, hx⟩)) ?_
  intro t a hr
  have h : RegularOn (fun s => t + s • a) slit := by fun_prop
  have ht := hr.stays _ zero_mem_slit
  exact hT.fare_emit_line hy.travel hf h (fun _ => hr.stays _)
    (fun _ hs => fibre_prod_of_mem (hr.stays _ hs) _)
    (hy.travel.reg.comp (h.prod (.const x)) (fun _ hs => ⟨hr.stays _ hs, hx⟩))
    (fun _ hw => hy.det _ ⟨ht, hw⟩) (hp x hx).nonneg hy.nonneg
    (fun y hw => (hp y hw).fare hr) (fun _ hw _ => ⟨hy.keel hr hx hw, hy.gain ht hx hw⟩)

/-! ### Stability of deck geometry

Smaller-than-one Lipschitz perturbation preserves all distances in
valuation (so also Jacobian determinants, by linearization).
Keel along rays persists by its own stability.
-/

section Comparison
open Filter Topology

theorem det_compare (A B : AsymptoticMatrix3) (h : ∀ u, ‖A *ᵥ u‖ ≤ ‖B *ᵥ u‖) :
    ‖A.det‖ ≤ ‖B.det‖ := by
  by_cases hb : B.det = 0
  · obtain ⟨v, hn, hz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hb
    have ha : A.det = 0 := Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hn, by simpa [hz] using h v⟩
    simp [ha, hb]
  change B.det ≠ 0 at hb
  have hm : ‖A * B⁻¹‖ ≤ 1 := relative_matrix hb.isUnit (by simpa only [one_mul])
  have e : A * B⁻¹ * B = A := by rw [mul_assoc, Matrix.nonsing_inv_mul _ hb.isUnit, mul_one]
  rw [← e, Matrix.det_mul, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _)
    ((norm_det_le _).trans (pow_le_one₀ (norm_nonneg _) hm))

theorem jacobianWithin_compare {f g : AsymptoticVector3 → AsymptoticVector3}
    (hf : RegularAt f x) (hg : RegularAt g x)
    (h : ∀ᶠ y in 𝓝 x, ‖f y - f x‖ ≤ ‖g y - g x‖) :
    ‖(jacobianWithin univ f x).det‖ ≤ ‖(jacobianWithin univ g x).det‖ := by
  refine det_compare _ _ (fun u => ?_)
  rw [jacobianWithin_mulVec, jacobianWithin_mulVec]
  exact dirDerivWithin_compare hf.diff hg.diff h u

end Comparison

section
variable {Y' : X × AsymptoticVector3 → AsymptoticVector3}
variable (hy : Deck S Ω Y m G) (hl : Lip S Ω Y (fun p => Y' p - Y p) H) (hlt : H < 1)
include hl hlt

omit [ColFD X] in
theorem perturb_norm (ht : t ∈ S.dom) (hx : x ∈ Ω) (he : y ∈ Ω) :
    ‖Y' (t, x) - Y' (t, y)‖ = ‖Y (t, x) - Y (t, y)‖ := by
  apply um_eq_rel hlt
  rw [sub_sub_sub_comm]
  simpa using (hl.fare (Ray.zero ht) hx he).bound zero_mem_slit

include hy

omit [ModelVectorSpace X X₀] [ColFD X] in
theorem Deck.perturb (hr : RegularOn Y' (S.dom ×ˢ Ω)) : Deck S Ω Y' m G := by
  have hd (p) (hp : p ∈ (S.dom ×ˢ Ω)) : 1 ≤ ‖(frame Y' p).det‖ := by
    have hn := (OpenRep.fibre hy.travel.op p.1).isOpen.mem_nhds (x := p.2) hp
    refine (hy.det p hp).trans <| jacobianWithin_compare ((hy.travel.reg.freeze _).regAt hn)
      ((hr.freeze _).regAt hn) ?_
    filter_upwards [hn] with x hx
    exact (perturb_norm hl hlt hp.1 hx.2 hp.2).ge
  refine ⟨⟨hy.travel.op, hr, ?_, fun p hp =>
    norm_pos_iff.mp (zero_lt_one.trans_le (hd p hp))⟩, hd, ?_, hy.nonneg, ?_⟩
  · intro t x hx y he e
    refine hy.travel.inj t hx he (sub_eq_zero.mp (norm_eq_zero.mp ?_))
    exact (perturb_norm hl hlt hx.1 hx.2 he.2).symm.trans
      (norm_eq_zero.mpr (sub_eq_zero.mpr e))
  · intro t a h x hx y he
    apply (hy.keel h hx he).perturb_rel _ hlt
    rw [zero_smul, add_zero]
    exact (hl.fare h hx he).congr (fun _ _ => sub_sub_sub_comm ..)
  · intro t ht x hx y he
    rw [perturb_norm hl hlt ht hx he]
    exact hy.gain ht hx he
end

/-!
## Swing in an extra slit

We extend S by a slit parameter. Prices there control
variation by transverse extraction: a Loan on the wider
sheet implies a Loan at the same price on S for the vertical
derivative through ε = 0.

Swing Y to Y + ε b w with small Lipschitz cost, ε the new
parameter. Deck hypotheses persist on the wider sheet.
We also check what prices there are on perturbation data
on this sheet; this will matter for mixed derivatives.
-/

def wide (S : Sheet X) : Sheet (X × 𝓡) :=
  ⟨S.dom ×ˢ slit,
   fun q => {p | Ray S q.1 p.1 ∧ Ray solo q.2 p.2}⟩

omit [ColFD X] in
theorem split {q p} (h : Ray (wide S) q p) : Ray S q.1 p.1 ∧ Ray solo q.2 p.2 := by
  rcases h.dir with g | rfl
  · exact g
  · exact ⟨.zero h.mem.1, .zero h.mem.2⟩

omit [ColFD X] in
theorem extract {f : X × 𝓡 → E} (h : LineExtensionBound (wide S) f A) :
    LineExtensionBound S (fun t => dirDerivWithin univ 1 (fun ε => f (t, ε)) 0) A :=
  LineExtensionBound.transverse h.ni
    (fun ε he => h.comp ⟨NearlyInternalOn.id.prod (.const ε), fun _ ht => ⟨ht, he⟩, fun _ a r =>
      ⟨(a, 0), .inl ⟨r, .zero he⟩, fun _ _ => by simp⟩⟩)
    (fun t ht => h.comp ⟨(NearlyInternalOn.const t).prod .id, fun _ he => ⟨ht, he⟩, fun _ b r =>
      ⟨(0, b), .inl ⟨.zero ht, r⟩, fun _ _ => by simp⟩⟩)

/-- Extend constantly. -/
def rest (f : X × AsymptoticVector3 → E) : (X × 𝓡) × AsymptoticVector3 → E :=
  fun p => f (feed Prod.fst p)

omit [ColFD X] in
theorem rest_dom (S : Sheet X) (Ω : Set AsymptoticVector3) :
    (wide S).dom ×ˢ univ ∩ feed Prod.fst ⁻¹' (S.dom ×ˢ Ω) = (wide S).dom ×ˢ Ω :=
  feed_domain (fun _ h => fibre_prod_of_mem h.1 _)

omit [ModelVectorSpace E E₀] [ColFD E] [ColFD X] in
theorem rest_lading (h : Lading S.dom (S.dom ×ˢ Ω) f) :
    Lading (wide S).dom ((wide S).dom ×ˢ Ω) (rest f) := by
  rw [← rest_dom S]
  exact h.base (h.op_base.prod openRep_slit) RegularOn.id.fst (fun _ h => h.1)

omit [ModelVectorSpace E E₀] [ColFD E] [ModelVectorSpace X X₀] [ColFD X] in
theorem rest_price (hp : Price S Ω f A) : Price (wide S) Ω (rest f) A :=
  fun x hx => (hp x hx).comp
    ⟨NearlyInternalOn.id.fst, fun _ h => h.1, fun _ p r => ⟨p.1, (split r).1.dir, fun _ _ => rfl⟩⟩

omit [ModelVectorSpace X X₀] [ColFD X] in
theorem rest_deck (hy : Deck S Ω Y m G) (ho : OpenRep S.dom) :
    Deck (wide S) Ω (rest Y) m G where
  travel := by
    rw [← rest_dom S]
    exact hy.travel.base (ho.prod openRep_slit) RegularOn.id.fst
  det p h := hy.det (feed Prod.fst p) ⟨h.1.1, h.2⟩
  keel r x hx y hy' := hy.keel (split r).1 hx hy'
  nonneg := hy.nonneg
  gain h x hx y hy' := hy.gain h.1 hx hy'

def turn (Y w : X × AsymptoticVector3 → AsymptoticVector3)
    (b : 𝓡) (p : (X × 𝓡) × AsymptoticVector3) :=
  rest Y p + (p.1.2 * b) • rest w p

/-- Parameter derivative. -/
def wind (u : X) (f : X × AsymptoticVector3 → E) := dirDerivWithin univ (u, 0) f

variable {b : 𝓡} {u : X}

omit [ModelVectorSpace E E₀] [ColFD E] [ModelVectorSpace X X₀] [ColFD X] in
theorem rest_deriv {q : X × 𝓡} (hf : RegularAt f (q.1, x)) (d : X × 𝓡) :
    HasRegularDerivAlongAt (q, x) (d, 0) (rest f) (wind d.1 f (q.1, x)) :=
  HasRegularDerivAlongAt.after (f := feed Prod.fst) f (by unfold feed; jets; rfl) hf

omit [ColFD X] in
theorem split_mul {q p} (r : Ray (wide S) q p) (b : 𝓡) :
    Fare (fun s => (q + s • p).2 * b) ‖b‖ := by
  simpa using (LineExtensionBound.fare_id.fare (split r).2).mul (LineExtensionBound.const _ b)

structure Impulse (S : Sheet X) (Ω : Set AsymptoticVector3)
    (Y : X × AsymptoticVector3 → AsymptoticVector3) (m : ℕ) (G : ℝ)
    (w : X × AsymptoticVector3 → AsymptoticVector3) (H : ℝ) (b : 𝓡) : Prop where
  op : OpenRep S.dom
  deck : Deck S Ω Y m G
  reg : RegularOn w (S.dom ×ˢ Ω)
  lip : Lip S Ω Y w H
  nz : b ≠ 0
  lt : ‖b‖ * H < 1

namespace Impulse
variable (h : Impulse S Ω Y m G w H b)
include h

omit [ModelVectorSpace X X₀] [ColFD X] in
theorem turn_lip :
    Lip (wide S) Ω (rest Y) (fun p => turn Y w b p - rest Y p) (‖b‖ * H) := by
  refine ⟨mul_nonneg (norm_nonneg _) h.lip.nonneg, ?_⟩
  intro q p r x hx y hy
  rw [mul_assoc]
  exact ((split_mul r b).smul (h.lip.fare (split r).1 hx hy)).congr
    (fun _ _ => by simp [turn, rest, feed, smul_sub])

omit [ModelVectorSpace X X₀] [ColFD X] in
theorem turn_deck : Deck (wide S) Ω (turn Y w b) m G := by
  have k := rest_deck h.deck h.op
  apply k.perturb h.turn_lip h.lt
  exact k.travel.reg.add ((RegularOn.id.fst.snd.mul (.const b)).smul
    (h.reg.comp (f := feed Prod.fst) (by unfold feed; fun_prop) (fun _ h => ⟨h.1.1, h.2⟩)))

omit [ColFD X] in
theorem turn_wind {q : X × 𝓡} (ht : q.1 ∈ S.dom) (hx : x ∈ Ω) (d : X × 𝓡) :
    wind d (turn Y w b) (q, x) =
      wind d.1 Y (q.1, x) + ((d.2 * b) • w (q.1, x) + (q.2 * b) • wind d.1 w (q.1, x)) := by
  have hn := h.deck.travel.nhds (p := (q.1, x)) ⟨ht, hx⟩
  have iy := rest_deriv (q := q) (h.deck.travel.reg.regAt hn) d
  have iw := rest_deriv (q := q) (h.reg.regAt hn) d
  unfold wind turn
  chain_cd
  simp [wind, rest, feed]

omit [ColFD X] in
theorem lip_wind (ht : Lip S Ω Y (wind u Y) P) (hz : Lip S Ω Y (wind u w) Z) :
    Lip (wide S) Ω (turn Y w b) (wind (u, 0) (turn Y w b)) (max P (‖b‖ * Z)) := by
  refine ⟨le_max_of_le_left ht.nonneg, ?_⟩
  intro q p r x hx y hy
  rw [perturb_norm h.turn_lip h.lt r.mem hx hy, max_mul_of_nonneg _ _ (norm_nonneg _), mul_assoc]
  have a := (split r).1
  apply ((ht.fare a hx hy).add ((split_mul r b).smul (hz.fare a hx hy))).congr
  intro s hs
  dsimp only
  rw [h.turn_wind (r.stays _ hs).1 hx, h.turn_wind (r.stays _ hs).1 hy]
  simp only [zero_mul, zero_smul, zero_add]
  rw [smul_sub, add_sub_add_comm]
  rfl

end Impulse

/-! ## Variation and prices -/

omit [ColFD E] [NormedAddCommGroup F] [NormedSpace 𝓡 F] [ColFD F] in
theorem pull_eq {P Q : Type} {D : Set (P × AsymptoticVector3)} {D' : Set (Q × AsymptoticVector3)}
    {Y : P × AsymptoticVector3 → AsymptoticVector3} {Y' : Q × AsymptoticVector3 → AsymptoticVector3}
    {f : P × AsymptoticVector3 → E} {f' : Q × AsymptoticVector3 → E}
    {t : P} {t' : Q}
    (hd : fibre D t = fibre D' t') (he : freeze Y t = freeze Y' t')
    (hg : freeze f t = freeze f' t') :
    pullOp T D Y f (t, x) = pullOp T D' Y' f' (t', x) := by
  change T (denPush (fibre D t) (freeze Y t) (freeze f t)) (freeze Y t x) = _
  rw [hd, he, hg]
  rfl

section
variable {Q : Type} {Q₀ : ℕ → Type} [Model Q Q₀] [NormedAddCommGroup Q] [NormedSpace 𝓡 Q]
  [ModelVectorSpace Q Q₀] [ColFD Q]

omit [ColFD E] [ColFD F] in
/-- The commutator depends only on its slice. -/
theorem comm_eq (hT : CargoOp m T) {U D U' D' Y' v' f'} {t' : Q}
    (hy : Travel D Y) (hf : Lading U D f)
    (hy' : Travel D' Y') (hf' : Lading U' D' f')
    (hd : fibre D t = fibre D' t')
    (he : freeze Y t = freeze Y' t') (hg : freeze f t = freeze f' t')
    (hv : EqOn (freeze v t) (freeze v' t') (fibre D t)) (hx : x ∈ fibre D t) :
    pullComm T D Y v f (t, x) = pullComm T D' Y' v' f' (t', x) := by
  have hx' : x ∈ fibre D' t' := hd ▸ hx
  unfold pullComm
  congr 1
  · rw [← ((COp.reg_pullOp hT.op hy hf).regAt (hy.nhds hx)).dirDerivWithin_right,
      ← ((COp.reg_pullOp hT.op hy' hf').regAt (hy'.nhds hx')).dirDerivWithin_right,
      show v (t, x) = v' (t', x) from hv hx]
    exact congrArg (fun k => dirDerivWithin univ _ k x) (funext fun _ => pull_eq hd he hg)
  · change T (denPush (fibre D t) (freeze Y t) (freeze (massDiv v f) t)) (freeze Y t x) =
      T (denPush (fibre D' t') (freeze Y' t') (freeze (massDiv v' f') t')) (freeze Y' t' x)
    rw [hd, he]
    refine congrArg (fun k => T k _) ((hy'.slice t').denPush_congr (fun _ _ => rfl) ?_)
    intro y hz
    have hw : y ∈ fibre D t := hd.symm ▸ hz
    unfold freeze massDiv
    have ee : frame v (t, y) = frame v' (t', y) :=
      jacobianWithin_congr (hv.eventuallyEq_of_mem ((OpenRep.fibre hy.op t).isOpen.mem_nhds hw))
    rw [ee, show f (t, y) = f' (t', y) from congrFun hg y,
      show v (t, y) = v' (t', y) from hv hw,
      ← (hf.reg.regAt (hy.nhds hw)).dirDerivWithin_right, ← (hf'.reg.regAt
        (hy'.nhds hz)).dirDerivWithin_right]
    unfold freeze at hg
    rw [hg]

omit [ColFD E] [ColFD F] [ColFD X] in
theorem comm_expansion {D} (p) :
    pullComm T D Y v f p = massDiv v (pullOp T D Y f) p -
      (frame v p).trace • pullOp T D Y f p - pullOp T D Y (massDiv v f) p := by
  rw [massDiv, add_sub_cancel_right, pullComm]

omit [ColFD E] [ColFD F] in
theorem reg_comm (hT : CargoOp m T) {U D} (hy : Travel D Y)
    (hf : Lading U D f) (hv : RegularOn v D) : RegularOn (pullComm T D Y v f) D := by
  have g := COp.reg_pullOp hT.op hy hf
  exact (((hv.massDiv g hy.isOpen).sub ((hv.frame hy.isOpen).trace.smul g)).sub
    (COp.reg_pullOp hT.op hy (hf.massDiv hv))).congr (fun _ _ => comm_expansion _)

end

variable (hT : CargoOp m T) (hy : Deck S Ω Y m G)
  (hf : Lading S.dom (S.dom ×ˢ Ω) f)
  (hp : Price S Ω f A) (hd : Price S Ω (wind u f) B) (ht : Lip S Ω Y (wind u Y) P)
  (hv : RegularOn v (S.dom ×ˢ Ω)) (hw : ∀ p ∈ S.dom ×ˢ Ω, frame Y p *ᵥ v p = w p)
  (hl : Lip S Ω Y w H) (hz : Lip S Ω Y (wind u w) Z)

include hy hf hv hw hl in
omit [ModelVectorSpace E E₀] [ColFD E] [ColFD X] in
theorem impulse (hb : b ≠ 0) (hs : ‖b‖ * H < 1) : Impulse S Ω Y m G w H b :=
  ⟨hf.op_base, hy, (hy.travel.reg_frame.mulVec hv).congr (fun p h => (hw p h).symm), hl, hb, hs⟩

def vertical (g : (X × 𝓡) × AsymptoticVector3 → F) (p : X × AsymptoticVector3) :=
  wind (0, 1) g ((p.1, 0), p.2)

include hT hf hw in
omit [ColFD E] [ColFD F] in
/-- Vertical derivative of the response reads off the commutator. -/
theorem Impulse.variation (h : Impulse S Ω Y m G w H b) {p : X × AsymptoticVector3}
    (hm : p ∈ S.dom ×ˢ Ω) :
    vertical (pullOp T ((wide S).dom ×ˢ Ω) (turn Y w b) (rest f)) p =
      b • pullComm T (S.dom ×ˢ Ω) Y v f p := by
  rcases p with ⟨t, x⟩
  have k := h.turn_deck.travel
  have a := rest_lading hf
  have ht : (t, 0) ∈ (wide S).dom := ⟨hm.1, zero_mem_slit⟩
  have h0 : ((t, 0), x) ∈ (wide S).dom ×ˢ Ω := ⟨ht, hm.2⟩
  -- Direction d derivative: source unchanged; hence commutator,
  -- along the label drift. It remains to identify this drift with v
  -- on this slice.
  let d : X × 𝓡 := (0, b⁻¹)
  have hh : (along (turn Y w b) ((t, 0), x)).1 ∈ (wide S).dom := ht
  have hz (y) (hy : y ∈ Ω) : dirDerivWithin univ (d, 0) (rest f) ((t, 0), y) = 0 := by
    have hn := h.deck.travel.nhds (p := (t, y)) ⟨hm.1, hy⟩
    rw [(rest_deriv (q := (t, 0)) (hf.reg.regAt hn) d).eqn]
    exact dirDerivWithin_zero_dir ..
  rw [vertical, wind, show ((0, 1), (0 : AsymptoticVector3)) =
    b • (d, 0) by simp [d, h.nz], dirDerivWithin_smul_dir,
    COp.dirDerivWithin_pullOp hT.op k a h0,
    pullOp, COp.emit_sub hT.op k a a hh (fun y hy => (hz y hy.2).trans (sub_self _).symm),
    sub_self, zero_add]
  have he : freeze (turn Y w b) (t, 0) = freeze Y t := by
    funext; simp [freeze, turn, rest, feed]
  refine congrArg (b • ·) (comm_eq hT k a h.deck.travel hf
    ((fibre_prod_of_mem ht _).trans (fibre_prod_of_mem hm.1 _).symm) he rfl ?_ h0)
  intro y hy
  have hp : (t, y) ∈ S.dom ×ˢ Ω := ⟨hm.1, hy.2⟩
  have hd : dirDerivWithin univ (d, 0) (turn Y w b) ((t, 0), y) = w (t, y) := by
    have hg : wind (0 : X) Y (t, y) = 0 := dirDerivWithin_zero_dir ..
    change wind d _ _ = _
    simpa [d, hg, h.nz] using h.turn_wind (q := (t, 0)) hm.1 hy.2 d
  have hr : frame (turn Y w b) ((t, 0), y) = frame Y (t, y) :=
    congrArg (fun g => jacobianWithin univ g y) he
  unfold freeze labelDrift
  rw [hd, sub_zero, hr, inv_mulVec_eq_iff (h.deck.travel.det _ hp).isUnit]
  exact (hw (t, y) hp).symm

variable {g : (X × 𝓡) × AsymptoticVector3 → F}

omit [ColFD X] in
/-- Vertical derivative through ε = 0 inherits price by exchange. -/
theorem Price.vertical (h : Price (wide S) Ω g A)
    (ho : IsOpen ((wide S).dom ×ˢ Ω)) (hr : RegularOn g ((wide S).dom ×ˢ Ω)) :
    Price S Ω (vertical g) A := by
  intro x hx
  refine (extract (h x hx)).congr (fun t ht => ?_)
  have k := hr.regAt (ho.mem_nhds (x := ((t, 0), x)) ⟨⟨ht, zero_mem_slit⟩, hx⟩)
  have r := k.comp (f := (·, x)) (by fun_prop)
  exact ((r.dirDerivWithin_right 1).trans (k.dirDerivWithin_left (0, 1))).symm

omit [ColFD F] [ColFD X] in
theorem comm_mixed {c : X × AsymptoticVector3 → F} {p}
    (hg : RegularAt g ((p.1, 0), p.2)) (hc : RegularAt c p)
    (he : vertical g =ᶠ[nhds p] fun p => b • c p) :
    b • wind u c p = vertical (wind (u, 0) g) p := by
  have k : dirDerivWithin univ (u, 0) (fun p => b • c p) p = b • wind u c p := by
    chain_cd [hc]
    simp [wind]
  rw [← k, ← dirDerivWithin_congr he]
  unfold vertical wind
  rw [hg.dirDerivWithin_comm]
  change dirDerivWithin univ _ (fun p : X × AsymptoticVector3 => cdVia
    (dirDerivWithin univ _ g) ((p.1, 0), p.2)) _ = _
  chain_cd
  · exact hg.cd _
  · rfl

include hT hy hf hp

include hv hw hl in
omit [ColFD E] in
theorem price_comm :
    Price S Ω (pullComm T (S.dom ×ˢ Ω) Y v f) (A * H * G) := by
  intro x hx
  apply LineExtensionBound.of_multiplier hl.nonneg (fun r => A * r * G) (by fun_prop)
  intro b hb hs
  have h := impulse hy hf hv hw hl hb hs
  have k := h.turn_deck
  have p := price_pull hT k (rest_lading hf) (rest_price hp)
  rw [← mul_assoc, mul_left_comm, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hb), mul_one]
  exact (p.vertical k.travel.isOpen (COp.reg_pullOp hT.op k.travel (rest_lading hf)) x hx).congr
    (fun t ht => (h.variation hT hf hw ⟨ht, hx⟩).symm)

include hd ht

omit [ColFD E] in
theorem price_wind :
    Price S Ω (wind u (pullOp T (S.dom ×ˢ Ω) Y f)) (max B (A * P) * G) := by
  intro x hx
  have r := price_comm hT hy hf hp (hy.travel.reg_labelDrift u 0)
    (fun p h => (hy.travel.mulVec_labelDrift h u 0).trans (sub_zero _)) ht x hx
  rw [max_mul_of_nonneg _ _ hy.nonneg]
  exact ((price_pull hT hy (hf.cd _) hd x hx).add r).congr
    (fun _ ht => COp.dirDerivWithin_pullOp hT.op hy.travel hf ⟨ht, hx⟩ _)

include hv hw hl hz

omit [ColFD E] in
/-- For derivative of commutator:
* Price primary derivative of the swung response (in the original parameter),
  using price_wind with wider-sheet data.
* Take vertical derivative through zero, still paid.
* Obtain b times the derivative in question, by mixed derivative symmetry
  and the first variation identity.
* Optimize in b. -/
theorem price_wind_comm :
    Price S Ω (wind u (pullComm T (S.dom ×ˢ Ω) Y v f)) (max (max B (A * P) * H) (A * Z) * G) := by
  intro x hx
  apply LineExtensionBound.of_multiplier hl.nonneg
    (fun r => max (max B (A * P) * r) (A * Z) * G) (by fun_prop)
  intro b hb hs
  have h := impulse hy hf hv hw hl hb hs
  have hd' : Price (wide S) Ω (wind (u, 0) (rest f)) B := fun y hy' =>
    (rest_price hd y hy').congr (fun q hq =>
      (rest_deriv (hf.reg.regAt (hy.travel.nhds ⟨hq.1, hy'⟩)) (u, 0)).eqn)
  have k := h.turn_deck
  have p := price_wind hT k (rest_lading hf) (rest_price hp) hd' (h.lip_wind ht hz)
  have r := COp.reg_pullOp hT.op k.travel (rest_lading hf)
  have e : ‖b‖ * (max (max B (A * P) * ‖b‖⁻¹) (A * Z) * G) =
      max B (A * max P (‖b‖ * Z)) * G := by
    rw [← mul_assoc, mul_max_of_nonneg _ _ (norm_nonneg _), mul_left_comm,
      mul_inv_cancel₀ (norm_ne_zero_iff.mpr hb), mul_one, mul_left_comm,
      mul_max_of_nonneg _ _ (hp x hx).nonneg, max_assoc]
  rw [e]
  refine (p.vertical k.travel.isOpen (r.cds_univ k.travel.isOpen [_]) x hx).congr ?_
  intro t h'
  have hn := hy.travel.nhds (p := (t, x)) ⟨h', hx⟩
  exact comm_mixed (r.regAt (k.travel.nhds ⟨⟨h', zero_mem_slit⟩, hx⟩))
    ((reg_comm hT hy.travel hf hv).regAt hn)
    (Filter.mem_of_superset hn (fun _ => h.variation hT hf hw))

end

end PassageProof

variable {L : Ledger AsymptoticVector3} {U : Set 𝓡} {D : Set (𝓡 × AsymptoticVector3)} {t : 𝓡}
  {Y w v : 𝓡 × AsymptoticVector3 → AsymptoticVector3} {f : 𝓡 × AsymptoticVector3 → E}

namespace PassageProof

/-! ## Localizing to scenes

Keep workspace Ω fixed and work over a time sheet with presentable
open domain; the actual D extends it. Every temporal ray we need
fits in such a scene.
-/

structure Scene (L : Ledger AsymptoticVector3) (D : Set (𝓡 × AsymptoticVector3))
    (Y : 𝓡 × AsymptoticVector3 → AsymptoticVector3)
    (m : ℕ) (G : ℝ) (S : Sheet 𝓡) (Ω : Set AsymptoticVector3) : Prop where
  passage : Ledger.Passage L D Y m G
  full : ∀ t ∈ S.dom, fibre L.dom t = Ω
  width : ∀ {t a}, Ray S t a → a ∈ L.clock.width t
  op : OpenRep S.dom
  space : OpenRep Ω
  inhabited : Ω.Nonempty

omit [ModelVectorSpace E E₀] [ColFD E] in
theorem timely (hy : Ledger.Passage L D Y m G)
    (h : ∀ {S Ω}, Scene L D Y m G S Ω → Price S Ω f A) : Timely L f A := by
  rintro ⟨t, x⟩ hp b hb
  have ht := hy.ok.time hp
  obtain ⟨V, op, same, hv⟩ : ∃ V, OpenRep V ∧ (∀ s ∈ V, L.clock.same t s) ∧
      ∀ s ∈ slit, t + s * b ∈ V := by
    by_cases hn : b = 0
    · exact ⟨_, .ball t (L.clock.span t),
        fun _ hs => ((dist_eq_norm ..).symm.trans_lt hs).le, by simp [hn, hy.ok.clock.pos ht]⟩
    refine ⟨(fun s => (s - t) / b) ⁻¹' slit,
      openRep_slit.preimage (by simp only [div_eq_mul_inv]; fun_prop), ?_, by simp [hn]⟩
    exact fun s hs => by simpa [hn] using hy.ok.clock.same_slit ht hb hs
  have scene : Scene L D Y m G (L.clock.sheet.restrict V) (fibre L.dom t) := by
    refine ⟨hy, ?_, ?_, op, hy.fibre_eq hp ▸ (OpenRep.fibre hy.travel.op) t, x, hp⟩
    · exact fun s hs => Set.ext fun _ => hy.ok.time_iff ht (same s hs)
    · intro s a r
      rcases r.dir with ha | rfl
      · exact ha
      · exact hy.ok.clock.zero (hy.ok.clock.mem ht (same s r.mem))
  exact (h scene x hp).fare (x := t) ⟨.inl hb, hv⟩

variable {S : Sheet 𝓡}

namespace Scene

variable (h : Scene L D Y m G S Ω)
include h

theorem mem : (S.dom ×ˢ Ω) ⊆ L.dom :=
  fun p hp => show p.2 ∈ fibre L.dom p.1 from by rw [h.full _ hp.1]; exact hp.2

theorem sub : (S.dom ×ˢ Ω) ⊆ D := h.mem.trans h.passage.sub

theorem deck : Deck S Ω Y m G where
  travel := h.passage.travel.mono (h.op.prod h.space) h.sub
  det _ hp := h.passage.det _ (h.mem hp)
  keel := by
    intro t a r x hx y hy
    simpa using h.passage.slip (h.mem (a := (t, x)) ⟨r.mem, hx⟩)
      (h.mem (a := (t, y)) ⟨r.mem, hy⟩) (a, 0) (.inl ⟨rfl, h.width r⟩)
  nonneg := h.passage.nonneg
  gain ht x hx y hy := h.passage.gain (h.mem ⟨ht, hx⟩) (h.mem ⟨ht, hy⟩)

omit [ModelVectorSpace E E₀] [ColFD E] in
theorem price (hp : LineExtensionBound L f A) : Price S Ω f A := by
  intro x hx
  refine hp.comp ⟨NearlyInternalOn.id.prod (.const x), fun _ ht => h.mem ⟨ht, hx⟩, fun _ a r => ?_⟩
  exact ⟨(a, 0), .inl (.inl ⟨rfl, h.width r⟩), fun _ _ => by simp⟩

theorem lip (hl : L.Lips Y w H) : Lip S Ω Y w H :=
  ⟨hl.nonneg, fun r _ hx _ hy =>
    hl.fare (h.mem ⟨r.mem, hx⟩) (h.mem ⟨r.mem, hy⟩) _ (h.width r)⟩

theorem fibre_all (ht : t ∈ S.dom) : fibre D t = Ω := by
  obtain ⟨x, hx⟩ := h.inhabited
  exact (h.passage.fibre_eq (h.mem (a := (t, x)) ⟨ht, hx⟩)).symm.trans (h.full _ ht)

theorem fibre_scene (ht : t ∈ S.dom) : fibre D t = fibre (S.dom ×ˢ Ω) t :=
  (h.fibre_all ht).trans (fibre_prod_of_mem ht _).symm

omit [ModelVectorSpace E E₀] [ColFD E] in
theorem lading (hf : Lading U D f) : Lading S.dom (S.dom ×ˢ Ω) f := by
  obtain ⟨x, hx⟩ := h.inhabited
  have e : S.dom ×ˢ univ ∩ feed id ⁻¹' D = (S.dom ×ˢ Ω) := feed_domain (fun _ ht => h.fibre_all ht)
  rw [← e]
  exact hf.base h.op RegularOn.id (fun t ht => (hf.world (h.sub (a := (t, x)) ⟨ht, hx⟩)).1)

omit [ColFD E] [NormedAddCommGroup F] [NormedSpace 𝓡 F] [ColFD F] in
theorem pull : EqOn (pullOp T D Y f) (pullOp T (S.dom ×ˢ Ω) Y f) (S.dom ×ˢ Ω) :=
  fun _ hp => pull_eq (h.fibre_scene hp.1) rfl rfl

omit [ColFD E] [ColFD F] in
theorem comm : EqOn (pullComm T D Y v f) (pullComm T (S.dom ×ˢ Ω) Y v f) (S.dom ×ˢ Ω) := by
  intro p hp
  have e := (h.pull (T := T) (f := f)).eventuallyEq_of_mem (h.deck.travel.nhds hp)
  rw [pullComm, pullComm, dirDerivWithin_congr e, h.pull hp]

end Scene

omit [ModelVectorSpace E E₀] [ColFD E] in
theorem Price.congr {g} (hp : Price S Ω f A) (e : EqOn g f (S.dom ×ˢ Ω)) :
    Price S Ω g A :=
  fun x hx => (hp x hx).congr (fun _ hs => e ⟨hs, hx⟩)

omit [ModelVectorSpace E E₀] [ColFD E] in
theorem Price.dot_congr {g} (hp : Price S Ω (wind 1 f) A)
    (h : Scene L D Y m G S Ω) (e : EqOn g f (S.dom ×ˢ Ω)) :
    Price S Ω (dot g) A :=
  hp.congr (fun _ hm => dirDerivWithin_congr (e.eventuallyEq_of_mem (h.deck.travel.nhds hm)) _)

/-! ## Spatial ray -/

omit [ColFD E] in
theorem reparam {S Ω : Set AsymptoticVector3}
    {Y Z : AsymptoticVector3 → AsymptoticVector3} {f : AsymptoticVector3 → E}
    (hy : IsChange Ω Y) (hz : Place S Z) (hm : MapsTo Z S Ω) (hs : SurjOn Z S Ω) :
    denPush S (Y ∘ Z) (f ∘ Z) = denPush Ω Y f := by
  rw [hy.denPush_comp hz.toIsChange hm]
  refine hy.denPush_congr (fun _ _ => rfl) ?_
  intro y h
  obtain ⟨x, hx, rfl⟩ := hs h
  rw [hz.denPush_apply hx, hz.vol x hx, abs_one, inv_one, one_smul]
  rfl

omit [ColFD E] in
/-- At fixed ledger time. Relabel by simultaneous translation along
the ray: volume preserving and carries the workspace onto itself.
Now use the temporal estimate for this motion on a slit;
the density push is unchanged by this reparametrization. -/
theorem space_test (hT : CargoOp m T) (hy : Ledger.Passage L D Y m G)
    (hf : Lading U D f) (hp : LineExtensionBound L f A)
    (hx : (t, x) ∈ L.dom) {u} (hu : ‖L.cap t u‖ < 1) :
    Fare (fun s => pullOp T D Y f (t, x + s • u)) (A * G) := by
  let Ω := fibre L.dom t
  let W := slit ×ˢ Ω
  have eΩ : Ω = fibre D t := hy.fibre_eq hx
  have e : slit ×ˢ univ ∩ feed (fun _ => t) ⁻¹' D = W := feed_domain (fun _ _ => eΩ.symm)
  have k := hy.travel.base openRep_slit (.const t)
  have kf := hf.base openRep_slit (.const t) (fun _ _ => (hf.world (hy.sub hx)).1)
  rw [e] at k kf
  have add {y s} (hy' : y ∈ Ω) (hs : s ∈ slit) : s • u + y ∈ Ω := by
    rw [add_comm]
    simpa [Ω, Ledger.sheet] using (hy.ok.space_ray (p := (t, y)) hy' hu).stays s hs
  have sub {y s} (hy' : y ∈ Ω) (hs : s ∈ slit) : -(s • u) + y ∈ Ω := by
    rw [← neg_smul]
    exact add hy' (by simpa [slit] using hs)
  let Z := fun p : 𝓡 × AsymptoticVector3 => p.1 • u + p.2
  let Y' := fun p => Y (t, Z p)
  let f' := fun p => f (t, Z p)
  have r : RegularOn (fun s => s • u) slit := by fun_prop
  have hz : Move W Z :=
    (Move.add_base openRep_slit r).mono k.op (fun _ h => ⟨h.1, trivial⟩)
  have h : Travel W Y' :=
    k.comp hz.toTravel (fun _ h => ⟨h.1, add h.2 h.1⟩)
  have g : Lading slit W f' := kf.translate r
    (fun _ h => ⟨h.1, add h.2 h.1⟩) (fun _ h => ⟨h.1, sub h.2 h.1⟩)
  have r' := h.reg.comp (RegularOn.id.prod (.const x)) (fun _ hs => ⟨hs, hx⟩)
  have h0 (y) : Y' (0, y) = Y (t, y) := by simp [Y', Z]
  have hd (y) (hy' : y ∈ Ω) : 1 ≤ ‖(frame Y' (0, y)).det‖ := by
    have q : frame Y' (0, y) = frame Y (t, y) :=
      congrArg (fun f => jacobianWithin univ f y) (funext h0)
    rw [q]
    exact hy.det _ hy'
  have hc (y) (hy' : y ∈ Ω) : Fare (fun s => f' (s, y)) A := by
    simp only [f', Z, add_comm _ y]
    exact hp.space_fare hy.ok hy' hu
  refine (hT.fare_emit h g r' hd hp.nonneg hy.nonneg hc ?_).congr ?_
  · intro y hy' _
    constructor
    · have hs := hy.slip hx hy' (0, u) (.inr ⟨rfl, hu⟩)
      simp only [Y', Z, add_comm _ x, add_comm _ y]
      simpa using hs
    · rw [h0, h0]
      exact hy.gain hx hy'
  · intro s hs
    have hm : MapsTo (freeze Z s) (fibre W s) (fibre D t) :=
      fun _ hh => eΩ ▸ add hh.2 hs
    have hj : SurjOn (freeze Z s) (fibre W s) (fibre D t) :=
      fun y hh => ⟨_, ⟨hs, sub (eΩ.symm ▸ hh) hs⟩, add_neg_cancel_left ..⟩
    dsimp only
    rw [add_comm]
    exact congrArg (fun f => T f (Y' (s, x))) (reparam (f := freeze f t)
      (hy.travel.slice t) (hz.place s) hm hj).symm

/-! ## Ledger estimates -/

theorem hasLineExtensionBound_div (ho : L.OK)
    (hv : HasLineExtensionBound L v) (hf : HasLineExtensionBound L f) :
    HasLineExtensionBound L (massDiv v f) := by
  have h (i : Fin 3) :=
    (((hv.loan.apply i).smul hf.loan).filed.cd ho.sheet (0, asymptoticUnitVec i)).loan
  refine (LineExtensionBound.sum_univ_jetMax h).filed.congr ?_
  intro p hp
  have hn := ho.sheet.open_dom.mem_nhds hp
  exact massDiv_eq ((hv.reg ho.sheet).regAt hn) ((hf.reg ho.sheet).regAt hn)

end PassageProof

namespace CargoOp
open PassageProof

variable (hT : CargoOp m T) (hy : Ledger.Passage L D Y m G)
  (hf : Lading U D f) (hp : LineExtensionBound L f A)
  (hd : LineExtensionBound L (dot f) B) (ht : L.Lips Y (dot Y) P)
  (hv : RegularOn v D) (hF : HasLineExtensionBound L v)
  (hw : ∀ p ∈ L.dom, frame Y p *ᵥ v p = w p)
  (hl : L.Lips Y w H) (hz : L.Lips Y (dot w) Z)

include hT hy hf hp

omit [ColFD E] in
/-- Pullback price (inputs are label densities).

This uses both temporal and spatial ray estimates. The remaining
prices need only be checked temporally: by this result and
expressions in filed quantities, outputs are fileable; hence temporal
estimates suffice for full estimates (temporal improvement lemma). -/
public theorem lineExtensionBound_pull : LineExtensionBound L (pullOp T D Y f) (A * G) :=
  LineExtensionBound.of_both hy.ok (mul_nonneg hp.nonneg hy.nonneg)
    ((COp.reg_pullOp hT.op hy.travel hf).ni.mono hy.sub)
    (timely hy (fun h =>
      (price_pull hT h.deck (h.lading hf) (h.price hp)).congr h.pull))
    (fun _ hx _ hu => space_test hT hy hf hp hx hu)

include hd ht in
omit [ColFD E] in
/-- Price of time derivative of pullback; charges for time derivative
of input or Lipschitz cost of placement velocity. -/
public theorem lineExtensionBound_dot : LineExtensionBound L
    (dot (pullOp T D Y f)) (max B (A * P) * G) := by
  apply ((lineExtensionBound_pull hT hy hf hp).filed.cd hy.ok.sheet _).improve hy.ok
    (mul_nonneg (le_max_of_le_left hd.nonneg) hy.nonneg)
  exact timely hy (fun h =>
    (price_wind hT h.deck (h.lading hf) (h.price hp) (h.price hd) (h.lip ht)).dot_congr h h.pull)

include hv hF hw hl

/-- Commutator price, charging for Lipschitz cost along label flow. More precisely
we charge Lipschitz cost of the induced physical displacement field, in pair
estimates for physical distances (only tested along temporal rays). -/
public theorem lineExtensionBound_comm : LineExtensionBound L (pullComm T D Y v f) (A * H * G) := by
  have tr : HasLineExtensionBound L.sheet (fun p => (frame v p).trace) := by
    apply (hasLineExtensionBound_div hy.ok hF (LineExtensionBound.const _ (1 : 𝓡)).filed).congr
    intro p _
    rw [massDiv, dirDerivWithin_const, zero_add, smul_eq_mul, mul_one]
  have k := lineExtensionBound_pull hT hy hf hp
  have k' := lineExtensionBound_pull hT hy (hf.massDiv hv)
    (hasLineExtensionBound_div hy.ok hF hp.filed).loan
  have g := (hasLineExtensionBound_div hy.ok hF k.filed).loan
  apply (((g.sub (tr.loan.smul k)).sub k').filed.congr (fun _ _ => comm_expansion _)).improve
    hy.ok (mul_nonneg (mul_nonneg hp.nonneg hl.nonneg) hy.nonneg)
  exact timely hy (fun h =>
    (price_comm hT h.deck (h.lading hf) (h.price hp) (hv.mono h.sub)
      (fun _ hp => hw _ (h.mem hp)) (h.lip hl)).congr h.comm)

include hd ht hz

/-- Price of time derivative of commutator, also charging for time
derivative of induced displacement. -/
public theorem lineExtensionBound_dot_comm :
    LineExtensionBound L (dot (pullComm T D Y v f)) (max (max B (A * P) * H) (A * Z) * G) := by
  apply ((lineExtensionBound_comm hT hy hf hp hv hF hw hl).filed.cd hy.ok.sheet _).improve hy.ok
    (mul_nonneg (le_max_of_le_right (mul_nonneg hp.nonneg hz.nonneg)) hy.nonneg)
  exact timely hy (fun h =>
    (price_wind_comm hT h.deck (h.lading hf) (h.price hp) (h.price hd) (h.lip ht) (hv.mono h.sub)
      (fun _ hp => hw _ (h.mem hp)) (h.lip hl) (h.lip hz)).dot_congr h h.comm)

end CargoOp

end AsymptoticField.MovingDomain

end

end OAI.Analysis
