module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Avg.OAverageRaw
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Peel

/-!
# Reading the real moving Hamiltonian across a synthesis axis

Here we pass from the single-axis optical averaging certificate
(`Passage.Claim`) to real Hamiltonians with controlled 4D shell error
(`Plate.error4`). In preparation also for casting the generating function
in a slot grammar, we want some very simple lemmas that can be applied
probe-by-probe (not on the ambient phase space with uniform bounds).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Kinnear

set_option autoImplicit false

public section

noncomputable section

open ZoomCalc Avg Set

variable [Zoom] {i : Type} {P P' : Passage i} {θ θ' : Clock i}
  {H H' : OP i} {Ω : Port} {z z' : Plate.Full K} {c s : K} {p : ℝ}

@[expose] def gen (P : Passage i) (θ : Clock i) : K → Plate.FullFn K :=
  fun s z => (P.gen s (θ,z)).re

theorem gen_zero (h : ∀ ℓ, P.G ℓ (θ,z) = 0) : gen P θ s z = 0 := by
  simp [gen, Passage.gen, Finset.sum_apply, h]

private theorem pricePow {a : KC} (ha : Price p a) (hs : Price 0 s) (ℓ : ℕ) :
    Price p (s^ℓ • a) := by
  simpa only [mul_zero, zero_add] using (hs.pow ℓ).smul ha

theorem price_gen (hs : Price 0 s) (h : ∀ ℓ, Price p (P.G ℓ (θ,z))) :
    Price p (gen P θ s z) := by
  apply Price.re
  simp only [Passage.gen, Finset.sum_apply, Pi.smul_apply]
  exact Price.sum fun ℓ _ => pricePow (h ℓ) hs ℓ

theorem price_gen_sub (hs : Price 0 s) (hc : P.cap = P'.cap)
    (h : ∀ ℓ, Price p (P.G ℓ (θ,z) - P'.G ℓ (θ',z'))) :
    Price p (gen P θ s z - gen P' θ' s z') := by
  rw [gen, gen, ← KC.sub_re]
  apply Price.re
  simp only [Passage.gen, hc, Finset.sum_apply, Pi.smul_apply, ← Finset.sum_sub_distrib,
    ← smul_sub]
  exact Price.sum fun ℓ _ => pricePow (h ℓ) hs ℓ

theorem gen_scale (hc : P.cap = P'.cap)
    (h : ∀ ℓ, P.G ℓ (θ,z) = c • P'.G ℓ (θ',z')) :
    gen P θ s z = c * gen P' θ' s z' := by
  rw [gen, gen, ← KC.smul_re]
  apply congrArg KC.re
  simp only [Passage.gen, hc, Finset.sum_apply, Pi.smul_apply, Finset.smul_sum, h]
  exact Finset.sum_congr rfl fun _ _ => smul_comm ..

variable [Finite i]

@[expose] def ham (P : Passage i) (H : OP i) (θ : Clock i) : K → Plate.FullFn K :=
  fun s z => (P.ham H s (θ,z)).re

theorem ham_zero : ham P H θ 0 z = (H (θ,z)).re := by
  rw [ham, P.ham_zero]

private theorem ham_eq :
    P.ham H s (θ,z) = Clock.mean H z + (1 - s) • (H (θ,z) - Clock.mean H z) +
      ∑ ℓ ∈ Finset.range P.cap, s^(ℓ+1) • P.V ℓ z := by
  simp only [Passage.ham, Passage.addend, Clock.osc, Pi.add_apply, inert,
    Finset.sum_apply, Pi.smul_apply, Pi.sub_apply]

theorem ham_scale_of_mean (hc : P.cap = P'.cap)
    (h : H (θ,z) = c • H' (θ',z'))
    (hm : Clock.mean H z = c • Clock.mean H' z')
    (hv : ∀ ℓ, P.V ℓ z = c • P'.V ℓ z') :
    ham P H θ s z = c * ham P' H' θ' s z' := by
  rw [ham, ham, ← KC.smul_re]
  apply congrArg KC.re
  rw [ham_eq, ham_eq, hc, hm, h, ← smul_sub, smul_comm (1 - s),
    smul_add, smul_add, Finset.smul_sum]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun ℓ _ => by rw [hv]; exact smul_comm ..)

theorem ham_scale (hc : P.cap = P'.cap)
    (h : ∀ t, H (t,z) = c • H' (t,z'))
    (hv : ∀ ℓ, P.V ℓ z = c • P'.V ℓ z') :
    ham P H θ s z = c * ham P' H' θ s z' :=
  ham_scale_of_mean hc (h θ)
    ((Clock.mean_congr (g := c • H') h).trans (congrFun (Clock.mean_smul c H') z')) hv

/-- Crude price comparison of the moving Hamiltonian across passages,
allowing different inputs. -/
theorem price_ham_sub [GenericTheory] [IntegrationTheory] (hs : Price 0 s)
    (hc : P.cap = P'.cap)
    (hl : LiftsOn (fun t => H (t,z) - H' (t,z')) unitZ.set)
    (h : ∀ t, Price p (H (t,z) - H' (t,z')))
    (hv : ∀ ℓ, Price p (P.V ℓ z - P'.V ℓ z')) :
    Price p (ham P H θ s z - ham P' H' θ s z') := by
  have hm : Price p (Clock.mean H z - Clock.mean H' z') := by
    unfold Clock.mean
    rw [← integralZ_sub, ← zero_add p]
    exact price_integralZ_finite (by rw [unitZ_mass]; exact .one) hl (fun t _ => h t)
  rw [ham, ham, ← KC.sub_re]
  apply Price.re
  rw [ham_eq, ham_eq, hc, add_sub_add_comm, add_sub_add_comm,
    ← smul_sub, sub_sub_sub_comm, ← Finset.sum_sub_distrib]
  apply (hm.add ?_).add (Price.sum (fun ℓ _ => ?_))
  · rw [← zero_add p]
    exact (Price.one.sub hs).smul ((h θ).sub hm)
  · rw [← smul_sub]
    exact pricePow (hv ℓ) hs _

theorem price_ham [GenericTheory] [IntegrationTheory] {q : KC} (hs : Price 0 s)
    (hl : LiftsOn (fun t => H (t,z)) unitZ.set)
    (h : ∀ t, Price p (H (t,z) - q))
    (hv : ∀ ℓ, Price p (P.V ℓ z)) :
    Price p (ham P H θ s z - q.re) := by
  let P' : Passage i := ⟨P.cap, 0, 0⟩
  have hh : ham P' (inert fun _ => q) θ s z = q.re := by
    rw [ham, ham_eq, Clock.mean_inert]
    simp [P', inert]
  rw [← hh]
  refine price_ham_sub hs rfl (hl.sub (.const q)) h ?_
  exact fun ℓ => by simpa [P'] using hv ℓ

/-! ## Width on shapes and probes -/

section Probe

-- Width tangent to probes: no transversality required.

variable {X R : Type} [Prices X] [Sub X] [Arcs X] [Reps X R]
  {w : ℝ} {U : Set X} {Px : X → Passage i} {Hx : X → OP i}
  {t : X → Clock i} {f : X → K} {g : X → Plate.Full K} {n : ℕ}

omit [Finite i] in
theorem well_genC (hc : ∀ x, (Px x).cap = n)
    (hf : Well w U f) (hg : ∀ ℓ, Well w U (fun x => (Px x).G ℓ (t x, g x))) :
    Well w U (fun x => (Px x).gen (f x) (t x, g x)) := by
  simp only [Passage.gen, hc, Finset.sum_apply, Pi.smul_apply]
  exact ⟨.sum fun ℓ _ => (hf.lifts.pow ℓ).smul (hg ℓ).lifts,
    fun x hx => .sum fun ℓ _ => ((hf.hol x hx).pow ℓ).smul ((hg ℓ).hol x hx)⟩

private theorem well_mean [GenericTheory] [IntegrationTheory]
    (hw : Wide w U)
    (hl : LiftsOn (fun xt : X × Clock i => Hx xt.1 (xt.2, g xt.1)) (U ×ˢ unitZ.set))
    (ht : ∀ t, Well w U (fun x => Hx x (t, g x))) :
    Well w U (fun x => Clock.mean (Hx x) (g x)) where
  lifts := .integralZ_finite hl
  hol x hx _ ha hd := arc_integralZ_finite
    (fun t _ => (ht t).hol x hx ha hd)
    (fun _ hs => hl.comp ((LiftsOn.const _).pair .id)
      (fun _ ht => ⟨hw _ hx (hd hs), ht⟩))

theorem well_hamC [GenericTheory] [IntegrationTheory]
    (hc : ∀ x, (Px x).cap = n) (hw : Wide w U)
    (hl : LiftsOn (fun xt : X × Clock i => Hx xt.1 (xt.2, g xt.1)) (U ×ˢ unitZ.set))
    (hf : Well w U f)
    (ht : ∀ t, Well w U (fun x => Hx x (t, g x)))
    (hh : Well w U (fun x => Hx x (t x, g x)))
    (hv : ∀ ℓ, Well w U (fun x => (Px x).V ℓ (g x))) :
    Well w U (fun x => (Px x).ham (Hx x) (f x) (t x, g x)) := by
  simp only [ham_eq, hc]
  let hm := well_mean hw hl ht
  constructor
  · exact (hm.lifts.add (((LiftsOn.const _).sub hf.lifts).smul (hh.lifts.sub hm.lifts))).add
      (.sum fun ℓ _ => (hf.lifts.pow _).smul (hv ℓ).lifts)

  · intro x hx
    let i := hm.hol x hx
    exact (i.add (((Hol.const _).sub (hf.hol x hx)).smul ((hh.hol x hx).sub i))).add
      (.sum fun ℓ _ => ((hf.hol x hx).pow _).smul ((hv ℓ).hol x hx))

omit [Finite i] in
theorem well_re {h : X → KC} (hh : Well w U h) :
    Well w U (fun x => (h x).re) :=
  ⟨hh.lifts.re, fun x hx _ ha hd => (hh.hol x hx ha hd).re⟩

end Probe

variable {D : Device i} {B : Guard i} {J : OH} {w r e : ℝ}
variable (cert : P.Claim Ω w r e D B H J)

omit [Finite i] in
private theorem over_freeze {f : OP i} (h : Well w (over Ω) f) (θ : Clock i) :
    Well w (univ ×ˢ Ω) (fun x : K × Plate.Full K => f (θ,x.2)) where
  lifts := h.lifts.comp ((LiftsOn.const _).pair (.snd .id)) (fun _ hx => hx.2)
  hol x hx := (h.hol (θ,x.2) hx.2).comp ((Hol.const _).pair (.snd .id)) <| by
    simp only [disc_prod]; exact fun _ hx => ⟨by simp, hx.2⟩

include cert

private theorem genC :
    Well w (univ ×ˢ Ω) (fun x => P.gen x.1 (θ,x.2)) :=
  well_genC (fun _ => rfl) ⟨LiftsOn.id.fst, fun _ _ => Hol.id.fst⟩
    (fun ℓ => over_freeze (cert.wellG ℓ) θ)

theorem well_gen :
    Well w (univ ×ˢ Ω) (Function.uncurry (gen P θ)) :=
  well_re (genC cert)

variable [GenericTheory] [IntegrationTheory]

private theorem hamC (hw : Wide w Ω) :
    Well w (univ ×ˢ Ω) (fun x => P.ham H x.1 (θ,x.2)) := by
  refine well_hamC (fun _ => rfl) ?_ ?_
    ⟨LiftsOn.id.fst, fun _ _ => Hol.id.fst⟩ (over_freeze cert.well) (over_freeze cert.well θ) ?_
  · intro x hx
    rw [disc_prod]
    exact fun _ hy => ⟨trivial, hw _ hx.2 hy.2⟩
  · exact cert.well.lifts.comp (LiftsOn.id.snd.pair LiftsOn.id.fst.snd) (fun _ hx => hx.1.2)
  · intro ℓ
    let h := cert.wellV ℓ
    refine ⟨h.lifts.comp LiftsOn.id.snd (fun _ hx => hx.2),
      fun x hx => (h.hol x.2 hx.2).comp Hol.id.snd ?_⟩
    rw [disc_prod]; exact fun _ hx => hx.2

theorem well_ham (hw : Wide w Ω) :
    Well w (univ ×ˢ Ω) (Function.uncurry (ham P H θ)) :=
  well_re (hamC cert hw)

omit cert

/-! ## Optical peeling accuracy -/

variable [ArcTheory]

omit [GenericTheory] [IntegrationTheory] in
private theorem br_re {g f : OH} (hg : HolAt g z) (hf : HolAt f z)
    (hr : ∀ x ∈ disc w z, (g x).im = 0) :
    OpticK.br (fun x => (g x).re) (fun x => (f x).re) z = (OpticK.brC g f z).re := by
  let g' := fun x => (g x).re
  have re v : difZ g' z v = (difZ g z v).re :=
    hg.difZ_linear KC.reₗ v
  have im v : (difZ g z v).im = 0 :=
    (hg.difZ_linear KC.imₗ v).symm.trans
      ((difZ_congr (g := fun _ => 0)
        (Filter.mem_of_superset (disc_mem_nhdsZ w) (fun x hx => hr x hx)) v).trans
        (difZ_const 0 z v))
  refine (show OpticK.br .. = (hf.difZLinear (OpticK.X g' z)).re
    from hf.difZ_linear KC.reₗ _).trans ?_
  rw [OpticK.map_eq_xp]
  simp only [OpticK.X, OpticK.brC, OpticK.dp, OpticK.dx, KC.mul_re, KC.re_sum,
    KC.smul_re, KC.add_re, KC.sub_re, Pi.neg_apply, re, im, zero_mul, sub_zero,
    ← Finset.sum_add_distrib, neg_mul, ← sub_eq_add_neg]
  rfl

variable [PassageTheory]
include cert

/-- Real optical homotopy error is small on the region with cut-off one
(or with locally vanishing oscillation). -/
theorem error (room : Passage.Room Ω w r)
    (hs : Price 0 s) (hz : z ∈ Ω)
    (hr : ∀ ℓ x, x ∈ disc w z → (P.G ℓ (θ,x)).im = 0)
    (h : D.χ z = 1 ∨ EqOn (Clock.osc H) 0 (over (disc w z))) :
    Price e (Plate.error4 (ham P H θ) (gen P θ) s z) := by
  have hb := (genC (θ := θ) cert).hol (s,z) ⟨trivial, hz⟩
  have ha := (hamC (θ := θ) cert room.wide).hol (s,z) ⟨trivial, hz⟩
  rw [disc_prod] at ha hb
  have ha' : HolAt (fun x => P.ham H x (θ,z)) s :=
    ⟨w, ha.comp (f := fun x => (x,z)) (Hol.id.pair (.const z)) (fun _ hx => ⟨hx, by simp⟩)⟩
  have hs' : MapsTo (fun x => (s,x)) (disc w z) (disc w s ×ˢ disc w z) :=
    fun _ hx => ⟨by simp, hx⟩
  have hb' : HolAt (fun x => P.gen s (θ,x)) z :=
    ⟨w, hb.comp (f := fun x => (s,x)) ((Hol.const s).pair .id) hs'⟩
  have ha'' : HolAt (fun x => P.ham H s (θ,x)) z :=
    ⟨w, ha.comp (f := fun x => (s,x)) ((Hol.const s).pair .id) hs'⟩
  have ht : Plate.ds (ham P H θ) s z = (difZ (fun x => P.ham H x (θ,z)) s 1).re :=
    ha'.difZ_linear KC.reₗ 1
  have hbr : OpticK.br (gen P θ s) (ham P H θ s) z =
      (br (P.gen s) (P.ham H s) (θ,z)).re :=
    br_re hb' ha'' (w := w) (fun x hx => by
      simp only [Passage.gen, Finset.sum_apply, Pi.smul_apply, KC.im_sum,
        KC.smul_im, hr _ x hx, mul_zero, Finset.sum_const_zero])
  rw [Plate.error4, ht, hbr, ← KC.add_re]
  exact (PassageTheory.homotopy cert room hs θ z hz h).re

omit [ArcTheory] [IntegrationTheory] [GenericTheory] in
/-- The post-averaging Hamiltonian is known up to a harmless multiple
and a high-priced error. Requires reality of the post-average only. -/
theorem final (room : Passage.Room Ω w r) (hz : z ∈ Ω) (hj : (J z).im = 0) :
    ∃ a, Price 0 a ∧ Price e (ham P H θ 1 z - a * (J z).re) := by
  let t := 1 - P.tax D z
  have ht : ExactPrice 0 t := ExactPrice.one.sub
    ((PassageTheory.tax_price cert room z hz).high (by linarith only [room.pos, room.le]))
  have hi : Price 0 t⁻¹ := by simpa only [neg_zero] using ht.inv.price
  have h : Price e (J z - t * (P.ham H 1 (θ,z))) := by
    rw [P.ham_one]
    exact cert.result z hz
  have h₁ := (hi.mul h).neg.re
  rw [zero_add, mul_sub, inv_mul_cancel_left₀ ht.ne_zero, neg_sub,
    KC.sub_re, KC.mul_re, hj, mul_zero, sub_zero] at h₁
  exact ⟨_, hi.re, h₁⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Kinnear
