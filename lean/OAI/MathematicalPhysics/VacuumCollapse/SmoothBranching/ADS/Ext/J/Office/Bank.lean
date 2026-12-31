module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Office.Union
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.SysMint
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Prize.Reserve
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.StampCalc

/-!
# Bank: context for the junction estimates

ADS janchor, jfabric, jbelt.
Combining solver, catalog and detector coefficients.

* `Bank`: working context for the Mint estimates.
* Quote fees, relating actual nominal scale factors and
  probe amplitudes.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Office

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped Stamp

section

open Anchor (Step)
open ZoomCalc Soft Det
open scoped ZoomCalc.Tablet

variable [Zoom] [Request] [Design] [Forecast]

open scoped ComplexConjugate

/-- All steps: scene and booth (microscopic shifts on and off),
and primitive responses for them. -/
structure Bank (S : Seats) (s : Stage) (G : Rest) (t : Step) : Prop where
  stock : S.Stock s G t
  scale : Bond.TrueScale s S.ratio
  laws : S.Laws s
  rates : Prim.Rates S.toBook s G (S.heard s G) S.ratio
  scene : (S.scene s G).Valid
  booth : (S.booth s G).Valid
  booth_fresh : (S.booth s G).Fresh
  noSlow : (S.scene s G).NoSlow
  responses : Prim.Responses (S.scene s G)
  lock : Prim.Responses (S.booth s G)

variable {S : Seats} {s : Stage} {G : Rest} {t : Step}

namespace Bank

variable (h : Bank S s G t)
include h

theorem album : S.toAlbum.Valid s := h.stock.valid
theorem book : S.toBook.Valid s := h.album.toValid
theorem stage : s.Valid := h.scene.stage
theorem calm : Calm s G := h.scene.pilot
theorem rules : S.Rules s := h.rates.rules
theorem board : Mode.Board s (s.keys G) := h.rules.board h.calm

theorem renders : (S.instrument s G).Renders s G :=
  h.lock.renders h.booth_fresh (fun i => (S.lock i).dot_zero) h.scene rfl h.stock.fresh h.noSlow

theorem lifts_reaction {v} (hv : Eligible s 0 v) : Lifts (S.reaction s G v) :=
  h.rates.lifts_kappa (Prim.scion (h.rules.testRules h.calm) hv)

theorem bond_reaction (v i) : S.reaction s G v (S.bond i) = S.reaction s G v i :=
  h.rates.kappa_bond ..

theorem real_test {v} (hv : Eligible s 0 v) (rv : conjR v = v) :
    bar (test s G 0 v) = test s G 0 v := by
  rw [← (h.rules.tools.linear h.calm).conjugate (Prim.testIn hv), rv, neg_zero]

theorem conj_reaction {v} (hv : Eligible s 0 v) (rv : conjR v = v) (i) :
    conj (S.reaction s G v i) = S.reaction s G v i := by
  have := (h.rates.license i).kappa_bar (Prim.scion (h.rules.testRules h.calm) hv)
  rw [h.real_test hv rv] at this
  exact this.symm

theorem conj_response {v} (hv : Eligible s 0 v) (rv : conjR v = v) (i) :
    conj (S.response s G v i) = S.response s G v i := by
  have p := h.rules.stationary h.calm (Prim.testIn hv)
  have := (h.board.insertions.note p.reg p.flo.still
    (h.board.calibration (h.rules.reed h.calm i)).center).star
  rw [h.real_test hv rv] at this
  exact this.symm

theorem price_reaction {v} (hv : Eligible s 0 v) (tv : TestSize s G 0 v) :
    Price (-s.ny (s.v 230.46)) (S.reaction s G v) :=
  fun i => (h.rates.kappa_price i hv tv).mono (by stamp_price s.weight_pos)

theorem price_response {v} (tv : TestSize s G 0 v) :
    Price (inkPrice s - s.ny (s.v 230.39)) (S.response s G v) :=
  fun i => tv.p_price _ rfl (h.rules.reed h.calm i)

end Bank

variable [Temper]

/-- Once Reserve is available we can use recognition there.
Hereafter we need only count and bins from the layout. -/
structure Till (S : Seats) (s : Stage) (G : Rest) (t : Step) (r : Roster S.Lock) : Prop
    extends Bank S s G t where
  reserve : ReserveRecognition s G S.toBook r (S.instrument s G)
  roster : r.Valid s
  count : Price (headcount s) (rCount S.toBook)

/-- At the last step, also with a projection net and Tanner recognition. -/
structure Shop (S : Seats) (s : Stage) (G : Rest) (k : S.Net) (r : Roster S.Probe) : Prop
    extends Bank S s G .tanner where
  till : ∃ r, Till S s G .tanner r
  net : k.Valid s
  tanner : TannerRecognition s G S.toAlbum k r (S.instrument s G)
  roster : r.Valid s
  count : Price (headcount s) (tabCard S.Probe)

/-! ## Scaling the measurements -/

namespace Bank

omit [Temper]

variable (h : Bank S s G t)
include h

theorem lifts_nominal : Lifts S.nominal :=
  LiftsOn.id.word_ink.ms_prod (LiftsOn.id.snd.snd.post h.album.lifts_amp)

theorem exact_probe (p) :
    ExactPrice (s.digit (S.layer p) - s.bandN)
      (S.nominal (S.probe p) * tScale s (S.probe p).len) := by
  have aux (m : Ink S.Wave) (hm : ∀ i ∈ m, i.2 ∈ (S.probe p).support) :
      ExactPrice (m.card * s.leaf (S.layer p))
        ((m.map (fun i => S.amp i.2)).prod / s.scale ^ m.card) := by
    induction m using Multiset.induction with
    | empty => simp; exact .one
    | cons i m ih =>
      rw [Multiset.card_cons, Multiset.map_cons, Multiset.prod_cons,
        pow_succ', mul_div_mul_comm, Nat.cast_add_one,
        add_comm (_ : ℝ) 1, add_mul, one_mul]
      exact (h.album.probe_price p i.2 (hm _ (by simp))).mul
        (ih (fun j hj => hm _ (Multiset.mem_cons_of_mem hj)))
  have n : ExactPrice (-s.bandN) s.n := by
    rw [Params.n, Params.fy, mul_neg]; exact .mon _
  rw [← s.probeLen_leaf, ← h.book.probe_len, tScale,
    mul_div_left_comm, mul_comm s.n]
  exact (aux _ (fun i hi => Word.mem_support_iff.mpr ⟨_,hi⟩)).mul n

theorem exact_lock {l} (hl : S.lockTeam l = .reserve) :
    ExactPrice s.vault (S.nominal (S.lock l)) := by
  have aux (m : Ink S.Wave) (hm : ∀ i ∈ m, S.team i.2 = .reserve) :
      ExactPrice ((m.countP fun i => S.weight i.2 = .resHi) * (s.L * s.rCost) +
        (m.countP fun i => S.weight i.2 = .resLo) * s.rCost) ((m.map (fun i => S.amp i.2)).prod) := by
    induction m using Multiset.induction with
    | empty => simp; exact .one
    | cons i m ih =>
      have wi : (S.weight i.2).team = .reserve := hm i (by simp)
      rw [Multiset.map_cons, Multiset.prod_cons, Multiset.countP_cons, Multiset.countP_cons]
      have a := h.album.amp_price i.2 (fun e => by rw [e] at wi; contradiction)
      convert a.mul (ih (fun _ hj => hm _ (Multiset.mem_cons_of_mem hj))) using 1
      generalize S.weight i.2 = w at wi ⊢
      cases w <;> try contradiction
      all_goals simp [Params.amplitude]; ring
  have c : s.vault = S.count (S.lock l) .resHi * (s.L * s.rCost) +
      S.count (S.lock l) .resLo * s.rCost := by
    rw [(h.book.res_count l hl).1, (h.book.res_count l hl).2,
        Nat.cast_sub (by eprice [])]
    unfold Params.vault Params.tCost
    push_cast
    ring
  rw [c]
  exact aux _ (fun _ hi => (h.book.lock_support _ _ (Word.mem_support_iff.mpr ⟨_,hi⟩)).trans hl)

end Bank

namespace Shop

variable {k : S.Net} {r : Roster S.Probe} (h : Shop S s G k r)
include h

/-- Find the scale along with a broad enclosure. -/
theorem quote (l) :
    ∃ C, Price (-s.fy 0.5) C ∧ Low (s.fy 0.5) C ∧
      LockSize s G C ((S.instrument s G).j l) ((S.instrument s G).t l) := by
  rcases h.book.lock_team l with res | tan
  · exact ⟨_, (Prize.price_rScale h.stage).mono (by stamp_price s.weight_pos),
      (Prize.low_rScale h.stage).mono (by stamp_price s.weight_pos),
      h.till.choose_spec.reserve.lock l res⟩
  · refine ⟨_, (Prize.price_tScale h.stage _).mono ?_, (Prize.low_tScale h.stage _).mono ?_,
      h.tanner.lock l tan⟩
    all_goals
      rcases h.laws.tanner_len tan with e|e <;> rw [e] <;> stamp_price s.weight_pos

theorem ratio (l) {w} (hw : ∀ C : K,
    LockSize s G C ((S.instrument s G).j l) ((S.instrument s G).t l) →
      Price (-feeGross s) (C⁻¹ • w)) :
    Price (-s.ny (s.v 230.461)) (w / (S.instrument s G).j l) := by
  obtain ⟨C,_,low,g⟩ := h.quote l
  have d := (hw C g).div g.low
  have nz : ((C⁻¹ : K) : KC) ≠ 0 := by rw [KC.ofK_inv]; exact inv_ne_zero low.ofK.ne_zero
  rw [KC.smul_def, KC.smul_def, mul_div_mul_left _
    _ nz] at d
  exact d.mono (by stamp_price s.weight_pos)

theorem fees : S.Fees s G where
  charge l := by
    obtain ⟨C,p,n,g⟩ := h.quote l
    rw [← smul_inv_smul₀ n.ne_zero ((S.instrument s G).j l)]
    exact ⟨(p.smul g.price).mono (by stamp_price s.weight_pos),
      (n.smul g.low).mono (by stamp_price s.weight_pos)⟩
  dim l v hv tv := h.ratio l (fun _ g => g.dim v hv tv)
  lock l v hv tv := h.ratio l (fun _ g => g.tested v hv tv)
  probe p := by
    have d := (h.exact_probe p).price.smul (h.tanner.probe p)
    rw [smul_smul,mul_inv_cancel_right₀ (tScale_pos h.stage _).ne'] at d
    exact d.mono (by stamp_price s.weight_pos)
  probe_test p v hv tv := by
    have d := (h.exact_probe p).price.smul (h.tanner.tested p v hv tv)
    rw [smul_smul,mul_inv_cancel_right₀ (tScale_pos h.stage _).ne'] at d
    exact d.mono (by stamp_price s.weight_pos)

end Shop
end

namespace Counter

open Anchor (Step)
open ZoomCalc Soft Det

variable [Zoom] [Request] [Design] [Forecast] [Stencil] [Chime]
variable {S : Seats} {s : Stage} {G : Rest} {t : Step} (h : Counter S s G t)
include h

theorem scene : (S.scene s G).Valid :=
  ⟨h.stage, h.calm, h.book, h.lifts_carrier, h.micro_lifts,
    carrier_ann h.book.toStructural, h.carrier_price.mono (by stamp_price s.weight_pos),
    h.micro_price⟩

theorem booth : (S.booth s G).Valid :=
  ⟨h.stage, h.calm, h.book, h.lifts_carrier, .const 0,
    h.scene.ann, h.scene.rho, .zero⟩

variable [PlaneTheory]

theorem booth_fresh : (S.booth s G).Fresh :=
  fun i => h.fresh_shift i ((h.carrier_price i).add .zero)

variable [GenericTheory] [BookTheory] [BondTheory] [PrimTheory]

theorem bank : Bank S s G t :=
  ⟨h.stock, h.scale, h.book.laws h.stage, h.rates, h.scene, h.booth,
    h.booth_fresh, dot_micro h.book.toStructural, PrimTheory.responses h.scene,
    PrimTheory.responses h.booth⟩

variable [Temper] [Recognizer]

theorem till (ht : t ≠ .solo) : ∃ r, Till S s G t r := by
  obtain ⟨r,f⟩ := h.layout ht
  exact ⟨r, h.bank, Recognizer.reserve h.stage h.calm h.scale f h.bank.renders,
    f.roster, f.count⟩

theorem shop (ht : t = .tanner) {k} (kit : Kit S s k) (hk : k.Valid s) :
    ∃ r, Shop S s G k r := by
  subst t
  obtain ⟨r,f⟩ := kit
  exact ⟨r, h.bank, h.till (by decide), hk, Recognizer.tanner
    h.stage h.calm h.scale h.album h.master.pairs f h.bank.renders, f.roster, f.count⟩

theorem fees (ht : t = .tanner) : S.Fees s G := by
  obtain ⟨k,h₁,h₂⟩ := (h.final ht).2
  exact (h.shop ht h₁ h₂).choose_spec.fees

end Counter

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Office
