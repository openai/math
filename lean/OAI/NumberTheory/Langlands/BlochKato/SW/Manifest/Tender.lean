module

public import OAI.NumberTheory.Langlands.BlochKato.SW.Mint

/-!
# Tender and the economic reduction

A local quote at a prime can be tendered as the price of a bill if
the quote's integral matches the bill value. Here prices are stated
in local units before the positive factor `D` of a run.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SW

open _root_.MeasureTheory Filter Cal _root_.Matrix
open scoped Classical Topology ComplexOrder Norms.Frobenius _root_.OAI.NumberTheory.Langlands.Matrix.Norms.Frobenius
open Test

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n : ℕ} {B : Movie K n 1} {R A : Type} {d : Knobs B} {g : Layout d.input R A} {T : Type} {H : Hall B T} {M : Manifest g H}
  {W : Wave B} {L : Leak H W} [Fintype T]

namespace Manifest
namespace Valid
variable (v : M.Valid)
include v

omit [Fintype T] in
private lemma rel_ceiling {r s y} (t : M.tag s = .inl r) (hy : y ∈ (H.seat s).arc) :
    g.s.t * ((1 + Real.exp y) * (H.seat s).cost H.gear y) ≤
      g.bandCap r / g.s.L := by
  let x := loc g r y
  have b := v.band t
  have mem := b.span hy
  have one : 1 ≤ x := ((v.layout.band r).lo.trans mem.1)
  have cost := (b.valid false
    (subset_closure ⟨hy,mem,by simp⟩)).weights.2
  have sc := v.layout.scale
  have factor : (1 + Real.exp y) * (H.seat s).h y =
      (1 + g.s.B x) * g.s.S x := by
    rw [add_mul 1 (g.s.B x), one_mul, Scale.BS, Seat.h,b.low]
    unfold x loc
    rw [S_coord sc.X_pos]
    cases (g.band r).side
    · simp [bit,Side.pitch,add_mul,← Real.exp_add]
    · simp [bit,Side.pitch,add_comm]
  rw [Scale.t,div_mul_eq_mul_div,Seat.cost,← mul_assoc (1 + Real.exp y),factor,
    Layout.bandCap,mul_assoc (1+g.s.B 1)]
  refine div_le_div_of_nonneg_right ?_ sc.L_pos.le
  rw [show g.s.T * (((1+g.s.B x)*g.s.S x)* (H.seat s).weight H.gear y) =
      (1+g.s.B x) * (g.s.T * g.s.S x * (H.seat s).weight H.gear y) by ring]
  exact mul_le_mul_of_nonneg
    (add_le_add (by rfl) (sc.B_anti.antitone one)) cost
    (add_nonneg zero_le_one (g.s.B_pos _).le)
    (mul_nonneg (v.input.stretch_pos _).le (v.layout.band r).target_pos.le)

omit [Fintype T] in
private lemma caps_point (s c k) (hk : 0 ≤ k) {a i} {z : W.X a i}
    (hz : z ∈ (H.seat s).life a) :
    k * g.s.t * ((a.fee false (a.y z) + a.fee true (a.y z)) *
      (H.seat s).cost H.gear (a.y z)) ≤
      route g (Bill.caps g c k) (a.y z) (M.tag s) := by
  rw [mul_assoc k]
  rcases t : M.tag s with r|⟨b,p⟩
  · obtain rfl := hz.1.trans (v.band t).patch
    change _ ≤ k * g.bandCap r / g.s.L
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (rel_ceiling v t hz.2.1) hk
  · obtain rfl := hz.1.trans (v.axis t).patch
    change _ ≤ k * (logPrime p * g.s.t * ((g.axis b).temp p).W) / logPrime p
    rw [← (v.axis t).temp,mul_assoc (logPrime p),mul_div_assoc k,
      mul_div_cancel_left₀ _ (logPrime_pos p).ne']
    simp only [Patch.fee, Patch.y, Seat.cost, Seat.h, neg_zero, Real.exp_zero,
      ite_self, one_mul, Seat.temp]
    cases bit (g.axis b).side <;> simp

variable (l : L.Nice)
include l

private lemma caps_tight (c k) : H.Tight (M.current L (Bill.caps g c k)) := by
  refine Deck.Tight.sum _ (f:=fun s a i z =>
    route g (Bill.caps g c k) (a.y z) (M.tag s) * tr (L.d s a i z)) fun s _ => ?_
  rcases M.tag s with _ | ⟨_,_⟩ <;> simp only [route,Bill.caps] <;>
    exact ((l.tight v.hall s).comp continuous_tr tr_zero).mul_left _

lemma caps (c k) (hk : 0 ≤ k) :
    ∃ z, M.Pays L (Bill.caps g c k) z ∧
      k * g.s.t * (L.velocity false + L.velocity true) - block n * c ≤ z := by
  have t := caps_tight v l c k
  refine ⟨_,⟨t,rfl⟩,sub_le_sub ?_ le_rfl⟩
  have q := (l.tight_output v.hall).along
  rw [Leak.velocity,Leak.velocity,
    ← (q false).value_add (q true), ← ((q false).add (q true)).value_mul]
  apply (((q false).add (q true)).mul_left _).value_mono t
  intro a i z
  simp only [along,Leak.output]
  rw [← add_mul,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro s _
  by_cases hz : z ∈ (H.seat s).life a
  · rw [Leak.out,← mul_assoc _ _ (tr _),← mul_assoc _ _ (tr _)]
    exact mul_le_mul_of_nonneg_right (caps_point v _ _ _ hk hz)
      (Complex.nonneg_iff.mp (l.pos ..).trace_nonneg).1
  · rw [Leak.out,l.off _ _ _ _ hz,tr_zero]
    simp

end Valid

variable (M L)

/-- Price before the run-specific D factor. -/
structure Tender (p : B.C.split) (q : ∀ i, W.Ray p i → ℝ) (b : Receivable g) : Prop where
  calm : Calm q
  pays : M.Pays L b ((logPrime p * g.s.L)⁻¹ * W.U.mean (W.leg p) q)

lemma tender_zero (p) : M.Tender L p (fun _ _ => 0) 0 := by
  refine ⟨.const _,?_⟩
  have e : W.U.mean (W.leg p) (fun _ _ => (0:ℝ)) = 0 :=
    UFrame.mean_eq (by simp)
  rw [e,mul_zero]
  have := M.pays_charge L 0
  rw [mul_zero,neg_zero] at this
  exact this

variable {M L} {p : B.C.split}

lemma Tender.add {q w b c} (h : M.Tender L p q b) (j : M.Tender L p w c) :
    M.Tender L p (fun i z => q i z + w i z) (b+c) where
  calm := h.calm.add j.calm
  pays := by
    rw [UFrame.mean_eq ((h.calm.leg.add j.calm.leg).congr
      (fun i => (integral_add (h.calm.integrable i) (j.calm.integrable i)).symm)),
      mul_add]
    exact h.pays.add j.pays

lemma Tender.sum {I : Type} (s : Finset I)
    {q : I → ∀ i, W.Ray p i → ℝ} {b : I → Receivable g}
    (h : ∀ j ∈ s, M.Tender L p (q j) (b j)) :
    M.Tender L p (fun i z => ∑ j ∈ s, q j i z) (∑ j ∈ s, b j) := by
  induction s using Finset.induction_on with
  | empty => simpa using M.tender_zero L p
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self ..)).add
      (ih fun _ hi => h _ (Finset.mem_insert_of_mem hi))

variable [NeZero n] (M L)

def BidReady : Prop :=
  ∀ {I : Type} [Fintype I] (r : Run B.C.split R A I) (ω : ℝ), r.Good g ω →
    ∀ p ∈ g.primes, ∃ q, M.Tender L p q (∑ j, Bill.clip g p (r.clip p j)) ∧
      L.Quote (p:=p.val) (fun i z => g.D p (r.multiplier p) ω * q i z)

namespace Valid
variable {M L} (v : M.Valid)
include v

private lemma bound {δ} (l : L.Valid δ)
    {q : (p : g.primes) → ∀ i, W.Ray p.val.val i → ℝ}
    (h : ∀ p, L.Quote (q p)) :
    g.s.t ^ 2 * (∑ p : g.primes, W.U.mean (W.leg p.val) (q p)) ≤
      limit g (block n) (L.velocity false) (L.velocity true) δ := by
  have ceiling : limit g (block n) (L.velocity false) (L.velocity true) δ =
      H.ceiling δ (L.velocity false) (L.velocity true) := by
    rw [Hall.ceiling,v.t,v.cap,v.tax]; rfl
  let e : H.primes ≃ g.primes := {
    toFun p :=
      have m : p.val ∈ shown g := v.primes ▸ p.prop
      ⟨⟨p,shown_split g _ m⟩, (shown_mem ..).mp m⟩
    invFun p := ⟨p.val,by rw [v.primes]; exact (shown_mem ..).mpr p.prop⟩
    left_inv _ := rfl
    right_inv _ := rfl
  }
  rw [ceiling,← v.t, ← e.sum_comp]
  exact l.capped (q:=fun p => q (e p)) (fun p => h (e p))

lemma capped {δ} (l : L.Valid δ) (ready : M.BidReady L) :
    (v.bank l.toNice).Capped (limit g (block n) (L.velocity false) (L.velocity true) δ) := by
  intro I _ r ω good
  choose w tender quote using fun p : g.primes => ready r ω good _ p.prop
  let q := fun (p : g.primes) i z => g.D p (r.multiplier p) ω * w p i z
  refine ⟨_, mul_le_mul_of_nonneg_left (bound v l (q:=q) quote) good.weight_pos.le, ?_⟩
  rw [Finset.mul_sum,Finset.mul_sum,Bill.receipt,← Finset.sum_attach]
  apply (v.bank l.toNice).sum
  intro p _
  have e : W.U.mean (W.leg p.val) (q p) =
      g.D p (r.multiplier p) ω * W.U.mean (W.leg p.val) (w p) :=
    UFrame.mean_eq (((tender p).calm.leg.const_mul _).congr fun _ =>
      (integral_const_mul ..).symm)
  have eq (u) : ω * (g.s.t^2 * (g.D p (r.multiplier p) ω * u)) =
      r.multiplier p * ((logPrime p.val * g.s.L)⁻¹ * u) := by
    have tp := v.layout.scale.t_pos
    have wp := good.weight_pos
    rw [Layout.D, show d.input.len p = logPrime p.val by rfl]
    field_simp
  rw [e,eq]
  exact (tender p).pays.smul _

theorem insolvent (win : Win g)
    (h : ∀ W' (L' : Leak H W'), L'.Nice → M.BidReady L') :
    H.Insolvent := by
  obtain ⟨δ,p,nogo⟩ := SW.insolvent g v.input win _ (block_pos n)
  refine ⟨δ,p,fun W L l => nogo (L.velocity false) (L.velocity true)
    (v.bank l.toNice) {
      v_nonneg := l.toNice.velocity_nonneg v.hall true
      rank := by
        rw [show d.input.rank = bulk n / block n by rfl,
          mul_div_cancel₀ _ (block_pos n).ne', ← v.cap, ← v.t]
        exact l.rank
      value := caps v l.toNice
      capped := capped v l (h _ _ l.toNice)
    }⟩

end Valid
end Manifest

end OAI.NumberTheory.Langlands.BlochKato.SW
