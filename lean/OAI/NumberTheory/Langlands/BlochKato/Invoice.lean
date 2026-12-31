module

public import OAI.NumberTheory.Langlands.BlochKato.Peel
public import OAI.NumberTheory.Langlands.BlochKato.Engine.PrefixAPI
import OAI.NumberTheory.Langlands.BlochKato.PlanRead
import OAI.NumberTheory.Langlands.BlochKato.Value
import OAI.NumberTheory.Langlands.BlochKato.Test.LotteryTest
import OAI.NumberTheory.Langlands.BlochKato.Both
import OAI.NumberTheory.Langlands.BlochKato.Drop
import OAI.NumberTheory.Langlands.BlochKato.Family.WorksBasic

/-!
# Billing for phased slots

Application of peeling to an engine. Pass from chart slots to phase bills
by testing against a challenge: the slot earnings are the degree of a
divisor, whose phases are the pointwise challenge applied to phase tones.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open EN TimeGroup _root_.MeasureTheory

variable {A M : ALab finiteKit}

section
variable {X : Geo finiteKit} (A M) (ℓ : ℕ) (f : Family X)

/-- Realization by a slotted test of perturbation v, upper budget u,
with earnings r(S) against challenges S. -/
private def Paid (v : State X (A.prod M).lab → ℝ) (u : ℝ) (r : Set A → ℝ) :=
  ∃ (T : Test X) (z : T.Refs (A.prod M).lab) (κ : T.ι → Quote A M),
    f.Works T ∧ (∀ i, Split (T.H i)) ∧
    (∀ i, Slot (T.H i) A M ℓ (κ i) (z i)) ∧
    (∀ x, T.value z x = v x) ∧
    (∑ i, T.w i * (κ i).1) = u ∧
    (∀ S : Set A, S.Nonempty → ∑ i, T.w i * challenge A M S (κ i).2 = r S)

variable {A M ℓ f}

open Test

private theorem Paid.avg (L : Lottery) {v : L → _} {r : L → _} {u : ℝ}
    (h : ∀ k, Paid A M ℓ f (v k) u (r k)) :
    Paid A M ℓ f (fun x => L.avg (fun k => v k x)) u (fun S => L.avg (fun k => r k S)) := by
  choose T z κ hw hs hq hv hu hr using h
  have e : (extract L T).Sample L T (fun y k i => y ⟨k,i⟩) :=
    ⟨fun _ _ _ => rfl, fun y x => extract_value L T (fun k i => y ⟨k,i⟩) x⟩
  refine ⟨_,extracts L T z,(fun j => κ j.1 j.2),e.works
    (extract_law _ _ fun k => (hw k).testLaw) (extract_adds _ _ fun k => (hw k).testAdds) hw,
    (fun _ => hs _ _),(fun _ => hq _ _), (fun x => ?_), ?_, (fun S hS => ?_)⟩
  · rw [extract_value]
    simp only [hv]
  · simp [extract, Fintype.sum_sigma, mul_assoc, ← Finset.mul_sum, hu]
    exact L.avg_const u
  · simp [extract, Fintype.sum_sigma, mul_assoc, ← Finset.mul_sum, hr _ S hS, Lottery.avg]

private theorem Paid.mix {D : Grades X} {v w u s r a b}
    (h : Paid A M ℓ D.h v u r) (k : Paid A M ℓ D.v w u s) (ha : 0 < a) (hb : 0 < b) :
    Paid A M ℓ (D.mix a b) (fun x => a * v x + b * w x) ((a+b)*u)
      (fun S => a * r S + b * s S) := by
  obtain ⟨T,z,κ,hw,hs,hq,hv,hu,hr⟩ := h
  obtain ⟨U,y,k,iw,is',iq,iv,iu,ir⟩ := k
  refine ⟨_, T.bothRefs U a b z y, Sum.elim κ k, hw.mix iw ha hb, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (i|i)
    · exact hs i
    · exact is' i
  · rintro (i|i)
    · exact hq i
    · exact iq i
  · intro x; rw [bothRefs_value, hv, iv]
  · refine (Fintype.sum_sum_type (α₁ := T.ι) (α₂ := U.ι) _).trans ?_
    simp [both, append, scale, mul_assoc, ← Finset.mul_sum, hu, iu, add_mul]
  · intro S hS
    refine (Fintype.sum_sum_type (α₁ := T.ι) (α₂ := U.ι) _).trans ?_
    simp [both, append, scale, mul_assoc, ← Finset.mul_sum, hr S hS, ir S hS]

end

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] {B : Surface G}

open Section

private theorem challenge_smul {S : Set A} (hs : S.Nonempty) {r : ℝ} (hr : 0 ≤ r) (t) :
    challenge A M S (r • t) = r * challenge A M S t := by
  rcases hr.eq_or_lt with h|h
  · simp [← h]
  apply le_antisymm
  · refine (div_le_iff₀' h).mp (le_challenge hs fun x hx => ?_)
    exact (div_le_iff₀' h).mpr (challenge_le S (r • t) hx)
  · exact le_challenge hs fun x hx => mul_le_mul_of_nonneg_left (challenge_le S t hx) hr

private theorem challenge_div {ι : Type} [Fintype ι] {d : ι → B.D} {t}
    (h : Script.Good d t) (v : LHom B.D ℝ) {S : Set A} (hs : S.Nonempty) :
    v (∑ i, challenge A M S (t i) • d i) = challenge A M S ((Script.chart d t).see v) := by
  rw [h.see_map _ _ (challenge_zero ..), map_sum]
  apply Finset.sum_congr rfl; intro i _
  rw [Script.see_single, challenge_smul hs (v.nonneg (h.nonneg i)),
    map_smul, smul_eq_mul, mul_comm]

namespace Engine

variable {E : Engine B}

structure Invoice (A M : ALab finiteKit) (P : Plan E.remote (A.prod M).lab)
    (S : Set A) (i : Bool) (k : P.both) (d : B.D) : Prop where
  nonneg : 0 ≤ d
  rel : ∀ᵐ z ∂kappa G, B.age d z = challenge A M S (P.rel.rel z)
  axis p : ∀ᵐ z ∂phaseMeasure G p,
    B.depth p (B.side i d) z = challenge A M S ((P.axis i (P.key i k)).axis i p z)

variable {P : Plan E.remote (A.prod M).lab} {a b c L : ℝ} {ℓ : ℕ}
  (hw : E.Works) (hs : E.SplitOK) (hv : E.Veiled A M P a b c ℓ)
  {q : E.remote.Refs A.lab} (eq : P.rig = E.remote.tens q 0)
  (hq : ∀ i p, EmitsPos A (q i p)) (hq' : ∀ i p, ShellCaps ℓ L A (q i p))
  (i : Bool)

include hw hs hv eq hq hq' in
private theorem paid_cell (k : P.both) :
    ∃ D : Set A → B.D, (∀ S, S.Nonempty → Invoice A M P S i k (D S)) ∧
      Paid A M ℓ (E.free.side i)
        (fun x => E.remote.value i P.rig x + E.value i (P.cell k).s x)
        ((∑ᶠ p : B.Bad, logPrime p.val) * L)
        (fun S => B.D.deg (D S) i) := by
  let := E.remote.finite
  let := Fintype.ofFinite B.Bad
  obtain ⟨ι,_,d,u,g,eqs⟩ := hv.valid.cell k
  obtain ⟨t,ht,veil,ph⟩ := g.clean i _ (Tone.Veil.zero A M)
    (fun _ _ => Tone.Veil.of_smul)
    (by rw [eqs, hv.valid.cell_rel]; exact hv.rel)
    (by rw [eqs, hv.valid.cell_axis]; exact hv.axis i _)
  rw [eqs] at ph
  refine ⟨fun S => ∑ j, challenge A M S (t j) • d j, ?_, ?_⟩
  · intro S hS
    constructor
    · exact Finset.sum_nonneg fun j _ => smul_nonneg
        (le_challenge hS fun _ _ => (veil j).nonneg ..) (ht.nonneg j)
    · filter_upwards [ph.rel] with z hz
      rw [← hv.valid.cell_rel k, hz]
      exact challenge_div ht (B.readRel z) hS
    · intro p
      filter_upwards [ph.axis p] with z hz
      rw [← hv.valid.cell_axis k, hz]
      exact challenge_div ht (B.readAxis i p z) hS
  · refine ⟨_, (E.remote.test i).concat (E.test i d) (P.rig i) (E.refs i d t),
      Sum.elim (fun _ => (L,0)) (fun j => (0,t j)),
      hw.works i ht.slots, ?_, ?_, ?_, ?_, ?_⟩
    · rintro (p|j)
      · exact hs.remote i p
      · exact hs.site i (d j)
    · rw [eq]
      rintro (p|j)
      · exact Slot.cat L (hq i p).em (hq' i p)
      · exact Slot.veil _ (veil j) (ht.tone j)
    · intro x
      dsimp only
      rw [Test.concat_value, ph.value E, hw.toCoreLaw.chart ht]
      rfl
    · refine (Fintype.sum_sum_type (α₁ := B.Bad) (α₂ := ι) _).trans ?_
      simp [Test.append, Remote.test, finsum_eq_sum_of_fintype, Finset.sum_mul]
    · intro S _
      refine (Fintype.sum_sum_type (α₁ := B.Bad) (α₂ := ι) _).trans ?_
      simp [Test.append, test, mul_comm]

/-- Earnings on one side. -/
def earnings (P : Plan E.remote (A.prod M).lab) (i : Bool) (d : P.both → B.D) :=
  P.both.avg fun k => B.D.deg (d k) i

include hw hs hv eq hq hq' in
private theorem paid_side :
    ∃ D : Set A → P.both → B.D, (∀ S, S.Nonempty → ∀ k, Invoice A M P S i k (D S k)) ∧
      Paid A M ℓ (E.free.side i) (E.extra P i)
        ((∑ᶠ p : B.Bad, logPrime p.val) * L)
        (fun S => earnings P i (D S)) := by
  choose D hd pd using paid_cell hw hs hv eq hq hq' i
  refine ⟨fun S k => D k S, fun _ hS k => hd k _ hS, ?_⟩
  have e : E.extra P i = fun x => P.both.avg
      (fun k => E.remote.value i P.rig x + E.value i (P.cell k).s x) := by
    funext x
    unfold extra
    rw [hw.toCoreLaw.read hv.valid, ← P.both_key, Lottery.avg_add, Lottery.avg_const]
    simp only [value, Jrel, Jaxis, hv.valid.cell_rel, hv.valid.cell_axis, Lottery.avg_add,
      Lottery.avg_const]
  rw [e]
  exact Paid.avg _ pd

/-- All admissible invoices give enough earnings. -/
def PaysBill (A M : ALab finiteKit) (P : Plan E.remote (A.prod M).lab)
    (a b c : ℝ) (S : Set A) :=
  ∀ d : Bool → P.both → B.D, (∀ i k, Invoice A M P S i k (d i k)) →
    c ≤ a * earnings P false (d false) + b * earnings P true (d true)

private theorem Paid_formula {u r} (hh : Paid A M ℓ (E.free.side i) (E.extra P i) u r)
    (x) :
    (E.obj P).side i x = E.free.side i _ x + E.extra P i x := by
  obtain ⟨T,z,_,hw,_,_,hv',_⟩ := hh
  have e : (E.obj P).side i = (E.free.side i (A.prod M).lab).perturb (E.extra P i) := by
    cases i <;> rfl
  rw [e, ← funext hv']
  exact hw.aug_apply z x

include hw hs hv in
theorem prefix_invoices [EmHeatTheorem]
    (hp : Peels A ℓ (PaysBill A M P a b c)) :
    E.PrefixBound A M P a b c := by
  obtain ⟨R,_,bound,q,eq,hq,kq⟩ := hv.rig
  choose D hd p using paid_side hw hs hv eq hq kq
  obtain ⟨T,z,κ,h,ht,hz,v,u,r⟩ := Paid.mix (D := E.free) (p false) (p true) hv.ha hv.hb
  have := hw.cone
  have := hs.base
  intro x hx
  rw [(E.obj P).mix_apply hv.ha hv.hb, ← DegreePair.side_false, ← DegreePair.side_true,
    Paid_formula false (p false), Paid_formula true (p true)]
  refine le_trans ?_ (h.passive_peels κ (by rw [u, ← mul_assoc]; exact bound)
    (hp.mono ?_) z hz x hx)
  · rw [h.aug_apply, v, Grades.mix_value _ hv.ha hv.hb]
    rw [mul_add, mul_add, add_add_add_comm]
    exact le_rfl
  · intro S hS bill
    rw [r S hS]
    exact bill _ (fun i => hd i S hS)

end Engine
end OAI.NumberTheory.Langlands.BlochKato
