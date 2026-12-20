module

public import OAI.NumberTheory.BSD.RADCOM.C14.Beacon.Flame.Update
import OAI.NumberTheory.BSD.RADCOM.C14.Beacon.Flame.Antipode

/-!
# Stabilization by minimizing squared norm

If a candidate fails stability, update it with the offending external
reading (rounded). Update lemmas ensure it is still a candidate; its
energy falls via the squared distance midpoint inequality.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C14
open Sheet NFlag Beacon OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.HeckeWeil.Information

namespace Pad

variable {W : Coh} [W.Metric] {G σ : Type} [AddCommGroup G]
  {β κ : Type} {D : ℕ}
  {q : Param} {P : Polar W G D σ} {S : Pad W G}
  {x z : σ → Fl W} {τ : ℝ}

def energy [Fintype σ] (z : σ → Fl W) : ℝ :=
  ∑ v, (z v).size ^ 2

variable [BackAPI] [W.Strict] [W.TensorCompat] [Coh.Book.EncAPI]
  (b : S.book.Enc β) {Q p : Fl W}

theorem energy_drop [Fintype σ] (hz : S.Plain z) (v : σ)
    (f : β → G)
    (law : Anneal (W.H S.sep) (W.H b.box) (S.rear b f) Q p) :
    let y := Q * z v
    energy (S.update b f Q p z) + y.d₂ ((S.shift b f).act y) ^ 2 / 4 ≤ energy z := by
  let penalty v := (Q * z v).d₂ ((S.shift b f).act (Q * z v)) ^ 2 / 4
  have hpos v : 0 ≤ penalty v := by unfold penalty; positivity
  have le := Finset.single_le_sum (fun w _ => hpos w) (Finset.mem_univ v)
  refine (add_le_add le_rfl le).trans ?_
  rw [energy, energy, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun v _ => ?_
  have e := law.energy (hz.test v).host
  rw [S.d₂_rear b (hz.test v).host law.hq] at e
  exact e

theorem anneal_exists (q : Param) (reg : W.Register S.sep)
    {r : β → κ} (hr : Uniform r) (f : β → G)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ Q p, (b.scaled q r).d₂ Q < ε ∧
      W.TestF b.box Q ∧ W.TestF b.box p ∧
      Anneal (W.H S.sep) (W.H b.box) (S.rear b f) Q p := by
  obtain ⟨g,d⟩ := exists_rnd (b.scaled_pos q r) (b.mean_scaled q hr) hε
  have qTest := (b.freeF_scaled q hr).rnd g
  obtain ⟨p,pTest,opp⟩ := b.antipode q hr g
  refine ⟨_,p,d,qTest,pTest, posH reg,b.box_rk_pos,qTest.host,pTest.host,
    by wt, by wt, opp, ?_⟩
  apply S.rear_fixed b qTest.host
  rwₒ [(push_rr_one (W.H b.box) (posH reg)).rnd,
    (S.iso_shift ..).push.rnd, S.shift_scaled b q hr]

variable [Fintype σ]

theorem optimum (valid : P.P.Valid)
    (h : S.Candidate q P x z)
    (pos : 0 < τ)
    (opt : ∀ {S' : Pad W G} {x' z'}, S'.Candidate q P x' z' →
      energy z ≤ energy z' + τ^2/16) :
    S.Calm q τ z := by
  intro β κ _ b r hr g v
  obtain ⟨δ,hδ,guard⟩ := h.guard
  have hε : 0 < min ((1e-21-δ)/2) (τ/4) := lt_min (by linarith only [hδ]) (by positivity)
  obtain ⟨Q,p,d,testQ,testP,law⟩ := anneal_exists b q h.plain.reg hr (g ∘ r) hε
  obtain ⟨d₁,d₂⟩ := lt_min_iff.mp d
  have candidate := h.update b valid guard hr g testQ testP law (by linarith only [d₁])
  have step :
      (Q * z v).d₂ ((S.shift b (g ∘ r)).act (Q * z v)) ≤ τ/2 := by
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [energy_drop b h.plain v _ law, opt candidate]
  change (b.scaled q r * z v).d₂ ((S.shift b (g ∘ r)).act (b.scaled q r * z v)) ≤ τ
  have hz := (h.plain.test v).host
  refine (d₂_disp (y := Q * z v) (by wt) (by wt) (by wt) (by wt)).trans ?_
  rw [d₂_mul_right (by wt) (posFlag h.plain.reg hz)]
  linarith only [step,d₂]

end Pad

open Pad

public theorem stabilize [BackAPI] [Coh.Book.EncAPI] : Stabilize where
  calm {W} _ _ _ {G} _ {D} {σ} _ {q} {P} valid {S} {x} bright calm {τ} pos := by
    let energies : Set ℝ := {e | ∃ (S' : Pad W G) (x' z' : σ → Fl W),
      S'.Candidate q P x' z' ∧ e = energy z'}
    have ne : energies.Nonempty := ⟨_, S,x,x, initial bright calm, rfl⟩
    have bd : BddBelow energies := by
      use 0
      rintro _ ⟨_,_,z',_,rfl⟩
      unfold energy; positivity
    obtain ⟨_,⟨S',_,z',h,rfl⟩,opt⟩ := exists_lt_of_csInf_lt ne
      (show sInf energies < sInf energies + τ^2/16 from lt_add_of_pos_right _ (by positivity))
    exact ⟨S',z', h.bright valid, optimum valid h pos (fun test =>
      opt.le.trans (add_le_add (csInf_le bd ⟨_,_,_,test,rfl⟩) le_rfl))⟩

end OAI.NumberTheory.BSD.RADCOM.C14
