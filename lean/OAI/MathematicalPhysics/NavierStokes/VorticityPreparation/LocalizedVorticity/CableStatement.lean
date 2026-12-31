module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Cable
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Compose
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.PathBasic


open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open Set
open scoped FastVector Analysis.NormEstimates.FastNormed

namespace VorticityPreparation.LocalizedVorticity

variable {r : Room} {S T : MotionSchedule} {e : Env} {J K : Track}

namespace Budget
variable {p q : Budget} {A : ℝ}

def driftCost (p : Budget) (A : ℝ) := p.gain * (p.err + A)

theorem le_driftCost (hg : 1 ≤ p.gain) (he : 0 ≤ p.err) (hA : 0 ≤ A) :
    A ≤ p.driftCost A :=
  (le_add_of_nonneg_left he).trans (le_mul_of_one_le_left (add_nonneg he hA) hg)

theorem driftCost_seq (hg : 1 ≤ p.gain) (hg' : 1 ≤ q.gain) (he' : 0 ≤ q.err) :
    q.driftCost (p.driftCost A) ≤ (p.seq q).driftCost A := by
  change q.gain * (q.err + p.gain * (p.err + A)) ≤
    p.gain * q.gain * (p.err + q.err + A)
  rw [mul_comm p.gain q.gain, mul_assoc, add_comm p.err q.err, add_assoc, mul_add p.gain q.err]
  exact mul_le_mul_of_nonneg_left (add_le_add_left (le_mul_of_one_le_left he' hg) _)
    (zero_le_one.trans hg')

theorem driftCost_mono (hpq : p ≤ q) (hg : 1 ≤ p.gain) (he : 0 ≤ p.err) (hA : 0 ≤ A) :
    p.driftCost A ≤ q.driftCost A :=
  mul_le_mul hpq.2.2.1 (add_le_add_left hpq.2.2.2 _) (add_nonneg he hA)
    (zero_le_one.trans (hg.trans hpq.2.2.1))

end Budget

variable {p q : Budget} {R ε ε' : ℝ}

theorem Dim.mono {f : VF} (h : Dim r R ε f) (he : ε ≤ ε') : Dim r R ε' f :=
  fun x hx hR => (h x hx hR).trans he

namespace Track

namespace Realizes
variable {c : Cell}
variable {x y z : Bool → VF}

theorem mono (h : J.Realizes c S e R p x y) (hpq : p ≤ q) :
    J.Realizes c S e R q x y where
  toGood := h.toGood.mono hpq
  thru := h.thru
  rides {u A} hu hA := by
    obtain ⟨ho, ht⟩ := h.rides hu hA
    have hle := Budget.driftCost_mono hpq h.gain.one_le h.err_nonneg hA.nonneg
    exact ⟨ho.mono hle, fun _ ht' => (ht _ ht').mono hle⟩

theorem seq (h : J.Realizes c S e R p x y) (k : K.Realizes c T e R q y z)
    (he : S.b = T.a) :
    Realizes c (S.seq T) e R (p.seq q) x z (splice S.b J K) where
  toGood := Good.seq h.toGood k.toGood he
  thru hlean t ht := by
    rcases lt_or_ge t S.b with hlt | hge
    · rw [splice, ite_eq_left hlt]
      exact h.thru hlean t ⟨ht.1, hlt⟩
    · rw [splice, ite_eq_right hge.not_gt]
      exact k.thru hlean t ⟨he.ge.trans hge, ht.2⟩
  rides {u A} hu hA := by
    have hl := MotionSchedule.left_subset he k.le
    have hr := MotionSchedule.right_subset he h.le
    obtain ⟨h1, hd1⟩ := h.rides ((hu.mono hl).congr_Ico (eqOn_refl ..)
      (fun _ ht => (velocity_seq_before ht.2).symm) (eqOn_refl ..)) hA
    rw [he] at h1
    obtain ⟨h2, hd2⟩ := k.rides ((hu.mono hr).congr_Ico (eqOn_refl ..)
      (fun _ ht => (velocity_seq_after (he.le.trans ht.1)).symm) (eqOn_refl ..)) h1
    have l1 := Budget.le_driftCost k.gain.one_le k.err_nonneg h1.nonneg
    have l2 := Budget.driftCost_seq (A := A) h.gain.one_le k.gain.one_le k.err_nonneg
    refine ⟨h2.mono l2, fun t ht => ?_⟩
    rcases le_total t S.b with ht' | ht'
    · exact (hd1 t ⟨ht.1, ht'⟩).mono (l1.trans l2)
    · exact (hd2 t ⟨he.ge.trans ht', ht.2⟩).mono l2

end Realizes
end Track

namespace Cable.Works

variable {ι κ τ ι' κ' : Type} [Fintype ι] [Fintype κ] [Fintype τ]
  [Fintype ι'] [Fintype κ']
variable {P : ControlBudget} {c : Cell} {d : ι → Port} {d' : κ → Port} {d'' : τ → Port}
  {D D' : Wire ι → Prop} {E : Wire κ → Prop} {M : Cable ι κ} {N : Cable κ τ}

theorem mono (h : M.Works c P R p d d' D) (hpq : p ≤ q) :
    M.Works c P R q d d' D :=
  ⟨h.performs, fun he hx => (h.realizes he hx).mono hpq, h.hol⟩

theorem restrict (h : M.Works c P R p d d' D) (hd : ∀ x, D' x → D x) :
    M.Works c P R p d d' D' :=
  ⟨h.performs, fun he hx => h.realizes he (hd _ hx),
   fun hU he hx => h.hol hU he (fun z hz => hd _ (hx z hz))⟩

theorem le (h : M.Works c P R p d d' D) : M.score.a ≤ M.score.b :=
  h.performs.1

theorem seq (h : M.Works c P R p d d' D)
    (k : N.Works c P R q d' d'' E) (he : M.score.b = N.score.a)
    (hd : ∀ ⦃e x⦄, Env.Allowed c M.score.I e → D x → E (M.out e x)) :
    Cable.Works c P R (p.seq q) d d'' D (M.seq N) where
  performs := h.performs.seq k.performs he
  realizes he' hx :=
    have hm := he'.mono (MotionSchedule.left_subset he k.le)
    have hn := he'.mono (MotionSchedule.right_subset he h.le)
    (h.realizes hm hx).seq (k.realizes hn (hd hm hx)) he
  hol {e x U} hU he' hx heh hxh := by
    have hl := MotionSchedule.left_subset he k.le
    have hr := MotionSchedule.right_subset he h.le
    have h1 := h.hol hU (fun z hz => (he' z hz).mono hl) hx (heh.mono hl) hxh
    have h2 := k.hol hU (fun z hz => (he' z hz).mono hr)
      (fun z hz => hd ((he' z hz).mono hl) (hx z hz)) (heh.mono hr) h1.2
    exact ⟨h1.1.seq h2.1 he, h2.2⟩

theorem wrap (h : M.Works c P R p d d' D)
    {u : ι' → Port} {v : κ' → Port} {Δ : Wire ι' → Prop}
    {f : Wire ι' → Wire ι} {g : Wire ι' → Wire κ → Wire κ'}
    (hd : ∀ x, Δ x → D (f x))
    (hin : ∀ x, Δ x → x.mass c.toRoom u = (f x).mass c.toRoom d)
    (hout : ∀ ⦃e x⦄, Env.Allowed c M.score.I e → Δ x →
      (g x (M.out e (f x))).mass c.toRoom v = (M.out e (f x)).mass c.toRoom d')
    (hf : ∀ ⦃U x⦄, Wire.Hol x U → Wire.Hol (fun z => f (x z)) U)
    (hg : ∀ ⦃U x y⦄, Wire.Hol x U → Wire.Hol y U → Wire.Hol (fun z => g (x z) (y z)) U) :
    Cable.Works c P R p u v Δ (M.wrap f g) where
  performs := h.performs
  realizes he hx := by
    dsimp only [Cable.wrap]
    rw [hin _ hx, hout he hx]
    exact h.realizes he (hd _ hx)
  hol hU he hx heh hxh := by
    have h1 := h.hol hU he (fun z hz => hd _ (hx z hz)) heh (hf hxh)
    exact ⟨h1.1, hg hxh h1.2⟩

end Cable.Works
end VorticityPreparation.LocalizedVorticity


namespace VorticityPreparation.LocalizedVorticity

/-- Witness at one environment and one choice of inks. -/
structure Tunnel (p : Cell) (S : MotionSchedule) (e : Env) (R : ℝ) (B : Budget)
    (K : ℝ) (F : VF) (x y : Bool → VF) (J : Track) : Prop where
  cut : Track.Realizes p S e R B x y J
  uncut : Track.Uncut K p.toRoom S e B.gain J F (y false)
  full : RunPrefix p.toRoom S e F S.b

namespace Tunnel

variable {p : Cell} {S : MotionSchedule} {e : Env} {R : ℝ} {B : Budget}
  {K : ℝ} {F : VF} {x y : Bool → VF} {J : Track}
  (h : Tunnel p S e R B K F x y J)
include h

theorem bound (t) (ht : t ∈ S.I) :
    SupLe (run p.toRoom S e F t) ((K ^ 10)⁻¹ + B.amp) := by
  simpa using (h.uncut.near _ ht).add (h.cut.bound _ ht)

def loss (B : Budget) (K A : ℝ) := (K ^ 10)⁻¹ * A + B.gain * B.err

theorem ride {g : VF} {A}
    (hg : WellField p.L g) (hb : SupLe g A) (hx : x true = g) :
    SupLe (probe p.toRoom S e F g S.b - y true) (loss B K A) ∧
    ∀ t ∈ S.I, Dim p.toRoom R (loss B K A) (probe p.toRoom S e F g t) := by
  obtain ⟨z, adv, hz, near⟩ := h.uncut.probe_near hg hb
  have ride := h.cut.rides adv (A := 0) (by
    rw [hx, hz, sub_self]; exact SupLe.zero)
  rw [add_zero] at ride
  exact ⟨(near _ h.full.time).trans ride.1, fun t ht x hx hout =>
    (norm_le_norm_sub_add _ (z t x)).trans (add_le_add (near t ht x) (ride.2 t ht x hx hout))⟩

end Tunnel

namespace Cable

variable {p : Cell} {R K : ℝ} {B : Budget} {ι κ : Type} [Fintype ι] [Fintype κ]
  {M : Cable ι κ} {d : ι → Port} {d' : κ → Port} {D : Wire ι → Prop} {P : ControlBudget}

theorem Works.tunnel (h : M.Works p P R B d d' D) {N e F} {w : Wire ι}
    (law : Track.UncutLaw N) (size : Track.UncutSize N K p.toRoom M.score e B)
    (offset : ∀ e', e.Nudge p.toRoom M.score.I K⁻¹ e' → e'.Allowed p M.score.I)
    (div : ∀ t ∈ M.score.I, coordDivergence (M.score.H t) = 0)
    (hw : D w) (eq : w.mass p.toRoom d false = F) :
    Tunnel p M.score e R B K F (w.mass p.toRoom d) ((M.out e w).mass p.toRoom d')
      (M.record e w) := by
  subst F
  have hK := size.L_pos.le.trans size.L_le
  have he := offset e (size.regular.self (inv_nonneg.mpr hK))
  have data : Track.UncutData K p.toRoom M.score e B (fun e' => M.record e' w) _
      (fun e' => (M.out e' w).mass p.toRoom d' false) := {
    good := fun e' he => (h.realizes (offset e' he) hw).toGood
    hol := fun _ he hh => (h.hol Metric.isOpen_ball
      (fun z hz => offset _ (he z hz)) (fun _ _ => hw) hh
      ⟨fun _ _ => differentiableOn_const _, fun _ => differentiableOn_const _⟩).1
  }
  have u := law size data
  have near := near_of_ζ size.regular.ν size.visc (zero_lt_one.trans_le size.V_ge) le_rfl
  exact ⟨h.realizes he hw, u, u.plays, size.L_pos,
    ⟨h.performs.1, le_rfl⟩, size.motionSchedule_reg, div,
    size.regular, near.visc⟩

end Cable
end VorticityPreparation.LocalizedVorticity

end

end OAI.MathematicalPhysics.NavierStokes
