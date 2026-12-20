module
public import OAI.NumberTheory.BSD.RADCOM.C09.Star.SoftHard
public import OAI.NumberTheory.BSD.RADCOM.C08.Core.ActionDefs
import OAI.NumberTheory.BSD.RADCOM.C08.Core.ActionBundle
import OAI.NumberTheory.BSD.RADCOM.C03.Clear.Batched
import OAI.NumberTheory.BSD.RADCOM.Pressure.Objective

/-!
# Operations for the mesh proof

* Core meets and hard rectangles.
* Refining a list of penalties, by replacing each term with n terms
  of weight divided by n.
* Making the SoftHard error terms small.
-/

namespace OAI.NumberTheory.BSD.RADCOM
open Sheet OAI.NumberTheory.HeckeWeil.AR C09.SoftHard Finset

variable {W : Coh} {G : QGroup} {Φ : CoreAction W G}
  {A : W.C.Ob} {X : W.G.Cut} {ι : Type*}

namespace CoreAction

variable [Φ.Basic] [W.Metric] {Y : ι → W.G.Cut}

public lemma Core.meets (h : Φ.Core A X) (k : ∀ i, Φ.Core A (Y i)) :
    Φ.Core A (meets X Y) :=
  pred_meets (Φ.isClosed_core A) h (fun i _ hz => hz.inf (k i))

public lemma Core.tr_meets (h : Φ.Core A X) (k : ∀ i, Φ.Core A (Y i)) (z : Z G) :
    Φ.tr A (OAI.NumberTheory.BSD.RADCOM.meets X Y) z = OAI.NumberTheory.BSD.RADCOM.meets (Φ.tr A X z) (fun i => Φ.tr A (Y i) z) := by
  cases isEmpty_or_nonempty ι
  · simp
  · rw [meets_eq,meets_eq,h.tr_inf (core_iInf k),tr_iInf k]

public lemma Code.meets [Finite ι] (h : Φ.Code A X) (k : ∀ i, Φ.Code A (Y i)) :
    Φ.Code A (meets X Y) :=
  pred_meets_finite h (fun i _ hz => hz.inf (k i))

end CoreAction

public lemma C09.SoftHard.ten_eq_mul_rest [Fintype ι] {T : ι → W.C.Ob}
    (ha : Pairwise (fun i j => (T i).Apart (T j))) (i : ι) :
    univ.ten T = T i * rest T i := by
  classical
  have e : insert i (univ.filter (· ≠ i)) = univ := by ext j; simp; tauto
  unfold rest
  exact (congrArg (fun s => s.ten T) e.symm).trans
    (ten_insert (by simp) fun _ _ _ _ h => (ha h).commute)


namespace CoreAction
variable [Φ.Basic] [W.Core] [Fintype ι]
  {T : ι → W.C.Ob} {C J : ι → W.G.Cut}

private lemma slot (hj : ∀ i, Φ.Core (T i) (J i))
    (ha : Pairwise (fun i j => (T i).Apart (T j))) (i : ι) :
    Φ.Core (univ.ten T) (J i * (W.η.ob (rest T i)).full) := by
  rw [ten_eq_mul_rest ha i]
  exact (hj i).mul ((Coh.neutral_ten (fun i _ => (hj i).neutral)).core_full Φ)

public lemma Core.hard (hx : Φ.Core A X) (hc : ∀ i, Φ.Core A (C i))
    (hj : ∀ i, Φ.Core (T i) (J i)) (ha : Pairwise (fun i j => (T i).Apart (T j))) :
    Φ.Core (A * univ.ten T) (hard A C T J X) :=
  (hx.mul ((Coh.neutral_ten (fun i _ => (hj i).neutral)).core_full Φ)).meets
    (fun i => (hc i).cyl (slot hj ha i))


public lemma Core.tr_hard (hx : Φ.Core A X) (hc : ∀ i, Φ.Core A (C i))
    (hj : ∀ i, Φ.Core (T i) (J i)) (ha : Pairwise (fun i j => (T i).Apart (T j))) (z : Z G) :
    Φ.tr (A * univ.ten T) (C09.SoftHard.hard A C T J X) z =
      C09.SoftHard.hard A (fun i => Φ.tr A (C i) z) T (fun i => Φ.tr (T i) (J i) z) (Φ.tr A X z) := by
  have n : W.Neutral (univ.ten T) := Coh.neutral_ten (fun i _ => (hj i).neutral)
  have f := n.core_full Φ
  unfold C09.SoftHard.hard
  rw [(hx.mul f).tr_meets (fun i => (hc i).cyl (slot hj ha i)), hx.tr_mul f, n.tr_full Φ]
  refine congrArg _ (funext fun i => ?_)
  rw [(hc i).tr_cyl (slot hj ha i)]
  have m : W.Neutral (rest T i) := Coh.neutral_ten (fun i _ => (hj i).neutral)
  rw [ten_eq_mul_rest ha i,(hj i).tr_mul (m.core_full Φ),m.tr_full Φ]

end CoreAction

namespace Pens
variable {L M : Type*} (p : Pens ι L) {n : ℕ}

/-- Replace each penalty term by n terms of weight divided by n. -/
@[expose] public noncomputable def refine (n : ℕ) : Pens (ι × Fin n) L :=
  ⟨fun i => p.w i.1 / n, fun i => p.tgt i.1⟩

@[simp] public lemma w_refine (i) : (p.refine n).w i = p.w i.1 / n := rfl
@[simp] public lemma tgt_refine (i) : (p.refine n).tgt i = p.tgt i.1 := rfl

public lemma map_refine (n : ℕ) (f : L → M) :
    (p.refine n).map f = (p.map f).refine n := rfl

public lemma scale_refine (n : ℕ) (c : ℝ) :
    (p.refine n).scale c = (p.scale c).refine n := by
  ext <;> simp [mul_div_assoc]

public lemma Nonneg.refine {p : Pens ι L} (hp : p.Nonneg) (n : ℕ) :
    (p.refine n).Nonneg := fun i => div_nonneg (hp i.1) (by positivity)

variable [Fintype ι]

public lemma Nonneg.w_le_mass {p : Pens ι L} (hp : p.Nonneg) (i) :
    p.w i ≤ p.mass :=
  single_le_sum (f := p.w) (fun j _ => hp j) (mem_univ i)

public lemma Nonneg.w_refine_le {p : Pens ι L} (hp : p.Nonneg) (n : ℕ) (i) :
    (p.refine n).w i ≤ p.mass / n :=
  div_le_div_of_nonneg_right (hp.w_le_mass i.1) (by positivity)

public lemma mass_refine (hn : 0 < n) : (p.refine n).mass = p.mass := by
  simp [mass,Fintype.sum_prod_type, mul_div_cancel₀ _ (show (n : ℝ) ≠ 0 by positivity)]

public lemma loss_refine [ValLat L] (hn : 0 < n) (X : L) :
    (p.refine n).loss X = p.loss X := by
  simp [loss_eq,Fintype.sum_prod_type,← mul_assoc,
    mul_div_cancel₀ _ (show (n : ℝ) ≠ 0 by positivity)]

end Pens

namespace Deg
variable {L : Type*} [ValLat L] (D : Deg L ℝ) [Fintype ι] (p : Pens ι L) {n : ℕ}

public lemma pObj_refine (hn : 0 < n) (t : ℝ) (X : L) :
    D.pObj (p.refine n) t X = D.pObj p t X := by rw [pObj,pObj,p.loss_refine hn]

public lemma P_refine (hn : 0 < n) (t : ℝ) :
    D.P (p.refine n) t = D.P p t :=
  P_congr (fun _ => .rfl) (fun X _ => D.pObj_refine p hn t X)

end Deg


namespace C09.SoftHard
open Filter Topology

/-- Make the mesh error terms small simultaneously on a finite set. -/
public lemma eventually_error_le (R K L : ℝ) (F : Finset ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      ∀ t ∈ F, error m t (L/n) R K L ≤ ε ∧ R * (L/n) * L ≤ ε ∧
        (K + (1 + max t 0)*R)*(L/n)*L ≤ ε := by
  filter_upwards [(tendsto_const_div_atTop_nhds_zero_nat (R*L)).eventually
    (gt_mem_nhds hε)] with m hm
  refine (eventually_all_finset F).mpr fun t _ => ?_
  have h := tendsto_const_div_atTop_nhds_zero_nat L
  have g : Tendsto (fun n : ℕ => (K + (1 + max t 0)*R)*(L/n)*L) atTop (𝓝 0) := by
    simpa using (h.const_mul (K + (1 + max t 0)*R)).mul_const L
  have l : Tendsto (fun n : ℕ => R * (L/n) * L) atTop (𝓝 0) := by
    simpa using (h.const_mul R).mul_const L
  have e : Tendsto (fun n : ℕ => error m t (L/n) R K L) atTop (𝓝 (R*L/m)) := by
    simpa [error] using (g.add_const (R*L/m)).add (h.const_mul (R*m))
  exact (e.eventually (ge_mem_nhds hm)).and ((l.eventually (ge_mem_nhds hε)).and
    (g.eventually (ge_mem_nhds hε)))

end C09.SoftHard
end OAI.NumberTheory.BSD.RADCOM
