module

public import OAI.NumberTheory.Langlands.BlochKato.Transverse.Meter.Root
public import OAI.NumberTheory.Langlands.BlochKato.Transverse.Meter.Site
public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.PaintAPI

/-!
# Places

A normalized height with exact probe responses according to a valuation.
It gives a global gauge with respect to any choice of local unit.

We construct fields of places satisfying a budget condition.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Transverse.Meter

open Section Fam MeasureTheory Topology
open Filter hiding map_sup map_inf
open scoped ENNReal

variable {D : DivSys} {F : Fam D}


structure Place (F : Fam D) where
  val : LHom D ℝ
  ht : F.Model → ℝ
  origin : ht F.free = 0
  mono : Monotone ht
  mod_add (M N) : ht (M ⊔ N) + ht (M ⊓ N) = ht M + ht N
  response (M) {d} (hd : 0 ≤ d) {x} (hx : F.Actual x) :
    ht (peek M x d) = ht M + val d * rk x

structure Priced {Ω : Type} [MeasurableSpace Ω] (sym : F.Aut → Prop)
    (i : Bool) (μ : Measure Ω) (read : Ω → LHom D ℝ) (g : Ω → Place F) : Prop where
  val (d) : ∀ᵐ z ∂μ, (g z).val d = read z d
  invariant (z) {σ} (hσ : sym σ) (M) :
    (g z).ht (σ.model M) = (g z).ht M
  dominates (z) {M N} (h : M ≤ N) (he : M.charges i = N.charges i) :
    (g z).ht M = (g z).ht N
  integrable (M) : Integrable (fun z => (g z).ht M) μ
  cost {M N} (h : M ≤ N) :
    ∫ z, (g z).ht N - (g z).ht M ∂μ ≤ N.charges i - M.charges i

variable [F.Sound] [BasicAPI]

lemma cap (M N : F.Model) : ∃ d, 0 ≤ d ∧ M ≤ twist d N := by
  obtain ⟨p,hp,_,hM⟩ := M.bounds
  obtain ⟨q,hq,hN,_⟩ := N.bounds
  refine ⟨p.val + q.val, add_nonneg hp hq,
    hM.trans (le_trans ?_ ((twist _).monotone hN))⟩
  rw [F.basic.twist_line]
  simp

namespace Place

variable [OrdinaryAPI] (r : Place F)

lemma turn (d) (M) : r.ht (twist d M) = r.ht M + r.val d := by
  have pos {e} (he : 0 ≤ e) (N) : r.ht (twist e N) = r.ht N + r.val e := by
    rw [← peek_top _ he, r.response _ he F.actual_top, F.basic.rk_top, mul_one]
  apply add_right_cancel (b := r.val d⁻)
  rw [← pos (negPart_nonneg d), ← twist_add, add_assoc, ← map_add, add_comm d⁻ d,
    ← (sub_eq_iff_eq_add.mp (posPart_sub_negPart d))]
  exact pos (posPart_nonneg d) M

lemma trim {M N} {e} (he : r.val e = 0) (h : M ≤ twist e N) :
    r.ht M = r.ht (M ⊓ N) := by
  have k := r.mono (sup_le (h.trans (twist_mono le_sup_left N))
    (twist_ge (le_sup_right (a := e)) N))
  rw [r.turn, map_sup, he, map_zero, sup_idem, add_zero] at k
  have j := r.mono (show N ≤ M ⊔ N from le_sup_right)
  linarith [r.mod_add M N]

lemma reads {d} (hd : 0 ≤ d) (hu : r.val d = 1) :
    F.ReadsGlobal d F.free r.ht r.val where
  add := map_add _
  smul := map_smul _
  inf := map_inf _
  unit := hu
  twist M e := r.turn e M
  nonneg := hd
  origin := r.origin
  mono := r.mono
  mod_add := r.mod_add
  spec M _ ht _ hx := by
    rw [← peek, r.response M (smul_nonneg ht hd) hx, map_smul, hu, smul_eq_mul, mul_one]
  lower M := by
    obtain ⟨e,_,he⟩ := cap F.free M
    refine ⟨-r.val e, r.trim (e := (-r.val e) • d + e) (by simp [hu]) ?_⟩
    rw [twist_add]
    exact (twist _).monotone he
  upper M := by
    obtain ⟨e,_,he⟩ := cap M F.free
    refine ⟨r.val e, r.trim (e := e - r.val e • d) (by simp [hu]) ?_⟩
    rwa [← twist_add, sub_add_cancel]

end Place
end OAI.NumberTheory.Langlands.BlochKato.Transverse.Meter
