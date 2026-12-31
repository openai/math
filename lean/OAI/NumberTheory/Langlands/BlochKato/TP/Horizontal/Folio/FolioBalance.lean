module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal.Folio
public import OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal.Docket.DocketTotal
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RowQP

/-!
# Balancing the folio
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal

open Studio Y Scale Filter

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

variable {V : Type} {E : Point} {X₀ X : ℕ → Type}
    [∀ n, AddCommGroup (X₀ n)] [∀ n, Module E.R (X₀ n)]
    [∀ n, AddCommGroup (X n)] [∀ n, Module E.R (X n)]
    {s : ∀ n, Board K V E (X₀ n) (X n)}

namespace Folio

variable {I : Batch} {ι : Type} [Fintype ι]
    {κ : ℕ → Cardinal} {T : Transfer (fun _ => E) κ}
    (F : Folio s I ι)

variable [∀ n j, Fintype (F.row n j).Tooth]

/-- Budget growth conditions, uniformly over the rows. -/
structure LeanPrice : Prop where
  price : QP' (fun n => (s n).price)
  teeth : RowQP (fun n j => ∑ i, (((F.row n j).e i).mass + ((F.row n j).e i).moment))
  size : RowQP (fun n j => (F.row n j).S.card)
  height : RowQP (fun n j => (F.row n j).α)

omit [∀ n, AddCommGroup (X₀ n)] [∀ n, Module E.R (X₀ n)] in
lemma qp_price (m : ∀ n, (s n).m = mg n) : QP' (fun n => (s n).price) := by
  have : QP' (fun n => Real.log ((s n).m : ℝ)) := by
    simp only [m]
    convert qp_logM using 2
    growth
  exact QP'.add qp_one this

variable {F}

lemma cheaper {x : ℕ → ℝ} (h : QP' x) :
    ∀ᶠ n in uf.f, x n ≤ q n := by
  refine (uf.cls_le ..).mp ?_
  growth [Q_space h, topCut_ge, Q_pos]

omit [Fintype ι] in
lemma LeanPrice.budget (h : F.LeanPrice) (C : ℕ) :
    ∀ᶠ n in uf.f, ∀ i, ((F.row n i).capH C (Fintype.card (I n)))^(C+1) ≤ q n := by
  have fee : RowQP (fun n i => (F.row n i).pressure C) :=
    ((RowQP.const _).mul (.uniform h.price)).mul h.teeth
  have cap : RowQP (fun n i => (F.row n i).capH C (Fintype.card (I n))) :=
    (RowQP.const _).add ((fee.abs.mul (RowQP.one.add (h.size.mul h.height))).mul
      (.uniform I.small))
  obtain ⟨_, hc, b⟩ := cap.pow (C+1)
  filter_upwards [b, cheaper hc] with n b cheap i
  exact (le_abs_self _).trans ((b i).trans cheap)

variable [AddCommGroup V]

/-- Reflected horizontal defect.
Here e clears the input and d is the sample scale. -/
theorem balanced
    (C : ℕ) (Y : ∀ᶠ n in uf.f, ∀ j, (s n).Bridges ι C (F.row n j).Z)
    (h : F.Honest) (price : F.LeanPrice)
    (ord : ∀ᶠ n in uf.f, ∀ j, (F.row n j).Orderly)
    (g : ∀ᶠ n in uf.f, ∀ j, (F.row n j).Crew)
    (e d : ℕ → ℝ) (he : ∀ᶠ n in uf.f, 1 ≤ e n)
    (tune : ∀ᶠ n in uf.f, ∀ j, (F.row n j).Tune (q n) (d n))
    (cap : ∀ᶠ n in uf.f, ∀ j, e n * q n ^ 4 * d n ≤ (F.row n j).cap)
    {x : T.Obj (PacketsOf I X₀)}
    (hx : ∀ᶠ ω in T.env, ∀ i, (s (T.idx ω)).small (e (T.idx ω) * q (T.idx ω)) (T.rep x ω i)) :
    F.Balanced x := by
  refine balanced_of_force h ?_
  have costs : ∀ᶠ n in uf.f, ∀ t : PacketsOf I X₀ n, (∀ i, (s n).small (e n * q n) (t i)) →
      E.Force 1 (fun m => ∀ i, (F.row n i).Solvent (m • t i)) := by
    filter_upwards [Y,ord,g,he,tune,cap,price.budget C] with n y o g e tune cap budget t ht
    have hr : (0:ℝ) < Fintype.card (I n) := by exact_mod_cast Fintype.card_pos
    refine (Point.Force.pi (fun i => Docket.force_solvent (y i) (o i) (g i) (tune i)
      hr (budget i) e (ht i) (cap i))).mono ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, one_div, mul_inv_cancel₀ hr.ne']
  filter_upwards [T.eventually_iff.mp costs,hx] with _ c hx using c _ hx

end Folio

end OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal
