module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BRawTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.UniformZ.BRawRegular

/-!
# Calculus with the density divergence

Some basic formulas for the divergence and for changing the connection
in that divergence. Used, for instance, when we cut a density request in
the simultaneous correction procedure of ADS breact.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Raw

set_option autoImplicit false

public section

noncomputable section

open Filter ZoomCalc

variable [Zoom] {g g' S T : MF} {x : K4}

lemma div_zero_field (g : MF) : div g 0 = 0 := by
  funext x i
  simp [div, EE.Spot.divDen, EE.divDen, EE.Spot.dm_apply, Cal.D_zoom]

lemma div_congr_at (g : MF) (h : S =ᶠ[nhdsZ x] T) : div g S x = div g T x := by
  have h' : S x = T x := (mem_nhdsZ.mp h).mem
  suffices hd : EE.Spot.dm S x = EE.Spot.dm T x by
    simp only [div, EE.Spot.divDen, hd, h']
  funext i j k
  simp only [EE.Spot.dm_apply, Cal.D_zoom]
  exact difZ_congr (h.mono (fun _ e => by rw [e])) _

section
variable [ArcTheory]

lemma div_add_at (g : MF) (hS : HolAt S x) (hT : HolAt T x) :
    div g (S + T) x = div g S x + div g T x := by
  funext i
  simp only [div, EE.Spot.divDen, EE.divDen, EE.Spot.dm_apply, Cal.D_zoom,
    Pi.add_apply, Matrix.add_apply, mul_add,
    ((hS.apply _).apply i).difZ_add ((hT.apply _).apply i), Finset.sum_add_distrib]
  rw [add_add_add_comm]

lemma div_sub_at (g : MF) (hS : HolAt S x) (hT : HolAt T x) :
    div g (S - T) x = div g S x - div g T x := by
  rw [eq_sub_iff_add_eq, ← div_add_at g (show HolAt (S - T) x from hS.sub hT) hT, sub_add_cancel]

lemma div_sum_at (g : MF) {ι : Type*} {s : Finset ι} {F : ι → MF}
    (h : ∀ i ∈ s, HolAt (F i) x) :
    div g (∑ i ∈ s, F i) x = ∑ i ∈ s, div g (F i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [div_zero_field]
  | insert _ s hi ih =>
    simp only [Finset.forall_mem_insert] at h
    have hs : HolAt (∑ i ∈ s, F i) x := by
      simpa only [← Finset.sum_apply] using
        (HolAt.sum (f := fun x i => F i x) h.2)
    rw [Finset.sum_insert hi, div_add_at g h.1 hs, ih h.2, Finset.sum_insert hi]

lemma div_smul {s : K4 → K} (hs : HolAt s x) (hS : HolAt S x) (i : Fin 4) :
    div g (fun y => s y • S y) x i =
      (∑ a : Fin 4, difZ s x (Pi.single a 1) • S x a i) + s x • div g S x i := by
  simp only [div, EE.Spot.divDen, EE.divDen, EE.Spot.dm_apply, Cal.D_zoom,
    Matrix.smul_apply, mul_smul_comm,
    hs.difZ_smul ((hS.apply _).apply i)]
  rw [Finset.sum_add_distrib, add_assoc, smul_add]
  simp only [Finset.smul_sum]

end

variable {w p q r : ℝ}

/-- Change the background metric in the divergence. Of course derivative terms on
the tensor cancel exactly, so there is no loss there (important in recovery). -/
lemma price_div_forward
    (hg : Price p (gamma g x - gamma g' x))
    (hS : Price q (S x)) : Price (p+q) (div g S x - div g' S x) := by
  intro i
  simp only [Pi.sub_apply, div, EE.Spot.divDen, EE.divDen, add_sub_add_left_eq_sub,
    ← Finset.sum_sub_distrib, ← sub_mul]
  exact Price.sum fun a _ => Price.sum fun b _ => (hg i a b).mul (hS a b)

lemma price_div_move [RawTheory]
    (hg : Patch w g x) (hg' : Patch w g' x)
    (hgg' : PriceOn (disc w x) p (g - g'))
    (hS : Price r (S x)) (h : Price q (div g' S x))
    (hq : q ≤ p - 10000*w + r) :
    Price q (div g S x) := by
  have hd := (price_div_forward (gamma_sub hg hg' hgg') hS).mono hq
  simpa only [sub_add_cancel] using hd.add h

/-- Cutoff in the density argument. On the collar where we differentiate
the cutoff, the density itself has to be smaller. -/
lemma price_div_cut [ArcTheory] {s : K4 → K}
    (hs : UniformZ w s) (hp : Price 0 s) (hS : HolAt S x)
    (h : Price q (div g S x))
    (h₀ : Price (q + w) (S x) ∨ ∃ c, s =ᶠ[nhdsZ x] (fun _ => c)) :
    Price q (div g (fun y => s y • S y) x) := by
  intro i
  rw [div_smul (hs.holAt x) hS]
  refine Price.add (.sum fun a _ => ?_) ?_
  · rcases h₀ with hsx | ⟨c, hc⟩
    · have v : Price 0 (Pi.single a 1 : K4) := by
        intro j
        rw [Pi.single_apply]
        split
        · exact .one
        · exact .zero
      exact ((hs.price_difZ hp v x).smul (hsx a i)).mono (by linarith)
    · rw [difZ_congr hc, difZ_const, zero_smul]
      exact .zero
  · simpa only [zero_add] using (hp x).smul (h i)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Raw
