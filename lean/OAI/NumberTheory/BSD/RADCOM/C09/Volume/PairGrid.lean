module

public import OAI.NumberTheory.BSD.RADCOM.C09.Volume.Iris
public import OAI.NumberTheory.BSD.RADCOM.C09.Volume.TensorLoss

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C09


open Weaver Sheet Filter Topology OAI.NumberTheory.HeckeWeil.AR
open scoped Classical

variable {W : Coh} [W.Core] {G : QGroup} {a : ℕ}
variable {L : Weaver W G} {R : Rotor W G} {S : Sky G a}
variable {ι J K : Type} [Finite ι] [Finite J] [Finite K]
variable {f : J ↪ ι} {g : K ↪ ι} {E : Edges ι (Profile G)} {q : ι → Profile G}

theorem Cells.sum_mass (U : Cells G) :
    ∑ n : U.s, (U.cell n).mass = U.total.mass :=
  (U.s.sum_attach (fun n => (U.cell n).mass)).trans U.sum_eq

namespace Weaver.Cloth
variable (c : L.Cloth ι)

section
variable [L.Ready] (b : Bool) [L.Mode b]

omit [Finite ι] in
theorem gap_needle (i P) : gap (c.fiber i).full (c.needle b i P) ≤ P.mass := by
  simpa [needleTape] using (c.basic_needle b i).gap_full_ker_le P

omit [Finite ι] in
theorem needle_total (i) (U : Cells G) :
    c.needle b i U.total =
      meets (c.fiber i).full (fun n : U.s => c.needle b i (U.cell n)) := by
  refine eq_of_forall_le_iff fun X => ?_
  rw [le_meets_iff]
  refine (and_iff_right_of_imp (fun h => h.trans (c.needle_le ..))).symm.trans
    (and_congr_right fun h => ?_)
  exact ((c.basic_needle b i).le_ker_finset_sup U.s U.cell h).trans
    ⟨fun h n => h n n.2, fun h n hn => h ⟨n,hn⟩⟩

theorem kAt_remainder {i} (d : Removes i f) (j : J) (P) :
    c.kAt b (f j) P = (c.fiber i).full * (c.pull f).kAt b j P := by
  rw [c.kAt_split b d.divides, (c.pull (spot i)).full_single ()]
  exact ((c.aparte_peel d).commute_cut le_rfl ((c.pull f).kAt_le ..)).eq.symm

/-- Induced slots opposite the n-th cell centered at i. -/
def induced (b : Bool) (E : Edges ι (Profile G)) (i : ι)
    (P : {j // j ≠ i} → Profile G) (U : Cells G) (n : ℕ) :=
  (c.erase i).sec (E.erase i) ⊓
    (c.erase i).kAll b (fun j => (P j).rt (U.z n))

theorem grid {i} {P : {j // j ≠ i} → Profile G} {U : Cells G}
    (rect : ∀ j n, (E.out i j).Rect (U.cell n) ((P j).rt (U.z n)))
    {N M} (hn : N ≤ (c.erase i).full) (hm : M ≤ (c.erase i).full)
    {g} (loss : ∀ n, gap (c.induced b E i P U n ⊓ N) M = g) :
    gap (c.sec E ⊓ (c.kAt b i U.total ⊔ (c.fiber i).full * N))
      (c.kAt b i U.total ⊔ (c.fiber i).full * M) ≤ U.total.mass * g := by
  change gap (c.sec E ⊓ (c.fiber i).cross (c.erase i).baseOb (c.needle b i U.total) N)
    ((c.fiber i).cross (c.erase i).baseOb (c.needle b i U.total) M) ≤ _
  rw [needle_total]
  have bound (n : U.s) : c.sec E ≤ (c.fiber i).cross (c.erase i).baseOb
      (c.needle b i (U.cell n)) (c.induced b E i P U n) :=
    c.sec_rect (removesSubtype i) b (fun j => rect j n)
  have le (n : U.s) : c.induced b E i P U n ≤ (c.erase i).baseOb.full :=
    inf_le_left.trans ((c.erase i).sec_le _)
  refine (gap_grid (fun _ => c.needle_le ..) le bound hm hn).trans ?_
  rw [← U.sum_mass, Finset.sum_mul]
  refine Finset.sum_le_sum fun n _ => ?_
  rw [← loss n]
  exact mul_le_mul_of_nonneg_right (c.gap_needle ..) (gap_nonneg ..)

end

variable (h : L.Link R S)

include h

theorem len_both (hE : E.Lsc) (b : Bool) (P Q) :
    len (c.sec E ⊓ c.kAll b P ⊓ c.kAll (!b) Q) =
    S.raw E (fun j => c.width j - (P j).mass - (Q j).mass) := by
  cases b with
  | false => exact h.deletion c hE P Q
  | true =>
    rw [inf_right_comm]
    exact (h.deletion c hE Q P).trans (congrArg _ (funext fun _ => sub_right_comm ..))

theorem len_single (hE : E.Lsc) (b : Bool) (P) :
    len (c.sec E ⊓ c.kAll b P) =
    S.raw E (fun j => c.width j - (P j).mass) := by
  have := h.ready
  have := h.shaded
  have e := c.len_both h hE b P 0
  rw [c.kAll_zero, inf_eq_left.mpr (inf_le_left.trans (c.sec_le _))] at e
  simpa using e

theorem len_single_at (hE : E.Lsc) (b : Bool) (i P) :
    len (c.sec E ⊓ c.kAt b i P) = S.raw E (c.width - atOne i P.mass) := by
  have := h.ready
  have := h.shaded
  rw [← kAll_atOne, c.len_single h hE]
  refine congrArg _ (funext fun j => ?_)
  by_cases e : j = i <;> simp [e]

theorem len_induced (hE : E.Lsc) (b : Bool) (i P U n) :
    len (c.induced b E i P U n) = S.ghost E c.width i (fun j => (P j).mass) := by
  rw [induced, (c.erase i).len_single h (hE.erase i)]
  simp_rw [Profile.mass_rt]
  rfl

theorem len_induced_at (hE : E.Lsc) (b : Bool) (i P U n j Q) :
    len (c.induced b E i P U n ⊓ (c.erase i).kAt (!b) j Q) =
    S.ghost E (c.width - atOne j.val Q.mass) i (fun k => (P k).mass) := by
  have := h.ready
  have := h.shaded
  rw [induced, ← kAll_atOne, (c.erase i).len_both h (hE.erase i), Sky.ghost]
  refine congrArg _ (funext fun k => ?_)
  rw [Profile.mass_rt, sub_right_comm]
  change c.width k - (atOne j Q k).mass - _ =
    c.width k - atOne j.val Q.mass k - _
  by_cases e : k = j
  · simp [e]
  · have : k.val ≠ j.val := fun f => e (Subtype.ext f)
    rw [atOne_other e, Profile.mass_zero, atOne_other this]

/-- Bounds on the loss before and after restricting by the shared cross.
These will be applied in opposite orientations. -/
theorem grid_pair (hE : E.Lsc) (b : Bool)
    {i} {P : {j // j ≠ i} → Profile G} {U : Cells G}
    (rect : ∀ j n, (E.out i j).Rect (U.cell n) ((P j).rt (U.z n)))
    {k} (hk : k ≠ i) (Q) :
    let X := c.kAt b i U.total
    let Y := c.kAt (!b) k Q
    let v := S.ghost E c.width i (fun j => (P j).mass)
    let v' := S.ghost E (c.width - atOne k Q.mass) i (fun j => (P j).mass)
    gap (c.sec E) (X ⊔ Y) ≤ U.total.mass * (v - v') ∧
    gap (c.sec E ⊓ (X ⊔ Y)) X ≤ U.total.mass * v' := by
  have := h.ready
  have := h.shaded
  intro X Y v v'
  let M := (c.erase i).kAt (!b) ⟨k,hk⟩ Q
  have hm : M ≤ (c.erase i).full := (c.erase i).kAt_le ..
  have hy : Y = (c.fiber i).full * M :=
    c.kAt_remainder (!b) (removesSubtype i) ⟨k,hk⟩ Q
  rw [hy]
  constructor
  · have le : c.sec E ≤ X ⊔ (c.fiber i).full * (c.erase i).full :=
      (c.sec_le E).trans ((c.full_peel (removesSubtype i)).le.trans le_sup_right)
    rw [← inf_eq_left.mpr le]
    apply c.grid b rect le_rfl hm
    intro n
    have le' : c.induced b E i P U n ≤ (c.erase i).full :=
      inf_le_left.trans ((c.erase i).sec_le _)
    rw [inf_eq_left.mpr le', gap_eq, c.len_induced h hE]
    unfold M
    rw [c.len_induced_at h hE]
  · have loss (n) : gap (c.induced b E i P U n ⊓ M) ⊥ = v' := by
      unfold M
      rw [gap_eq, inf_bot_eq, Cut.len_bot, sub_zero, c.len_induced_at h hE]
    simpa using c.grid b rect hm bot_le loss

end Weaver.Cloth

theorem Weaver.Link.twoRaw (h : L.Link R S) : S.TwoRaw := by
  intro ι _ E hE w x z ne P Q hp hq s t hs ht
  obtain ⟨U,hU,rU⟩ := Cells.exists_rect (E.out x) P (fun _ => hE _ _) hp.below hs
  obtain ⟨V,hV,rV⟩ := Cells.exists_rect (E.out z) Q (fun _ => hE _ _) hq.below ht
  let c : L.Cloth ι := ⟨palette ι,w⟩
  let X := c.kAt true x U.total
  let Y := c.kAt false z V.total
  let A := c.sec E
  have d : gap A X = gap A (Y ⊔ X) + gap (A ⊓ (X ⊔ Y)) X := by
    rw [sup_comm Y, gap_eq, gap_eq, gap_eq, inf_assoc, inf_eq_right.mpr (show X ≤ X ⊔ Y from le_sup_left)]
    ring
  rw [← hU, ← hV]
  have a : len A = S.raw E w := h.len_sec c hE
  have b : len (A ⊓ X) = S.raw E (w - atOne x U.total.mass) :=
    c.len_single_at h hE true x U.total
  rw [← a, ← b, ← gap_eq, d]
  exact add_le_add (c.grid_pair h hE false rV ne U.total).1
    (c.grid_pair h hE true rU ne.symm V.total).2

end OAI.NumberTheory.BSD.RADCOM.C09
