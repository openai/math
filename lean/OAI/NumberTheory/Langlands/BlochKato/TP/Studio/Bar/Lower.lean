module

import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Tactic.Abel

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Bar.Seal

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

namespace Bar

variable {R E : Type} [Ring R] [AddCommGroup E] [Module R E]

section
variable {D : Type} [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]

/-- Denominator obeys the meet law, given a cover at the bottom corner. -/
lemma fold_sup {f : D → Submodule R E} (mono : Monotone f)
    (d : D) {a b u v : D} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : Meet f a b)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : Meet f u v)
    (cover : f (d+u+v) ≤ f (d+u) ⊔ f (d+v)) :
    (f (d+u+a) ⊔ f (d+u+b)) ⊓ (f (d+v+a) ⊔ f (d+v+b)) ≤ f (d+a) ⊔ f (d+b) := by
  intro e he
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp he.1
  obtain ⟨z,hz,w,hw,l⟩ := Submodule.mem_sup.mp he.2
  have eq : x - z = w - y := by rw [sub_eq_sub_iff_add_eq_add, ← l]; abel
  have g : x - z ∈ f (d+u+v) := by
    have lu : d+u ≤ d+u+v := le_add_of_nonneg_right hv
    have lv : d+v ≤ d+u+v := by gcongr; exact le_add_of_nonneg_right hu
    refine hab _ ⟨?_,?_⟩
    · exact Submodule.sub_mem _ (mono (add_le_add lu le_rfl) hx) (mono (add_le_add lv le_rfl) hz)
    · rw [eq]
      exact Submodule.sub_mem _ (mono (add_le_add lv le_rfl) hw) (mono (add_le_add lu le_rfl) hy)
  obtain ⟨p,hp,q,hq,k⟩ := Submodule.mem_sup.mp (cover g)
  refine Submodule.mem_sup.mpr ⟨x-p,huv _ ⟨?_,?_⟩,y+p,huv _ ⟨?_,?_⟩,by abel⟩
  · rw [add_right_comm]; exact Submodule.sub_mem _ hx (mono (le_add_of_nonneg_right ha) hp)
  · have : x-p = q+z := by rw [sub_eq_iff_eq_add, add_right_comm, add_comm q p, k]; abel
    rw [this,add_right_comm]
    exact Submodule.add_mem _ (mono (le_add_of_nonneg_right ha) hq) hz
  · rw [add_right_comm]; exact Submodule.add_mem _ hy (mono (le_add_of_nonneg_right hb) hp)
  · rw [eq] at k
    have : y+p = w-q := by rw [eq_sub_iff_add_eq, add_assoc, k]; abel
    rw [this,add_right_comm]
    exact Submodule.sub_mem _ hw (mono (le_add_of_nonneg_right hb) hq)

end

variable {P S B : Type}
  [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
  [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [Turn S]
  [AddCommGroup B] [Lattice B] [IsOrderedAddMonoid B]
variable {t : Bar P S B} {X : Twist P S → Submodule R E}

local notation "D" => Twist P S

lemma Source.cover_sat (s : t.Source X) (i : ℕ) {u v : P}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u ⊓ v = 0) {d : D} (hd : t.High d) :
    Cover (t.sat X) (mark i u) (mark i v) d := by
  rw [Cover, s.toSeed.sat_eq ((hd.mark s.ok hu).mark s.ok hv),
    s.toSeed.sat_eq (hd.mark s.ok hu),s.toSeed.sat_eq (hd.mark s.ok hv)]
  exact s.crt i hu hv huv d hd

/-- Lower the threshold for a hit down to high bottom corners. -/
lemma Hit.lower {a b c : D} {w} (h : t.Hit X a b c w) (s : t.Source X)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : Meet (t.sat X) a b)
    {d} (hd : t.High d) :
    ∀ e, t.High e → d+c = e+a+b → X d ≤ t.sat X (e+a) ⊔ t.sat X (e+b) := by
  let M (d) := t.High d → ∀ e, t.High e → d+c = e+a+b → X d ≤ t.sat X (e+a) ⊔ t.sat X (e+b)
  refine s.ok.bed.liftWide M ?_ d Set.univ w ?_ ?_ hd
  · intro d i u v hu hv huv ihu ihv _ hd e he eq
    have go (u) (hu : 0 ≤ u) (ih : M (d + mark i u)) :
        X d ≤ t.sat X (e + mark i u + a) ⊔ t.sat X (e + mark i u + b) := by
      have k := hd.mark (i := i) s.ok hu
      refine le_trans (s.mono hd k (le_add_of_nonneg_right (mark_nonneg.mpr hu)))
        (ih k _ (he.mark s.ok hu) ?_)
      rw [add_right_comm, eq]; abel
    exact (le_inf (go u hu ihu) (go v hv ihv)).trans
      (fold_sup sat_mono e ha hb hab (mark_nonneg.mpr hu) (mark_nonneg.mpr hv)
        (s.toSeed.sat_mark_meet i hu hv huv) (s.cover_sat i hu hv huv he))
  · refine w.support.finite_toSet.subset ?_
    intro i k
    exact Finsupp.mem_support_iff.mpr fun g => k.2 (g ▸ hd.2 i)
  · intro d _ _ hw hd e _ eq
    have k := h d hd (fun i => hw i (Set.mem_univ _))
    rw [eq, add_sub_cancel_right, add_right_comm e a b, add_sub_cancel_right, sup_comm] at k
    exact k

end Bar
end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
