module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Parapet.Gauze.Coarse

/-!
Recover stock by large powers plus tiny finite fees.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

namespace Parapet.Gauze

open Oscillator OC Literal Filter
open scoped NNRat
variable {p : ℕ} [Fact p.Prime] {N L L' : Type}
variable {Ω : Type} {Ls : Ω → Type} {κ : Casting Ls L} [∀ n, Finite (Ls n)]
variable [Finite L] [Finite L']

variable {c : LocalScene p N} {P : Probe c.D.data L} {K J : Kit c.s p N L}
variable {x : Book N} {b d r s : ℝ} {A B : Tray c.s p L} {v w : Waves c.s p L}
variable {a : Offer c.s p N L} {T : Stamp c.s p N L}

def through (m : ℕ) (s : ℝ) := ∑ i : Fin m, i.val * s

variable [Process] [Helpers]

lemma fill_cap (h : PriceTag c P K x b v s) {m : ℕ} (hm : 0 < m)
    (a : Available c P K ⟨x,m*b,v^m⟩) (n : ℕ) :
    Nib c P K x (Tray.powers b v n) (through m s) := by
  obtain ⟨A,hA,_,z⟩ := Nib.collect (S := Finset.univ) h.good
    (fun i (_ : i ∈ (Finset.univ : Finset (Fin m))) => h.pow i.val)
  have t := (Nib.of_ready (a.powers n)).pair hA
  rw [zero_add] at t
  refine t.make (Tray.legal_powers h.proper) (Tray.Covers.makes (Tray.covers_of_eq ?_))
  intro i
  obtain ⟨j,l,e⟩ := z ⟨i.val % m,Nat.mod_lt _ hm⟩ (Finset.mem_univ _)
  change v ^ (i.val % m) = _ at e
  have eq : m * (i.val / m) + i.val % m = i.val := Nat.div_add_mod ..
  refine ⟨(⟨_,lt_of_le_of_lt (Nat.div_le_self i.val m) i.isLt⟩,j),?_,?_⟩
  · refine le_trans ?_ (add_le_add_right l ((i.val / m : ℕ) * (m*b)))
    exact le_of_eq ((congrArg (fun k : ℕ => k*b) eq.symm).trans (by push_cast; ring))
  · change v ^ i.val = (v ^ m) ^ (i.val / m) * A.val j
    rw [← e,← pow_mul,← pow_add,eq]

lemma refill (h : PriceTag c P K x b v s) {m : ℕ} (hm : 0 < m)
    (a : Available c P K ⟨x,m*b,v^m⟩) :
    Charge c P K {⟨x,b,v⟩} (through m s) where
  good := h.good
  legal := Kit.legal_singleton.mpr h.proper
  bound g _ hg l _ ht := by
    rw [Set.image_singleton,total_add_singleton hg ((h.context g hg l).proper) ht]
    refine iSup_le (fun n => ?_)
    rw [Offer.powers_tray]
    exact (fill_cap h hm a n).bound g hg l ht

lemma step_refill {q : ℚ≥0} {X : Signal p L}
    (h : PriceTag c P K x (q*b) (power c.frame q X) s) {m : ℕ} (hm : 0 < m)
    (a : Charge c P K {.step c.frame x X b (q*m)} r) :
    Charge c P K {.step c.frame x X b q} (r + through m s) := by
  have t := h.extend Kit.sub_add a.target
  have k := Available.of_mem (P := P) a.target
    (a := Offer.step c.frame x X b (q*m)) (.inr rfl)
  refine (refill t hm ?_).reflect_add a
  exact k.weaker (t.proper.pow _) (by push_cast; exact le_of_eq (by ring))
    (fun _ => (power_len_mul_natCast ..).mono fun _ hi => hi _)


open Topology

lemma One.step {D : Stage p N κ} {W : World D} {X : Raw p Ls} {q : ℚ≥0}
    (h : One W x X b q) {m : ℕ} (hm : 0 < m)
    (a : W.Afford (D.step x X b (q*m)) r) :
    W.Afford (D.step x X b q) r := by
  intro y hy
  obtain ⟨z,l,g⟩ := exists_between hy
  have lim : Tendsto (fun s => z + through m s) (𝓝[>] 0) (𝓝 z) := by
    have c : ContinuousAt (fun s => z + through m s) 0 := by unfold through; fun_prop
    simpa [through] using c.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
  obtain ⟨s,e,k⟩ := (eventually_mem_nhdsWithin.and (lim.eventually (gt_mem_nhds g))).exists
  filter_upwards [h _ e,a _ l] with _ h a using (step_refill h hm a).mono (le_of_lt k)

end Parapet.Gauze

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
