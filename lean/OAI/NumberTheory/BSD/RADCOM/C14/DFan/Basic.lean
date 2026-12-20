module
public import OAI.NumberTheory.BSD.RADCOM.C14.DFan.Defs
public import OAI.NumberTheory.BSD.RADCOM.C04.Fan.Map
public import OAI.NumberTheory.BSD.RADCOM.C04.Fan.Rank

/-!
# Increasing fan API

Basic wrappers of C04 primal results.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM
open OrderDual Set

variable {L M : Type*} [Lattice L] [OrderBot L] [Lattice M] [OrderBot M]
  {Λ Λ' ι κ : Type*}
  {hi x y u v : L} {a b : ℝ} {P : Λ → ℝ → L} {Q : Λ' → ℝ → L}
  {s : Finset Λ} {d : Λ → ℝ} {g : Λ} {c : ℝ}
  {C : Set ι} {w : ι → ℝ} {F : ι → Λ → ℝ → L} {i : ι} {S : Finset ι}
  {r : L → ℝ}

namespace IsDFan

variable (h : IsDFan hi a P)
include h

theorem stable_hi : DFanStable hi a P hi := h.dual.stable_lo

theorem stable_bot : DFanStable hi a P ⊥ := h.dual.stable_hi

theorem comp (f : Λ' → Λ) (hf : Function.Injective f) : IsDFan hi a (P ∘ f) :=
  h.dual.comp f hf

theorem pair_one (hg : g ∉ s) (hc : 0 ≤ c) (hd : ∀ i ∈ s, 0 ≤ d i) (he : c + s.sum d = a) :
    DFanPair a P (P g c) (s.sup (fun i => P i (d i))) := by
  have t := h.dual.pair_one hg hc hd he
  rw [packetMeet_dual] at t
  exact t

theorem exists_pair [Nontrivial Λ] (g c) :
    ∃ y, DFanPair a P (P g c) y := h.dual.exists_pair g c

theorem cover (hd : ∀ i ∈ s, 0 ≤ d i) (he : a ≤ s.sum d) :
    s.sup (fun i => P i (d i)) = hi := by
  have t := h.dual.packetMeet_eq_lo_of_le hd he
  rw [packetMeet_dual] at t
  exact t

theorem disjoint (hg : g ∉ s) (hc : 0 ≤ c) (hd : ∀ i ∈ s, 0 ≤ d i) (he : c + s.sum d ≤ a) :
    Disjoint (P g c) (s.sup (fun i => P i (d i))) := by
  have t := h.dual.sup_packetMeet hg hc hd he
  rw [packetMeet_dual] at t
  exact disjoint_iff.mpr t

variable [IsModularLattice L]

theorem lower (hu : DFanStable hi a P u) :
    IsDFan u a (fun g t => u ⊓ P g t) := h.dual.upper hu

theorem lower_cover (hu : DFanStable hi a P u)
    (hd : ∀ i ∈ s, 0 ≤ d i) (he : a ≤ s.sum d) :
    s.sup (fun i => u ⊓ P i (d i)) = u := (h.lower hu).cover hd he

theorem stable_sup {t : Finset κ} {e : κ → L}
    (k : ∀ i ∈ t, DFanStable hi a P (e i)) :
    DFanStable hi a P (t.sup e) := by
  have m := h.dual.stable_hi.fmeet (S := t) (f := toDual ∘ e) k
  rw [fmeet_top] at m
  exact m

end IsDFan

namespace DFanStable

theorem inf (hu : DFanStable hi a P u) (hv : DFanStable hi a P v) :
    DFanStable hi a P (u ⊓ v) := hu.dual.sup hv

theorem fmeet {t : Finset κ} {e : κ → L} (hu : DFanStable hi a P u)
    (k : ∀ i ∈ t, DFanStable hi a P (e i)) :
    DFanStable hi a P (fmeet u t e) := hu.dual.fjoin (f := toDual ∘ e) k

variable [IsModularLattice L]

theorem sup (hu : DFanStable hi a P u) (hv : DFanStable hi a P v) :
    DFanStable hi a P (u ⊔ v) := hu.dual.inf hv

theorem splits (hu : DFanStable hi a P u) (hp : DFanPair a P x y) :
    SplitsAt x y u := (hu.dual.splits hp).dual

end DFanStable

section
variable {hi' : M} {f : L → M} {P' : Λ → ℝ → M} {Q' : Λ' → ℝ → M}

theorem IsDFan.map (h : IsDFan hi a P) (hf : LatMapOn ⊥ hi ⊥ hi' f)
    (hp : ∀ g t, f (P g t) = P' g t) :
    IsDFan hi' a P' := h.dual.map hf.dual hp

theorem IsDFan.map_stable (h : IsDFan hi a P) (hf : LatMapOn ⊥ hi ⊥ hi' f)
    (hp : ∀ g t, f (P g t) = P' g t) (hu : DFanStable hi a P u) :
    DFanStable hi' a P' (f u) := h.dual.map_stable hf.dual hp hu

theorem CompatibleDFans.map (h : CompatibleDFans hi a b P Q)
    (hf : LatMapOn ⊥ hi ⊥ hi' f)
    (hp : ∀ g t, f (P g t) = P' g t) (hq : ∀ g t, f (Q g t) = Q' g t) :
    CompatibleDFans hi' a b P' Q' := h.dual.map hf.dual hp hq

end

theorem CompatibleDFans.right_unit (h : CompatibleDFans hi a b P Q) :
    CompatibleDFans hi a 1 P (fun g t => Q g (t * b)) := by
  let Q' : Λ' → ℝ → Lᵒᵈ := fun g t => Q g (t * b)
  have hp : ∀ g t, toDual (Q g (b*t)) = Q' g t := fun g t => by rw [mul_comm]; rfl
  exact ⟨h.left, h.right.dual.rescale h.right.pos (mul_one b) hp, fun g t =>
    (fanStable_rescale_iff h.right.pos (mul_one b) hp).mpr (h.stable_left ..),
    fun g t => h.stable_right g (t*b)⟩

namespace IsDFanFam

variable (h : IsDFanFam hi C w F)
include h

theorem comp (f : ι → Λ' → Λ) (hf : ∀ i ∈ C, Function.Injective (f i)) :
    IsDFanFam hi C w (fun i => F i ∘ f i) := h.dual.comp f hf

theorem stable_hi : DFamStable hi C w F hi := h.dual.stable_lo

theorem stable_bot : DFamStable hi C w F ⊥ := h.dual.stable_hi

theorem rect_stable (hi' : i ∈ C) (hu : DFanStable hi (w i) (F i) u)
    (hs : ↑S ⊆ C) (he : i ∉ S) (g : ι → Λ) (d : ι → ℝ) :
    DFanStable hi (w i) (F i) (fmeet u S (fun j => F j (g j) (d j))) :=
  h.dual.packetRect_stable hi' hu hs he g d

theorem rect_mono (hs : ↑S ⊆ C) (g : ι → Λ) {d e : ι → ℝ}
    (hle : ∀ i ∈ S, d i ≤ e i) :
    fmeet u S (fun i => F i (g i) (d i)) ≤ fmeet u S (fun i => F i (g i) (e i)) :=
  h.dual.packetRect_anti hs hle

end IsDFanFam

section Rank

variable [Infinite Λ]

namespace IsDFan
variable (h : IsDFan hi a P) (hr : IsValOn ⊥ hi r) (hr0 : r ⊥ = 0)
include h hr hr0

theorem rank_inf (hu : DFanStable hi a P u) (g t) :
    r (u ⊓ P g t) = r u * (min a (max 0 t) / a) := by
  simpa only [ofDual_top, hr0, neg_zero, zero_sub, neg_neg, min_comm, max_comm]
    using! h.dual.rank_sup hr.dual hu.dual g t

theorem rank (g t) : r (P g t) = r hi * (min a (max 0 t) / a) := by
  simpa only [inf_eq_right.mpr (h.le g t)] using h.rank_inf hr hr0 h.stable_hi g t

theorem rank_inf_of_mem (hu : DFanStable hi a P u) (g) (hc : c ∈ Icc 0 a) :
    r (u ⊓ P g c) = r u * (c / a) := by
  rw [h.rank_inf hr hr0 hu, max_eq_right hc.1, min_eq_right hc.2]

theorem rank_of_mem (g) (hc : c ∈ Icc 0 a) : r (P g c) = r hi * (c / a) := by
  rw [h.rank hr hr0, max_eq_right hc.1, min_eq_right hc.2]

theorem rank_inf_join (hu : DFanStable hi a P u) (s : Finset Λ) (d : Λ → ℝ) :
    r (u ⊓ s.sup (fun i => P i (d i))) = r u * (min a (∑ i ∈ s, max 0 (d i)) / a) := by
  simpa only [packetMeet_dual, ofDual_top, hr0, neg_zero, zero_sub, neg_neg, min_comm, max_comm]
    using! h.dual.rank_sup_packetMeet hr.dual hu.dual s d

end IsDFan

theorem IsDFan.stable_of_inf (h : IsDFan hi a P) (hr : IsStrictOn ⊥ hi r) (hr0 : r ⊥ = 0)
    (hu : u ≤ hi)
    (bd : ∀ g, ∀ t ∈ Icc 0 a, r u * (t / a) ≤ r (u ⊓ P g t)) :
    DFanStable hi a P u :=
  h.dual.stable_of_sup hr.dual ⟨hu,bot_le⟩ fun g t ht => by
    simpa only [ofDual_top, hr0, neg_zero, zero_sub, neg_neg] using! bd g t ht

theorem IsDFanFam.rank_rect (h : IsDFanFam hi C w F) (hr : IsValOn ⊥ hi r) (hr0 : r ⊥ = 0)
    (hu : DFamStable hi C w F u) (hs : ↑S ⊆ C) (g : ι → Λ) (d : ι → ℝ) :
    r (fmeet u S (fun i => F i (g i) (d i))) =
      r u * ∏ i ∈ S, min (w i) (max 0 (d i)) / w i := by
  simpa only [ofDual_top, hr0, neg_zero, zero_sub, neg_neg, min_comm, max_comm]
    using! h.dual.rank_packetRect hr.dual hu.dual hs g d

end Rank
end OAI.NumberTheory.BSD.RADCOM
