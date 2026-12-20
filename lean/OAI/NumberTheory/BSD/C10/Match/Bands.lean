module
public import OAI.NumberTheory.BSD.C10.Match.Stats
public import OAI.NumberTheory.BSD.C10.Reactor.Good
public import OAI.NumberTheory.BSD.C10.Match.CapSpectrum

/-!
# Sector statistics

On a good profile we need only establish a concentration band for
each ribbon interval. This file handles the direct sum assembly,
including identification of each zone spectrum with the spectrum
of the generating ribbon interval.
-/

public noncomputable section
namespace OAI.NumberTheory.BSD.C10
open ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj HeckeWeil.AR
open scoped Matrix Matrix.Norms.Frobenius

namespace Carrier
variable {L M : Stage} [L.Tensor] [M.Tensor] (c : Carrier L M)
    (I : Idx) {E : L.Obj}

section
variable {R : Type} [Fintype R] {F : R → L.Obj}
    (d : Direct E F)

theorem direct_eq_cup (U : ∀ i, (c.cube I (F i)).Cut) :
    (c.mapIso I d.iso).cut ((d.map (c.functor I)).cut U) = c.cup I F U := by
  ext y
  obtain ⟨x,rfl⟩ := (c.mapIso I d.iso).surjective y
  rw [Iso.apply_mem_cut, Direct.mem_cut, cup, ← Iso.comap_eq_cut, Hom.mem_comap, Cut.mem_pi]
  refine forall_congr' fun i => ?_
  change _ ↔ ((c.functor I).map (Obj.eval F i) ∘ₒ (c.functor I).map d.iso.hom) x ∈ U i
  rw [← AddFun.map_comp]
  rfl

end

variable {c} [M.Full] [Nonempty I]

namespace Profile

variable {π : c.Profile}

/-- Horizontal sector concentration. -/
structure Band (π : c.Profile) (I : Idx) [Nonempty I] {E : L.Obj}
    (s : Span (c.cube I E)) (w : ℝ) (q : QHerm I) (ε : ℝ) : Prop where
  lo : (π.D I E).reg s.lo
  hi : (π.D I E).reg s.hi
  law (x : QCol I) : (π.spectrum I E x s.lo s.hi).Concentrated w
    (q.eval x) (ε * ∑ i, ‖x i ()‖^4)

namespace Band

variable {I} {s : Span (c.cube I E)} {w ε : ℝ} {q : QHerm I}
    (h : π.Band I s w q ε) (g : π.Regular)
include h g

theorem len_eq : len s.hi - len s.lo = w :=
  ((g.box I E).mass_spectrum h.lo s.le h.hi 0).symm.trans (h.law 0).mass

theorem d_eq : (π.D I E).d s.hi - (π.D I E).d s.lo = w • q := by
  apply QHerm.ext_eval
  intro x
  rw [← (g.box I E).mean_spectrum h.lo s.le h.hi, QHerm.eval_smul]
  exact (h.law x).mean

end Band

namespace Good
variable [c.Good] [M.TensorFlat] [M.TensorVol] [L.Full]
    (g : π.Good) {R : Type} [Fintype R] {F : R → L.Obj}
    (d : Direct E F)
include g

theorem reg_direct (U) :
    (π.D I E).reg ((d.map (c.functor I)).cut U) ↔
      ∀ i, (π.D I (F i)).reg (U i) := by
  rw [← g.reg_mapIso I d.iso, direct_eq_cup, g.reg_pi]

theorem d_direct (U) (h : ∀ i, (π.D I (F i)).reg (U i)) :
    (π.D I E).d ((d.map (c.functor I)).cut U) = ∑ i, (π.D I (F i)).d (U i) := by
  rw [← g.d_mapIso I d.iso, direct_eq_cup, g.d_pi I F U h]

theorem spectrum_direct (x) {U V} (huv : U ≤ V)
    (hu : ∀ i, (π.D I (F i)).reg (U i)) (hv : ∀ i, (π.D I (F i)).reg (V i)) :
    π.spectrum I E x ((d.map (c.functor I)).cut U) ((d.map (c.functor I)).cut V) =
      ∑ i, π.spectrum I (F i) x (U i) (V i) := by
  rw [← g.spectrum_mapIso I d.iso x ((d.map _).cut_mono huv)
    ((g.reg_direct I d U).mpr hu) ((g.reg_direct I d V).mpr hv),
    direct_eq_cup, direct_eq_cup, g.spectrum_pi I F x huv hu hv]

end Good
end Profile
end Carrier

namespace Layout
variable {L M : Stage} [L.Tensor] [M.Tensor] [M.Full] {c : Carrier L M}
    {D E : L.Obj} {R P I : Type} [Fintype R] [Fintype I] [DecidableEq I]
    {pair : Span (c.cube (.of Bool) D)}
    {d : Layout D E R P I}

local notation "ix" => Idx.of I

theorem zone_eq_cut [DecidableEq R] (r : R) :
    d.zone c pair r = (d.directCube c).cut (fun i =>
      if i = r then ((d.ribbon i).interval c pair).hi
      else ((d.ribbon i).interval c pair).lo) := by
  rw [zone_eq, interval_lo]
  apply le_antisymm
  · refine sup_le ((d.directCube c).cut_mono (fun i => ?_)) ?_
    · split
      · exact Span.le _
      · exact le_rfl
    · refine le_trans ?_ ((d.directCube c).map_inj_le _ r)
      rw [ite_eq_left rfl]
  · refine (d.directCube c).cut_le.mpr fun i => ?_
    split
    · subst i; exact le_sup_right
    · exact le_sup_of_le_left ((d.directCube c).map_inj_le
        (fun j => ((d.ribbon j).interval c pair).lo) i)

variable [Fintype P] [DecidableEq P] [Nonempty I]

@[expose] def Bands (d : Layout D E R P I) (π : c.Profile) (pair : Span (c.cube (.of Bool) D))
    (tiny : ℝ) (q : QHerm Bool) (ε : ℝ) : Prop :=
  ∀ r : R, π.Band ix ((d.ribbon r).interval c pair)
    (d.weight tiny r) ((d.ribbon r).mu q) ε

namespace Bands
variable {π : c.Profile} {tiny : ℝ} {q : QHerm Bool} {ε a : ℝ}
    (h : d.Bands π pair tiny q ε) [c.Good] [M.TensorFlat] [M.TensorVol] [L.Full]
    (g : π.Good)
include h g

theorem lo : (π.D ix E).reg (d.interval c pair).lo := by
  rw [interval_lo, directCube, g.reg_direct ix]
  exact fun r => (h r).lo

theorem hi : (π.D ix E).reg (d.interval c pair).hi := by
  rw [interval_hi, directCube, g.reg_direct ix]
  exact fun r => (h r).hi

theorem len_eq : len (d.interval c pair).hi - len (d.interval c pair).lo = d.mass tiny := by
  rw [interval_hi, interval_lo, Direct.len_cut, Direct.len_cut, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun r _ => (h r).len_eq g.toRegular

theorem d_eq :
    (π.D ix E).d (d.interval c pair).hi - (π.D ix E).d (d.interval c pair).lo =
      d.form tiny q := by
  rw [interval_hi, interval_lo, directCube, g.d_direct ix, g.d_direct ix,
    ← Finset.sum_sub_distrib]
  · exact Finset.sum_congr rfl fun r _ => (h r).d_eq g.toRegular
  · exact fun r => (h r).lo
  · exact fun r => (h r).hi

theorem zone_band (r : R) :
    π.Band ix (E := E)
      ⟨(d.interval c pair).lo, d.zone c pair r, d.lo_le_zone c pair r⟩
      (d.weight tiny r) ((d.ribbon r).mu q) ε := by
  classical
  let a i := ((d.ribbon i).interval c pair).lo
  let b i := if i = r then ((d.ribbon i).interval c pair).hi else a i
  have hab : a ≤ b := by
    intro i
    dsimp only [b]
    split
    · exact Span.le _
    · exact le_rfl
  have hb (i) : (π.D ix _).reg (b i) := by
    dsimp only [b]
    split
    · exact (h i).hi
    · exact (h i).lo
  constructor
  · exact h.lo g
  · change (π.D ix E).reg (d.zone c pair r)
    rw [zone_eq_cut, directCube, g.reg_direct ix]
    exact hb
  · intro x
    change (π.spectrum ix E x (d.interval c pair).lo (d.zone c pair r)).Concentrated _ _ _
    rw [zone_eq_cut, interval_lo, directCube,
      g.spectrum_direct ix d.direct x hab (fun i => (h i).lo) hb,
      Finset.sum_eq_single_of_mem r (Finset.mem_univ _)]
    · dsimp only [b]
      rw [ite_eq_left rfl]
      exact (h r).law x
    intro i _ hir
    apply Law.mass_eq_zero.mp
    rw [(g.box ix _).mass_spectrum (h i).lo (hab i) (hb i),
      show b i = a i from ite_eq_right hir, sub_self]

theorem stats (hp : ∀ x, PressureOK len (π.W ix E x))
    (hc : ∀ x, ∃ m,
      CapEnds len (π.W ix E x) (d.interval c pair).lo (d.interval c pair).hi
        m (a * ‖x‖ ^ 2)) :
    d.Stats π pair tiny q a ε where
  lo := h.lo g
  hi := h.hi g
  len_eq := h.len_eq g
  d_eq := h.d_eq g
  reg_zone r := (h.zone_band g r).hi
  len_zone r := (h.zone_band g r).len_eq g.toRegular
  d_zone r := (h.zone_band g r).d_eq g.toRegular
  spectrum_zone r := (h.zone_band g r).law
  upper x t ht := by
    obtain ⟨_,hm⟩ := hc x
    exact hm.pairLimit_lower (hp x) (d.interval c pair).le (by simp) (by simpa)
  lower x t ht := by
    obtain ⟨_,hm⟩ := hc x
    rw [← h.d_eq g, QHerm.eval_sub, hm.d_lo (g.box ix E) (h.lo g),
      hm.d_hi (g.box ix E) (h.hi g), zero_sub, neg_neg, ← h.len_eq g]
    exact hm.pairLimit_upper (hp x) (d.interval c pair).le (by simp) ht

end Bands
end Layout
end OAI.NumberTheory.BSD.C10
