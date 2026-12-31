module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Slot.Premium
import Mathlib.Tactic.LinearCombination

/-!
# Square exactness of sector costs
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Slot.Deck

open Fusion

variable {L Δ : Type} [CompleteLattice L]
variable {D : Length L} {d b c e : Deck L Δ} {r : Rim} {ρ : Rate}

/-- A diagram of two independent increases. -/
structure Square (D : Length L) (d b c e : Deck L Δ) : Prop where
  ab : d.Link D b
  ac : d.Link D c
  be : b.Link D e
  ce : c.Link D e
  w : d.W = b.W ⊓ c.W
  wall (η t) : d.wall η t = b.wall η t ⊓ c.wall η t

theorem Square.z (h : Square D d b c e) :
    d.Z = b.Z ⊓ c.Z := by
  refine le_antisymm (le_inf h.ab.z h.ac.z) ?_
  rw [← h.ab.pull, h.w]
  exact le_inf (inf_le_inf h.ab.hi.le h.ac.hi.le) inf_le_left

private def affine (a b c d : ℝ) := a + d = b + c

private theorem minus {a b c d i j k l : ℝ}
    (h : affine a b c d) (g : affine (a-i) (b-j) (c-k) (d-l)) :
    affine i j k l := by
  unfold affine at *
  linear_combination h - g

private theorem square_iff {a b c d : L}
    (oa : D.ok a) (ob : D.ok b) (oc : D.ok c) (od : D.ok d)
    (ab : a ≤ b) (ac : a ≤ c) (bd : b ≤ d) (cd : c ≤ d)
    (h : affine (D.d a) (D.d b) (D.d c) (D.d d)) :
    a = b ⊓ c ↔ b ⊔ c = d := by
  have v := D.valuation ob oc
  unfold affine at h
  constructor
  · rintro rfl
    apply D.eq (D.sup ob oc) od (sup_le bd cd)
    linear_combination h - v
  · rintro rfl
    apply D.eq oa (D.inf ob oc) (le_inf ab ac)
    linear_combination v - h

private theorem cut_eq (h : Square D d b c e) {η : Δ} {t : ℝ}
    (az : affine (D.d d.Z) (D.d b.Z) (D.d c.Z) (D.d e.Z))
    (ah : affine (D.d (d.wall η t)) (D.d (b.wall η t)) (D.d (c.wall η t)) (D.d (e.wall η t)))
    (ak : affine (D.d (d.cut η t)) (D.d (b.cut η t)) (D.d (c.cut η t)) (D.d (e.cut η t))) :
    d.cut η t = b.cut η t ⊓ c.cut η t := by
  have z := (square_iff h.ab.lo.z h.ab.hi.z h.ac.hi.z h.be.hi.z h.ab.z h.ac.z
    h.be.z h.ce.z az).mp h.z
  have w := (square_iff (h.ab.lo.wall ..) (h.ab.hi.wall ..) (h.ac.hi.wall ..)
    (h.be.hi.wall ..) (h.ab.wall ..) (h.ac.wall ..) (h.be.wall ..) (h.ce.wall ..)
    ah).mp (h.wall ..)
  apply (square_iff (h.ab.lo.cut_ok ..) (h.ab.hi.cut_ok ..) (h.ac.hi.cut_ok ..)
    (h.be.hi.cut_ok ..) (h.ab.cut ..) (h.ac.cut ..) (h.be.cut ..) (h.ce.cut ..) ak).mpr
  unfold cut
  rw [← w,← z,sup_sup_sup_comm]

variable {u v t : ℝ}

private theorem vol (p : d.Premium D r ρ) :
    D.d d.W = r.full (r.x * r.y) :=
  p.vol.trans (p.wide.mono p.tau).vol_eq

private theorem price (p : d.Premium D r ρ) (η : Δ) (ht : 0 ≤ t) (ho : r.Admits ρ.τ t) :
    D.d d.W - D.d (d.wall η t) = r.loss (r.x*r.y) r.active t := by
  rw [p.vol, p.toFunded.single _ ht, (ho.threshold p.good ht p.tau).retained, sub_sub_cancel]

/-- Sector quotient detects via the two expansions, since prices are
affine along this square. -/
theorem Square.cut (h : Square D d b c e)
    (p : d.Premium D r ρ) (qb : b.Premium D (r.add u v) ρ)
    (qc : c.Premium D (r.add u v) ρ)
    (qe : e.Premium D (r.add (u+u) (v+v)) ρ)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (axis : u*v = 0)
    (η : Δ) (ht : 0 ≤ t) (ho : r.Admits ρ.τ t) :
    d.cut η t = b.cut η t ⊓ c.cut η t := by
  have aw : affine (D.d d.W) (D.d b.W) (D.d c.W) (D.d e.W) := by
    rw [vol p,vol qb,vol qc,vol qe]
    simp only [affine,Rim.full,Rim.add]
    linear_combination 2 * r.f * r.z * axis
  have m := ho.add p.good ht hu hv
  have n := ho.add p.good ht (add_nonneg hu hu) (add_nonneg hv hv)
  refine cut_eq h (minus aw ?_) (minus aw ?_) (minus aw ?_)
  · rw [p.region.full,qb.region.full,qc.region.full,qe.region.full]
    simp only [affine,Rate.full,Rate.area,Rim.full,Rim.add]
    ring
  · rw [price p η ht ho,price qb η ht m,price qc η ht m,price qe η ht n]
    simp only [affine,Rim.loss,Rim.active,Rim.add]
    linear_combination 2 * r.f * r.hz * t * axis
  · rw [← bill,← bill,← bill,← bill,p.bill η ht ho,qb.bill η ht m,qc.bill η ht m,qe.bill η ht n]
    simp only [affine,Rate.loss,Rate.area,Rim.loss,Rim.add]
    ring

end OAI.NumberTheory.Langlands.BlochKato.TP.Slot.Deck
