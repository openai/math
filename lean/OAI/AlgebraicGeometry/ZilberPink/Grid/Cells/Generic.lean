module

public import OAI.AlgebraicGeometry.ZilberPink.Grid.Cells.Range
public import OAI.AlgebraicGeometry.ZilberPink.Grid.Cells.Volume

/-!
This follows the Hodge grid (§§L1–3) and wire calculus (§F) of the Zilber–Pink
manuscript and uses the formalization of *Arithmetic estimates*.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Grid.GridSystem
open OAI.NumberTheory.Transcendence.PeriodBounds

open Nonstandard PadCalculus ValuedLattice
variable [M : World] [Arith M] [BandRules M]
variable {k : ★ ℝ} {a : ★ Arena} {c : ℕ} (m : GridSystem k a c)

open Set

def imageAt (P : ℕ) (β : ★ ℝ) :=
  active (pulse k β) (m.lo P) (m.hi P)

def trace (P : ℕ) (β : ★ ℝ) : ℝ :=
  st (tally (m.imageAt P β))

def bad : Set ℝ :=
  ⋃ P, ⋃ q : ℚ, {x |
    (∃ β, Limited β ∧ st β = x ∧ m.trace P β < q) ∧
    (∃ β, Limited β ∧ st β = x ∧ q < m.trace P β)}

structure Generic (β : ★ ℝ) : Prop where
  pos : 0 < st β
  upper : st β < 1
  regular : st β ∉ m.bad

private theorem image_anti (P : ℕ) : Antitone (m.imageAt P) :=
  fun _ _ h => active_compare (pulse_ne _ _) (pulse_ne _ _) (pulse_anti m.huge_k h) _ _

private theorem trace_lim (P : ℕ) (β : ★ ℝ) :
    Limited (tally (m.imageAt P β)) := by
  have h := (Limited.ofNat (M:=M) 2).mul (Limited.natCast P)
  exact Limited.between
    (show Limited (tally (m.lo P)) by simpa using h)
    (show Limited (tally (m.hi P)) by simpa using h)
    (ht_mono (le_active ..))
    (ht_mono ((pulse_soft m.huge_k β).active_le (m.lo_hi P)))

private theorem trace_anti (P : ℕ) : Antitone (m.trace P) :=
  fun _ _ h => (m.trace_lim P _).st_mono (m.trace_lim P _) (ht_mono (m.image_anti P h))

theorem bad_countable : m.bad.Countable := by
  refine countable_iUnion fun P => countable_iUnion fun q => Subsingleton.countable ?_
  have ord {x y : ℝ} (p : ∃ β, Limited β ∧ st β = x ∧ m.trace P β < q)
      (r : ∃ β, Limited β ∧ st β = y ∧ q < m.trace P β) : y ≤ x := by
    obtain ⟨β,l,rfl,a⟩ := p
    obtain ⟨γ,t,rfl,b⟩ := r
    exact t.st_mono l (le_of_not_gt fun g => (a.trans b).not_ge (m.trace_anti P g.le))
  rintro x ⟨a,b⟩ y ⟨c,d⟩
  exact (ord c b).antisymm (ord a d)

namespace Generic

variable {m} {β γ : ★ ℝ} (h : m.Generic β)
include h

theorem limited : Limited β := limited_of_st_ne_zero h.pos.ne'

theorem listen : Listen β := ⟨(pos_of_st_pos h.pos).le,h.limited,h.upper⟩

theorem congr (e : st β = st γ) : m.Generic γ :=
  ⟨e ▸ h.pos,e ▸ h.upper,e ▸ h.regular⟩

private theorem image_le (e : st β = st γ) (P : ℕ) :
    m.imageAt P γ ≤ m.imageAt P β := by
  by_contra g
  have l : γ ≤ β := le_of_not_gt fun t => g (m.image_anti P t.le)
  have a := m.image_anti P l
  have t := m.trace_anti P l
  rcases t.eq_or_lt with eq|lt
  · apply g
    refine (eq_of_ht_le a ?_).ge
    apply le_of_eq
    rw [← ht_trim (m.imageAt P β),← ht_trim (m.imageAt P γ),
        trim_of_limited (m.trace_lim P _),trim_of_limited (m.trace_lim P _)]
    exact congrArg realEmbed eq.symm
  obtain ⟨q,p,r⟩ := exists_rat_btwn lt
  exact h.regular (mem_iUnion.mpr ⟨P,mem_iUnion.mpr ⟨q,⟨β,h.limited,rfl,p⟩,
    ⟨γ,(h.congr e).limited,e.symm,r⟩⟩⟩)

private theorem stable_box (e : st β = st γ)
    (P : ℕ) (I : Type) [FrameIx I] [Finite I] :
    active (pulse k β) (padSections I (m.lo P)) (padSections I (m.hi P)) =
    active (pulse k γ) (padSections I (m.lo P)) (padSections I (m.hi P)) := by
  rw [active_tutti (pulse_ne _ _),active_tutti (pulse_ne _ _)]
  congr 1
  exact le_antisymm ((h.congr e).image_le e.symm P) (h.image_le e P)

theorem cuts (P : ℕ) (I : Type) [FrameIx I] [Finite I] :
    Cuts (pulse k β) (padSections I (m.lo P)) (padSections I (m.hi P)) := by
  obtain ⟨γ,_,s,p⟩ := pulse_square m.huge_k h.limited
  refine (pulse_soft m.huge_k β).cuts (m.bound P I) ?_
  rw [h.stable_box s.symm P I, active,active,scale_eq
    (mul_ne_zero (pulse_ne _ _) (pulse_ne _ _)) (pulse_ne k γ) (by rw [p])]

theorem cut (P : ℕ) : Cuts (pulse k β) (m.lo P) (m.hi P) := by
  simpa using h.cuts P Unit

variable {I : Type} [FrameIx I] [Finite I] {P : ℕ} {z : ★ ℂ}

theorem stable (e : st β = st γ)
    {X : m.Orb I} (hx : X ∈ m.box P I) :
    active (pulse k β) (padSections I (m.lo P)) X = active (pulse k γ) (padSections I (m.lo P)) X ∧
    dormant (pulse k β) (padSections I (m.lo P)) X = dormant (pulse k γ) (padSections I (m.lo P)) X :=
  (pulse_soft m.huge_k β).stable (pulse_soft m.huge_k γ) (h.stable_box e P I) hx.2

/-- Any contraction with inverse polynomial in the active scale has full
effectiveness on the active part. -/
theorem full {X : m.Orb I} (soft : Soft k z) (p : Poly (sExp (k ^ β)) (cnorm z)⁻¹)
    (hx : X ∈ Icc (padSections I (m.lo P))
      (active (pulse k β) (padSections I (m.lo P)) (padSections I (m.hi P)))) :
    active z (padSections I (m.lo P)) X = X := by
  obtain ⟨γ,_,e,l⟩ := pulse_smaller m.huge_k h.pos (cnorm_pos soft.ne) p
  apply soft.full_of (pulse_ne _ _) l hx.1
  rw [h.stable_box e.symm] at hx
  have c := (h.congr e.symm).cuts P I
  exact c.sub c.full_image le_rfl hx.1 hx.2

theorem full_scalar {X : m.Orb Unit} (soft : Soft k z) (p : Poly (sExp (k ^ β)) (cnorm z)⁻¹)
    (hx : X ∈ Icc (m.lo P) (active (pulse k β) (m.lo P) (m.hi P))) :
    active z (m.lo P) X = X := by
  simpa using h.full (X:=X) (P:=P) soft p (by simpa)

/-- Kill dormant box piece by any positive power of the contraction. -/
theorem kill (ne : z ≠ 0) {d : ℝ} (hd : d < 0) (p : Cost (sExp (k ^ β)) d (cnorm z)) (P : ℕ) :
    scale z (dormant (pulse k β) (m.lo P) (m.hi P)) ≤ m.lo P := by
  obtain ⟨γ,_,e,l⟩ := pulse_larger m.huge_k h.pos hd p
  have g : m.hi P ∈ m.box P Unit := by rw [box_unit]; exact ⟨m.lo_hi P,le_rfl⟩
  have eq := (h.stable e.symm g).2
  rw [tutti_unit] at eq
  rw [eq]
  exact (scale_compare ne (pulse_ne _ _) (stamp_mono m.huge_k (cnorm_pos ne) l) _).trans
    ((pulse_soft m.huge_k γ).kill ..)

theorem maps_kill {J : Type} [FrameIx J] [Finite J] {f : Matrix J I (★ ℂ)}
    {d : ℝ} (hd : d < 0) (hf : Limits (sExp (k ^ β)) d f) (P : ℕ) :
    Maps f (dormant (pulse k β) (padSections I (m.lo P)) (padSections I (m.hi P))) (padSections J (m.lo P)) := by
  rw [dormant_tutti (pulse_ne _ _),padSections,padSections,maps_stacks]
  exact fun j i n => h.kill n hd (hf j i) P

end Generic

end OAI.AlgebraicGeometry.ZilberPink.Grid.GridSystem
