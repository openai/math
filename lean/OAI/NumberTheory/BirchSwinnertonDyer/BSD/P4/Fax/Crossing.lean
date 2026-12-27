module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Flights
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Incidence.Bounds
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.WeilDegree
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Phase.FiniteDeck
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FPlace.Action


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter TopologicalSpace Real Set

namespace BSD.P4.Fax
open P2 P3 Incidence
variable {p : Nat.Primes} {F : Level}

abbrev locals (F : Level) (p : Nat.Primes) : GalAbs ℚ_[p] →* F.G :=
  F.res.comp (ratPlace p).loc.toMonoidHom

def basin (p : Nat.Primes) (i : F.G) : TopologicalSpace.Clopens (PhasePlace p) :=
  ⟨{z | F.res z.transport = i}, (isClopen_discrete ({i} : Set F.G)).preimage
    (F.continuous_res.comp PhasePlace.continuous_transport)⟩

private lemma find_weil (j : (locals F p).range) :
    ∃ w : WeilGroup p, locals F p (WeilGroup.gal w) = j.1 := by
  obtain ⟨g,hg⟩ := j.2
  exact WeilGroup.denseRange_gal.exists_mem_open
    ((isOpen_discrete ({j.1} : Set F.G)).preimage
      (F.continuous_res.comp (ratPlace p).loc.continuous)) ⟨g,hg⟩

section

variable {U : Clopens (PhasePlace p)} {R B : Seam} {h : ℝ}

/-- The chosen winding has a fixed color on the basin (for
suitable transporters). -/
def Beacon (U : Clopens (PhasePlace p)) (w : WeilGroup p) (i : F.G) : Prop :=
  ∀ v ∈ U, ∃ g : GQ, g • PlaceOver.origin (.finite p) = v ∧
    F.res g * locals F p (WeilGroup.gal w) * (F.res g)⁻¹ = i

lemma Beacon.height {w : WeilGroup p} {i : F.G} (b : Beacon U w i)
    (r : Hue F 1 R) (nn : 0 ≤ h) :
    ∃ M, ∀ B : Seam,
      (∀ x y : TimeAxis, 0 < R x → y.t = x.t + w.deg * Phase.period p →
        F.res y.g = i → M ≤ B y) →
      Bounds p U R B h := by
  obtain ⟨C,c⟩ := R.bounded
  let d := Nat.card F.G * h / log p
  refine ⟨d + (p : ℝ)^(-w.deg) * (C + d),fun B plateau v hv => ?_⟩
  obtain ⟨g,t,l⟩ := b v hv
  let a := F.res g • Phase.originAt p F
  have m : i ∈ a.frobCoset ℚ w.deg := by
    rw [← l,FPlace.frobCoset_smul,← Phase.color_origin]
    exact ⟨_,⟨w,rfl,rfl⟩,rfl⟩
  refine ⟨F,a,?_,point_mass m ?_⟩
  · rw [← t,PlaceOver.val_smul,AbsPlace.res_smul]
    rfl

  · intro x y s gap e
    rw [r _ s,mul_one] at e
    have hp : (0:ℝ) < p := by exact_mod_cast p.property.pos
    have da : Guard.index a * h / log p ≤ d := by
      refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ nn) (Phase.period_pos p).le
      exact_mod_cast (a.inertiaOver ℚ).card_le_card_group
    exact (add_le_add da (mul_le_mul_of_nonneg_left
      (add_le_add (le_trans (le_abs_self _) (c x)) da) (by positivity))).trans (plateau _ _ s gap e)

/-- A mate for a red beam. -/
lemma Beacon.mate {w : WeilGroup p} {i : F.G} (b : Beacon U w i)
    (r : Hue F 1 R) (s : ∀ z, 0 < R z → z.t ∈ Icc 0 (log 2 / 2)) (nn : 0 ≤ h) :
    ∃ B, Beam B (w.deg * Phase.period p - log 2 / 4) ∧
      Hue F i B ∧ Bounds p U R B h := by
  obtain ⟨M,m⟩ := b.height r nn
  obtain ⟨B,beam,hue,big⟩ := outer F i (w.deg * Phase.period p) M
  refine ⟨B,beam,hue,m B fun x y hx t => big y ?_⟩
  obtain ⟨l,u⟩ := s x hx
  constructor <;> linarith

private lemma pan_bounds (b : Bounds p U R B 1) (hh : 0 < h) :
    Bounds p U (pan R h) (pan B h) h := by
  intro v hv
  obtain ⟨F,a,e,d,f,g,u,t,ineq⟩ := b v hv
  refine ⟨F,a,e,d,f,g,u,t,fun σ τ m n x y s gap col => ?_⟩
  rw [pan_apply,mul_pos_iff_of_pos_left hh] at s
  have q := ineq σ τ m n _ ⟨y.t + log h,y.g⟩ s
    (show y.t + log h = x.t + log h + _ by linarith) col
  rw [pan_apply,pan_apply]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left q hh.le)
  ring

end

/-- All geometric data for one orientation of one edge of the reference
uniqueness test. Use the same data both ways. -/
structure Course (A : Primary) (p : Nat.Primes) (h : ℝ) where
  E : Seam
  c : ℝ
  r : ℝ
  B : Pole
  cutoff : 0 ≤ c
  flight : Flight A p E h h c r B

private lemma outer_course (A : Primary) {R : Seam} (color : Hue F 1 R)
    (s : ∀ z, 0 < R z → z.t ∈ Icc 0 (log 2 / 2))
    (i : F.G) (j : (locals F p).range) :
    ∀ᶠ h in atTop, ∃ C : Course A p h,
      Hue F (i * j.1 * i⁻¹) C.E ∧ Bounds p (basin p i) (pan R h) C.E h := by
  obtain ⟨v,hv⟩ := find_weil j
  have b : Beacon (basin p i) v (i * j.1 * i⁻¹) := by
    intro x hx
    refine ⟨x.transport,Phase.transport_smul_origin x,?_⟩
    rw [show F.res x.transport = i from hx,hv]
  obtain ⟨E,g,hue,m⟩ := b.mate color s zero_le_one
  filter_upwards [eventually_gt_atTop 0, g.reference A p] with h hh t
  obtain ⟨c,hc,r,B,hB⟩ := t
  exact ⟨⟨_,c,r,B,hc,hB⟩,hue.swept hh,pan_bounds m hh⟩

abbrev Slots (F : Level) (p : Nat.Primes) := Option (F.G × (locals F p).range)

/-- Finite reference geometry. Distinguished red edge (path none);
other edges transfer via all local decomposition labels and the sectors. -/
structure Fleet (A : Primary) (p : Nat.Primes) (F : Level) (d h : ℝ) where
  path : Slots F p → Course A p h
  mass : d < (path none).E.nu
  red : Hue F 1 (path none).E
  hue : ∀ i j, Hue F (i * j.1 * i⁻¹) (path (some (i,j))).E
  cross : ∀ i j, Bounds p (basin p i) (path none).E (path (some (i,j))).E h

theorem fleet (A : Primary) (p : Nat.Primes) (F : Level) (d : ℝ) :
    ∀ᶠ h in atTop, Nonempty (Fleet A p F d h) := by
  obtain ⟨R,m,g,e,s⟩ := runway F d
  filter_upwards [eventually_gt_atTop 0, g.reference A p, eventually_all.mpr fun i =>
    eventually_all.mpr (outer_course (p := p) A e s i)] with h hh t o
  obtain ⟨c,hc,r,B,f⟩ := t
  choose C hC cross using o
  let red : Course A p h := ⟨_,_,_,_,hc,f⟩
  refine ⟨⟨fun a => a.elim red (fun i => C i.1 i.2),?_,e.swept hh,hC,cross⟩⟩
  exact lt_of_lt_of_eq m (nu_pan R hh).symm

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax
