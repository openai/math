module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Cap.Actor
public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Mask
public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Focus

/-!
# Ticket

Static cost for unrestricted unary mark evaluations proportional to degree;
and for a homogeneous dual pair, at extra charge p. One ticket locks in
passive actor caps, at five times the charge. Two disjoint tickets certify
high columns ("focus").
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y

open ED ED.Torsion Cap

variable {R U : Type} [CommRing R] [Algebra K0 R]
  [AddCommGroup U] [Lattice U] [Module ℝ U]

omit [Algebra K0 R] in
theorem cache_pow {B : Budget R U} {x : R} {p : U}
    (hx : x ∈ cache B p) (n : ℕ) : x ^ n ∈ cache B ((n : ℝ) • p) := by
  induction n with
  | zero =>
    rw [pow_zero,Nat.cast_zero,zero_smul]
    exact ⟨B.static.one_mem,B.one_mem⟩
  | succ n ih =>
    rw [pow_succ,Nat.cast_succ,add_smul,one_smul]
    exact cache_mul ih hx

variable [Division] [TorsionData]

structure Ticket (B : Budget R U) (x : Mark R) (f p : U) : Prop where
  regular : x.Regular
  paid (d : ℚ) (g) : x.eval d g ∈ cache B ((d : ℝ) • f)
  pair : ∃ s t : R, s * x.eval 2 (Edges.col false) + t * x.eval 2 (Edges.col true) = 1 ∧
    s ∈ cache B (p - (2:ℝ) • f) ∧ t ∈ cache B (p - (2:ℝ) • f)

variable {B : Budget R U} {x : Mark R} {f p q : U}

namespace Ticket

variable (h : Ticket B x f p)
include h

theorem active : Active x where
  regular := h.regular
  pair := by obtain ⟨s,t,e,_⟩ := h.pair; exact ⟨s,t,e⟩

variable [Code.Phases] [Quartic]

theorem column_paid (a : P) (i) : column x a i ∈ cache B ((4:ℝ) • f) := by
  simpa only [Rat.cast_ofNat,column] using h.paid 4 (shift a i)

variable [Package] [ActorLaws]

theorem row (a : P) :
    ∃ r : Vec → R, (∀ i, r i ∈ cache B ((5:ℝ) • p - (4:ℝ) • f)) ∧
      column x a ⬝ᵥ r = 1 := by
  obtain ⟨s,t,e,hs,ht⟩ := h.pair
  refine ActorLaws.pair x h.regular a _ _ _ e fun i j hij g _ => ?_
  have := cache_mul (cache_mul (cache_pow hs i) (cache_pow ht j)) (h.paid 6 g)
  rw [← add_smul,← Nat.cast_add,hij,Nat.cast_ofNat,Rat.cast_ofNat] at this
  rwa [show (5:ℝ) • p - (4:ℝ) • f = (5:ℝ) • (p - (2:ℝ) • f) + (6:ℝ) • f by module]

theorem cache_loc_shift (t : DeckMod) :
    Under (cache B ((5:ℝ) • p)) (loc x + tor R t) := by
  obtain ⟨a,rfl⟩ := red_surjective t
  obtain ⟨r,paid,row⟩ := h.row a
  refine ⟨_,(ActorLaws.caps h.active _ _).mpr ⟨r,row,rfl⟩,fun i j => ?_⟩
  have := cache_mul (h.column_paid a i) (paid j)
  rw [add_sub_cancel] at this
  exact this

theorem cache_loc : Under (cache B ((5:ℝ) • p)) (loc x) := by
  simpa using h.cache_loc_shift 0

theorem focus (hq : Ticket B x f q) (disj : (5:ℝ) • p ⊓ (5:ℝ) • q = 0) (t : DeckMod) :
    Focus B (loc x + tor R t) ((4:ℝ) • f) := by
  obtain ⟨a,rfl⟩ := red_surjective t
  obtain ⟨Q,cap⟩ := exists_caps (loc x + tor R (red a))
  obtain ⟨r,paid,row⟩ := h.row a
  obtain ⟨r',paid',row'⟩ := hq.row a
  exact ⟨Q,_,cap,(ActorLaws.caps h.active _ _).mp cap,
    fun i => (h.column_paid a i).2,_,_,disj,
    ⟨r,row,fun i => (paid i).2⟩,r',row',fun i => (paid' i).2⟩

end Ticket

variable [Code.Phases] [Quartic] [Package] [ActorLaws]

theorem fixed_loc (h : Active x) (φ : R →ₐ[K0] R) (fixed : ∀ g, φ (x.eval 4 g) = x.eval 4 g) :
    map φ (loc x) = loc x := by
  suffices map φ (loc x + tor R (red 0)) = loc x + tor R (red 0) by simpa using this
  obtain ⟨Q,cap⟩ := exists_caps (loc x + tor R (red 0))
  refine (cap.map φ).unique ((ActorLaws.caps h _ _).mpr ?_)
  have := ((ActorLaws.caps h _ _).mp cap).map φ.toRingHom
  rw [show φ.toRingHom ∘ column x 0 = column x 0 from funext fun _ => fixed _] at this
  exact this

end OAI.NumberTheory.Langlands.BlochKato.TP.Y
