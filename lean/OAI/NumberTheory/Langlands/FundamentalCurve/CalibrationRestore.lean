module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Matched
public import OAI.NumberTheory.Langlands.FundamentalCurve.Ground.Retained
public import OAI.NumberTheory.Langlands.OrdersMarks
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Orders.Restrict

/-!
# Readback compares systems of unary orders
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open Sites TopologicalSpace HeckeLFunctions
open scoped CompactlySupported

variable {k : Type} [CommRing k]
variable {D E C : Display k} {F : DisplayMap C D} {F' : DisplayMap C E}

namespace Marks.Across

variable [IsSite C] [IsSite D] [IsSite E]
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {M : Marks X D} {N : Marks Y E} {t : Pattern.Twist Y X}

theorem comparable (h : M.Across N F F' t) (m : M.Fracs) (n : N.Fracs) :
    (M.orders.restrict F).Comparable (N.orders.restrict F') (.id C)
      t.signedProfiles.toLinearMap where
  mono := t.signedProfiles_mono
  transports s := by
    have fit : ∀ f, M.orders.Fits s f → N.orders.Fits (t.regionOf s) (t.signedProfiles f) := by
      intro f hf
      change tsupport _ ⊆ _
      rw [t.signedProfiles_ts]
      exact Set.preimage_mono hf
    refine ⟨t.regionOf s, fun hf => fit _ hf, (h.patch s).ge, fun {f} hf => ?_⟩
    rw [Frac.restrict_id]
    have he : _ = (N.orders.restrict F').ideal (t.regionOf s) (t.signedProfiles f) :=
      h.frac m n hf
    refine (congrArg (· * _) he).trans ?_
    have := n.orders_law
    exact (Orders.Law.ideal_add (L := N.orders.restrict F')
      (fit f hf) (Orders.Law.zero_fits _)).symm.trans (by rw [add_zero]; rfl)

end Marks.Across

variable {G H : Ground} [G.Places] [H.Places] [G.OrbitRules] [H.OrbitRules]

namespace Ground.Retained

private theorem cell_hit (o : G.Retained) {x i} (h : x ∈ o.slot i) :
    o.slot i = G.cell (G.place x) := by
  apply SetLike.coe_injective
  rw [o.eq_orbit h]
  exact Set.ext fun y => (OrbitRules.place_eq x y).symm.trans eq_comm

/-- The numbering just amounts to a numbering of places. -/
theorem slot_matches_cell (o : G.Retained) :
    ∃ e : ℕ ≃ Option Nat.Primes, ∀ i, o.slot i = G.cell (e i) := by
  choose f hf using o.nonempty
  refine ⟨Equiv.ofBijective (fun i => G.place (f i)) ⟨?_,?_⟩, fun i => o.cell_hit (hf i)⟩
  · intro i j e
    exact o.inj ((o.cell_hit (hf i)).trans
      ((congrArg G.cell e).trans (o.cell_hit (hf j)).symm))
  · intro v
    obtain ⟨x,rfl⟩ := (OrbitRules.surjective (G := G)) v
    obtain ⟨i,hi⟩ := o.cover x
    exact ⟨i, G.mem_cell _ _ |>.mp (o.cell_hit hi ▸ hf i)⟩

end Ground.Retained

namespace Readback

variable {M : Marks G.Pt D} {N : Marks H.Pt E}
variable {T : G.Z → DisplayMap D D} {S : H.Z → DisplayMap E E} {w : UnaryWitness T S}
variable (r : Readback w M N)
variable (span : ∀ I, I.restrict F = (w.eqn I).restrict F')
include r span

theorem retained (o : G.Retained) (o' : H.Retained) :
    ∃ e : ℕ ≃ ℕ, ∀ i,
      (M.orders.patch (o.slot i)).restrict F = (N.orders.patch (o'.slot (e i))).restrict F' := by
  obtain ⟨a,ha⟩ := o.slot_matches_cell
  obtain ⟨b,hb⟩ := o'.slot_matches_cell
  refine ⟨a.trans b.symm, fun i => ?_⟩
  rw [ha,hb,Equiv.trans_apply,Equiv.apply_symm_apply,← r.regionOf_cell]
  exact (r.across span).patch _

variable [IsSite C] [IsSite D] [IsSite E]
variable (m : M.Fracs) (n : N.Fracs)
include m n
omit [H.OrbitRules]

theorem comparable :
    (M.orders.restrict F).Comparable (N.orders.restrict F') (.id C)
      r.profiles.toLinearMap :=
  (r.across span).comparable m n

theorem comparable_symm :
    (N.orders.restrict F').Comparable (M.orders.restrict F) (.id C)
      r.profiles.symm.toLinearMap :=
  (r.across span).symm.comparable n m

end Readback

end OAI.NumberTheory.Langlands.FundamentalCurve
