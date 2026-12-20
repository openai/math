module
public import OAI.NumberTheory.BSD.RADCOM.C04.Packet.RF
import OAI.NumberTheory.BSD.RADCOM.EC.Local.Galois

/-!
# Finite sectoring of the Frobenius relabeling

For all sufficiently large primes, the action on a given fixed grid
is controlled by finitely many zones (indeed this holds whenever
the torsion field is unramified).
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Curve
open Filter OAI.NumberTheory.RankCircuits NumberField

private lemma ev_unram (F : NF) : ∀ᶠ p in cofinite, Unram F p := by
  have ht : Tendsto (Subtype.val : Nat.Primes → ℕ) cofinite atTop :=
    Nat.cofinite_eq_atTop ▸ Subtype.val_injective.tendsto_cofinite
  filter_upwards [ht.eventually (eventually_gt_atTop (discr F).natAbs)] with p hp
  rw [Unram, ← Int.dvd_natAbs, Int.natCast_dvd_natCast]
  exact fun h => hp.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr (discr_ne_zero F)) h)

theorem eventually_zones (E : Curve) (n : ℕ) [NeZero n] (hn : E.grid n ≤ E.dyadic) :
    ∀ᶠ p : Nat.Primes in cofinite,
    ∃ s : Finset (Zone p), s.sup id = ⊤ ∧
      ∀ S ∈ s, ∃ σ : E.grid n ≃+ E.grid n,
        ∀ g, S.Sends 1 (AddSubgroup.inclusion hn g) (AddSubgroup.inclusion hn (σ g)) := by
  classical
  filter_upwards [ev_unram (E.gridField n)] with p hp
  use (Finset.univ : Finset (Sector (E.gridField n) p)).image AV.zone
  constructor
  · rw [Finset.sup_image]
    exact AV.sup_zone
  · intro S hS
    obtain ⟨t,-,rfl⟩ := Finset.mem_image.mp hS
    let σ := E.gal t.lift.frob
    refine ⟨{
      toEquiv := σ.toEquiv.subtypeEquiv fun g => (E.gal_grid _ _).symm
      map_add' := fun _ _ => Subtype.ext (map_add σ _ _)
    }, ?_⟩
    intro g v hv
    rw [zpow_one]
    change E.gal v.frob g.val = E.gal t.lift.frob g.val
    have hr (x : E.gridField n) : v.frob x = t.lift.frob x := by
      rw [v.frob_restr hp, t.lift.frob_restr hp, AV.mem_zone.mp hv, t.restr_lift]
    obtain ⟨hx,hy⟩ := E.mem_rational.mp (E.grid_le_rational n g.property)
    refine Point.ext (by simp) ?_ ?_
    · rw [x_gal, x_gal]
      exact hr ⟨_,hx⟩
    · rw [y_gal, y_gal]
      exact hr ⟨_,hy⟩

end OAI.NumberTheory.BSD.RADCOM.Curve
