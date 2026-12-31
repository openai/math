module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Footer
public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.CrewTicket
public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Fare

/-!
# Paying ground fare

Aggregate three tickets for wall marking.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y

open ED ED.Torsion Cap

variable {R U : Type} [CommRing R] [Algebra K0 R]
  [AddCommGroup U] [Lattice U] [Module ℝ U] [IsOrderedAddMonoid U] [PosSMulMono ℝ U]
variable {B : Budget R U} [B.Scalar]

theorem cache_cost {p : U} (hp : 0 ≤ p) : Cost (fun t : ℝ => cache B (t • p)) where
  scalar x := by simpa using cache_scalar B x
  mono _ h := cache_mono B (smul_le_smul_of_nonneg_right h hp)
  mul _ _ _ _ h k := by rw [add_smul]; exact cache_mul h k

variable [Division] [TorsionData] [Code.Phases] [Quartic] [Package] [ActorLaws]
variable {w : Wall R} {xf zf xp yp : U}

structure Cached (B : Budget R U) (p : U) (x : Mark R) : Prop where
  active : Active x
  cost : Under (cache B p) (loc x)

omit [B.Scalar] [IsOrderedAddMonoid U] [PosSMulMono ℝ U] in
theorem Ticket.cached {x : Mark R} (h : Ticket B x xf xp) :
    Cached B ((5:ℝ) • xp) x :=
  ⟨h.active,h.cache_loc⟩

omit [Module ℝ U] [B.Scalar] [IsOrderedAddMonoid U] [PosSMulMono ℝ U] [ActorLaws] in
theorem Cached.mono {x : Mark R} (h : Cached B xp x) (hle : xp ≤ yp) : Cached B yp x :=
  ⟨h.active,h.cost.mono (cache_mono B hle)⟩

theorem Cached.zero : Cached B 0 (Mark.zero R) := by
  refine ⟨ActorLaws.active_zero R,?_⟩
  rw [ActorLaws.loc_zero]
  simpa only [zero_smul] using Under.zero (cache_cost (B := B) (p := 0) le_rfl) le_rfl

def Sailed (B : Budget R U) (a : U) (x : Mark R) : Prop :=
  ∃ t : ℝ, 0 ≤ t ∧ Cached B (t • a) x

theorem Sailed.zero (a : U) : Sailed B a (Mark.zero R) :=
  ⟨0,le_rfl,by rw [zero_smul]; exact Cached.zero⟩

omit [B.Scalar] [IsOrderedAddMonoid U] in
theorem Ticket.sailed {a u : U} {x : Mark R} {c : ℝ}
    (h : Ticket B x xf (c • u)) (hc : 0 ≤ c) (le : u ≤ a) :
    Sailed B a x :=
  ⟨5*c, by positivity, h.cached.mono (by
    rw [← mul_smul]
    exact smul_le_smul_of_nonneg_left le (by positivity))⟩

theorem floating {L a : U} (hL : 0 ≤ L) (ha : 0 ≤ a)
    (test : w.Column B) {m : ℝ} (hm : 0 < m)
    (hx : Sailed B a w.x) (hy : Sailed B a w.y)
    (hz : Ticket B w.z zf ((8 / m^2) • L)) :
    ∃ t : ℝ, 0 ≤ t ∧ ∀ η,
      Ground (w.shape B η) ((floatFee / m^2) • (L+t • a)) (wallLoc w - tor R η) := by
  obtain ⟨u,hu,x⟩ := hx
  obtain ⟨v,hv,y⟩ := hy
  let c := 5 * (8 / m^2)
  have hc : 0 < c := by unfold c; positivity
  let t := (u+v)/c
  have ht : 0 ≤ t := div_nonneg (add_nonneg hu hv) hc.le
  refine ⟨t,ht, fun η => wall_ground x.active y.active hz.active test η ?_⟩
  let F := L+t • a
  have hF : 0 ≤ F := add_nonneg hL (smul_nonneg ht ha)
  have split : c • F = c • L + (u+v) • a := by
    rw [smul_add,← mul_smul,mul_div_cancel₀ _ hc.ne']
  have proj : (u+v) • a ≤ c • F :=
    split.symm ▸ le_add_of_nonneg_left (smul_nonneg hc.le hL)
  have rule := cache_cost (B := B) hF

  have pair : Under (cache B ((10*c) • F)) (loc w.x + loc w.y) :=
    Under.add (x.mono ((smul_le_smul_of_nonneg_right (le_add_of_nonneg_right hv) ha).trans
      proj)).cost (y.mono ((smul_le_smul_of_nonneg_right (le_add_of_nonneg_left hu) ha).trans
      proj)).cost rule hc.le
  have z : Under (cache B ((10*c) • F)) (loc w.z + tor R (-η)) :=
    (hz.cache_loc_shift (-η)).mono (cache_mono B (by
      rw [← mul_smul]
      exact smul_le_smul (by change c ≤ _; linarith only [hc])
        (le_add_of_nonneg_right (smul_nonneg ht ha)) hc.le hF))
  rw [wallLoc,sub_eq_add_neg,← map_neg,add_assoc (loc w.x + loc w.y)]
  refine (pair.add z rule (by positivity)).mono (rule.mono (by positivity) ?_)
  dsimp [c]
  rw [← mul_div_assoc,← mul_div_assoc,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by norm_num [floatFee]) (sq_nonneg m)

end OAI.NumberTheory.Langlands.BlochKato.TP.Y
