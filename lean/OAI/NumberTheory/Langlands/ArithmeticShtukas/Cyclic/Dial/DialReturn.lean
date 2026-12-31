module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Dial.DialRoots
public import OAI.NumberTheory.Langlands.LatticeModifications.Translate
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Plane.StampLift
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Atlas

/-!
# Transporting fixed endpoints back to the standard point
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Dial
open CategoryTheory AG Space

open LatticeModifications Diag

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} {θ : Equiv.Perm E} (d : Dial p k n E θ)

attribute [local instance] basePerfect
open Plane _root_.OAI.NumberTheory.Langlands.Witt

theorem return_root [Finite E] (y : d.Hub) (j : J p k n θ)
    (h : Lat.gauge (j.ghost d.σ) (upward p (d.root y)) = Lat.std p n k)
    (h' : ∀ i ∉ d.RingSet, j.gauge i = 1) :
    y ≫ incl d.spin ≫ d.endpt ≫ latSpace.translate j = latSpace.stdHom .. := by
  let z := ground (y ≫ incl d.spin)
  let w := (latSpace.translate j).app (d.endpt.app z)
  let u := lat.std p n (baseAlg k)
  have comp (i : E) (L : Lat p n (baseAlg k)) (hi : L.pt = d.endpt.app z i)
      (hl : Lat.gauge (j.ghost i) L = Lat.std p n _) :
      w i = u := by
    change (lat.translate j i).app (d.endpt.app z i) = _
    have t : j.map (algebraMap k (baseAlg k)) = j := j.map_id
    rw [← hi, lat.translate_pt, t, hl, Lat.pt_std]
  have center : w d.σ = u := comp _ _ (d.wp_coords z (cycleSet.base θ d.σ)) h
  have off (i) (hi : i ∉ d.RingSet) : w i = u := by
    have eh : j.ghost i = 1 := by
      change MatUnit.map _ (j.gauge i) = 1
      rw [h' i hi,map_one]
    exact comp _ _ (Lat.pt_std.trans ((d.ends z).2 i hi)) (by rw [eh, Lat.gauge_one])

  have spin_z : d.spin.app z = z :=
    congrArg ground (congrArg (y ≫ ·) (stable d.spin))
  have spin_w : (latSpace.F _ _ _ 1 θ).app w = w :=
    (congrArg (·.app (d.endpt.app z)) (latSpace.F_translate j)).trans
      (congrArg ((d.endpt ≫ latSpace.translate j).app) spin_z)
  have on (i : d.RingSet) : w i = u := by
    refine cycleSet.propagate θ d.σ (c := cycleSet.base θ d.σ)
      (P := fun a => w a = u) center (fun a ha _ => ?_) i
    rw [← spin_w, latSpace.F_app_apply, cycleSet.step_val,
      Equiv.symm_apply_apply, ha]
    exact lat.frob_std _
  refine ground.injective (show w = _ from funext fun i => ?_)
  by_cases hi : i ∈ d.RingSet
  · exact on ⟨i,hi⟩
  · exact off i hi

section
variable {F : Type} [Field F] [NumberField F] {n : ℕ}
  {q : Nat.Primes} (l : Atlas F q n)
  (t : Dial q.val (Base q) n l.Emb l.perm)

open Classical in
theorem root_scope :
    ∃ g : Satake.Cell n (l.above t.σ).1.Comp t.r ≃ t.Hub,
      ∀ c b, Stamp q.val (turnCell t.t.rank_le c) b →
        g c ≫ incl t.spin ≫ t.endpt ≫
          latSpace.translate (l.rise (Pi.mulSingle (l.above t.σ) b)) = latSpace.stdHom .. := by
  obtain ⟨g,hg⟩ := t.roots (l.res t.σ) (l.range_res t.σ)
  refine ⟨(turnCell t.t.rank_le).trans g, fun c b hb => t.return_root _ _ ?_ ?_⟩
  · rw [Equiv.trans_apply,hg]
    change Lat.gauge (MatUnit.map _ (J.gauge _ t.σ)) _ = _
    rw [l.gauge_rise, Pi.mulSingle_eq_same]
    exact gauge_stamp (l.emb t.σ).toRingHom _ (l.isometry_emb _) (l.digit_zero _) _ b hb
  · intro i hi
    have ne : l.above i ≠ l.above t.σ := fun e => hi ((l.above_eq_iff).mp e.symm)
    rw [l.gauge_rise, Pi.mulSingle_eq_of_ne ne,map_one]

lemma res_zero (i : l.Emb) :
    (q.val : resField (l.above i).1.Comp) = 0 := by
  apply (l.res i).injective
  rw [map_natCast,map_zero]
  exact CharP.cast_eq_zero _ _

end

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Dial
