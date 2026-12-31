module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Fleet.Boathouse
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Boat.Stowage
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Fleet.Boatyard.Sale

/-!
# At endpoint

Buy after endpoint arrow. Use support-preserving right fraction;
denominator cancellation gives exact comparison of lifts.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Fleet.Boatyard
open LatticeModifications Coat PIT
open scoped Ac
open Filter Cloud
open scoped Topology

variable [Wires.ExtensionKit.{0,0}] (q : Fleet) (w : Height)

abbrev spot (g : Grade) := tUnit q.N ⊗ₒ q.coeff g

private lemma lim (X : q.N) (s t : q.Bags w X) :
    Tendsto (fun i => gap (s i) (t i)) q.U.f
      (𝓝 (gap (q.ship w X s) (q.ship w X t))) := by
  erw [gap, ← (q.ferry w).inf X s t]
  exact ((q.ferry w).size X s).sub ((q.ferry w).size X _)

abbrev view (p : q.Buoy w) {g Y} (n : q.Fam (spot q g) Y) :
    q.Bags w Y :=
  fun i => viewHigh (q.CA i) p.lamp (n i)

private lemma ship_view (p : q.Buoy w) {g Y} (n : q.Fam (spot q g) Y) :
    q.ship w Y (view q w p n) =
      (q.rise w _ Y n).push (q.hiA w (tUnit _) g) :=
  (q.ferry w).push (spot q g) Y (fun i => p.lamp.eye.map (n i))
    (fun i => (q.plateA w (tUnit _) g i).q.hi)

abbrev Purse (g) := ∀ i, Pay (q.CA i) g

variable {q w} {r : q.I → q.a.S.Region} {g h : Grade} {Y : q.N}

namespace Purse

abbrev notes (u : Purse q g) : q.Fam (tUnit _) (spot q g) :=
  fun i => (u i).note

abbrev money (u : Purse q g) : q.Money g :=
  fun i => (u i).coin

def funded (u : Purse q g) (r : q.I → q.a.S.Region) : Prop :=
  ∀ᶠ i in q.U.f, q.A.B.s.Supports (r i) (u.money i)

variable (w)

abbrev lift (u : Purse q g) : q.EFee w g :=
  .mk (q.rise w _ (spot q g) u.notes)

lemma lifted (u : Purse q g) : q.LiftA w (q.banknote u.money) (u.lift w) :=
  ⟨(fun i => .mk (u i).note), (fun i => (u i).rep), q.seesA w _ _ u.notes⟩

end Purse

private lemma both (stow : q.Stowage w) (p : q.Buoy w)
    (ok : Furnished p.lamp) (bank : q.d.S.Bank (q.U.cls r))
    (n : q.Fam (spot q g) Y) (d : q.Fam (spot q h) Y)
    (supp : ∀ᶠ i in q.U.f,
      q.A.B.s.Supports (r i) (n i) ∧ q.A.B.s.Supports (r i) (d i)) :
    ∃ (u : Purse q g) (v : Purse q h),
      u.funded r ∧ v.funded r ∧
      (q.E.eye w).store.Supports (q.U.cls r) (u.lift w).arr ∧
      (u.lift w).arr ≫ₐ q.rise w _ Y n = (v.lift w).arr ≫ₐ q.rise w _ Y d ∧
      p.affords u.money (p.factor *
        gap ((q.rise w _ Y n).push (q.hiA w (tUnit _) g))
            ((q.rise w _ Y d).push (q.hiA w (tUnit _) h))) := by
  choose! u v works using fun i bank a b =>
    sale (g := g) (h := h) (n := n i) (d := d i) (r := r i) (q.CA i) ok bank a b
  have sold := (((q.U.store_bank (fun _ => q.a.S) r).mp bank).and supp).mono
    (fun i hi => works i hi.1 hi.2.1 hi.2.2)
  refine ⟨u,v, sold.mono (fun _ a => a.buy), sold.mono (fun _ a => a.sell), ?_, ?_, ?_⟩
  · exact stow.support _ _ _ _ (sold.mono fun _ a => a.note)
  · refine ((q.seesA w _ _ (Purse.notes u)).seq (q.seesA w _ _ n)).eq.symm.trans ?_
    refine Eq.trans ?_ ((q.seesA w _ _ (Purse.notes v)).seq (q.seesA w _ _ d)).eq
    exact (q.ferry w).congr _ _ (sold.mono fun _ a => a.synch)
  · have t := (lim q w Y (view q w p n) (view q w p d)).const_mul p.factor
    rw [ship_view, ship_view] at t
    exact fun _ h => (sold.and (t.eventually (gt_mem_nhds h))).mono
      fun _ a => a.1.cheap.mono a.2.le

/-- Bid after a right fraction. -/
lemma buy (stow : q.Stowage w) (p : q.Buoy w)
    (ok : Furnished p.lamp) (bank : q.d.S.Bank (q.U.cls r))
    (α : q.HE w (spot q g) (spot q h))
    (supp : (q.E.eye w).store.Supports (q.U.cls r) α) :
    ∃ (u : Purse q g) (v : Purse q h),
      u.funded r ∧ v.funded r ∧
      (q.E.eye w).store.Supports (q.U.cls r) (u.lift w).arr ∧
      (u.lift w).arr ≫ₐ α = (v.lift w).arr ∧
      p.affords u.money (p.factor *
        gap (α.push (q.hiA w (tUnit _) g)) (q.hiA w (tUnit _) h)) := by
  obtain ⟨n,d,iso,e,s⟩ := stow.frac _ _ _ bank _ supp
  obtain ⟨u,v,hu,hv,su,z,c⟩ := both stow p ok bank n d s
  erw [← e] at z c
  erw [← Mor.seq_assoc] at z
  rw [Mor.seq_push] at c
  exact ⟨u,v,hu,hv,su,iso.monic.cancel.mp z,fun _ h =>
    c _ ((mul_le_mul_of_nonneg_left (Mor.gap_push ..) p.pos.le).trans_lt h)⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Fleet.Boatyard
