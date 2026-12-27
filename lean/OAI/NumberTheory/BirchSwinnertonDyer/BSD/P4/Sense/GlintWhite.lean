module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Glint
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.AddOnDisplay
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WW.PutVec
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Zone
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Sat.SatAdd

/-! # Basic glints -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open P2 P3 Patch SharedCat _root_.CategoryTheory CategoryTheory
variable {R : Realization} [R.World] {p : Nat.Primes}
variable {I : Type} [Finite I] [LinearOrder I] {S : Sense R p I}
variable {x y : Wrd I} {ps : List (Cut (STw p I))}
variable {i : I} {k l : I → ℕ}
variable {hx : (S.basis x).Clears k}
variable {hy : (S.basis y).Clears k}
variable {m : S.Moored ps i}
variable {a : S.per.A}

variable (hx m)

lemma η_lam (j : x.ι) (a : S.per.A) :
    (S.η x ps _ hx j).append (lam m 1 a) =
    (S.η x ps _ hx j).prepend (lam m x a) :=
  ((S.eta x).respects_out k hx j).slot i (m.live _) (m.live _) a |>.symm

lemma Glint.scalar (r : Brume p) :
    Glint (S.brume x m r) hx hx m (Brume.red p S.n r • (1 : Matrix x.ι x.ι S.per.A)) 1 := by
  intro j
  rw [lam_one, Sat.append_id, Finset.sum_eq_single j, Matrix.smul_apply,
    Matrix.one_apply_eq, smul_eq_mul, mul_one, η_lam]
  · rfl
  · intro h _ ne
    rw [Matrix.smul_apply, Matrix.one_apply_ne (Ne.symm ne), smul_zero,
      map_zero, Sat.append_zero]
  · simp

private lemma append_lam_int (j : x.ι) (z : ℤ) :
    (S.η x ps _ hx j).append (lam m 1 (z : S.per.A)) = z • S.η x ps _ hx j := by
  rw [← zsmul_one, map_zsmul, lam_one]
  ext
  simp

lemma Glint.glob {f : S.X x ⟶ S.X y} {F : Matrix y.ι x.ι ℤ}
    (hd : S.DisplayX (Sat.ofNat f) (F.castInt _)) :
    Glint (QSlot.map ps f) hx hy m (F.castInt _) 1 := by
  intro j
  have eq := hd.eq_relax (N:=F) S.bright_nil hx hy (zero_add _).le le_rfl j
  have eq' := congrArg (Sat.qslot · ps) eq
  simp only [Sat.relax_qslot, Sat.comp_qslot, Sat.ofNat_qslot] at eq'
  simp only [Sat.ofNat_comp_left,
    Sat.relax_relax, Sat.relax_refl, Sat.sum_qslot, Sat.zsmul_qslot] at eq'
  rw [lam_one, Sat.append_id]
  exact eq'.trans (Finset.sum_congr rfl fun u _ => (append_lam_int hx m u (F j u)).symm)

variable {bg : Option (Wrd I)} (hl : (S.basis (bg.getD 1)).Clears l)

variable (bg ps) in
/-- Adding on at a slot. -/
abbrev addOnSlot (j : x.ι) :
    Sat (S.slot (x.onRight bg) ps) (S.slot (bg.getD 1) ps) (S.net.cost k).val :=
  ((S.addOn x bg).out k hx j).qslot ps

private lemma η_addOn (j : x.ι) (u : (bg.getD 1).ι) :
    S.η (x.onRight bg) ps _ ((S.stitch_addOn x bg).clear hx hl) (x.pairRight bg (j,u)) =
    ((addOnSlot ps hx bg j).comp (S.η (bg.getD 1) ps l hl u)).relax
      (by rw [S.net.cost_add]; exact le_rfl) := by
  rw [addOnSlot, η, η, ← Sat.comp_qslot, (S.stitch_addOn x bg).out, Sat.relax_qslot, Sat.relax_relax]
  exact (Sat.relax_refl _).symm

variable (hu : x.axes ⊆ {i}) (h : x.ι) (v : x.ι → S.per.A)

lemma Glint.ι (hv : ∀ j, S.per.incl (v j) = S.per.incl a * (S.basis x i).val j h) :
    Glint ((S.white x bg hu m).ι h) (hl.mono le_add_self) ((S.stitch_addOn x bg).clear hx hl)
      m (x.putVec bg v) a := by
  intro t
  obtain ⟨⟨j,u⟩,rfl⟩ := (x.pairRight bg).surjective t
  have eq : ((addOnSlot ps hx bg j).prepend ((S.white x bg hu m).ι h)).append
      (lam m _ a) = (Sat.ofNat (lam m _ (v j))).relax (S.net.cost k).2 :=
    ((S.addOn x bg).strip _ (S.unary_basis _ _ hu)).ι_out (m.live _) (m.live _) k hx h j a _ (hv j)
  rw [Finset.sum_eq_single u, WW.putVec_apply, ite_eq_left rfl, η_addOn hx hl,
    Sat.relax_prepend, Sat.relax_append, ← Sat.prepend_comp, ← Sat.comp_append, η_lam,
    ← Sat.append_comp, eq, Sat.relax_comp_left, Sat.ofNat_comp_left, Sat.relax_relax,
    Sat.relax_relax, ← η_lam, ← Sat.relax_append]
  · rw [← S.relax_η _ _ _ (k+l) hl u le_add_self]
  · intro w _ ne; rw [WW.putVec_apply, ite_eq_right (Ne.symm ne), map_zero, Sat.append_zero]
  · simp

lemma Glint.π (hv : ∀ j, S.per.incl (v j) = S.per.incl a * (S.basis x i)⁻¹.val h j) :
    Glint ((S.white x bg hu m).π h) ((S.stitch_addOn x bg).clear hx hl) (hl.mono le_add_self)
      m (x.takeVec bg v) a := by
  intro u
  let d := (S.white x bg hu m).π h ≫ lam m _ a
  have eq : (Sat.ofNat d).relax (S.net.cost k).2 =
      ∑ j, (addOnSlot ps hx bg j).append (lam m _ (v j)) :=
    ((S.addOn x bg).strip _ (S.unary_basis _ _ hu)).π_eq (m.live _) (m.live _) k hx h a v hv
  calc
    _ = (((Sat.ofNat d).relax (S.net.cost k).2).comp (S.η (bg.getD 1) ps l hl u)).relax
          (by rw [S.net.cost_add]; exact le_rfl) := by
        rw [Sat.prepend_append, η_lam, Sat.prepend_prepend, Sat.relax_comp_left,
          Sat.ofNat_comp_left, Sat.relax_relax, Sat.relax_relax,
          ← S.relax_η _ _ _ (k+l) hl u le_add_self, Sat.relax_prepend]
    _ = _ := by
      rw [← (x.pairRight bg).sum_comp, Fintype.sum_prod_type, eq, ← Sat.postcomp_apply, map_sum, Sat.relax_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [Sat.postcomp_apply]
      rw [Finset.sum_eq_single u, WW.takeVec_apply, ite_eq_left rfl, η_addOn hx hl,
        Sat.relax_append, ← Sat.comp_append, η_lam, ← Sat.append_comp]
      · intro w _ ne; rw [WW.takeVec_apply, ite_eq_right (Ne.symm ne), map_zero, Sat.append_zero]
      · simp

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
