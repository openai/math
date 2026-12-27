module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Blink
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Glimpse
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PMatOps

/-! # Determination by white coordinates -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
open P2 P3 Patch SharedCat _root_.CategoryTheory CategoryTheory
variable {R : Realization} [R.World] {p : Nat.Primes}
variable {I : Type} [Finite I] [LinearOrder I] {S : Sense R p I}
variable {x y : Wrd I} {ps rs : List (Cut (STw p I))}
variable {f : S.slot x ps ⟶ S.slot y ps}
variable {i : I} {k : I → ℕ}
variable {hx : (S.basis x).Clears k}
variable {hy : (S.basis y).Clears k}
variable {m : S.Moored ps i}
variable {A : Matrix y.ι x.ι S.per.A} {a : S.per.A}
variable {M : Matrix y.ι x.ι (Brume p)}

lemma Glint.pt (hf : Glint f hx hy m A a) (v) (j) :
    ((S.η y ps _ hy j).pt (v.ap f)).ap (lam m 1 a) =
    (∑ u, (S.η x ps _ hx u).append (lam m 1 (A j u))).pt v := by
  rw [← Sat.pt_prepend, ← Sat.pt_append, hf j]

lemma slot_nat_ext (rx : QSlot.Regular (S.X x) ps) (ry : QSlot.Regular (S.X y) rs)
    {f g : S.slot x ps ⟶ S.slot y rs}
    (h : ∀ v : Pt (S.slot x ps), v.ap f = v.ap g) :
    f = g := by
  apply Function.LeftInverse.injective Sat.nat_ofNat
  have a := (S.isPMat x).qslot rx
  have b := (S.isPMat y).qslot ry
  exact Sat.ext_pt a.toIsSheaf b.toIsSheaf a.spannedHigh b.spannedHigh (by simpa using h)

lemma Impl.tint_res (hf : S.Tints i f M)
    {g : S.slot x rs ⟶ S.slot y rs} (hg : S.Tints i g M)
    (m : S.Moored ps i) (h : S.Restr ps rs) :
    S.res x h ≫ g = f ≫ S.res y h := by
  obtain ⟨d,hd⟩ := m
  obtain ⟨k,hx,hy⟩ : ∃ k, (S.basis x).Clears k ∧ (S.basis y).Clears k :=
    let ⟨k,hx⟩ := (S.basis x).clear
    let ⟨l,hy⟩ := (S.basis y).clear
    ⟨k⊔l,hx.mono le_sup_left,hy.mono le_sup_right⟩
  obtain ⟨l,hl⟩ := (S.basis y)⁻¹.clear
  obtain ⟨n,⟨A,ha,u⟩,B,hb,w⟩ := ((hf.glimpse hx hy).and (hg.glimpse hx hy)).exists
  cases ha.unique hb
  let D := d + (n + (k+l) i)
  have r := ((S.flood_oculus i d).mono (show d ≤ D from le_self_add)).oculus
  have s := r.trans hd.oculus
  obtain ⟨F,e,t⟩ := u D s
  obtain ⟨G,e',t'⟩ := w D (s.trans h)
  have eq : F ≫ S.res y r = G ≫ S.res y r := by
    apply slot_nat_ext (S.regular_oculus _ _ _) (S.regular_oculus _ _ _)
    intro v
    rw [Pt.ap_comp, Pt.ap_comp]
    exact blink hy hl (n:=n) rfl r (Eq.refl v.deg) fun j => (t.pt v j).trans (t'.pt v j).symm
  rw [← cancel_epi (S.res x s), ← Category.assoc, res_comp, e',
    ← Category.assoc, e, Category.assoc, res_comp]
  rw [← S.res_comp y r (hd.oculus.trans h), ← Category.assoc, ← eq, Category.assoc]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
