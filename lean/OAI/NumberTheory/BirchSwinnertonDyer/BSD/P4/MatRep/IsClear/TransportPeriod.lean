module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.DiskTransport
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep.Period
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Disk.Thick
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Cris.PhiEquiv
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep.Finish

/-!
# Transport of crystalline periods

The compatibility condition is always **x-period = Φ^{-d}(y-period)**
for each active degree d.
* `IsClear.period`: compatibility on nilpotent tests.
* `IsClear.represents`: cleared version to desired order.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep.IsClear

open BSD.Common BSD.Common.Hodge Disk P3
open scoped _root_.Matrix

variable {p : Nat.Primes} {ι : Type} [Fintype ι] [DecidableEq ι]
  {X : LocalRep p ι} {h : EdgeProfile p} {o : Dir}
  {B C : MIso ι ι (Mer p)} {i j : ℤ}
  {w : h.R} {T : Matrix ι ι h.R} {m : ℕ} {vx vy : X.DC}

lemma period (ht : X.IsClear h o B C w T)
    (hw : X.DRWeights 0 m) (hB : X.IsFrame i B) (hC : X.IsFrame j C)
    (hc : o.Covers h i j)
    (hv : ∀ d ∈ h.degrees, vx = (Cris.phiEquiv (base p) X.V ^ (-d)) vy)
    {S : Type} [CommRing S] (f : h.R →+* S) (hp : IsUnit (p : S))
    (hz : IsNilpotent (f h.X)) :
    let x := X.period i B (f.comp h.x.toRingHom) vx
    let y := X.period j C (f.comp h.y.toRingHom) vy
    T.map f *ᵥ o.src x y = f w • o.dest x y := by
  exact period_proof ht hw hB hC hc hv f hp hz

/-- Integral transport modulo any t dividing the given precisions on both sides.
Often t = h.X^n (then choose k large enough). -/
lemma represents (ht : X.IsClear h o B C w T) (hw : X.DRWeights 0 m)
    {n k : ℕ} {a b : ι → AInf p}
    (ha : X.Represents i B n vx a) (hb : X.Represents j C k vy b)
    (hc : o.Covers h i j)
    (hv : ∀ d ∈ h.degrees, vx = (Cris.phiEquiv (base p) X.V ^ (-d)) vy)
    {t : h.R} (hx : t ∣ h.X ^ n) (hy : t ∣ h.Y ^ k) (l : ι) :
    let x := h.x ∘ a
    let y := h.y ∘ b
    t ∣ (T *ᵥ o.src x y) l - w * o.dest x y l := by
  have u : IsUnit (h.toLaurent t) :=
    isUnit_of_dvd_unit (map_dvd _ hx) (by rw [map_pow]; exact h.isUnit_toLaurent_X.pow _)
  obtain ⟨S, _, f, q⟩ := exists_isRQ p t (fun _ _ => (h.cancel_pow_p t u ..).mp)
  have zx : f h.X ^ n = 0 := by rwa [← map_pow, q.ker]
  have zy : f h.Y ^ k = 0 := by rwa [← map_pow, q.ker]
  have e := ht.period hw ha.isFrame hb.isFrame hc hv f q.unit ⟨_, zx⟩
  dsimp only at e ⊢
  rw [← ha.eq _ q.unit zx, ← hb.eq _ q.unit zy] at e
  rw [← q.eq, f.map_mulVec, map_mul]
  cases o <;> exact congrFun e l

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep.IsClear
