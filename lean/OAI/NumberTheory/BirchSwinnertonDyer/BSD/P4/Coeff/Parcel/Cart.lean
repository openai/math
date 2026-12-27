module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Voucher
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Polaris.Cart.CartImpl

/-!
# Joining parcels

Combining two parcels into one while controlling the test leak.
This lets Customs (every vector cleared) be propagated through
sums, positive twists and stamps.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff

open CategoryTheory Common TruncPath
open scoped Analytic _root_.Matrix

theorem Parcel.exists_add {A : Coeff} {V : Submodule ℂ (A.ι → ℂ)}
    {r s : Parcel A} (hr : r.Into V) (hs : s.Into V) :
    ∃ w : Parcel A, w.value w.arc = r.value r.arc + s.value s.arc ∧ w.Into V ∧
      (∀ t, ∃ p q, w.value t = r.value p + s.value q) := by
    obtain ⟨w,h,k,e,-⟩ := Polaris.Cart.exists_add hr hs
    refine ⟨w,h,k,fun t => ?_⟩
    obtain ⟨⟨p,q⟩, epq⟩ := e.le (Set.mem_range_self t)
    exact ⟨p,q,epq.symm⟩

theorem Parcel.exists_tensor {A B : Coeff} (r : Parcel A) {s : Parcel B} (hs : s.Into ⊥) :
    ∃ w : Parcel (A.tensor B),
      w.value w.arc = (fun i => r.value r.arc i.1 * s.value s.arc i.2) ∧ w.Into ⊥ := by
    obtain ⟨w,h,k,-⟩ := Polaris.Cart.exists_tensor r hs
    exact ⟨w,h,k⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff
