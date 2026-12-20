module
public import OAI.NumberTheory.BSD.RADCOM.C03.Limit.Defs
public import OAI.NumberTheory.BSD.RADCOM.C11.Graded.ColOver
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Unzip
import OAI.NumberTheory.BSD.RADCOM.C03.Limit.BArr
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Functorial
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.LawUI

/-!
# Compatibility of transport and unzip with links
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM
open Filter Sheet

variable [UPTheory] {ι : Type*} [Small.{1} ι] {U : Ultrafilter ι}

open Coh in
theorem Coh.Ultra.Pass.transport
    {X : ι → Coh} {D : Coh}
    [∀ i, (X i).Metric] [∀ i, (X i).Strict] [D.Strict]
    {L : Ultra U X D} [L.BundleLaws] {l k : L.g.UPLink}
    {B : ∀ i, (X i).C.Ob} {A : D.C.Ob}
    (h : L.Pass B l A) {f g} (hf : l.Arr k f g) (hi : ∀ᶠ i in U, (f i).Iso) :
    L.Pass (fun i => (X i).transport (B i) (f i)) k (D.transport A g) := by
  let a : L.BLink := ⟨_, _, _, h⟩
  let B' i := (X i).transport (B i) (f i)
  have he : ∀ᶠ i in U, (X i).Isom (B i) (B' i) (f i) := by
    filter_upwards [hi,hf.host,a.bundle_src,a.eta_src] with i hi hf hb he
    exact (X i).transport_isom hb (hf.src.trans he.symm) hi
  have ha : Adm U X B' :=
    ⟨he.mono (fun _ hi => hi.right), a.adm.ui.congr (he.mono fun _ hi => hi.slope_eq)⟩
  obtain ⟨A',hA⟩ := L.passLaw.exists_pass ha k
    ((he.and hf.host).mono fun _ hi => hi.1.on.tgt.symm.trans hi.2.tgt)
  let b : L.BLink := ⟨_, _, _, hA⟩
  rw [show D.transport A g = A' from (a.isom b hf he).transport_eq]
  exact hA

namespace Sheet.Map.UPLink.Endpoints

variable {C : ι → Sheet} [∀ i, (C i).Length]
  [∀ i, (C i).Reg] [∀ i, (C i).Tensor]
  [∀ i, (C i).Rectangle] [∀ i, (C i).ProductLength]
  {D : Sheet} [D.Tensor] {F : (UP U C).Map D} [F.Sym]

variable {l m n k : F.UPLink}
variable {x y z w : ∀ i, (C i).Ob} {X Y Z W : D.Ob}

theorem swap (h : l.Endpoints x X) (g : m.Endpoints y Y) :
    (l*m).Arr (m*l) (fun i => (x i).swap (y i)) (X.swap Y) := by
  rw [← h.tgt, ← g.tgt]
  apply (Arr.swap l m).congr
  filter_upwards [h.src, g.src] with i h g
  rw [h,g]

theorem interchange (a : l.Endpoints x X) (b : m.Endpoints y Y)
    (c : n.Endpoints z Z) (d : k.Endpoints w W) :
    ((l*m)*(n*k)).Arr ((l*n)*(m*k))
      (fun i => (x i).interchange (y i) (z i) (w i)) (X.interchange Y Z W) := by
  simpa only [Ob.interchange, mul_assoc] using (a.id.mul (b.swap c)).mul d.id

variable {I : Type*} {p q : I → F.UPLink}
variable {u v : I → ∀ i, (C i).Ob} {A B : I → D.Ob}
variable (a : ∀ j, (p j).Endpoints (u j) (A j)) (b : ∀ j, (q j).Endpoints (v j) (B j))
include a

theorem tenList_all (s : List I) :
    (s.ten p).Endpoints (fun i => s.ten (fun j => u j i)) (s.ten A) := by
  induction s with
  | nil => exact ⟨.of_forall fun _ => rfl, rfl⟩
  | cons j _ ih => exact (a j).tensor ih

theorem ten_all (s : Finset I) :
    (s.ten p).Endpoints (fun i => s.ten (fun j => u j i)) (s.ten A) :=
  tenList_all a s.toList

include b

theorem unzipWord_all (s : List I) :
    (s.ten (fun j => p j * q j)).Arr (s.ten p * s.ten q)
      (fun i => Ob.unzipWord s (fun j => u j i) (fun j => v j i))
      (Ob.unzipWord s A B) := by
  induction s with
  | nil => simpa using (Arr.one (F := F))
  | cons j s ih =>
    simp only [Ob.unzipWord_cons]
    exact ((a j).interchange (b j) (tenList_all a s)
      (tenList_all b s)).comp (((a j).tensor (b j)).id.mul ih)
theorem unzipTen_all (s : Finset I) :
    (s.ten (fun j => p j * q j)).Arr (s.ten p * s.ten q)
      (fun i => Ob.unzipTen s (fun j => u j i) (fun j => v j i))
      (Ob.unzipTen s A B) :=
  unzipWord_all a b s.toList

end Sheet.Map.UPLink.Endpoints
end OAI.NumberTheory.BSD.RADCOM
