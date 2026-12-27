module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch.Scheme
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Raw
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch.AccessMark

/-!
# Same-root arrows

The stellar maps agree with the wide static maps at fixed root
(for increasing cutoff). This is used to apply the additive
criterion for transfers and for comparison with the open port.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch

open _root_.CategoryTheory CategoryTheory SharedCat P3.Stars


variable {I : Type} {s : Finset ℝ}

theorem pointMap_same (e : Epoch) (hs : e.Zone s) (k : Docking)
    {q r : ℝ} {A B : Short s}
    (le : A ≤ B) (root : A.val.root = B.val.root) (cut : q ≤ r) :
    e.pointMap hs k q r le =
      (e.good_const Bgt.spark k q A).mono
        (e.good_const Bgt.spark k r B) hs (fun _ => le) (fun _ => root) (fun _ => cut) := by
  rw [pointMap, atlas_eq, Pilot.atlas_eq _ _ _ (Aster.canSwitch_same root cut), Make.pilot_same _ _ _ _ root cut]


namespace Good

variable {e : Epoch} {b : Bgt I} {k : I → Docking} {q r : I → ℝ}
    {A B : I → Short s}
variable (hA : e.Good b k q A) (hB : e.Good b k r B) (hs : e.Zone s)

theorem flux_same (f : Flight b q A B)
    (root : ∀ i, (A i).val.root = (B i).val.root) (cut : q ≤ r) :
    hA.flux hB hs f = hA.mono hB hs f.le root cut := by
  apply PCat.point_ext
  intro i
  exact (hA.point_flux hB hs f i).trans
    ((e.pointMap_same hs _ _ (root i) (cut i)).trans
      (hA.reindex_mono hB hs f.le root cut (b.change_point i)).symm)

theorem flux_forward (f : Flight b q A B)
    (root : ∀ i, (A i).val.root = (B i).val.root) (cut : q ≤ r) :
    Forward (hA.flux hB hs f) := by
  rw [flux_same _ _ _ _ root cut]
  exact mono_forward ..

theorem flux_static (f : Flight b q A B)
    (root : ∀ i, (A i).val.root = (B i).val.root) (cut : q ≤ r) :
    (hA.flux hB hs f).Static := by
  rw [flux_same _ _ _ _ root cut]
  exact mono_static ..


instance mono_iso (hA' : e.Good b k r A) (cut : q ≤ r) :
    IsIso (hA.mono hA' hs le_rfl (fun _ => rfl) cut) := by
  rw [← flux_same _ _ _ (.refl hA.cut) (fun _ => rfl) cut]
  infer_instance

end Good

variable (e : Epoch) (hs : e.Zone s)
  {b : Bgt I} {k : I → Docking} (hk : b.Orb k) (q : ℝ → ℝ)
  {A B : Short s} (f : A ⟶ B)

theorem scheme_same (root : A.val.root = B.val.root) :
    (e.scheme hs hk q).map f =
      (hk.good e (q A.val.root) A).mono (hk.good e (q B.val.root) B) hs
        (fun _ => leOfHom f) (fun _ => root) (fun _ => (congrArg q root).le) :=
  (hk.good e _ A).flux_same (hk.good e _ B) hs (.fixed _ _ (leOfHom f))
    (fun _ => root) (fun _ => (congrArg q root).le)

theorem scheme_forward (root : A.val.root = B.val.root) :
    Forward ((e.scheme hs hk q).map f) := by
  rw [scheme_same _ _ _ _ _ root]
  exact Good.mono_forward ..

theorem scheme_static (root : A.val.root = B.val.root) :
    ((e.scheme hs hk q).map f).Static := by
  rw [scheme_same _ _ _ _ _ root]
  exact Good.mono_static ..

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch
