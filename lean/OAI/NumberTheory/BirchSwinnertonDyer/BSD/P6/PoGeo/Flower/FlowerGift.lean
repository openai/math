module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Current.CurrentAux
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Flower.FlowerThread
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Specimen.Good.Trophy
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GlobTracks

/-!
# The Fermat gift
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo

open Common.TruncPath Plate Plate.Sing Ad.Door VHS Filter _root_.Topology Topology Matrix

namespace Flower

variable {L : Latch} {n : ℕ} (F : Flower L (2*n))

private theorem gift_of_fermat {K : Type} [Field K] {p : Specimen (2*n) K} (h : p.Good)
    (hp : p = fermat (2*n) K) (b : K →+* Qbar) :
    Current.Gift n h.deck b := by
  obtain ⟨x,hx,anti,hm,ha⟩ := h.fermat_class hp b
  refine ⟨x,hx,anti,?_,?_⟩
  · have T := h.Y.dRF_tracks (arch b) h.proj n
    obtain ⟨u,e⟩ := T.bijective.2 (Current.push ℂ x)
    exact ⟨u,(T.mem _).mp (e.symm ▸ hm),e⟩
  · intro g hg
    have ha' : h.Y.gact b ℚ_[2] g (Current.push ℚ_[2] x) =
        (cycl ℚ_[2] g ^ (-(n:ℤ))).val • Current.push ℚ_[2] x :=
      eventually_principal.mp (eventually_sup.mp ha).2 g hg
    have : cycl₂ g ^ n = (cycl ℚ_[2] g ^ n).val := (Units.val_pow_eq_pow_val (cycl ℚ_[2] g) n).symm
    rw [ha', this,zpow_neg,zpow_natCast,smul_smul,←Units.val_mul,mul_inv_cancel,Units.val_one,one_smul]

theorem gift (_hn : 0 < n) :
    Current.Gift n (F.deck.bc L.aux) L.K.val.toRingHom := by
  exact gift_of_fermat (F.good.bc L.aux) F.work_aux _

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Flower
