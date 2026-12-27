module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.RegImage.Vault
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Rig.Ready
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.RegImage.Root
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Thom.Focus
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Crown.API

/-!
# Passing the motion test after shrinking
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.RegImage

open Common Plate


open PathMark Thom Filter BSDSpec.RegImage Slat

variable {E : EC ℚ} {n : ℕ}

theorem Ledger.woven (L : Ledger E n) (hn : 1 ≤ n)
    {U : Cord meshQ} {i p}
    (s : (E.qp.cordOne.twist (n+1:ℕ)).SeqQ U (Cord.unit meshQ) i p)
    (mem : s.cls ∈ L.reg.range) :
    Rig.Ready E.qp (n+1:ℕ) U i p := by
  obtain ⟨x,hreg⟩ := mem
  obtain ⟨r,hr,β,B,z,le,hz,q,hq,hx⟩ := cover L.K x
  have deg : ∀ i, B.dia.deg i ≤ (2*n:ℕ) :=
    fun i => Int.ofNat_le.mpr (le i.1 i.2)
  have := integral E
  let t := routeTip (diag E r) B
  obtain ⟨c,h,⟨A⟩⟩ := (Crown.eventually_certificate (p := E.sap) (m := (n+1:ℕ)) (r := r)
    (t.coda.tag (VI.gl _ _))
    ((flag (diag E r) (B.port β z hz)).tag (VI.gl _ _))
    (by omega) (by omega) (by omega) (fun _ => rfl) (fun i => ⟨t.pos i,deg i⟩)).exists
  refine ⟨c,A.B,_,neg_ne_zero.mpr (div_ne_zero hq (factor_ne_zero n)),
    ready_of_certificate c.a c.smooth (k := r-(n+1)) (m := n+1)
      (routeTip (down h r) B) (flag _ (B.port β z hz)) A
      (by omega) (by omega) deg (pool_paths E c) (pool_le E c h) s
      (((Dia.ofHom c.ι).cordBQPiece 1 1 (add_zero _)).twist _) _ ?_⟩
  change (q / factor n) • localize c (n+1) s.cls = _
  rw [← hreg, div_eq_inv_mul, mul_smul,← map_smul,← map_smul L.reg,
    L.compute h r β B z hz (q • x) hx,
    inv_smul_smul₀ (factor_ne_zero n)]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.RegImage
