module

public import OAI.NumberTheory.Langlands.AG.Ideal
public import OAI.NumberTheory.Langlands.AG.DimAPI
import OAI.NumberTheory.Langlands.AG.Specializes

/-! # A touch with prescribed center -/

namespace OAI.NumberTheory.Langlands.AG

public theorem touchAPI (k : Type) [Field k] [ChartDimAPI k] : TouchAPI k where
  touch_at {X G t} hx hd {x} h := by
    have := hx.noetherian
    have := hx.quasiSober
    obtain ⟨y, -, he, z, hz, hyz⟩ := closure_bridge (hd x)
    have hy := hyz.mem_open (t.sec.isClosed_zeroSet (QC.unit_isLine _).isBundle).isOpen_compl hz
    obtain ⟨A, u, rfl, rfl⟩ := hx.specializes he
    have hu : t.val u ≠ 0 := fun e => hy ((t.point_zeroSet _ _).mpr e)
    let r := A.val (A.ι (t.val u))
    have hr : 0 < r := by
      have hne := A.ι_eq_zero.not.mpr hu
      exact (A.val_nonneg hne).lt_of_ne'
        (mt (A.val_eq_zero_iff hne).mp ((t.point_zeroSet _ _).mp h))
    let B : ValEnv k := { A with
      val := fun x => A.val x / r
      val_mul := fun h h' => by rw [A.val_mul h h', add_div]
      mem := fun h => by rw [le_div_iff₀ hr, zero_mul];exact A.mem h
    }
    exact ⟨⟨B, u, hu, div_self hr.ne'⟩, rfl⟩

end OAI.NumberTheory.Langlands.AG
