module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Book
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Squeeze

/-!
# Book parameters

We take the squeeze used in design to be the one in the binding
analysis. A size condition on the design is also recorded.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo

set_option autoImplicit false

public section
noncomputable section

class GaugeBook [Book] : Prop where
  squeeze (k : ℕ) : (Book.plan k).g = Wave.Mem.squeeze

variable [Request] [Design] [Book]

class BookSized : Prop where
  count : book.n ≤ c 10

theorem total_pos : 0 < book.total :=
  Finset.sum_pos (fun i _ => book_good.m_pos i) Finset.univ_nonempty

theorem factor_pos : 0 < book.factor :=
  div_pos (one_div_pos.mpr (Nat.cast_pos.mpr (c_pos (by decide)))) total_pos

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo
