module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Breeze
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Site
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Breeze.Forecast
import OAI.NumberTheory.Langlands.RankQuotClosure

/-!
# Breeze boost (closure)
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal

public theorem BreezeKit.proved : BreezeKit := by
  constructor
  intro _ _ _ _ K _ S B M G H _ _ P Q g h r inc b hb
  have harps {d} (hd : 0 < d) : Nonempty (b.StringData inc hd) := by
    obtain ⟨D,⟨u⟩⟩ := b.exists_ul hd
    obtain ⟨σ,e,a,c⟩ := hb.specializes hd u
    exact ⟨D,u,σ,e,a,c⟩
  let k : b.Harp inc := fun hd => (harps hd).some
  refine ⟨_, Breeze.forecast g h k ?_ hb⟩
  intro d hd X p q
  rw [(k hd).read,(k hd).read,b.dif_eq (k hd).u,mul_div_cancel_right₀ _ hd.ne']

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal
