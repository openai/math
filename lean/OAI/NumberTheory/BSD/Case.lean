module

public import OAI.NumberTheory.RankCircuits.EC.Atlas

@[expose] public section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD

structure Case : Type where
  E : RankCircuits.EC.Geo
  a : ℕ
  pos : 0 < a

end OAI.NumberTheory.BSD
