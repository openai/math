module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.AddAPI
import OAI.ArithmeticGeometry.Langlands.Viaduct.Stripe
import OAI.ArithmeticGeometry.Langlands.Viaduct.Pad.Padding

public section

namespace OAI.ArithmeticGeometry.Langlands.Viaduct

open NumberTheory.Langlands

variable {W : Ac.{0}} [Tensor W] {B H : WireSys W} [B.Independent] [H.Complete]
  [H.Independent] {i : B.Emb H}

theorem additive_of_sums [B.Attained] [B.HasTransverse] (hs : Sums i) : Additive i :=
  Stripe.close hs

theorem Additive.laminates [B.Complete] (h : Additive i) : Laminates i :=
  Pad.close h

end OAI.ArithmeticGeometry.Langlands.Viaduct
