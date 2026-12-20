module
public import OAI.NumberTheory.BSD.RADCOM.Pencil.SoundAPI
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Defs
import OAI.NumberTheory.BSD.RADCOM.Pencil.Product
import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Bundle
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Mul

/-!
# Products of Fine/Sound pencils

Convenience wrappers. `Fine.prod` in the biexact case;
`Sound.prod_bundle` for bundles. For generality use `Ready.fine`.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Pen
open Sheet
variable {T : OAI.NumberTheory.BSD.RADCOM.Tower} {C : Sheet}
variable [C.Linear KB] [C.Tensor]
variable {F G : Pen T C} {P Q R : C.Ob → Prop}

section
variable [T.Laws] [Laws] [C.Reg] [C.Compatible KB]

lemma Ready.fine (h : F.Ready G) (hf : F.Fine) (hg : G.Fine) : (F.prod G).Fine :=
  ⟨h.ex hf.ex hg.ex, h.linear, h.product.nonempty hf.nonempty hg.nonempty⟩

lemma Ready.sound (h : F.Ready G) (hf : F.Sound P) (hg : G.Sound Q)
    (hr : KClosed R) (hm : ∀ ⦃X Y⦄, P X → Q Y → R (X*Y)) :
    (F.prod G).Sound R :=
  (h.fine hf.fine hg.fine).sound (h.all_mul hr hf.all hg.all hm)

end

namespace Fine

variable [C.Biexact] (hf : F.Fine) (hg : G.Fine) (hd : Disjoint F.supp G.supp)
include hf hg hd

lemma ready : F.Ready G :=
  .of_biexact hd hf.lex hg.lex hf.linear hg.linear

variable [T.Laws] [Laws] [C.Reg] [C.Compatible KB]

lemma prod : (F.prod G).Fine := (hf.ready hg hd).fine hf hg

lemma product : (F.prod G).Product F G := (hf.ready hg hd).product

end Fine

section Bundle
variable {W : Coh} [W.C.Linear KB] {F G : Pen T W.C}

lemma Sound.ready_bundle (hf : F.Sound W.Bundle) (hg : G.Sound W.Bundle)
    (hd : Disjoint F.supp G.supp) : F.Ready G :=
  .of_flat hd hf.lex hg.lex hf.linear hg.linear
    (fun _ hu => (hf.all hu).flat) (fun _ hu => (hg.all hu).flat)

lemma Sound.ready_bundle_left (hf : F.Sound W.Bundle) (hg : G.Fine)
    (hd : Disjoint F.supp G.supp) : F.Ready G :=
  .of_flat_left hd hf.ex hg.lex hf.linear hg.linear (fun _ hu => (hf.all hu).flat)

lemma Fine.ready_bundle_right (hf : F.Fine) (hg : G.Sound W.Bundle)
    (hd : Disjoint F.supp G.supp) : F.Ready G :=
  .of_flat_right hd hf.lex hg.ex hf.linear hg.linear (fun _ hu => (hg.all hu).flat)

namespace Sound
variable [W.C.Compatible KB]

lemma tensR_bundle (hf : F.Sound W.Bundle) {X} (hx : W.Bundle X) :
    (F.tensR X).Sound W.Bundle :=
  hf.tensR hx.flat (fun _ ha => ha.mul hx)

lemma tensL_bundle (hf : F.Sound W.Bundle) {X} (hx : W.Bundle X) :
    (F.tensL X).Sound W.Bundle :=
  hf.tensL hx.flat (fun _ ha => hx.mul ha)

variable [T.Laws] [Laws]

lemma prod_bundle (hf : F.Sound W.Bundle) (hg : G.Sound W.Bundle)
    (hd : Disjoint F.supp G.supp) : (F.prod G).Sound W.Bundle :=
  (hf.ready_bundle hg hd).sound hf hg (bundle_kClosed W) (fun _ _ hx hy => hx.mul hy)

lemma product_bundle (hf : F.Sound W.Bundle) (hg : G.Sound W.Bundle)
    (hd : Disjoint F.supp G.supp) : (F.prod G).Product F G :=
  (hf.ready_bundle hg hd).product

end Sound

end Bundle
end OAI.NumberTheory.BSD.RADCOM.Pen
