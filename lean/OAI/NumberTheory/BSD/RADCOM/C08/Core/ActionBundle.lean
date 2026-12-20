module

public import OAI.NumberTheory.BSD.RADCOM.C08.Core.Action
public import OAI.NumberTheory.BSD.RADCOM.C08.Core.ChargeDist
public import OAI.NumberTheory.BSD.RADCOM.C03.Cyl.Saturation

/-!
# Core action: more API using bundle theory

Clear if fixed, code operations, rules for cylinders.
-/

set_option maxHeartbeats 60000

public section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet OAI.NumberTheory.HeckeWeil.AR

variable {W : Coh} {G : QGroup} {A B : W.C.Ob} {X Y : W.G.Cut} {f : W.G.Arr}

namespace Coh.Neutral

variable (Φ : CoreAction W G) [Φ.Basic] (h : W.Neutral A)
include h

lemma code_bot : Φ.Code A ⊥ := h.clear_bot.code Φ
lemma core_bot : Φ.Core A ⊥ := (h.code_bot Φ).core
lemma tr_bot (z) : Φ.tr A ⊥ z = ⊥ := h.clear_bot.tr Φ z

lemma code_full : Φ.Code A (W.η.ob A).full := h.clear_full.code Φ
lemma core_full : Φ.Core A (W.η.ob A).full := (h.code_full Φ).core
lemma tr_full (z) : Φ.tr A (W.η.ob A).full z = (W.η.ob A).full := h.clear_full.tr Φ z

end Coh.Neutral

namespace CoreAction
variable {Φ : CoreAction W G} [Φ.Basic]
namespace Core

lemma clear [W.Metric] (h : Φ.Core A X) (e : ∀ z, Φ.tr A X z = X) :
    W.Clear A X :=
  h.cheap.clear h.neutral <| by
    rw [funext e]
    exact tendsto_const_nhds

lemma cyl (h : Φ.Core A X) (k : Φ.Core B Y) :
    Φ.Core (A * B) (W.cyl A B X Y) :=
  (h.mul (k.neutral.core_full Φ)).sup ((h.neutral.core_full Φ).mul k)

lemma tr_cyl (h : Φ.Core A X) (k : Φ.Core B Y) (z) :
    Φ.tr (A * B) (W.cyl A B X Y) z = W.cyl A B (Φ.tr A X z) (Φ.tr B Y z) := by
  have h' := h.neutral.core_full Φ
  have k' := k.neutral.core_full Φ
  unfold Coh.cyl Ob.cross
  rw [(h.mul k').tr_sup (h'.mul k), h.tr_mul k', h'.tr_mul k,
      h.neutral.tr_full Φ, k.neutral.tr_full Φ]

end Core

namespace Code

lemma inf (h : Φ.Code A X) (k : Φ.Code A Y) : Φ.Code A (X ⊓ Y) :=
  ⟨h.core.inf k.core, h.reg.inf k.reg⟩

lemma sup (h : Φ.Code A X) (k : Φ.Code A Y) : Φ.Code A (X ⊔ Y) :=
  ⟨h.core.sup k.core, h.reg.sup k.reg⟩

lemma map (h : Φ.Code A X) (i : W.Integral A B f) (b : W.Neutral B) :
    Φ.Code B (f.map X) :=
  ⟨h.core.map i b, i.reg_map h.reg⟩

lemma comap (h : Φ.Code B Y) (i : W.Integral A B f) (a : W.Neutral A) :
    Φ.Code A (f.comap Y) :=
  ⟨h.core.comap i a, i.reg_comap h.reg⟩

lemma mul [W.Strict] (h : Φ.Code A X) (k : Φ.Code B Y) :
    Φ.Code (A * B) (X * Y) :=
  ⟨h.core.mul k.core, h.reg.mul k.reg⟩

lemma cyl [W.Strict] (h : Φ.Code A X) (k : Φ.Code B Y) :
    Φ.Code (A * B) (W.cyl A B X Y) :=
  ⟨h.core.cyl k.core, h.reg.cyl k.reg⟩

end Code
end CoreAction
end OAI.NumberTheory.BSD.RADCOM
