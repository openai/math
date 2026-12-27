module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Drape
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Germ.Certificate

/-!
# The input on the spare

`SeedTicket`: a visible reel (extension into actual wire), that
reproduces and retains at eventual sensors, and is readable (`Can`)
when tested through a longer marker. In particular no requirement of
a rig on the spare wire.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.P4.Germ
open P2 Log SharedCat

variable {R : Realization} [R.World]
    {M : ModelPlan} {n : ℕ∞} {C : Catalog R M n}
    {α : Type} {b : Budget α}
    {B : α × ℕ → AxBlock ℝ Unit} {w : α × ℕ → Wrd Unit}

structure SeedTicket (S : Drapery R) (p : Boot C b.bump B w)
    (d : Baton w) (x : OTb b.bump Unit) (s m l : Cut (Ctrl b.bump.u ℝ)) where
  sm : s ≤ m
  ml : m ≤ l
  reel : Pin R B w x m ⟶ Wire R B w x
  comm : reel ≫ d.onWire R B x = d.onPin R B x m ≫ reel
  ret : S.Close (read R B w x m ≫ reel) (𝟙 _)
  short : S.Close (reel ≫ read R B w x s) (snip R B w x sm)
  can : S.Can (p.rig x m) (p.rig x l) (reel ≫ read R B w x l)

def Cert.ticket {p : Boot C b.bump B w} {d x s m l} (c : Cert p d x s m l) :
    SeedTicket (.ordinary R) p d x s m l where
  sm := c.sm
  ml := c.ml
  reel := c.r
  comm := c.comm
  ret := by rw [c.ret]; exact fun _ => Filter.Eventually.of_forall fun _ => rfl
  short := by rw [c.short]; exact fun _ => Filter.Eventually.of_forall fun _ => rfl
  can := c.lift_r.comp c.lift_long

end BSD.P4.Germ

end OAI.NumberTheory.BirchSwinnertonDyer
