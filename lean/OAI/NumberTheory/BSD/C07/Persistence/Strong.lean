module

public import OAI.NumberTheory.BSD.C07.Persistence.Red
public import OAI.NumberTheory.BSD.C04.RF.Strong

/-!
# From strong links to weak
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.PlaceEnv.Map

open ShaFiniteness Stage

variable {A A' : AC} [A.Tensor] [A'.Tensor] {pr : Set Nat.Primes} [SlotAPI]
variable {V : PlaceEnv A pr} {V' : PlaceEnv A' pr}
variable (M : V.Map V') {X Y : RDiag A pr} {x y : RDiag A' pr}

@[implicit_reducible]
def rlink (l : M.F.DLink X x) (hX : X.Pre V) (hx : x.Pre V') : M.RLink X x where
  slot B w := M.weak (l.slot B w)
  res h w := (l.rel_res h w).fiber
  srad B p _ _ h := (l.rel_srad B p h).fiber
  cross p _ _ _ h w := by
    rw [red_weak, red_weak]
    exact l.rel_cross (M.place p).bare hx (hX.hasCross p h) w

theorem rlink_rel {l : M.F.DLink X x} {m : M.F.DLink Y y}
    {hX : X.Pre V} {hx : x.Pre V'} {hY : Y.Pre V} {hy : y.Pre V'}
    {f : X ⟶ᴰ Y} {g : x ⟶ᴰ y} (h : l.relHom m f g) :
    (M.rlink l hX hx).Rel (M.rlink m hY hy) f g :=
  fun B w => (h (.slot B w)).fiber

end OAI.NumberTheory.BSD.PlaceEnv.Map
