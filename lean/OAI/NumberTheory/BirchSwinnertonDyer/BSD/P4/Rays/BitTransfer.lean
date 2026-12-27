module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Glow
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rays.Kbit
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Width

/-!
# Pressure through the split sequence

On local Laurent terms use pressure and bias depth labels.
The same arithmetic estimate passes through all three terms,
using the actual Laurent sequence models and their support.
Then obtain the digit weights on all terms.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rays

open _root_.CategoryTheory CategoryTheory _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Depth P3.Vol Log Wide OpenPort

local notation "Places" => Place ℚ
local notation "∞ₚ" => (Place.infinite () : Places)

variable {P : Probe} [P.Saturated] {W : Lat P}
  {I : Type} {u v h : I → ℝ} {p : I → Places}
  {A B : I → Ocean W} {f : ∀ i, A i ⟶ B i}

namespace Pressure

lemma slipsL (k : Pressure u v h f) (hh : Moderate u h)
    (hp : Moderate u (fun i => (p i).sizeR)) :
    Slips W.tameA u v 0 (fun i => ⌈h i⌉) (fun i => ((f i).localMap (p i)).mat) := by
  obtain ⟨_,g⟩ := k
  exact (g.shift hp).slips g.nonneg (.const _ (↑(0:ℤ) : ℝ)) hh.ceil
    (fun i => by simpa using Int.le_ceil (h i))

lemma kbitL (k : Pressure u v h f) (hh : Moderate u h)
    (hp : Moderate u (fun i => (p i).sizeR)) :
    Kbit u v h (fun i => (litLMap (p i) (f i)).mat) :=
  (k.slipsL hh hp).lights W.visibleA hh

variable {s : I → Finset Places} {a b : I → Pole Places}
    (k : Pressure u v h f) (hh : Moderate u h)
    (ms : SmallSet Place.sizeR u s) (ha : PoleCtrl v a) (hb : PoleCtrl v b)
    (hs : ∀ i, ∞ₚ ∈ s i)
    (hx : Glow u v A) (hy : Glow u v B)

include k hh ms

lemma slipsLocals :
    Slips W.tameA u v 0 (fun i => ⌈h i⌉) (fun i => ((f i).locals (s i)).mat) := by
  let π : (Σ i, ↥(s i)) → I := Sigma.fst
  exact Slips.blocks (f := fun i x => ((f i).localMap (x : s i)).mat)
    (by simpa using ms.card)
    ((k.reindex π).slipsL (hh.comp π) ((ms.comp π).mem (fun j => j.2.property)))

lemma kbitLocals :
    Kbit u v h (fun i => ((lit W).map ((f i).locals (s i))).mat) :=
  (k.slipsLocals hh ms).lights W.visibleA hh

include ha hb hx hy

lemma slipsEnds :
    Slips W.tameA u v 0 (fun i => ⌈h i⌉)
      (fun i => ((f i).actΓ (s i) (a i) (b i) (hs i)).mat) ∧
    Slips W.tameA u v 0 (fun i => ⌈h i⌉)
      (fun i => ((f i).actY (s i) (a i) (b i) (hs i)).mat) :=
  let l := k.slipsLocals hh ms
  let x := hx.model ms ha hs
  let y := hy.model ms hb hs
  let xm i := (A i).model (s i) (a i) (hs i)
  let ym i := (B i).model (s i) (b i) (hs i)
  let rx := Laurent.expLin_radius hx.ceil hx.floor s ha
  let ry := Laurent.expLin_radius hy.ceil hy.floor s hb
  ⟨(Slips.of_drop x.incl rx (fun i => (xm i).incl_drop) (.const ..)).comp
    (l.comp (.of_drop y.ret ry (fun i => (ym i).ret_drop) hh.ceil) hx.poly) hx.poly,
   (Slips.of_drop x.sec rx (fun i => (xm i).sec_drop) (.const ..)).comp
    (l.comp (.of_drop y.proj ry (fun i => (ym i).proj_drop) hh.ceil) hx.poly) hx.poly⟩

lemma kbitEnds :
    Kbit u v h (fun i => ((lit W).map ((f i).actΓ (s i) (a i) (b i) (hs i))).mat) ∧
    Kbit u v h (fun i => (litYMap (s i) (a i) (b i) (hs i) (f i)).mat) :=
  let ⟨l,r⟩ := k.slipsEnds hh ms ha hb hs hx hy
  ⟨l.lights W.visibleA hh, r.lights W.visibleA hh⟩

end Pressure

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rays
