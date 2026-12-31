module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Slender
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Fleet.Square

/-!
# Narrower clearance
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard

open scoped Ac
open LatticeModifications Coat Cloud

variable [Wires.ExtensionKit.{0,0}]

variable {w v : Height}

section

variable (A : Cloud) (le : v ≤ w)

omit [Wires.ExtensionKit] in
lemma slim_seq {X Y Z : A.N} (f : Mor (A.W.aperture w X) (A.W.aperture w Y))
    (g : Mor (A.W.aperture w Y) (A.W.aperture w Z)) :
    slim A le (f ≫ₐ g) = slim A le f ≫ₐ slim A le g :=
  A.W.res_seq le (long f) (long g)

variable [QLinear A.C] {X Y : A.armor.B.N}
variable (f : Mor ((A.armor.eye w).eval X) ((A.armor.eye w).eval Y))

lemma slim_wr (Z : A.armor.B.N) :
    slim A le ((A.armor.eye w).active.wr f Z) =
      (A.armor.eye v).active.wr (slim A le f) Z := by
  obtain ⟨f,rfl⟩ : ∃ g : A.armor.B.Arr X Y, (A.armor.eye w).map g = f :=
    A.W.X_coeff_surj (long f)
  rw [← Bench.Eye.map_wr]
  erw [slim_eye, slim_eye]
  exact (A.armor.eye v).map_wr ..

lemma slim_map (g : Mor X Y) :
    slim A le ((A.armor.eye w).eval.map g) = (A.armor.eye v).eval.map g :=
  slim_eye A le _

end

namespace Fleet

variable (q : Fleet) (le : v ≤ w)
variable {g h k : PIT.Grade} {X Y Z : q.N}

lemma slimmer_then (c : q.ECar w g X Y) (d : q.ECar w h Y Z)
    (e : g + h = k) :
    q.slimmer le (c.thenTo d e) =
      (q.slimmer le c).thenTo (q.slimmer le d) e := by
  apply Car.ext
  erw [slimmer, Car.arr_mk, Car.arr_thenTo, Car.arr_thenTo, Car.act, Car.act]
  erw [slim_seq, slim_seq, slim_wr, slim_map]
  rfl

lemma slimmer_add (c d : q.ECar w g X Y) :
    q.slimmer le (c + d) = q.slimmer le c + q.slimmer le d :=
  Car.ext (q.e.W.res_add le (long c.arr) (long d.arr))

variable {a b l : q.PP}

def slimM (le : v ≤ w) (c : q.EMat w a b) : q.EMat v a b :=
  fun j k => q.slimmer le (c.at j k)

set_option backward.isDefEq.respectTransparency.types false in
lemma slimM_seq (c : q.EMat w a b) (d : q.EMat w b l) :
    q.slimM le (c.seq d) = (q.slimM le c).seq (q.slimM le d) := by
  apply Mat.ext
  intro i k
  change q.slimmer le ((c.seq d).at i k) = _
  rw [Mat.seq_at, Mat.seq_at, apply_sum_additive _ (q.slimmer_add le)]
  exact Finset.sum_congr rfl (fun _ _ => q.slimmer_then ..)

variable {q}
variable {f : q.DMat a b} {i : q.AMat a b} {c : q.EMat w a b}

lemma LiftDM.slim (p : q.LiftDM w f c) (le : v ≤ w) :
    q.LiftDM v f (q.slimM le c) :=
  fun _ _ => (p _ _).slim le

lemma LiftAM.slim (p : q.LiftAM w i c) (s : q.Slender) (le : v ≤ w) :
    q.LiftAM v i (q.slimM le c) :=
  fun _ _ => (p _ _).slim s le

lemma NearM.slim {d} (p : q.NearM w c d) (s : q.Slender) (le : v ≤ w) :
    q.NearM v (q.slimM le c) (q.slimM le d) :=
  fun _ _ => q.near_slim s le (p _ _)

lemma EchoM.slim (p : q.EchoM w f i) (s : q.Slender) (le : v ≤ w) :
    q.EchoM v f i :=
  fun _ _ => (p _ _).slim s le

lemma Square.slim {x : q.PP} {g : q.AMat b x} {h : q.AMat a l} {k}
    (p : q.Square w f g h k) (s : q.Slender) (le : v ≤ w) :
    q.Square v f g h k := by
  obtain ⟨_,_,_,_,pf,pg,ph,pk,p⟩ := p
  refine ⟨_,_,_,_,pf.slim le,pg.slim s le,ph.slim s le,pk.slim le,?_⟩
  rw [← slimM_seq, ← slimM_seq]
  exact p.slim s le

end Fleet
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard
