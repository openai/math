module
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Fleet.Boathouse
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Fleet.Square

/-!
# Passage in singleton packets

Make a receipt (two clearance squares) from an annual trade.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Fleet
open Filter LatticeModifications PIT Cloud
open scoped Ac

variable [Wires.ExtensionKit.{0,0}] (q : Fleet) (w : Height)

abbrev AFee (g : PIT.Grade) := q.ACar g (tUnit _) (tUnit _)
abbrev tray (x : PIT.Grade) : q.PP := .atom x (tUnit _)

open Classical in
def note (x y : PIT.Grade) {g} (u : q.Money g) : q.AFee (y-x) :=
  fun i => if e : g = y - x then (q.banknote u i).regrade e else 0

abbrev Post (x y x' y' : PIT.Grade)
    (f : q.DFee (y-x)) (r : q.AFee (y'-y)) (l : q.AFee (x'-x)) (g : q.DFee (y'-x')) :=
  q.Square w (a := q.tray x) (b := q.tray y) (c := q.tray x') (d := q.tray y')
    (fun _ _ => f) (fun i _ _ => r i) (fun i _ _ => l i) (fun _ _ => g)

def dot (x : PIT.Grade) : q.DFee (x-x) :=
  Ent.id _ _ ⟨x,tUnit _⟩

def point (x : PIT.Grade) : q.EFee w (x-x) :=
  Ent.id _ _ ⟨x,(q.endpt (tUnit _))⟩

variable {q w} {x y x' y' : PIT.Grade}

omit [Wires.ExtensionKit] in
private lemma plus (x y z : PIT.Grade) : (y - x) + (z - y) = z - x :=
  (add_comm ..).trans (sub_add_sub_cancel ..)

private lemma pack
    {f : q.DFee (y-x)} {r : q.AFee (y'-y)} {l : q.AFee (x'-x)} {g : q.DFee (y'-x')}
    {F R L G}
    (a : q.LiftD w f F) (b : q.LiftA w r R) (c : q.LiftA w l L) (d : q.LiftD w g G)
    (e : F.thenTo R (plus x y y') = L.thenTo G (plus x x' y')) :
    q.Post w x y x' y' f r l g := by
  refine ⟨fun _ _ => F, fun _ _ => R, fun _ _ => L, fun _ _ => G,
    fun _ _ => a, fun _ _ => b, fun _ _ => c, fun _ _ => d, ?_⟩
  suffices ∀ (u : q.EMat w (q.tray x) (q.tray y')) v, u = v → q.NearM w u v by
    apply this; apply Mat.ext; intro i j
    erw [Mat.seq_at, Mat.seq_at]
    exact Finset.sum_congr rfl (fun _ _ => e)
  rintro _ _ rfl
  exact q.nearM_refl _ _ _ _

private lemma cent : q.LiftD w (q.dot x) (q.point w x) :=
  (q.liftD_pure w (q.seesD_id w _)).regrade (sub_self x).symm

private lemma point_to (u : q.EFee w (y-x)) :
    (q.point w x).thenTo u (plus x x y) = u :=
  Ent.id_seq (x := ⟨_,_⟩) (y := ⟨_,_⟩) u

private lemma mark {T} {u : q.Money T} {a}
    (h : q.LiftA w (q.banknote u) a) (e : T = y-x) :
    q.LiftA w (q.note x y u) (a.regrade e) := by
  rw [show q.note x y u = _ from funext fun _ => dite_eq_left e]
  exact h.regrade e

lemma receipt
    (d : y-x = y'-x') {z T U V : PIT.Grade}
    (left : T = x'-x) (right : T = y'-y)
    (via : U = x'-z) (top : V = y'-z)
    (trades : q.Trades w) (p : q.Buoy w) (lamp : Furnished p.lamp)
    {r : q.I → q.a.S.Region} (bank : q.d.S.Bank (q.U.cls r))
    {f : q.DFee (y-x)}
    (ink : (q.ink w).Legal f)
    (support : q.D.B.s.Supports (q.U.cls r) f.arr) :
    ∃ (e : q.Money T) (u : q.Money U) (v : q.Money V),
      p.affords e 0 ∧ p.affords u (p.ask U V) ∧
      (∀ᶠ i in q.U.f,
        q.A.B.s.Supports (r i) (e i) ∧
        q.A.B.s.Supports (r i) (u i) ∧
        q.A.B.s.Supports (r i) (v i)) ∧
      q.Post w x y x' y' f (q.note y y' e) (q.note x x' e) (f.regrade d) ∧
      q.Post w z z x' y' (q.dot z) (q.note z y' v) (q.note z x' u) (f.regrade d) := by
  have step : U + (y-x) = V := by rw [via,top,d]; exact plus ..
  obtain ⟨e,u,v,cheap,fit,held,β,ε,a,b,F,E,A,B,comm,seq⟩ :=
    trades p lamp r bank T U _ V step f ink support
  refine ⟨e,u,v,cheap,fit,held,?_,?_⟩
  · refine pack F (mark E right) (mark E left) (F.regrade d) ?_
    rw [Car.thenTo_regrade, Car.regrade_thenTo, Car.thenTo_regrade]
    have i : y - x + T = y'-x := by rw [right]; exact plus ..
    simpa only [Car.thenTo_change] using congrArg (fun g => g.regrade i) comm
  · refine pack cent (mark B top) (mark A via) (F.regrade d) ?_
    rw [point_to, Car.regrade_thenTo, Car.thenTo_regrade, ← seq, Car.thenTo_change]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Fleet
