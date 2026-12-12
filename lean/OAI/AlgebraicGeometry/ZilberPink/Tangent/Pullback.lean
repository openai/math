module

public import OAI.AlgebraicGeometry.ZilberPink.Tangent.Paths

/-!
Tangential pullback of a ArithmeticSystem.
Cf. `ArithmeticSystem.pull`.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Tangent
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.PeriodBounds OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems
open scoped unitInterval

structure PathPullback (D U : Hall) (E : Edge D.A U.A) where
  lift : C(D.Mark,U.Mark)
  ray : D.Mark → Ray E.A
  family : E.Family ray
  runs (s) : E.Runs (ray s) (D.loc s).toRingHom (U.loc (lift s)).toRingHom
  steady {s t} (e : D.loc s = D.loc t) : ray s = ray t

variable {D U : Hall} {E : Edge D.A U.A}

lemma Edge.up_hall_sail [Current] (E : Edge D.A U.A) {x y : D.Pt} {u v : U.Pt}
    {a b : Ray E.A}
    (h : E.Runs a x.toRingHom u.toRingHom)
    (k : E.Runs b y.toRingHom v.toRingHom)
    (p : Path x y) (q : Path u v)
    (r : I → Ray E.A) (h0 : r 0 = a) (h1 : r 1 = b)
    (runs : ∀ i, E.Runs (r i) (p i).toRingHom (q i).toRingHom)
    (fam : E.Family r) :
    E.up h k (D.sail ⟦p⟧) = U.sail ⟦q⟧ := by
  rw [← sail_forget, ← sail_forget]
  exact E.up_sail h k _ _ r h0 h1 runs fam

lemma Edge.up_dock [Current] (E : Edge D.A U.A) {x y : D.Pt} {u v : U.Pt}
    {a b : Ray E.A}
    (h : E.Runs a x.toRingHom u.toRingHom) (k : E.Runs b y.toRingHom v.toRingHom)
    (e : x = y) (d : u = v) (he : a = b) :
    E.up h k (D.dock e) = U.dock d := by
  subst y v b
  rw [Hall.dock_rfl, Hall.dock_rfl]; exact E.up_refl h

namespace PathPullback
variable (F : PathPullback D U E)

lemma overlaps {s t} (e : D.loc s = D.loc t) : U.loc (F.lift s) = U.loc (F.lift t) := by
  have h : (U.loc (F.lift s)).toRingHom = (U.loc (F.lift t)).toRingHom := by
    let := E.loc.toAlgebra
    have : IsLocalization.Away E.t U.A := E.away
    apply IsLocalization.ringHom_ext (Submonoid.powers E.t)
    exact (F.runs s).finish.symm.trans (by rw [F.steady e]; exact (F.runs t).finish)
  have := DFunLike.congr_fun h
  exact Sol.ext this

variable [Current]

def up (s t) (p : D.Route (D.loc s) (D.loc t)) :
    U.Route (U.loc (F.lift s)) (U.loc (F.lift t)) :=
  E.up (F.runs s) (F.runs t) p

lemma up_dock {s t} (e : D.loc s = D.loc t) :
    F.up s t (D.dock e) = U.dock (F.overlaps e) :=
  E.up_dock (F.runs s) (F.runs t) e (F.overlaps e) (F.steady e)

lemma up_sail {s t} (p : Path.Homotopic.Quotient s t) :
    F.up s t (D.sail (p.map D.loc)) =
      U.sail ((p.map F.lift).map U.loc) := by
  induction p with
  | mk p =>
    exact E.up_hall_sail (F.runs s) (F.runs t)
      (p.map D.loc.continuous)
      ((p.map F.lift.continuous).map U.loc.continuous)
      (fun i => F.ray (p i))
      (by rw [p.source]) (by rw [p.target])
      (fun i => F.runs (p i))
      (F.family.comp p.continuous)

lemma up_trans (s t u) (p : D.Route (D.loc s) (D.loc t)) (q : D.Route (D.loc t) (D.loc u)) :
    F.up s u (p.trans q) = (F.up s t p).trans (F.up t u q) :=
  E.up_trans (F.runs s) (F.runs t) (F.runs u) p q

variable {p : ℕ} [Fact p.Prime] {n : Type} [DecidableEq n] [Fintype n]

def pull (V : ArithmeticSystem p U n) : ArithmeticSystem p D n where
  tr s t r := V.tr _ _ (F.up s t r)
  shift _ _ e := V.shift _ _ (F.overlaps e)
  continuous_tr s t := (V.continuous_tr _ _).comp (E.continuous_up (F.runs s) (F.runs t))
  tr_trans s t u r r' := by rw [F.up_trans s t u,V.tr_trans]
  tr_sail s t q := by rw [F.up_sail,V.tr_sail]
  tr_dock s t e := by rw [F.up_dock,V.tr_dock]

lemma pull_tr (V : ArithmeticSystem p U n) (s t r) :
    (F.pull V).tr s t r = V.tr _ _ (F.up s t r) := rfl

lemma pull_shift (V : ArithmeticSystem p U n) (s t e) :
    (F.pull V).shift s t e = V.shift _ _ (F.overlaps e) := rfl

lemma integral_pull {V : ArithmeticSystem p U n} (h : V.Integral) :
    (F.pull V).Integral :=
  fun s t r => h _ _ (F.up s t r)

lemma bettiIntegral_pull {V : ArithmeticSystem p U n} (h : V.BettiIntegral) :
    (F.pull V).BettiIntegral :=
  fun _ _ e => h _ _ (F.overlaps e)

end PathPullback
end OAI.AlgebraicGeometry.ZilberPink.Tangent
