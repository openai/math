module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Renewal.Unipotent
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Windmill.Vary


public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Renewal

open _root_.CategoryTheory CategoryTheory Category Limits
open Probe SharedCat Parity Strict P3 Adic

variable {P : Probe.{0}} [P.Saturated] {p : ℕ} {R : ℤ → P.RAb}
  {s : Paired.Sums R} {B : ∀ n, Subobject (R n)} {d : Diff s} {x : ℝ}

/-- A deformation from a unipotent endpoint gives the price of
any nearby lattice complex, provided fined. -/
theorem variation (hp : p.Prime) (r : Rapid p B) (z : IsZero (s 0).pt)
    (v : Windmill.Vary p s d (split s B) x) (sq : ∀ n, d n ≫ d (n+1) = 0)
    {U : Jars s} (c : Close p Windmill.degree (split s B) U)
    {V : CochainComplex P.RAb ℤ} {k} (a : Fits V d U k) :
    (∀ i, Quenched p (coho V i)) ∧
    (∀ y, Clay p (coho V) y → y = altSum p U (split s B) + x) := by
  obtain ⟨t,h,eq⟩ := v.scale
  have l : Near p (split s B) v.L :=
    ⟨r.slot s, by rw [funext eq]; exact .scaled _ _ h⟩
  have n := Near.trans ((show Near p _ _ from ⟨l.left,c⟩).symm) l
  let i := fun n => (v.L n).arrow
  have m n : Mono (i n) := inferInstanceAs (Mono ((v.L n).arrow))
  have g n : imageSubobject (i n) = v.L n := by simp [i, imageSubobject_mono]

  have high : Fits v.D.sat1 d v.L i := ⟨m,g,fun n => (v.high n).symm⟩
  have slide := n.slide sq a high
  refine ⟨fun j => (slide.kill j).mpr (v.killed j), fun y C => ?_⟩

  have woven := Woven.scaled r l.close (z.of_epi (s 0).fst) t h (fun n _ => eq n)
  have low : Fits v.D.sat0 v.d₀ v.L i := ⟨m,g,fun n => (v.low n).symm⟩
  have lo := woven.clay v.sq v.mild z low hp
  have hi := slide.clay.mp C
  have e := v.cost lo.finite_tot hi.finite_tot
  have u : Annulus.ν v.D.sat0 = _ := lo.price
  have w : Annulus.ν v.D.sat1 = _ := hi.price
  rw [← e, u, w, (n.delta.trans l.symm.delta).eq]
  abel

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Renewal
