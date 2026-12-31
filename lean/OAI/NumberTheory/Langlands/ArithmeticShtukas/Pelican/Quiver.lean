module

import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Fire
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican.Bandolier

/-! Transition of a sensor along joint tester arrows -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican

set_option backward.isDefEq.lazyProjDelta false

open _root_.CategoryTheory DG LatticeModifications Supply PIT Emission Shuttle Galley Podium

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {S : Store} {r : S.Routes}
    {a o : Room K r} {e : Podium.Link a o} {M : Type}

variable {F G H : Face}

variable {g : SSP.Gate a.br.W o.br.W} {u : Arc e g}
    {s : ℕ → ℕ} {d : ℕ} {x y : Panel} [GeneralizedBooleanAlgebra M]

variable {c : Course M s d x y} {p : Camp c a}

open Probe DG.Brand
open scoped Fuel
variable [Db.Law]

variable [Fuel] [S.Pulls] [a.U.CI] [o.U.CI]
variable {δ : ℝ} {t : Tour c u}


open Dace Filter Brine
open scoped Ac


omit [Fuel] [S.Pulls] [a.U.CI] in
private lemma discrete {A B : a.br.C.Obj} {f g}
    {r : Spot f A} {s : Spot g B} (p : r.Clear) (q : s.Clear) :
    a.br.C.NoNeg A B := by
  exact (Cuts.noNeg_heart (Db.price a.br.E).toCuts
      (Db.unit _ _) (Db.unit _ _)).of_iso
    (@asIso _ _ _ _ _ p.iso) (@asIso _ _ _ _ _ q.iso)

namespace Camp.Belt

variable (b : p.Belt)

abbrev Priceable (c : Course M s d x y) (θ : JointTest a (x.twin y)) :=
  ∀ v : c.D.Index a, (x.twin y).face.White (Dace.price θ (decode v))

omit [Fuel] [S.Pulls] [a.U.CI] in
lemma covers (i m n) : Priceable c (b.test i m n) := by
  intro v
  obtain ⟨⟨u,p⟩⟩ := Address.nonempty c.D.d v
  exact (b.wide i m n ⟨u,p⟩).1

abbrev herald := b.tab.1.sensor



variable {θ η : JointTest a (x.twin y)}

abbrev score (τ : Tape a.bow.M θ.val.box η.val.box)
    (v : JointCell a (x.twin y)) : Tape a.bow.M (Dace.box θ v) (Dace.box η v) :=
  τ.wl _

omit [Db.Law] [Fuel] [S.Pulls] [a.U.CI] in
private lemma flip (τ : Tape a.bow.M θ.val.box η.val.box)
    (k : τ.Uses a.U (fun _ => (joint r).regionTest))
    {v w : JointCell a (x.twin y)}
    (f : a.bow.Arrow _ _ v w) :
    ∀ᶠ i in a.U.f,
      (Dace.tape θ f).fire i ≫ₐ (score τ w).fire i =
        (score τ v).fire i ≫ₐ (Dace.tape η f).fire i := by
  have h : f.shoot.tape.Uses a.U (fun _ => (joint r).regionSeed) :=
    f.legal.supports.mono fun _ p _ _ => p
  have q :
      ((Dace.tape θ f).seq (score τ w)).Same a.U ((score τ v).seq (Dace.tape η f)) :=
    (h.wl _).interchange k (.of_forall fun _ => (joint_valid r).region_disjoint)
  refine Eventually.mono q fun i e => ?_
  unfold Tape.fire
  rw [← Machine.fire_seq, ← Machine.fire_seq]
  exact congrArg (a.bow.M.fire i) e


lemma step (f : Priceable c θ) (g : Priceable c η)
    (τ : Tape a.bow.M θ.val.box η.val.box)
    (k : τ.Uses a.U (fun _ => (joint r).regionTest)) :
    ∃ t : (b.herald θ).lens.h ⟶ (b.herald η).lens.h,
      ∀ v : c.D.Index a,
        ((b.herald θ).spot (decode v)).Seen ((b.herald η).spot (decode v))
          (t.app ((cabinet a x.F y.F).point v)) (score τ (decode v)).fire := by
  have h := b.tab.2.good θ
  have j := b.tab.2.good η
  have l v := h.clear _ (f v)
  have r v := j.clear _ (g v)
  choose u p using fun v => Spot.lift (l v) (r v) (score τ (decode v)).fire
  obtain ⟨t,a⟩ := b.good.surplus.pass a.br.good.complete.direct
    (h.bounded (mem_mid _)) (j.bounded (mem_mid _))
    (fun v w => discrete (l v) (r w)) u (by
      intro v w e
      exact ((h.arrow e (f v) (f w)).seq (p w)).eq ((p v).seq (j.arrow e (g v) (g w)))
        (flip τ k e) (l v))
  refine ⟨t,fun v => ?_⟩
  rw [a]
  exact p v


theorem step_edge {i j : c.D.Input a}
    (f : a.bow.Arrow _ _ (decode i) (decode j)) (m n) :
    ∃ t : (b.lens i m n).h ⟶ (b.lens j m n).h,
      ∀ v : c.D.Addressing a,
        (b.hit i m n v).Seen (b.hit j m n v) (t.app (c.D.part v.tag))
          ((p.tusk.testTape f (c.xline m) (c.yline n)).wl (p.tusk.stamped v.1)).fire :=
  let ⟨t,h⟩ := b.step (b.covers i m n) (b.covers j m n) _
    (p.tusk.testTape_uses f (c.xline m) (c.yline n))
  ⟨t,fun v => h v.tag.1⟩

theorem step_tick (i : c.D.Input a) {m m'} (f : c.xline m ⟶ c.xline m') (n) :
    ∃ t : (b.lens i m n).h ⟶ (b.lens i m' n).h,
      ∀ v : c.D.Addressing a,
        (b.hit i m n v).Seen (b.hit i m' n v) (t.app (c.D.part v.tag))
          ((p.tusk.testTick (decode i) f (c.yline n)).wl (p.tusk.stamped v.1)).fire :=
  let ⟨t,h⟩ := b.step (b.covers i m n) (b.covers i m' n) _
    (p.tusk.testTick_uses (decode i) b.tusk.x.passive f (c.yline n))
  ⟨t,fun v => h v.tag.1⟩

end Camp.Belt
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican
