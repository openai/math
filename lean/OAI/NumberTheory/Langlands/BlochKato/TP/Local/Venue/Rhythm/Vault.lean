module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Venue.Rhythm.Hall

/-!
# Vault evaluation as an action by DC endomorphisms
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local.Venue

open Studio DC BKF

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
  {R₀ : Type} [Ring R₀]
  {p : ℕ} [Fact p.Prime] {W : Warp R₀ (Paint K)}
  {V : Venue p W}

namespace Rhythm

variable (g : V.Rhythm)


open R.Arcade.Band

private lemma loop_dc (h : ∀ X : DC R₀, AddMonoid.End X)
    (hh : ∀ {X Y} (f : X ⟶d Y) z, h Y (f.f z) = f.f (h X z)) :
    g.Loop (fun i => h i.obj) where
  natural hf z := by
    cases hf with
    | move _ _ _ k => exact (hh k.map z).symm
    | down _ _ le => exact (hh ((W.slot ..).down le) z).symm
  move i a z := hh _ _

private def actScalar (r : R₀) (X : DC R₀) : AddMonoid.End X :=
  ⟨⟨fun z => r • z, smul_zero r⟩, smul_add r⟩

variable {I J : Gap p}

private lemma act_dc (h : ∀ X : DC R₀, AddMonoid.End X)
    (hh : ∀ {X Y} (f : X ⟶d Y) z, h Y (f.f z) = f.f (h X z))
    (i : V.Box) (a : g.vault I J) (z : i.obj) :
    h i.obj (a.act i z) = a.act i (h i.obj z) :=
  a.natural (Edge.loop (g.loop_dc h hh) i) z

private def evDC (i : V.Box) (a : g.vault I J) : End i.obj where
  f := { a.act i with
    map_smul' := fun r z =>
      (g.act_dc (actScalar r) (fun f _ => (map_smul f.f ..).symm) i a z).symm }
  d_f := g.act_dc (fun X => X.d.toAddMonoidHom) Hom.d_f i a
  p_f n := g.act_dc (fun X => (X.p n).toAddMonoidHom) (fun f => f.p_f n) i a

variable (I J) in
def pay (i : V.Box) : g.vault I J →ₙ+* End i.obj where
  toFun := g.evDC i
  map_zero' := Hom.ext_apply (Bank.zero_act (P:=g.band I J) i)
  map_add' a b := Hom.ext_apply (Bank.add_act a b i)
  map_mul' a b := Hom.ext_apply (Bank.mul_act a b i)

lemma pay_act (i : V.Box) (a : g.vault I J) (z : i.obj) :
    (g.pay I J i a).f z = a.act i z := by rfl

lemma pay_natural {i j : V.Box} {f : i.obj →+ j.obj} (hf : V.Straight f)
    (a : g.vault I J) (z : i.obj) :
    f ((g.pay I J i a).f z) = (g.pay I J j a).f (f z) :=
  a.natural (Edge.step hf) z

lemma pay_comm (i : V.Box) (a : g.vault I J) (b : Duet p) :
    Commute (g.pay I J i a) (g.run i b) :=
  Hom.ext_apply fun z => (a.natural (Edge.loop (g.stride_loop b) i) z).symm

variable (I J)

lemma pay_deposit (i : V.Box) (a) :
    g.pay I J i (g.deposit I J a) = g.run i (Duet.gap I J * a) :=
  Hom.ext_apply (g.deposit_act I J a i)

lemma pay_one (i : V.Box) :
    g.pay I J i 1 = g.run i (Duet.gap I J) := by
  rw [← map_one (g.deposit I J), pay_deposit, mul_one]

variable {I J}

lemma pay_dep_mul (i : V.Box) (a) (b : g.vault I J) :
    g.pay I J i (g.deposit I J a * b) = g.run i a * g.pay I J i b := by
  rw [map_mul, pay_deposit, mul_comm (Duet.gap ..), map_mul, mul_assoc,
    ← pay_one, ← map_mul, one_mul]

lemma pay_mul_dep (i : V.Box) (a : g.vault I J) (b) :
    g.pay I J i (a * g.deposit I J b) = g.pay I J i a * g.run i b := by
  rw [map_mul, pay_deposit, map_mul, ← mul_assoc,
    ← pay_one, ← map_mul, mul_one]

lemma pay_ext {a b : g.vault I J}
    (h : ∀ i, g.pay I J i a = g.pay I J i b) :
    a = b := Bank.ext fun i z => DFunLike.congr_fun (congrArg Hom.f (h i)) z

end Rhythm
end OAI.NumberTheory.Langlands.BlochKato.TP.Local.Venue
