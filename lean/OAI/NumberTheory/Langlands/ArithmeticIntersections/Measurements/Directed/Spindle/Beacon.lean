module
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Sea.World
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LocalSingularAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PlaceBridge.Zoom
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle.Bell
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.ScrollAPI
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.EvalAverage
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.StateValue

/-! Sea views. LMaps convergence of singCall from cost images.
Thus given also a flagged scaling operation on evals intertwining calls, we get the flat-rack scan property Rings for observations read out at each old eval. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle
open scoped Ac
open Arith Filter

variable {I : Type} {U : UFrame I} {R : I → Arith} {S : Arith} {p : Passage U R S}
  {v : ∀ i, (R i).Place} {w : S.Place}
  {A B : ∀ i, (R i).Bundle} {X Y : S.Bundle}
  {a : Bridge p A X} {b : Bridge p B Y}

private theorem image_len {T : Arith} {u : T.Place} (e : u.Eval)
    {X Y : u.Tors} (f : Mor X Y) :
    e.length.rk f = e.len (u.forget.map f).range.obj := by
  have g : u.forget.Exact := u.torsSub.incl_exact
  rw [← g.sub_range]
  exact e.isState.iso (g.leftExact.objComp_isIso f.range).iso

theorem cost_image {T : Arith} [LocalSingAPI T] {u : T.Place} [u.Central]
    (e : u.Eval) {X Y : T.Bundle} {f : u.Lhom X Y} {t} (hf : u.HasBound f t) (x) :
    u.singCall e f x = e.len (hf.costImage (t-x)).obj := by
  rw [LocalSingAPI.singCall_win u e hf x]
  exact image_len e _

open scoped _root_.Topology

variable [∀ i, (v i).Central] [w.Central] [GoodModelAPI]
    [∀ i, LocalSingAPI (R i)] [LocalSingAPI S]
    {R₀ : Arith} {v₀ : R₀.Place} {br : PlaceBridge p v w}
    {δ : ∀ i, v₀.Eval → (v i).Eval}
    {f : ∀ i, (v i).Lhom (A i) (B i)} {g : w.Lhom X Y}

theorem sea_call (s : Sea br δ) (z : s.base)
    (m : br.LMaps a b f g) (x) :
    Tendsto (fun y : I × v₀.Eval => (v y.1).singCall (δ y.1 y.2) (f y.1) x) (s.clock z).toFilter
      (𝓝 (w.singCall (s.atNew z) g x)) := by
  classical
  obtain ⟨t, h⟩ := m.bounded
  let f' := fun i => if (v i).HasBound (f i) t then f i else 0
  have e : ∀ᶠ i in U.f, f i = f' i := h.mono fun i hi => (ite_eq_left hi).symm
  have m' := m.congr e
  have h' (i) : (v i).HasBound (f' i) t := by
    unfold f'; split
    · assumption
    · apply Place.hasBound_zero
  rw [cost_image _ (m.hasBound h), ← m'.win_costImage h']
  refine (s.len b _ _ _ z).congr' ?_
  filter_upwards [(s.proj z).eventually e] with y ey
  rw [ey, cost_image _ (h' _)]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle

end
end

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle
open scoped Ac
open Arith Filter

variable {I : Type} {c : Clock I} {A S : Arith}

variable {J : Ribbon A.B} {p : Passage c.U (ebb A c) S} {F : Frame c S.B}

variable {v : A.Place} [v.Central] {w : S.Place}
  [∀ i, (lock c v i).Central] [SlopeTensor A] [∀ i, SlopeTensor (ebb A c i)]
  {b : Spring J p F}

structure Beacon (h : Harbor b v w) where
  δ (i : I) : v.Eval → (lock c v i).Eval
  scaled (i : I) (e : v.Eval) {X Y : A.B}
      (f : Mor (v.atL X) (v.atL Y)) (x : ℝ) :
    (lock c v i).singCall (δ i e) ((h.wheel i).map f) x =
      (c.n i : ℝ)⁻¹ * v.singCall e f (c.n i * x)
  sea : Sea h.br δ

namespace Beacon

variable {h : Harbor b v w} (k : Beacon h)

abbrev obs (z : k.sea.base) : Observation I v.L where
  J := I × v.Eval
  proj := Prod.fst
  u := k.sea.clock z
  read y := locScroll v y.2
  base := locScroll v (k.sea.base.eval z)

variable [BandAPI A] [LocalSingAPI A]

theorem obs_law [LocScrollAPI A] (z) : (k.obs z).Law c.timer (localKit v) where
  tendsto := k.sea.proj z
  reads _ := LocScrollAPI.locScroll_law v _
  base := LocScrollAPI.locScroll_law v _
  scan _ _ f x :=
    ((LocalSingAPI.continuous_singCall v f x).tendsto _).comp (k.sea.old z)

theorem raft_eq (j : J.Valid) {X Y : Arbor c (localKit v)}
    (f : Arr X.obj Y.obj) (eq : X.energy = Y.energy) (i) (e) (x) :
    (lock c v i).singCall (k.δ i e) (h.raft X Y f i) x =
      Real.exp (-X.energy i) / c.n i * v.singCall e (f i) (c.n i * x) := by
  erw [Harbor.raft, k.scaled, Ribbon.Tie.wet_call _ _ _ _ (congrFun eq i), j.rank]
  rw [div_eq_mul_inv, ← mul_assoc, mul_comm _ (Real.exp _)]
  rfl

variable [GoodModelAPI] [w.Central] [LocalSingAPI S] [∀ i, LocalSingAPI (ebb A c i)]

theorem rings {N : Type} (j : J.Valid) (z) :
    h.Rings (N := N) (k.obs z) (k.sea.atNew z) := by
  intro x y f hf _ _ r
  exact (sea_call k.sea z (h.sends (nSafe hf)) r).congr
    (fun i => k.raft_eq j (X := node _ hf.src) (Y := node _ hf.tgt) f hf.balance i.1 i.2 r)

end Beacon

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle

end
end
