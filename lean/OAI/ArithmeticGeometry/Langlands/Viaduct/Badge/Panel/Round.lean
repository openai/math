module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Badge.Panel
import OAI.NumberTheory.Langlands.Port.Laws
import OAI.NumberTheory.Langlands.Port.TensorLaws
import OAI.NumberTheory.Langlands.StringDiagramTactic
import OAI.NumberTheory.Langlands.WireSys.Estimates

/-!
# Rounds with test column, and patching price
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open OAI.NumberTheory.Langlands

/-! ## One round with test column -/

namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Badge

open scoped Ac
open Filter

variable {W : Ac.{0}} [Tensor W]

open Spin Mosaic Grid Port

namespace Panel

variable {S : WireSys W} (b : Panel S)

variable {X Y Z : W}

private lemma front_assoc (p : Port X Y) (C : W) :
    ((p.trans (.inl Y Z)).tensor (.refl C)).trans (.ofIso (tAssoc ..)) =
      p.tensor (.inr Z C) := by
  have h : ((inl Y Z).tensor (.refl C)).trans (.ofIso (tAssoc ..)) =
      (refl Y).tensor (.inr Z C) := by
    rw [inl, Port.refl, ofIso, tensor_mk, trans_mk_ofIso, Port.refl, ofIso, inr, tensor_mk]
    exact mk_eq_mk.mpr ⟨tBraid .., by unfold tInterchange; strings⟩
  have f := tensor_trans_tensor p (.refl C) (.inl Y Z) (.refl C)
  rw [refl_trans] at f
  rw [← f, trans_assoc, h, tensor_trans_tensor, trans_refl, refl_trans]

private lemma tail_assoc {T} (p : Port T X) (q : Port Z Y) (C : W) :
    ((p.tensor q).trans (.inl _ C)).trans (.ofIso (tAssoc ..)) =
      p.tensor (q.trans (.inl ..)) := by
  have h : (inl (X ⊗ₒ Y) C).trans (.ofIso (tAssoc ..)) =
      (refl X).tensor (.inl ..) := by
    rw [inl_ofIso, Port.refl, ofIso, inl, tensor_mk]
    exact mk_eq_mk.mpr ⟨(tLUnit _).symm, by unfold tInterchange; strings⟩
  rw [trans_assoc, h, tensor_trans_tensor, trans_refl]

def frontRack (v : Rack X Y) : Rack X (Y ⊗ₒ X) where
  p
    | 0 => .inr ..
    | n+1 => (v.p n).trans (.inl ..)
  apart := by
    have a (n) : (inr Y X).Apart ((v.p n).trans (.inl ..)) :=
      (Apart.both Y X).symm.right ⟨_, rfl⟩
    rintro (_|i) (_|j) h
    · exact False.elim (h rfl)
    · exact a j
    · exact (a i).symm
    · exact (v.apart (fun e => h (congrArg Nat.succ e))).post _

structure Round (X Y : W) where
  s : ℕ → ℕ
  t : ℕ
  u : Rack b.R X
  v : Rack b.C Y

namespace Round

variable {b} (l : b.Round X Y)

abbrev tail : Edge → S.pred (X ⊗ₒ Y) :=
  b.deck l.s (fun _ => l.t) l.u l.v

abbrev pl (i : ℕ) : Port b.R (X ⊗ₒ Y) :=
  (l.u.p i).trans (.inl ..)

abbrev front (i : ℕ) : S.pred ((X ⊗ₒ Y) ⊗ₒ b.C) :=
  row S (l.pl i) (b.P (l.s i) l.t)

def full : Edge → S.pred ((X ⊗ₒ Y) ⊗ₒ b.C)
  | (i,0) => l.front i
  | (i,n+1) => S.ten.port (.inl ..) (l.tail (i,n))

lemma full_seed (w : Word) :
    (seed w).eval l.full = S.ten.cyl b.C (w.eval l.tail) := by
  rw [seed, Expr.eval_paint, ← S.ten.port_inl, port_eval]
  rfl

lemma full_hit (w : Word) (σ : ℕ → ℕ) :
    (hit w σ).eval l.full =
      S.ten.cyl b.C (w.eval l.tail) ⊓ l.front 0 ⊓ l.front (σ 0) := by
  rw [← l.full_seed]; rfl

lemma full_assoc (z : Edge) :
    S.ten.port (.ofIso (tAssoc ..)) (l.full z) =
      b.deck l.s (fun _ => l.t) l.u (frontRack l.v) z := by
  rcases z with ⟨i, _|n⟩
  · rw [full, front, row, seat, ← S.ten.port_trans, pl, front_assoc]
    rfl
  · rw [full, tail, deck, seat, ← S.ten.port_trans _ (.inl ..), ← S.ten.port_trans, tail_assoc]
    rfl

lemma rk_full (w : Word) :
    rk (w.eval l.full) =
      rk (w.eval (b.deck l.s (fun _ => l.t) l.u (frontRack l.v))) := by
  rw [← S.rk_map_hom (tAssoc X Y b.C), ← S.ten.port_ofIso, port_eval]
  simp_rw [full_assoc]

end Round

end Panel

end OAI.ArithmeticGeometry.Langlands.Viaduct.Badge

/-! ## The price of patching in late rounds -/

namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Badge

open scoped Ac
open Filter

variable {W : Ac.{0}} [Tensor W]

open Spin Mosaic Grid Port

namespace Panel

variable {S : WireSys W} (b : Panel S)

namespace Round

variable {b} {X Y : W} {r : Word → ℝ} {a : ℝ}

open scoped Topology

def wins (d : Dance r a) :=
  gather (fun i => hit (d.piece i) (d.step i))

def price (d : Dance r a) (l m : b.Round X Y) : ℝ :=
  rk (aim.eval l.full) + rk (aim.eval m.full) - 2 * rk ((wins d).eval l.full) +
    2 * (2 * (∑ i, rk ((d.piece i).eval l.tail)) -
      rk ((gather d.piece).eval l.tail) - rk ((gather d.piece).eval m.tail))

def limitPrice (d : Dance r a) : ℝ :=
  r aim + r aim - 2 * r (wins d) +
    2 * (2 * (∑ i, r (d.piece i)) - r (gather d.piece) - r (gather d.piece))

lemma limitPrice_lt (d : Dance r a) : limitPrice d < 20 * a := by
  unfold limitPrice wins
  linarith only [d.win, d.fill, d.budget]

variable {I : Type}

structure Late (F : Filter I) (l : I → b.Round X Y) : Prop where
  mx : S.mass X = 1
  my : S.mass Y = 1
  schedules (n : ℕ) : ∀ᶠ k in F, (∀ i, n ≤ (l k).s i) ∧ n ≤ (l k).t

variable {F : Filter I} {l m : I → b.Round X Y} (h : Arrives r b.ins)
include h

lemma Late.tail (u : Late F l) (w : Word) :
    Tendsto (fun k => rk (w.eval (l k).tail)) F (𝓝 (r w)) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨N, g⟩ := h w ε he
  apply (u.schedules N).mono
  rintro k ⟨s,t⟩
  rw [Real.dist_eq]
  exact g _ _ s (fun _ => t) X Y u.mx u.my _ _

lemma Late.full (u : Late F l) (w : Word) :
    Tendsto (fun k => rk (w.eval (l k).full)) F (𝓝 (r w)) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨N, g⟩ := h w ε he
  apply (u.schedules N).mono
  rintro k ⟨s,t⟩
  rw [Real.dist_eq, rk_full]
  exact g _ _ s (fun _ => t) X (Y ⊗ₒ b.C) u.mx
    (by rw [S.mass_tensor, u.my, b.massC, one_mul]) _ _

lemma cheap (d : Dance r a) (u : Late F l) (v : Late F m) :
    ∀ᶠ k in F, price d (l k) (m k) ≤ 20 * a := by
  have : Tendsto (fun k => price d (l k) (m k)) F (𝓝 (limitPrice d)) :=
    (((u.full h aim).add (v.full h aim)).sub ((u.full h _).const_mul 2)).add
      ((((tendsto_finsetSum _ (fun i _ => u.tail h (d.piece i))).const_mul 2).sub
        (u.tail h _)).sub (v.tail h _) |>.const_mul 2)
  exact this.eventually (ge_mem_nhds (limitPrice_lt d))

end Round

end Panel

end OAI.ArithmeticGeometry.Langlands.Viaduct.Badge
