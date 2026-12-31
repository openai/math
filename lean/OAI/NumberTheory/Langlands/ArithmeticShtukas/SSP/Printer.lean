module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP.Polished
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP.Shell
public import OAI.NumberTheory.Langlands.LatticeModifications.Pins.Banner
import OAI.Probability.Langlands.Amal.Tuple.Filtered

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP

open LatticeModifications

/-!
# Annual printer mechanism

Signature needed from the colored-stock pin construction.
-/

open Probability.Langlands.Amal Filter
open scoped Ac

variable {A B : Ac.{0}} [Tensor A] [Abel A] [Measured A]
    [Tensor B] [Abel B] [Measured B] [TensorMeasured B]
    {S T : Store.{0}} {W : Stock A S} {V : Stock B T}
    [V.Sound]
    {Δ : Type} {D : UFrame Δ} [Serre.Available.{0}] {v : V.F.Scales 1}
    {Λ : Type}

def yearMove (D : UFrame Δ) (μ : S.Move → T.Move) (n : S.Move) :
    (Depot D T).Move :=
  D.cls fun _ => μ n

structure Printer (g : Gate W V) (μ : S.Move → T.Move) (core : S.Region)
    (x : Tuple Λ B) (p : Session D V v) where
  m : Medal Λ (g.seq (Gate.diag p)) (yearMove D μ) core
  d : T.Region
  bank : T.Bank d
  fixed (n) : S.Agree core n 1 → T.Agree d (μ n) 1
  away {X Y} (k : W.arr X Y) : V.stored.Supports dᶜ (g.map k)
  y : Tuple Λ A
  len_y : len A y.obj = 1
  test_y {I : Type} [Fintype I] (w : I → List Λ) {X Y : A} (f : I → Mor X Y) :
    (len A).rk (y.test (.id A) w f) = (len B).rk (x.test g.j w f)
  test (σ) {I : Type} [Fintype I] (w : I → List Λ) {X Y : A} (f : I → Mor X Y) :
    (len m.Z.C).rk (Pins.play m.Z.A (fun l => (m.perm σ).map (m.z l)) w f)
      = (len B).rk (x.test g.j w f)
  comm (σ l) {X Y} (k : W.arr X Y) :
    m.Z.A.Commute ((m.perm σ).map (m.z l)) (m.add.map k)
  print (σ) :
    ∃ b : Δ → Λ → Shelf V,
      (∀ l, entry p (fun i => b i l) = m.color σ l) ∧
      ∀ᶠ i in D.f, Pins.Prints V d
        (if σ 0 = 0 then x else y.map g.j.toAF) (b i)

/-- Set up before knowing source or column count. -/
def Printers (g : Gate W V) (μ : S.Move → T.Move)
    (core : S.Region) (v : V.F.Scales 1) (Λ : Type) : Prop :=
  ∀ x : Tuple Λ B, len B x.obj = 1 →
    ∃ (Δ : Type) (D : UFrame Δ) (_ : D.CI) (p : Session D V v),
      Nonempty (Printer g μ core x p)

namespace Printer
variable {g : Gate W V} {μ : S.Move → T.Move} {core : S.Region}
  {x : Tuple Λ B} {p : Session D V v}
  (z : Printer g μ core x p)

theorem natural (σ) : (g.seq (Gate.diag p)).Natural (z.m.color σ) := by
  intro X Y l f
  have h : action z.m.Z ((z.m.perm σ).map (z.m.z l)) X ≫ₐ z.m.add.map f =
      z.m.add.map f ≫ₐ action z.m.Z ((z.m.perm σ).map (z.m.z l)) Y :=
    action_comm _ (z.comm σ l f)
  have e : z.m.gate.map (z.m.add.map f) = (g.seq (Gate.diag p)).map f := z.m.chain f
  have k := congrArg z.m.gate.map h
  rw [Gate.map_seq,Gate.map_seq,Gate.map_action,Gate.map_action] at k
  rw [← e]
  exact k

theorem color_test (σ) {I : Type} [Fintype I] (w : I → List Λ)
    {X Y : A} (f : I → Mor X Y) :
    (len _).rk ((g.seq (Gate.diag p)).run (z.m.color σ) w (fun i => W.F.map (f i))) =
      (len B).rk (x.test g.j w f) := by
  apply Eq.trans _ (z.test σ w f)
  rw [← z.m.gate.map_rank]
  congr 1
  erw [Gate.run,Pins.play,Gate.map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  let s := fun l => (z.m.perm σ).map (z.m.z l)
  change _ = z.m.gate.map (line z.m.Z s X (w i) ≫ₐ z.m.Z.F.map (f i))
  rw [Gate.map_seq,Gate.map_line,Gate.passive,Gate.passive]
  rfl

variable [W.Sound]

-- Padded shell and its printed filtered partners
theorem folio (u : W.F.Scales 1) (rel : Releases W) (σ)
    {a : Λ → Shelf V} (ha : Shell a (if σ 0 = 0 then x else z.y.map g.j.toAF)) :
    ∃ (k : Λ → Shelf V) (b : Δ → Λ → Shelf V),
      (wrap k).Same (wrap a) ∧
      (∀ l, entry p (fun i => b i l) = z.m.color σ l) ∧
      (∀ᶠ i in D.f, (wrap k).Filtered (wrap (b i))) ∧
      (∀ n, S.Agree core n 1 → ∀ l, V.stored.move (μ n) (k l) = k l) ∧
      (g.seq (Gate.diag p)).Paired ((Gate.diag p).send ∘ k) (z.m.color σ) := by
  obtain ⟨k,hk,hs⟩ := Shell.pad v _ (ha.one v) z.d z.bank
  obtain ⟨b,hb,hb'⟩ := z.print σ
  refine ⟨k,b,Tuple.Same.trans hk (Tuple.Same.symm ha),hb,?_,
    fun n h l => (hs l).fix (z.fixed n h),?_⟩
  · refine hb'.mono ?_
    rintro i ⟨Z,y,e,hZ,hf,_,he⟩
    exact ((hf.map v.exact).pre (hk.right v Z hZ)).post ⟨e,he⟩
  · have h : g.Natural k :=
      fun _ _ l f => action_comm _ ((hs l).commute (z.away f) disjoint_compl_right)
    apply Gate.paired_of_passive rel (h.post (Gate.diag p)) (z.natural σ)
    intro I _ w X Y f
    rw [z.color_test, ← Gate.map_run,Gate.map_rank]
    split at hk
    · exact hk.test g v w f
    · obtain ⟨c,hc,_⟩ := Shell.pad u z.y z.len_y _ S.bank_top
      exact (Shell.test_base g u v hc hk w f).trans (z.test_y w f)

end Printer
end OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP
