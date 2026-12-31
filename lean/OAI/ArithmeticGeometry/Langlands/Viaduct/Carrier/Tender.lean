module

public import OAI.NumberTheory.Langlands.WireSys.UL
public import OAI.NumberTheory.Langlands.WireSys.RankHom
public import OAI.NumberTheory.Langlands.RankPP.RankComplete
public import OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier.Bid

/-!
# Tendering stair uplifts
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier

open NumberTheory.Langlands

open scoped Ac _root_.Topology
open Filter

variable {W : Ac.{0}} [Tensor W] {X Y : W}

structure Tender (u : UFrame ℕ) (H L : WireSys W) where
  M : WireSys W
  Q : WireSys.UL u (fun _ => H) M
  i : L.Emb M

namespace Tender
variable {u : UFrame ℕ} {H L : WireSys W} {d : Tender u H L}
variable {x y : L.pred X} {a b : ℕ → H.pred X}

def Rep (d : Tender u H L) (x : L.pred X) (a : ℕ → H.pred X) : Prop :=
  d.Q.cls a = d.i x

lemma Rep.rank (h : d.Rep x a) :
    Tendsto (fun n => rk (a n)) u.f (𝓝 (rk x)) := by
  rw [← d.i.rk_app, ← h]
  exact d.Q.tendsto_rk a

lemma Rep.top : d.Rep (⊤ : L.pred X) (fun _ => ⊤) := by
  rw [Rep, d.Q.cls_top, d.i.app_top]

lemma Rep.bot : d.Rep (⊥ : L.pred X) (fun _ => ⊥) := by
  rw [Rep, d.Q.cls_bot, d.i.app_bot]

lemma Rep.inf (h : d.Rep x a) (k : d.Rep y b) :
    d.Rep (x ⊓ y) (fun n => a n ⊓ b n) := by
  rw [Rep, d.Q.cls_inf, h, k, d.i.app_inf]

lemma Rep.sup (h : d.Rep x a) (k : d.Rep y b) :
    d.Rep (x ⊔ y) (fun n => a n ⊔ b n) := by
  rw [Rep, d.Q.cls_sup, h, k, d.i.app_sup]

lemma Rep.rect {y : L.pred Y} {b : ℕ → H.pred Y} (h : d.Rep x a) (k : d.Rep y b) :
    d.Rep (L.ten.rect x y) (fun n => H.ten.rect (a n) (b n)) := by
  rw [Rep, d.Q.cls_rect, h, k, d.i.app_rect]

lemma fold {ι : Type*} {x : ι → L.pred X} {a : ι → ℕ → H.pred X}
    (s : Finset ι) (h : ∀ j, d.Rep (x j) (a j)) :
    d.Rep (s.sup x) (fun n => s.sup (fun j => a j n)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sup_empty] using Rep.bot
  | @insert j s _ ih => simpa only [Finset.sup_insert] using (h j).sup ih

variable [H.Complete] [L.Complete] {k l : ℕ}

/-- Representative rungwise. -/
def Row (d : Tender u H L) (f : Stair (L.pred X) k)
    (a : ℕ → Stair (H.pred X) k) : Prop :=
  ∀ j, d.Rep (f.rung j) (fun n => (a n).rung j)

lemma row (d : Tender u H L) (f : Stair (L.pred X) k) : ∃ a, d.Row f a := by
  choose x h using fun j => d.Q.surj (d.i (f.rung j))
  change ∀ j, d.Rep _ (x j) at h
  refine ⟨fun n => Stair.close k (fun i => x i n), fun j => ?_⟩
  by_cases hj : j ≤ k
  · simp only [Stair.close, ite_eq_left hj]
    clear hj
    induction j with
    | zero => simpa [f.zero] using Rep.top
    | succ j ih =>
      simp only [Finset.range_add_one, Finset.inf_insert]
      simpa only [inf_eq_left.mpr (f.anti j.le_succ)] using (h (j+1)).inf ih
  · simpa only [Stair.close, ite_eq_right hj, f.tail (not_le.mp hj)] using Rep.bot

lemma Row.test {f : Stair (L.pred X) k} {g : ℕ → Stair (H.pred X) k}
    (h : d.Row f g) (hx : d.Rep x a) :
    Tendsto (fun n => (g n).test (a n)) u.f (𝓝 (f.test x)) := by
  refine Tendsto.sub ?_ (hx.rank.const_mul _)
  exact tendsto_finsetSum _ (fun j _ => ((h _).inf hx).rank)

variable [H.Independent] [L.Independent]

lemma Row.tensor {f : Stair (L.pred X) k} {g : Stair (L.pred Y) l}
    {a b} (hf : d.Row f a) (hg : d.Row g b) :
    d.Row (f.tensor (L.pair X Y) g) (fun n => (a n).tensor (H.pair X Y) (b n)) := by
  intro j
  simp only [Stair.rung_tensor, WireSys.pair_rect]
  exact fold _ (fun _ => (hf _).rect (hg _))

end Tender
end OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier
