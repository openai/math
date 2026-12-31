module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.ScalarAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Price.Law.OrdScore

/-! Literal reader price of a 0/1 small-leg packet. -/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.LocalScene

open Analysis.Langlands

open Literal

variable {p : ℕ} [Fact p.Prime] {N : Type} (c : LocalScene p N) (T : Tag N)

variable (g : T.Val → Prop) [DecidablePred g]

private theorem gather_one {V : Type} [AddCommMonoid V] (v : V) (t : T.Val) :
    gather (Subtype.val : Subtype g → _) (fun _ => v) t = if g t then v else 0 := by
  split
  · rename_i h
    exact gather_single ⟨t, h⟩ rfl (by
      rintro ⟨_, _⟩ rfl; simp)
  · exact gather_zero (by rintro ⟨_, _⟩ rfl; contradiction)

private theorem valid {L : Type} (f : Entries (QpBar p) L
    (.one (s := c.s)) .one T) (h : ∀ l t i j k, f l t i j k ∈ ({0,1} : Set _)) :
    Valid c.budget .one .one T f :=
  ⟨rfl, fun l t => .forward
    ⟨rfl, c.budget.adm_mono c.budget.adm_bool
      (.of_forall fun _ _ ⟨_, _, e⟩ => e ▸ h l t _ _ _)⟩
    (fun i => nomatch i)⟩

public theorem price_indicator :
    c.reader.price .one .one T (fun t _ _ _ => if g t then 1 else 0) =
      wExtend (c.ordinary.score T.fmt (fun t => if g t then 1 else 0) T.score) := by
  classical
  let u : Subtype g → T.Val := Subtype.val
  let f : Entries (QpBar p) (Subtype g) (.one (s := c.s)) .one T :=
    fun l t _ _ _ => if u l = t then 1 else 0
  have hv := valid c T f (by unfold f; intros; split <;> simp)
  trans ((c.reader.read .one .one T f).push (fun _ => ())).price
  · rw [Reader.price, ← c.readerLaw.push _ hv]
    congr 2
    funext m t i j k
    simpa [gather_finsum, f, u] using (gather_one T g (1 : QpBar p) t).symm
  rw [Probe.price_push]
  rw [show c.reader.read .one .one T f = _ from c.read_tag T u]
  rw [ordinary, c.bookLaw.toLaw.ordinary_score T.ok]
  have h := c.D.price_arrow_tag (Runnable.scalar _ (fun _ => aid _)) T.ok u
  simpa [Directed.Price.quoteRat, funext (gather_one T g (aid (tUnit c.C))), ite_smul,
    u] using h

public theorem read_indicator {L : Type} [Finite L] :
    c.reader.read .one .one T (fun (_ : L) t _ _ _ => if g t then 1 else 0) =
      Probe.scalar (wExtend
        (c.ordinary.score T.fmt (fun t => if g t then 1 else 0) T.score)) := by
  rw [← price_indicator, Reader.price, ← Probe.pull_scalar (fun _ => ()),
    Probe.scalar_unit_price, ← c.readerLaw.pull]
  exact valid c T _ (by intros; split <;> simp)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.LocalScene
