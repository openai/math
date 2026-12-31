module

public import OAI.NumberTheory.Langlands.LMSPull
public import OAI.NumberTheory.Langlands.LMS.Subsystem
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tiny.TinyDish

/-!
# Pulling smaller systems and families along rows
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Tiny

open Filter
open scoped Topology

structure Semiplump {C : Ac.{0}} [Tensor C] [Rows C] {Ω : Type}
    {S : Ω → LMS C} (d : Dish S) : Prop where
  full : d.cooks.Full
  closed {A : Row C} {x : ℕ → ∀ ω, S ω A} {y : ∀ ω, S ω A}
    (hx : ∀ n, d.cooks.has (x n))
    (h : ∀ ω, Tendsto (fun n => x n ω) atTop (𝓝 (y ω))) : d.cooks.has y

namespace Tables


open LMS

variable {C D : Ac.{0}} [Tensor C] [Rows C] [Tensor D] [Rows D]
variable (F : RowFun C D)

section

variable {A B : Row C} (S : LMS D)

lemma proj (h : A.Same B) (x : (S.pull F) h.sum) :
    (S.pull F).proj h x = S.proj (F.same h) (S.act (F.sumIso h).symm x) :=
  ((S.pull F).proj_naturality S h (F.same h)
    (S.act (F.sumIso h).symm) id id (S.act_sup _)
    (fun _ _ => S.act_symm_act ..) x).symm

lemma rest (h : A.Same B) (x : (S.pull F) h.sum) :
    (S.pull F).rest h x = S.rest (F.same h) (S.act (F.sumIso h).symm x) :=
  ((S.pull F).rest_naturality S h (F.same h)
    (S.act (F.sumIso h).symm) id id (S.act_inf _)
    (fun _ _ => S.act_symm_act ..) x).symm

variable {S}

def sub (u : S.Subsys) : (S.pull F).Subsys where
  has x := u.has x
  zero _ := u.zero _
  act hx _ := u.act hx _
  shift hx t := u.shift hx t
  sum hx hy _ := u.act (u.sum hx hy _) _
  mul hx hy := u.act (u.mul hx hy) _
  sup := u.sup
  inf := u.inf
  proj _ _ hx := by rw [proj]; exact u.proj _ (u.act hx _)
  rest _ _ hx := by rw [rest]; exact u.rest _ (u.act hx _)
  closed _ := u.closed _

theorem sub_system (u : S.Subsys) :
    (sub F u).system = u.system.pull F := rfl

end


variable {Ω : Type} {S : Ω → LMS D}

def dish (d : Dish S) : Dish (fun ω => (S ω).pull F) where
  σ := d.σ
  small ω := sub F (d.small ω)
  cooks := {
    has x := d.cooks.has x
    zero _ := d.cooks.zero _
    act hx _ := d.cooks.act hx _
    shift hx t := d.cooks.shift hx t
    sum hx hy _ := d.cooks.act (d.cooks.sum hx hy _) _
    mul hx hy := d.cooks.act (d.cooks.mul hx hy) _
  }
  in_small := d.in_small
  meas := d.meas

lemma semiplump {d : Dish S} (h : Semiplump d) : Semiplump (dish F d) where
  full := {
    sup := h.full.sup
    inf := h.full.inf
    proj _ _ hx := by
      simp only [proj]
      exact h.full.proj _ (d.cooks.act hx _)
    rest _ _ hx := by
      simp only [rest]
      exact h.full.rest _ (d.cooks.act hx _)
  }
  closed := h.closed

lemma plump {d : Dish S} (h : Plump d) : Plump (dish F d) where
  full := (semiplump F (d := d) ⟨h.full,h.closed⟩).full
  closed := h.closed
  ite := h.ite
  spice := h.spice

end Tables
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tiny
