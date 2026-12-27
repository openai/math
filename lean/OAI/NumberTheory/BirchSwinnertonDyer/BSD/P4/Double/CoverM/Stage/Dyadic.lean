module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Double.CoverM.Stage.Deal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Double.CoverM.Recurrence

/-!
# Amplification: assembling the trials over dyadic subdivision
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Double.CoverM
open _root_.CategoryTheory CategoryTheory Limits P2 Log SharedCat

open BSD.Bound

variable {R : Realization} [R.World] {N : Model R}
variable {α β I : Type} {v : Budget α}

namespace Stage

structure Depth (P : Stage N) (v : Budget α) where
  n : α → ℕ
  ge i : P.n₀ ≤ n i
  lin : Lin v.u (fun i => n i)
  light : v.Light

namespace Depth

variable {P : Stage N} (d : P.Depth v)

lemma cheap : Poly v.v (fun i => d.n i) := d.light.u_poly.trans d.lin.poly

@[instance_reducible]
def pull (r : β → α) : P.Depth (v.comp r) :=
  ⟨d.n ∘ r, fun _ => d.ge _, d.lin.comp r, d.light.comp r⟩

structure Cell (i : α) where
  level : ℕ
  le : level ≤ d.n i
  l : ℝ
  r : ℝ
  al : P.a ≤ l
  rd : r ≤ P.d
  width : r - l = P.a * δ level

namespace Cell
variable {d} {i : α} (c : d.Cell i)

lemma lr : c.l < c.r := by
  rw [← sub_pos, c.width]
  exact mul_pos P.a_pos (δ_pos _)

lemma tiny (h : ¬ c.level < d.n i) : c.r ≤ c.l * (1 + δ (d.n i)) := by
  rw [← c.le.antisymm (not_lt.mp h)]
  nlinarith [c.width, c.al, δ_pos c.level]

def mid := (c.l + c.r) / 2

private lemma ratio (n : ℕ) : δ (n+1) = δ n / 2 := by
  rw [δ, δ, pow_succ]
  field_simp


def left (h : c.level < d.n i) : d.Cell i :=
  ⟨_, h, _, c.mid, c.al, by unfold mid; linarith [c.rd,c.lr],
    by unfold mid; rw [ratio]; linarith [c.width]⟩

def right (h : c.level < d.n i) : d.Cell i :=
  ⟨_, h, c.mid, _, by unfold mid; linarith [c.al,c.lr], c.rd,
    by unfold mid; rw [ratio]; linarith [c.width]⟩

end Cell

@[instance_reducible]
def tree : Arbor v where
  fiber := d.Cell
  inner j := j.snd.level < d.n j.fst
  sprout := Bool.rec (fun j => j.val.snd.right j.property) (fun j => j.val.snd.left j.property)
  height j := d.n j.fst - j.snd.level
  lower := by
    rintro e ⟨⟨i,c⟩,h⟩
    change c.level < d.n i at h
    have : d.n i - (c.level+1) < d.n i - c.level := by omega
    cases e <;> exact this
  cheap := (d.cheap.comp Sigma.fst).of_le fun j => by
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity), Nat.cast_le]
    exact Nat.sub_le ..

def root (i : α) : d.tree.Node :=
  ⟨i,0,Nat.zero_le _,P.a,P.d,le_rfl,le_rfl,by simp [Stage.d, δ]; ring⟩

def range : P.Window d.tree.Node where
  l j := j.snd.l
  r j := j.snd.r
  al j := j.snd.al
  lr j := j.snd.lr
  rd j := j.snd.rd

def tip : P.Tip (d.tree.budget.comp d.tree.leaf) where
  toWindow := d.range.pull d.tree.leaf
  n j := d.n j.val.fst
  lin := d.lin.comp (d.tree.base ∘ d.tree.leaf)
  ge _ := d.ge _
  tiny j := j.val.snd.tiny j.property

variable (c : α → ℝ)

def fee (j : d.tree.Node) :=
  (100/R.b^2) * Real.exp (c j.fst) * (j.snd.r - j.snd.l) * δ (d.n j.fst)

lemma nonneg (j : d.tree.Node) : 0 ≤ d.fee c j := by
  have := sub_pos.mpr j.snd.lr
  have := δ_pos (d.n j.fst)
  unfold fee
  positivity

lemma add (j : d.tree.Bud) :
    d.fee c (d.tree.kid true j) + d.fee c (d.tree.kid false j) ≤
      d.fee c (d.tree.bud j) := by
  let x := j.val.snd
  let m := (100/R.b^2) * Real.exp (c j.val.fst)
  let n := δ (d.n j.val.fst)
  exact le_of_eq (show m * (x.mid - x.l) * n + m * (x.r - x.mid) * n =
    m * (x.r - x.l) * n by ring)

def price (i : α) :=
  (100/R.b^2) * Real.exp (c i) * (P.d - P.a) * δ (d.n i)

lemma price_nonneg (i) : 0 ≤ d.price c i := d.nonneg c (d.root i)

end Depth

namespace Deal

variable {P : Stage N} {B : α → AxBlock ℝ I} {U Z : α → AxBlock ℝ Unit}
variable (T : P.Deal) (q : Query R v B)
    (h : ∀ i, Forked (Z i).s (B i).s (U i).s)
    (s : Seat N v Z)

private abbrev ticket (r : β → α) (w : P.Window β) :
    Token R (v.comp r) (fun i => Z (r i)) :=
  T.coupon (s.reindex r (s.light.comp r)) w

private abbrev trial (r : β → α) (w : P.Window β) :
    Query R (v.comp r) (fun i => U (r i)) :=
  (q.re r).tensor (fun i => h (r i)) (T.ticket s r w)

private lemma base :
    T.trial q h s id (P.whole _) = q.tensor h (T.coupon s (P.whole _)) :=
  congrArg (fun p => p.tensor h (T.coupon s (P.whole _))) q.pull_id

private lemma transfer (r : β → α) (w : P.Window β)
    {γ : Type} (f : γ → β) :
    let p := (T.trial q h s r w).re f
    let t := T.trial q h s (r ∘ f) (w.pull f)
    p.Via t ∧ t.Via p := by
  obtain ⟨a,b⟩ := (q.re r).via_pull_tensor (U := fun i => U (r i))
    (fun i => h (r i)) (T.ticket s r w) f (.refl _)
  have eq : (q.re r).pull f (.refl _) = q.re (r ∘ f) :=
    q.pull_comp r .rfl f .rfl .rfl
  rw [eq] at a b
  have twin : ((T.ticket s r w).re f).Twin (T.ticket s (r ∘ f) (w.pull f)) :=
    T.pull _ _ f .rfl (s.light.comp (r ∘ f))
  exact ⟨a.trans (Query.via_tensor _ _ twin), (Query.via_tensor _ _ twin.symm).trans b⟩

private lemma halve (r : β → α) (a b c : P.Window β)
    (h₁ : a.l = b.l) (h₂ : b.r = c.l) (h₃ : c.r = a.r) :
    (T.trial q h s r a).Both (T.trial q h s r b) (T.trial q h s r c) :=
  Query.both_tensor _ _ (T.split _ a b c h₁ h₂ h₃)

/-- Assemble the dyadic subdivision using binary splits at coupons. -/
lemma dyadic (d : P.Depth v) (c : α → ℝ)
    (tip : ∀ {β : Type} (r : β → α) (t : P.Tip (v.comp r)),
      ((q.re r).tensor (U := fun i => U (r i)) (fun i => h (r i))
        (T.coupon (s.reindex r (s.light.comp r)) t.toWindow)).Approx (t.error (c ∘ r))) :
    (q.tensor h (T.coupon s (P.whole _))).Approx (d.price c) := by
  let r := d.tree.base
  let p := T.trial q h s r d.range
  have ok : p.Approx (d.fee c) := by
    refine d.tree.approx p _ (d.nonneg c) (d.add c) ?_ ?_
    · exact (T.transfer q h s r d.range d.tree.leaf).1.approx
        (tip (r ∘ d.tree.leaf) d.tip)
    · have split := T.halve q h s (r ∘ d.tree.bud)
        (d.range.pull d.tree.bud) (d.range.pull (d.tree.kid true))
        (d.range.pull (d.tree.kid false)) rfl rfl rfl
      exact (T.transfer q h s r d.range d.tree.bud).1.both
        (split.via (T.transfer q h s r d.range (d.tree.kid true)).2
          (T.transfer q h s r d.range (d.tree.kid false)).2)
  rw [← T.base]
  exact (T.transfer q h s r d.range d.root).2.approx (ok.pull d.root .rfl)

end Deal
end Stage

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Double.CoverM
