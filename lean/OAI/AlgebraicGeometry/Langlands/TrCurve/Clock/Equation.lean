module
public import OAI.AlgebraicGeometry.Langlands.TrCurve.TestEquation
import Mathlib.Tactic.Abel

/-!
Comparing trace equations along isomorphisms, twists, exact sequences.
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.TrCurve.Clock
open EtaleTheory CategoryTheory NumberTheory.Langlands.AG.Space

variable {ℓ : ℕ} [Fact ℓ.Prime] {S : Site} {X Y Z : Spc}
  {A B C : Adic ℓ S X} {a : A.Hom A} {b : B.Hom B}

section
variable (d : Clock S X) {u : A.Hom B}

lemma trace_rat : d.trace A a = ratTrace (d.action A a) := rfl

lemma actionLink (hu : u.comp a = b.comp u) :
    Link (d.action A a).Q (d.action B b).Q (u.pt d.p).Q := by
  apply link_Q
  rw [action,action, tow_assoc (b.pt _), u.pass, ← tow_assoc, ← tow_assoc]
  exact congrArg (fun m => (Adic.Hom.pt m d.p).comp _) hu

lemma trace_eq (hu : u.comp a = b.comp u) (hb : Function.Bijective (u.pt d.p).Q) :
    d.trace A a = d.trace B b := (d.actionLink hu).trace_eq hb

lemma trace_zero (hz : Subsingleton (A.pt d.p).Q) : d.trace A a = 0 := by
  rw [trace, Subsingleton.elim (d.action A a).Q 0, map_zero]

end

variable (c : Clock S Y) (f : X ⟶ Y)

def globalTrace (A : Adic ℓ S X) (a : A.Hom A) :=
  c.trace _ (a.image f 0) - c.trace _ (a.image f 1) + c.trace _ (a.image f 2)

lemma equation : c.Equation f A a ↔ c.globalTrace f A a = c.localTrace f A a := .rfl

section
variable {u : A.Hom B}

omit [Fact ℓ.Prime] in
lemma comp_image (hu : u.comp a = b.comp u) (i) :
    (u.image f i).comp (a.image f i) = (b.image f i).comp (u.image f i) := by
  rw [← Adic.Hom.comp_image, ← Adic.Hom.comp_image, hu]

lemma local_eq (hu : u.comp a = b.comp u)
    (hp : ∀ p, Function.Bijective (u.pt p).Q) :
    c.localTrace f A a = c.localTrace f B b :=
  finsum_congr fun _ => trace_eq _ hu (hp _)

lemma global_eq (hu : u.comp a = b.comp u)
    (hg : ∀ i, Function.Bijective ((u.image f i).pt c.p).Q) :
    c.globalTrace f A a = c.globalTrace f B b := by
  simp only [globalTrace, c.trace_eq (comp_image f hu _) (hg _)]

lemma equation_eq (hu : u.comp a = b.comp u)
    (hp : ∀ p, Function.Bijective (u.pt p).Q)
    (hg : ∀ i, Function.Bijective ((u.image f i).pt c.p).Q) :
    c.Equation f A a ↔ c.Equation f B b := by
  rw [equation, equation, local_eq _ _ hu hp, global_eq _ _ hu hg]

lemma equation_iso (hu : u.comp a = b.comp u) (hb : u.Bijective) :
    c.Equation f A a ↔ c.Equation f B b :=
  c.equation_eq f hu
    (fun p => Tower.Hom.Bijective.Q fun n => hb n p)
    (fun i => Tower.Hom.Bijective.Q fun n => hb.image f i n c.p)

end

def FiberOK (A : Adic ℓ S X) : Prop := ∀ i, Function.Bijective (A.fiber f c.p i).Q

lemma fiber_eq (h : c.FiberOK f A) (a : A.Hom A) (i) :
    c.trace _ (a.image f i) = ratTrace (c.fiberAction f A a i) :=
  ratTrace_eq (c.fiber_action f A a i) (h i)

section
variable {c f}

lemma Twist.local_eq (t : c.Twist f A a B) :
    c.localTrace f A a = c.localTrace f B B.id :=
  finsum_congr fun x => ratTrace_eq (t.fixed x)
    (Tower.Hom.Bijective.Q fun n => t.bij n x.pt)

lemma Twist.global_eq (t : c.Twist f A a B) (h : c.FiberOK f A) (k : c.FiberOK f B) :
    c.globalTrace f A a = c.globalTrace f B B.id := by
  have (i : ℕ) : c.trace _ (a.image f i) = c.trace _ (B.id.image f i) := by
    rw [fiber_eq _ _ h, fiber_eq _ _ k]
    exact ratTrace_eq (t.fiber i) (t.bij.H i).Q
  simp only [globalTrace, this]

lemma Twist.equation_eq (t : c.Twist f A a B) (h : c.FiberOK f A) (k : c.FiberOK f B) :
    c.Equation f A a ↔ c.Equation f B B.id := by
  rw [equation, equation, t.local_eq, t.global_eq h k]

end

/-- Finiteness bounds convenient for trace additivity. -/
structure Bounds (A : Adic ℓ S X) : Prop where
  pt (p : S.Pt X) : (A.pt p).FiniteLevels
  fg (p : S.Pt X) : (A.pt p).FG
  image (i : ℕ) : ((A.image f i).pt c.p).FiniteLevels
  limit (i : ℕ) : ((A.image f i).pt c.p).FG

section
variable {c f}
variable {r : C.Hom C} {u : A.Hom B} {v : B.Hom C}
  (s : Adic.SES u v) (hu : u.comp a = b.comp u) (hv : v.comp b = r.comp v)
  (hA : c.Bounds f A) (hB : c.Bounds f B) (hC : c.Bounds f C)
  (zero : Subsingleton ((A.image f 3).pt c.p).Q)

include s hu hv hA hB

lemma local_add [Finite (c.Fixed f)] :
    c.localTrace f B b = c.localTrace f A a + c.localTrace f C r := by
  let := Fintype.ofFinite (c.Fixed f)
  simp only [localTrace, finsum_eq_sum_of_fintype, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  let d := c.atFixed x
  have := (hB.fg d.p).Q
  exact (d.actionLink hu).trace_exact (d.actionLink hv)
    (Tower.Hom.Injective.Q fun n => (s n d.p).inj)
    (Tower.Exact.Q (fun n => (s n d.p).exact) (hA.pt _))
    (Tower.Hom.Surjective.Q (fun n => (s n d.p).surj) (hB.pt _))

include hC zero

lemma global_add :
    c.globalTrace f B b = c.globalTrace f A a + c.globalTrace f C r := by
  have L (i : ℕ) := c.actionLink (comp_image f hu i)
  have R (i : ℕ) := c.actionLink (comp_image f hv i)
  have D (i : ℕ) := c.actionLink (s.image_naturality f s a b r hu hv i)
  have btr (i) : c.trace _ (b.image f i) = (L i).tr + (R i).tr :=
    letI := (hB.limit i).Q
    (L i).trace_add (R i)
      (Tower.Exact.Q (fun n => s.image_exact_middle f i n _) (hA.image _))
  have ctr (i) : c.trace _ (r.image f i) = (R i).tr + (D i).tr :=
    letI := (hC.limit i).Q
    (R i).trace_add (D i)
      (Tower.Exact.Q (fun n => s.image_exact_right f i n _) (hB.image _))
  have atr (i) : c.trace _ (a.image f (i+1)) = (D i).tr + (L (i+1)).tr :=
    letI := (hA.limit (i+1)).Q
    (D i).trace_add (L _)
      (Tower.Exact.Q (fun n => s.image_exact_left f i n _) (hC.image _))
  have first : c.trace _ (a.image f 0) = (L 0).tr :=
    ((L 0).tr_of_injective (Tower.Hom.Injective.Q fun n => s.image_injective f n _)).symm
  have last : (D 2).tr = 0 :=
    ((D 2).tr_of_surjective (fun _ => ⟨0, zero.allEq ..⟩)).trans (c.trace_zero zero)
  unfold globalTrace
  rw [first, atr 0, atr 1]
  simp only [btr, ctr, last]
  abel

lemma equation_of_ses [Finite (c.Fixed f)] (hc : c.Equation f C r) :
    c.Equation f B b ↔ c.Equation f A a := by
  rw [equation, equation, global_add s hu hv hA hB hC zero, local_add s hu hv hA hB,
    (c.equation f).mp hc, add_left_inj]

end

end OAI.AlgebraicGeometry.Langlands.TrCurve.Clock
