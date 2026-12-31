module

public import OAI.NumberTheory.Langlands.MapWire
public import OAI.NumberTheory.Langlands.AF.AFGraph
public import OAI.NumberTheory.Langlands.Trial
import OAI.NumberTheory.Langlands.AcBasic

/-!
# PP couplings

Relations between subobjects closed under PP operations. Closure on graphs.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal

open scoped Ac
open bip

variable {K C B : Ac.{0}} [Abel C] [Abel B]
    {F : AF K C} {G : AF K B}

structure Coupling (F : AF K C) (G : AF K B) where
  Rel {X} : Sb (F X) → Sb (G X) → Prop
  bot (X) : Rel (X := X) ⊥ ⊥
  top (X) : Rel (X := X) ⊤ ⊤
  inf {X p q p' q'} : Rel (X := X) p q → Rel p' q' → Rel (p ⊓ p') (q ⊓ q')
  sup {X p q p' q'} : Rel (X := X) p q → Rel p' q' → Rel (p ⊔ p') (q ⊔ q')
  map {X Y} (u : Mor X Y) {p q} :
    Rel p q → Rel ((F.map u).push p) ((G.map u).push q)
  pre {X Y} (u : Mor X Y) {p q} :
    Rel p q → Rel ((F.map u).pull p) ((G.map u).pull q)

namespace Coupling

variable {X Y Z : K} (c : Coupling F G)

def Ray (f : Mor (F X) (F Y)) (g : Mor (G X) (G Y)) : Prop :=
  c.Rel (F.graphSb f) (G.graphSb g)

variable (F)

theorem graph_wire (f : Mor X Y) :
    F.graphSb (F.map f) = (F.map ((fst ≫ₐ f) - snd)).pull ⊥ := by
  ext; simp [sub_eq_zero]

theorem graph_seq (f : Mor (F X) (F Y)) (g : Mor (F Y) (F Z)) :
    F.graphSb (f ≫ₐ g) =
      (F.map (lift fst (snd ≫ₐ snd))).push
        (F.eqSb f (fst : Mor (bip X (bip Y Z)) _) (snd ≫ₐ fst) ⊓
          F.eqSb g (snd ≫ₐ fst) (snd ≫ₐ snd)) := by
  ext w
  rw [F.mem_graphSb, Mor.seq_apply]
  constructor
  · intro h
    let x := F.map fst w
    let z := F.map snd w
    exact ⟨F.pair x (F.pair (f x) z), by simp [x,z,h], by simp [F.map_lift_apply,x,z]⟩
  · rintro ⟨v,h,rfl⟩
    rw [Sb.mem_inf, AF.mem_eqSb, AF.mem_eqSb] at h
    rw [F.map_lift_apply, F.fst_pair, F.snd_pair, h.1, h.2]

theorem graph_add (f g : Mor (F X) (F Y)) :
    F.graphSb (f + g) =
      (F.map (lift fst ((snd ≫ₐ fst) + (snd ≫ₐ snd)))).push
        (F.eqSb f (fst : Mor (bip X (bip Y Y)) _) (snd ≫ₐ fst) ⊓
          F.eqSb g fst (snd ≫ₐ snd)) := by
  ext w
  rw [F.mem_graphSb, Mor.add_apply]
  constructor
  · intro h
    let x := F.map fst w
    exact ⟨F.pair x (F.pair (f x) (g x)), by simp, by simp [F.map_lift_apply,F.map_add,x,h]⟩
  · rintro ⟨v,h,rfl⟩
    rw [Sb.mem_inf, AF.mem_eqSb, AF.mem_eqSb] at h
    rw [F.map_lift_apply, F.fst_pair, F.snd_pair, h.1, h.2,F.map_add,Mor.add_apply]

variable {F}

theorem wire (u : Mor X Y) : c.Ray (F.map u) (G.map u) := by
  rw [Ray,graph_wire,graph_wire]
  exact c.pre _ (c.bot _)

theorem prod {p q p' q'} (h : c.Rel (X := X) p q) (h' : c.Rel (X := Y) p' q') :
    c.Rel (F.prodSb p p') (G.prodSb q q') :=
  c.inf (c.pre _ h) (c.pre _ h')

variable {f : Mor (F X) (F Y)} {g : Mor (G X) (G Y)}

theorem push (h : c.Ray f g) {p q} (hp : c.Rel p q) :
    c.Rel (f.push p) (g.push q) := by
  rw [F.push_via_graph, G.push_via_graph]
  exact c.map _ (c.inf h (c.pre _ hp))

theorem pull (h : c.Ray f g) {p q} (hp : c.Rel p q) :
    c.Rel (f.pull p) (g.pull q) := by
  rw [F.pull_via_graph, G.pull_via_graph]
  exact c.map _ (c.inf h (c.pre _ hp))

theorem seq (h : c.Ray f g) {u : Mor (F Y) (F Z)} {v} (hu : c.Ray u v) :
    c.Ray (f ≫ₐ u) (g ≫ₐ v) := by
  rw [Ray, graph_seq, graph_seq]
  unfold AF.eqSb
  exact c.map _ (c.inf (c.pre _ h) (c.pre _ hu))

theorem add (h : c.Ray f g) {u v} (hu : c.Ray u v) :
    c.Ray (f + u) (g + v) := by
  rw [Ray, graph_add, graph_add]
  unfold AF.eqSb
  exact c.map _ (c.inf (c.pre _ h) (c.pre _ hu))

def Functional : Prop :=
  ∀ {X : K} {p q q'}, c.Rel (X := X) p q → c.Rel p q' → q = q'

variable {c}

theorem Functional.le (hc : c.Functional)
    {p q p' q'} (h : c.Rel (X := X) p q) (h' : c.Rel p' q') (hp : p ≤ p') :
    q ≤ q' :=
  inf_eq_left.mp (hc (c.inf h h') (by rwa [inf_eq_left.mpr hp]))

theorem Functional.graph (hc : c.Functional)
    {q} (h : c.Rel (F.graphSb f) q) : ∃ g, G.graphSb g = q := by
  have P := c.prod (c.bot X) (c.top Y)
  exact G.of_complement q (hc (c.inf h P) (by rw [AF.graphSb_inf]; exact c.bot _))
    (hc (c.sup h P) (by rw [AF.graphSb_sup]; exact c.top _))

section Trial

structure Reading (F : AF K C) (V : K → Type) (I : Type) where
  cut {X : K} : V X → Sb (F X)
  mark {X : K} : I → Sb (F X)

variable {V : K → Type} {I : Type} (p : Reading F V I) (q : Reading G V I)

def Reading.run (j : PPTrial V I X) : Sb (F X) :=
  j.read (S := F.pp.toRawPP) p.cut p.mark

def trial : Coupling F G where
  Rel a b := ∃ j, p.run j = a ∧ q.run j = b
  bot _ := ⟨.bot,rfl,rfl⟩
  top _ := ⟨.top,rfl,rfl⟩
  inf := by rintro _ _ _ _ _ ⟨j,rfl,rfl⟩ ⟨k,rfl,rfl⟩; exact ⟨.inf j k,rfl,rfl⟩
  sup := by rintro _ _ _ _ _ ⟨j,rfl,rfl⟩ ⟨k,rfl,rfl⟩; exact ⟨.sup j k,rfl,rfl⟩
  map := by rintro _ _ u _ _ ⟨j,rfl,rfl⟩; exact ⟨j.map u,rfl,rfl⟩
  pre := by rintro _ _ u _ _ ⟨j,rfl,rfl⟩; exact ⟨j.pre u,rfl,rfl⟩

theorem trial_cut (a : V X) : (trial p q).Rel (p.cut a) (q.cut a) :=
  ⟨PPTerm.cut a,rfl,rfl⟩

theorem trial_mark (i : I) : (trial p q).Rel (X := X) (p.mark i) (q.mark i) :=
  ⟨PPTerm.mark i,rfl,rfl⟩

end Trial
end Coupling

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal
