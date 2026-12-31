module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Ambient.Lane.Fluent

/-!
If a single bridge equation realizes contact on both sides,
the Y-match of two lanes descends to a curve match. In fact,
for any left realized labels agreeing modulo tube, the
equation vanishes. It vanishes on the whole lifting family
from the right, hence the images in the right curve agree.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Ambient

open CategoryTheory
open Sites

open Context
variable {k l m : Type} [Field k] [Field l] [Field m]
variable {C : Type 2} [Category.{1} C]
variable {B : Display m}
variable {G H : Ground} {F : Frame k G.Z} {F' : Frame l H.Z}
variable {e : Retag k m} {d : Retag l m}
variable {p : F.site.Sh ⥤ C} {q : F'.site.Sh ⥤ C}
variable {S : Tower p} {T : Tower q}
variable {r : B.Test ⥤ C} {A : C}
variable (b : Lane e S false r A) (c : Lane d T false r A)

namespace Lane

def strand (X : (cargo r A 2).site.Test) (j : Fin 2) :=
  (cargo r A 2).label X j

lemma strand_pull {X Y : (cargo r A 2).site.Test} (f : X ⟶ Y) (j) :
    strand X j = r.map ((cargo r A 2).proj.map f) ≫ strand Y j :=
  congrFun ((cargo r A 2).proj_matches f) j

abbrev node (X : F.site.Test) (i j : Label (F.idx X)) :=
  (b.load 2).obj (F.point false X (pair i j))

/-- The equation realizes the tube. -/
def Cuts (I : (cargo r A 2).site.Eqn) : Prop :=
  ∀ X i j, I.on (b.node X i j) = F.contactIdeal X i j

lemma node_surj {P : (cargo r A 2).site.Test → Prop} (h : ∀ X i j, P (b.node X i j)) :
    ∀ X, P ((b.load 2).obj X) := by
  rintro ⟨D,x,⟨s⟩⟩
  have : ∀ a : F.idx ⟨D,x⟩ ⟶ free G.Z 2, ∃ i j, a = pair i j := fun a =>
    ⟨a.label 0,a.label 1,hom_ext (by intro i; fin_cases i <;> rfl)⟩
  obtain ⟨i,j,rfl⟩ := this s
  exact h ⟨D,x⟩ i j

abbrev pour : A ⟶ leg p true :=
  b.way.inv ≫ quotient p

lemma pour_tag (X : F.site.Test) (i) :
    b.tag (X := X) i ≫ b.pour = (b.test X).hom ≫ S.legPt true i.toOne := by
  simp [tag,pour,S.leg_quotient]

def Same (X : (cargo r A 2).site.Test) : Prop :=
  strand X 0 ≫ b.pour = strand X 1 ≫ b.pour

lemma same_pre {X Y : (cargo r A 2).site.Test} (f : X ⟶ Y) (h : b.Same Y) : b.Same X := by
  rw [Same,strand_pull f,strand_pull f 1,Category.assoc,Category.assoc,h]

variable [IsSite F.site] [IsSite F'.site] [F.TubeLaw] [F'.TubeLaw]

lemma same_node (X) (i j) :
    b.Same (b.node X i j) ↔ F.Contact X i j := by
  change b.tag i ≫ b.pour = b.tag j ≫ b.pour ↔ _
  rw [pour_tag,pour_tag,cancel_epi,S.leg_equal,F.agree_true]
  simp only [Label.toOne_label,forall_const,F.rel_iff]

variable {I : (cargo r A 2).site.Eqn}

lemma same_zero (h : b.Cuts I) :
    ∀ X, I.on ((b.load 2).obj X) = ⊥ → b.Same ((b.load 2).obj X) :=
  b.node_surj (P := fun Y => I.on Y = ⊥ → b.Same Y) (fun X i j => by
    rw [h,b.same_node]; exact id)

lemma same_local [IsSite B] (h : b.Cuts I) {Y} (hz : I.on Y = ⊥) :
    Locally Y (fun Z _ => b.Same Z) :=
  ((b.load 2).hit Y).mono (by
    rintro _ _ ⟨X,f,g,_⟩
    exact b.same_pre f (b.same_zero h X (by rw [← I.map g,hz,Ideal.map_bot])))

variable [IsSite B]

omit [F.TubeLaw] in
lemma sep {X} {W : C} {u v : r.obj (b.i.obj X) ⟶ W}
    (h : Locally (b.i.obj X) (fun _ f => r.map f ≫ u = r.map f ≫ v)) : u = v := by
  rw [← cancel_epi (b.test X).inv]
  apply S.sep
  refine (b.i.comapLocally h).mono ?_
  intro Y f e
  rw [← cancel_epi (b.test Y).hom, ← Category.assoc, ← b.natural,← Category.assoc (b.test Y).hom,
      ← b.natural, Category.assoc, Category.assoc,Iso.hom_inv_id_assoc,Iso.hom_inv_id_assoc,e]

omit [F.TubeLaw] [IsSite F'.site] [F'.TubeLaw] in
lemma same_of_local {X i j} (h : Locally (b.node X i j) (fun Z _ => c.Same Z)) :
    c.Same (b.node X i j) := by
  let Y := b.node X i j
  unfold Same
  refine b.sep (X := X) (h.map (cargo r A 2).proj ?_)
  intro Z f eq W p
  change r.map (p ≫ _) ≫ strand Y 0 ≫ c.pour =
      r.map (p ≫ _) ≫ strand Y 1 ≫ c.pour
  rw [r.map_comp,Category.assoc,Category.assoc]
  exact congrArg (fun u => r.map p ≫ u)
    (show _ ≫ strand Y 0 ≫ c.pour = _ ≫ strand Y 1 ≫ c.pour by
      rw [← Category.assoc, ← Category.assoc _ (strand Y 1), ← strand_pull f,
        ← strand_pull f]
      exact eq)

lemma swap (hb : b.Cuts I) (hc : c.Cuts I) {X i j} (h : F.Rel X i j) :
    c.Same (b.node X i j) :=
  b.same_of_local c (c.same_local hc (by rw [hb]; exact F.rel_iff.mp h))

lemma respects (hb : b.Cuts I) (hc : c.Cuts I)
    {X} {s t : F.idx X ⟶ free G.Z 1} (h : F.Agree true X s t) :
    S.legPt false s ≫ b.way.hom ≫ c.pour = S.legPt false t ≫ b.way.hom ≫ c.pour := by
  have he := b.swap c hb hc (h 0)
  change b.tag (s.label 0) ≫ c.pour = b.tag (t.label 0) ≫ c.pour at he
  have eq (u : F.idx X ⟶ free G.Z 1) : (u.label 0).toOne = u :=
    hom_ext (by intro i; obtain rfl : i = 0 := Subsingleton.elim ..; rfl)
  rw [tag,tag,eq,eq, Category.assoc,Category.assoc _ _ c.pour,
      Category.assoc (b.test X).hom, cancel_epi, Category.assoc] at he
  exact he

lemma pours (hb : b.Cuts I) (hc : c.Cuts I) :
    ∃ f : leg p true ⟶ leg q true, b.pour ≫ f = c.pour := by
  obtain ⟨f,h⟩ := S.label_desc (F.space true (free G.Z 1))
    (fun _ s => S.legPt false s.down ≫ b.way.hom ≫ c.pour)
    (fun f s t e => by
      rw [← Category.assoc (S.map f), S.leg_res]
      exact b.respects c hb hc e)
  refine ⟨f, ?_⟩
  rw [pour, ← cancel_epi b.way.hom,Category.assoc,Iso.hom_inv_id_assoc]
  exact S.leg_ext false (fun X s => by
    rw [← Category.assoc,S.leg_quotient]; exact h X (.up s))

variable [p.IsEquivalence] [q.IsEquivalence]

lemma fuse (hb : b.Cuts I) (hc : c.Cuts I) :
    ∃ v : leg p true ≅ leg q true,
      quotient p ≫ v.hom = b.way.hom ≫ c.way.inv ≫ quotient q := by
  obtain ⟨f,h⟩ := b.pours c hb hc
  obtain ⟨g,k⟩ := c.pours b hc hb
  have : Epi b.pour := by unfold pour; infer_instance
  have : Epi c.pour := by unfold pour; infer_instance
  refine ⟨⟨f, g, ?_, ?_⟩, ?_⟩
  · rw [← cancel_epi b.pour,← Category.assoc,h,k,Category.comp_id]
  · rw [← cancel_epi c.pour,← Category.assoc,k,h,Category.comp_id]
  · change quotient p ≫ f = b.way.hom ≫ c.pour
    rw [← h,pour,Category.assoc,Iso.hom_inv_id_assoc]

end Lane
end OAI.NumberTheory.Langlands.FundamentalCurve.Ambient
