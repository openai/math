module

public import OAI.NumberTheory.Langlands.AG.EO.Bind
public import OAI.NumberTheory.Langlands.AG.EO.Grading
public import OAI.NumberTheory.Langlands.AG.Op.Leads

/-!
# Leading parts on EO
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

namespace EO

open Space locus
variable {k : Type} [Field k]
variable {X Y Z : Space k}
variable {G : GD X} {H : GD Y} {I : GD Z}
variable {S T U : Space k}
variable [ChowBM k] [Biv (Space k)]

variable {s t : Set X.Pt} {w : Set (locus t).Pt}
variable {x a : EO G s} {i j : ℤ}

structure Leads (x : EO G s) (i : ℤ) (a : EO G s) : Prop where
  lower : ∀ j < i, part j x = 0
  part : part i x = a

lemma Leads.zero (G : GD X) (s) (i : ℤ) : Leads (0 : EO G s) i 0 :=
  ⟨fun _ _ => map_zero _, map_zero _⟩

lemma Leads.add {y b : EO G s} (hx : Leads x i a) (hy : Leads y i b) :
    Leads (x+y) i (a+b) :=
  ⟨fun j h => by rw [map_add,hx.lower j h,hy.lower j h,add_zero],
    by rw [map_add,hx.part,hy.part]⟩

lemma Leads.smul (hx : Leads x i a) (r : ℚ) : Leads (r • x) i (r • a) :=
  ⟨fun j h => by rw [map_smul,hx.lower j h,smul_zero], by rw [map_smul,hx.part]⟩

variable [BMLaws (Space k)] [CycleAPI k]
variable [GradeLaw (Space k)] [HomogeneousSeeds (Space k)]

lemma Leads.degree (hx : Leads x i a) (hs : IsClosed s) : HasDegree a i := by
  rw [← hx.part]
  exact part_degree hs i x

lemma HasDegree.leads (hx : HasDegree x i) (hs : IsClosed s) : Leads x i x :=
  ⟨fun _ h => hx.part_zero hs h.ne, hx.part_self hs⟩

lemma act_part (hs : IsClosed s) (P : Profile G S) {u} (e : P.Cut s u) (i) (x) :
    P.act e (part i x) = (P.act e x).part i := eval_part hs (Profile.test e) i x

lemma Leads.act (hx : Leads x i a) (hs : IsClosed s) (P : Profile G S) {u} (e : P.Cut s u) :
    Op.Leads (P.act e x) i (P.act e a) :=
  ⟨fun j h => by rw [← act_part hs,hx.lower j h,map_zero], by rw [← act_part hs,hx.part]⟩

lemma leads_act (hs : IsClosed s) (h : ∀ {S} (P : Profile G S) {u} (e : P.Cut s u),
    Op.Leads (P.act e x) i (P.act e a)) : Leads x i a :=
  ⟨fun j hj => ext' fun P _ e => by rw [act_part hs,(h P e).lower j hj,map_zero],
   ext' fun P _ e => by rw [act_part hs,(h P e).part]⟩

lemma Leads.pull (hx : Leads x i a) (hs : IsClosed s) {f : Y ⟶ X}
    (m : GD.Map H G f) {s'} (e : ptMap f ⁻¹' s = s') :
    Leads (pull m e x) i (pull m e a) :=
  ⟨fun j hj => by rw [← pull_part m hs,hx.lower j hj,map_zero],
   by rw [← pull_part m hs,hx.part]⟩

lemma enlarge_part (hs : Support G s) (ht : Support G t)
    (h : s ⊆ t) (i) (x : EO G s) :
    enlarge h (part i x) = part i (enlarge h x) := by
  refine ext' fun P _ d => ?_
  have e := P.cut hs.stable
  have re := Carries.of_closed (e.closed hs.closed)
  have rd := Carries.of_closed (d.closed ht.closed)
  have p : BProper (sub (e.mono d h)) := BProper.of_comp (by rw [sub_incl]; exact re.proper) rd.rep
  rw [act_part ht.closed,act_enlarge hs ht h _ e,act_enlarge hs ht h _ e,act_part hs.closed]
  exact (Op.part_post _ p rd.rep (sub_incl _) i).symm

lemma Leads.enlarge (hx : Leads x i a) (hs : Support G s) (ht : Support G t) (h : s ⊆ t) :
    Leads (enlarge h x) i (enlarge h a) :=
  ⟨fun j hj => by rw [← enlarge_part hs ht,hx.lower j hj,map_zero],
    by rw [← enlarge_part hs ht,hx.part]⟩

lemma Leads.bind {x a : EO G t} {y b : EO (G.restrict (incl t)) w}
    (hx : Leads x i a) (hy : Leads y j b) (hs : Support G s)
    (ht : Support G t) (hw : Support (G.restrict (incl t)) w)
    (h : w ⊆ ptMap (incl t) ⁻¹' s) :
    Leads (bind h x y) (i+j) (bind h a b) := by
  refine leads_act hs.closed fun P _ e => ?_
  have d := P.cut ht.stable
  have c := (P.focus d).cut hw.stable
  have re := Carries.of_closed (e.closed hs.closed)
  have rd := Carries.of_closed (d.closed ht.closed)
  have rc := Carries.of_closed (c.closed hw.closed)
  rw [act_bind hs ht hw h _ _ d c, act_bind hs ht hw h _ _ d c, SupOp.bind_apply, SupOp.bind_apply]
  refine ((hx.act ht.closed _ d).thenOp (hy.act hw.closed _ c) rd.rep rc.rep).post ?_ re.rep _
  exact BProper.of_comp (by erw [map_incl]; exact rc.proper.comp rd.proper) re.rep

lemma Leads.mul {u} {x a : EO G t} {y b : EO G u}
    (hx : Leads x i a) (hy : Leads y j b) (hs : Support G s)
    (ht : Support G t) (hu : Support G u)
    (h : t ∩ u ⊆ s) :
    Leads (mul h x y) (i+j) (mul h a b) :=
  hx.bind (hy.pull hu.closed (G.restrictMap (incl t)) rfl) hs ht
    (hu.preimage (G.restrictMap _)) (inter_pre h)

end EO
end OAI.NumberTheory.Langlands.AG

