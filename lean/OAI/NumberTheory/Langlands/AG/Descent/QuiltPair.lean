module

public import OAI.NumberTheory.Langlands.AG.Descent.Quilt

/-!
# Two-panel compatibility for descent pairs
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.AG.Descent

open _root_.CategoryTheory Space

variable {k : Type} [Field k]
variable {X Y Z : Space k}
variable [ChowBM k] [Biv (Space k)]
variable {T U V W : Space k} {f : Y ⟶ X} {u : T ⟶ X} {v : U ⟶ Y} {p : U ⟶ T}
variable {a : V ⟶ T} {b : W ⟶ U} {r : W ⟶ V}
variable {R C D : Space k} {g : R ⟶ X} {i : C ⟶ X} {d : ℤ}

structure Panel (f : Y ⟶ X) (g : R ⟶ X) (d : ℤ) where
  S : Space k
  l : S ⟶ Y
  q : S ⟶ R
  sq : IsPullback l q f g
  α : Op q
  deg : α.HasDegree d

namespace Panel

open Langlands

variable (P : Panel f g d) (Q : Panel f i d)

def Here (u : T ⟶ X) (v : U ⟶ Y) (c : T ⟶ R) (μ : Op p) : Prop :=
  c ≫ g = u ∧ ∃ e, e ≫ P.l = v ∧ ∃ s : IsPullback e p P.q c, P.α.base s = μ

def Fit (u : T ⟶ X) (v : U ⟶ Y) (μ : Op p) : Prop :=
  ∃ c, P.Here u v c μ

def Agree : Prop :=
  ∀ {T U} {u : T ⟶ X} {v : U ⟶ Y} {p : U ⟶ T} {μ ν : Op p},
    P.Fit u v μ → Q.Fit u v ν → μ = ν

lemma start : P.Here g P.l (𝟙 _) P.α :=
  ⟨by simp, _, Category.id_comp _,.id_horiz _, Op.base_id _⟩

variable {P Q} {c : T ⟶ R} {μ ν : Op p}

lemma Fit.sq (h : P.Fit u v μ) : IsPullback v p f u := by
  obtain ⟨_,rfl,_,rfl,s,_⟩ := h
  exact s.paste_horiz P.sq

lemma Fit.deg (h : P.Fit u v μ) : μ.HasDegree d := by
  obtain ⟨_,_,_,_,s,rfl⟩ := h
  exact P.deg.base s

lemma Here.base (h : P.Here u v c μ) (s : IsPullback b r p a) :
    P.Here (a ≫ u) (b ≫ v) (a ≫ c) (μ.base s) := by
  obtain ⟨rfl,_,rfl,t,rfl⟩ := h
  exact ⟨Category.assoc ..,_,Category.assoc ..,s.paste_horiz t,(Op.base_base ..).symm⟩

lemma Fit.base (h : P.Fit u v μ) (s : IsPullback b r p a) :
    P.Fit (a ≫ u) (b ≫ v) (μ.base s) := by
  obtain ⟨_,h⟩ := h
  exact ⟨_,h.base s⟩

lemma Here.eq (h : P.Here u v c μ) (k' : P.Here u v c ν) : μ = ν := by
  obtain ⟨_,e,ee,s,rfl⟩ := h
  obtain ⟨_,e',ee',t,rfl⟩ := k'
  have : e = e' := P.sq.hom_ext (by rw [ee,ee']) (by rw [s.w,t.w])
  subst e
  rfl

lemma mono [Mono g] : Agree P P := by
  rintro _ _ _ _ _ _ _ ⟨c,h⟩ ⟨c',k⟩
  have : c = c' := (cancel_mono g).1 (h.1.trans k.1.symm)
  subst c
  exact h.eq k

lemma cross {j : D ⟶ R} {m : D ⟶ C} (s : IsPullback j m g i)
    {w : D ⟶ X} {z : Z ⟶ Y} {q : Z ⟶ D} {α : Op q}
    (l : P.Here w z j α) (r : Q.Here w z m α) : Agree P Q := by
  have t := Fit.sq ⟨_,l⟩
  intro _ _ u _ _ _ _ hl hr
  have top := hl.sq
  obtain ⟨c,h⟩ := hl
  obtain ⟨d,k⟩ := hr
  let e := s.lift c d (h.1.trans k.1.symm)
  have eu : e ≫ w = u := by rw [← l.1, ← Category.assoc, show e ≫ j = c from s.lift_fst ..,h.1]
  obtain ⟨_,t',ev⟩ := map_pb top t eu
  have hl := l.base t'
  have hr := r.base t'
  rw [eu,ev] at hl hr
  rw [show e ≫ j = c from s.lift_fst ..] at hl
  rw [show e ≫ m = d from s.lift_snd ..] at hr
  exact (h.eq hl).trans (hr.eq k)

variable (P) in
lemma exists_fit (s : IsPullback v p f u) (e : c ≫ g = u) : ∃ μ : Op p, P.Fit u v μ := by
  obtain ⟨_,t,h⟩ := map_pb s P.sq e
  exact ⟨_,_,e,_,h,t,rfl⟩

variable [CycleAPI k] [DimLift k]

lemma detect
    (H : ∀ x, ∃ (V : Space k) (a : V ⟶ T), BProper a ∧ x ∈ Set.range (ptMap a) ∧
      ∀ {W b} {r : W ⟶ V} (s : IsPullback b r p a), μ.base s = ν.base s) :
    μ = ν := by
  apply Op.ext
  intro V W _ a b r s
  suffices LinearMap.ker (μ.act s - ν.act s) = ⊤ from
    fun x => sub_eq_zero.mp (this.ge (Submodule.mem_top (x := x)))
  refine full_of_cl _ fun x => ?_
  obtain ⟨_,c,pc,hit,eq⟩ := H (ptMap a x)
  have t := pb.isPullback a c
  have hit' : x ∈ Set.range (ptMap (pb.fst a c)) := by rw [t.range_ptMap]; exact hit
  have pi := pc.base t.flip
  obtain ⟨z,_,hz⟩ := lift_cl pi hit'
  have m := pb.isPullback p c
  obtain ⟨_,_,_,_,sa,sb,e⟩ := fork s m t.w
  have := pi.rep.source
  rw [← hz, LinearMap.mem_ker,LinearMap.sub_apply,
    Op.natural μ (sb.paste_horiz m) s pi t.w e sa.w,
    Op.natural ν (sb.paste_horiz m) s pi t.w e sa.w,
    ← Op.base_act μ m sb, ← Op.base_act ν m sb, eq m, sub_self]

lemma left (pair : DescentPair g i) (h : Agree P Q) : Agree P P := by
  intro T U u v p μ ν hm hn
  have sq := hm.sq
  obtain ⟨c,hc⟩ := hm
  obtain ⟨d,hd⟩ := hn
  let e := pb.lift c d (hc.1.trans hd.1.symm)
  have ec : e ≫ pb.fst .. = c := pb.lift_fst ..
  have ed : e ≫ pb.snd .. = d := pb.lift_snd ..
  apply detect
  intro x
  rcases pair.overlaps (ptMap e x) with q|q
  · let j := pb.lift (𝟙 _) (𝟙 _) (f := g) (g := g) (by simp)
    have pj : BProper j := by
      refine .of_comp ?_ (pair.properLeft.base (pb.isPullback g g).flip).rep
      rw [show j ≫ pb.fst .. = 𝟙 _ from pb.lift_fst ..]
      exact .id _
    have t := pb.isPullback e j
    refine ⟨_,_,pj.base t.flip,by rw [t.range_ptMap]; exact q,fun s => ?_⟩
    refine (hc.base s).eq ?_
    have eq : pb.fst e j ≫ c = pb.fst e j ≫ d := by
      rw [← ec,← ed,← Category.assoc,t.w,Category.assoc,pb.lift_fst,
        ← Category.assoc (pb.fst e j), t.w, Category.assoc, pb.lift_snd]
    rw [eq]; exact hd.base s
  · have t := pb.isPullback u i
    rw [← ptMap_comp, ← Category.assoc, ec,hc.1] at q
    refine ⟨_,_,pair.properRight.base t.flip,by rw [t.range_ptMap]; exact q,fun s => ?_⟩
    obtain ⟨α,w⟩ := Q.exists_fit (s.paste_horiz sq) t.w.symm
    exact (h ⟨_,hc.base s⟩ w).trans (h ⟨_,hd.base s⟩ w).symm

variable [Orientation k] [FlatAPI k] [ProjLineAPI k] [CycleRelAPI k]

lemma glue (pair : DescentPair g i) (h : Agree P Q) (rep : BRep f) :
    ∃ γ : Op f, γ.HasDegree d ∧ γ.base P.sq = P.α ∧ γ.base Q.sq = Q.α := by
  have := pair.mono
  let L : Quilt f d := {
    rep := rep
    patch := fun u v _ μ => P.Fit u v μ ∨ Q.Fit u v μ
    square := fun e => e.elim Fit.sq Fit.sq
    degree := fun e => e.elim Fit.deg Fit.deg
    base := fun e => by intros; exact e.imp (fun h => h.base _) (fun h => h.base _)
    sep := fun e w => e.elim
      (fun l => w.elim (left pair h l) (h l))
      (fun r => w.elim (fun l => (h l r).symm) (mono r))
    cover := fun x => (pair.cover x).elim
      (fun l => ⟨_,_,_,_,_,_,Or.inl ⟨_,P.start⟩,pair.properLeft,l⟩)
      (fun r => ⟨_,_,_,_,_,_,Or.inr ⟨_,Q.start⟩,pair.properRight,r⟩)
  }
  obtain ⟨γ,hg,b⟩ := L.glue
  exact ⟨γ,hg,b (Or.inl ⟨_,P.start⟩),b (Or.inr ⟨_,Q.start⟩)⟩

end Panel

variable [CycleAPI k] [DimLift k]
variable [Orientation k] [FlatAPI k] [ProjLineAPI k] [CycleRelAPI k]

lemma op_glue {j : D ⟶ R} {m : D ⟶ C}
    (pair : DescentPair g i) (s : IsPullback j m g i) :
    OpGlueSquare j m g i := by
  intro _ _ _ _ f _ _ _ _ _ _ _ d rep sj sm sg si w α β da db e
  let P : Panel f g d := ⟨_,_,_,sg,α,da⟩
  let Q : Panel f i d := ⟨_,_,_,si,β,db⟩
  refine Panel.glue (P := P) (Q := Q) pair ?_ rep
  exact Panel.cross s (α := α.base sj) ⟨rfl,_,rfl,sj,rfl⟩ ⟨s.w.symm,_,w.symm,sm,e.symm⟩

theorem descentAPI : DescentAPI k where
  surj := surj
  kernel := kernel
  glue := op_glue
  lift := lift

end OAI.NumberTheory.Langlands.AG.Descent
