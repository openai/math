module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello.Run.Playbill
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello.Cloud
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello.Debt

/-!
# Short exact sequences for single-seat transitions
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello


open Function
open scoped Classical

variable {E : Point} {X : Sys E.R Area} {D : Deck} {A : Pack D}
variable {c : Run X D} {S T : Stage D c.toll}
variable {i j : Tab D}

lemma Tide.cover (f : Tide S T) (i : Tab D) : Surjective ((c.fade f.le).app i) := by
  refine SQ.incl_surj (c.part_anti f.le i) ?_
  intro x hx
  obtain ⟨y,hy,h⟩ := f.surj i.sub hx
  exact ⟨y,hy,sub_flip h⟩

namespace Knot

variable (k : Knot S T A)

variable (S T A) in
abbrev seam (i : Tab D) :=
  (c.mist A (T.seat A) .wall).quo (c.mist A (S.seat A) .wall) i

include k in
lemma graph (i : Tab D) : (c.part S i).Graph (seam A S T i) (Debt T A) where
  total x hx := by
    obtain ⟨u,h⟩ := k.debt i.sub hx
    exact ⟨u,k.smaller hx h,h⟩
  add h g := by simpa using h.sub ((Debt.zero Talk.zero).sub g)
  smul r _ _ h := h.smul r
  zero _ _ _ _ h s := h.silent i.sub (k.silent s)

def owing : (c.concert S).Hom (c.seam A (S.seat A) (T.seat A)) where
  app i := (k.graph i).via
  map_res {j i} l z := by
    obtain ⟨x,hx,rfl⟩ := (c.part S i).exists_cls z
    obtain ⟨u,hu,h⟩ := (k.graph i).total x hx
    obtain ⟨y,hy,a⟩ := (c.duet S l).total x hx
    have d : Debt T A y (Cloud.gate X A l u) := by
      rw [Cloud.gate]
      split
      · exact k.outside a j.sub ‹_› h
      · exact k.packed hx a j.sub i.ok.1 ‹_›
    rw [c.cast l hx a,(k.graph i).via_cls hx hu h,
      (k.graph j).via_cls hy (k.smaller hy d) d]
    exact (Cloud.res (c.mist A _ _) (c.mist A _ _) l hu).symm

lemma exact : Board.Exact (c.fade k.le) k.owing := by
  intro i
  change SES _ (k.graph i).via
  refine ⟨SQ.incl_inj (c.part_anti k.le i) (fun _ _ => k.silent),?_,?_⟩
  · intro z
    constructor
    · obtain ⟨x,hx,rfl⟩ := (c.part S i).exists_cls z
      obtain ⟨u,hu,h⟩ := (k.graph i).total x hx
      rw [(k.graph i).via_cls hx hu h,SQ.cls_eq_zero _ hu]
      exact fun d => ⟨_,c.fade_cls k.le ((k.zero_iff hx h).mp d)⟩
    · rintro ⟨z,rfl⟩
      obtain ⟨x,hx,rfl⟩ := (c.part T i).exists_cls z
      rw [c.fade_cls k.le hx,(k.graph i).via_cls (Talk.earlier hx k.le)
        (Submodule.zero_mem _) (Debt.zero hx),SQ.cls_zero]
  · intro z
    obtain ⟨u,hu,rfl⟩ := (seam A S T i).exists_cls z
    obtain ⟨x,hx,h⟩ := k.surj i.sub hu
    exact ⟨_,(k.graph i).via_cls hx hu h⟩

end Knot

/-- A single flood. -/
structure Rise (S T : Stage D c.toll) (A : Pack D) : Prop extends S.One T A where
  flood : (S.seat A).Flood (T.seat A)

namespace Rise

variable (S T A) in
abbrev pool (i : Tab D) :=
  (c.mist A (T.seat A) .all).quo
    (c.mist A (T.seat A) .wall ⊓ c.mist A (S.seat A) .all) i

variable (S T A) in
def Filled {I} (u : ambient X I) (x : Verse X D I) :=
  Silent S x ∧ u - x A ∈ c.mode T I A .all

variable (k : Rise S T A)

include k

lemma tide : Tide S T := Tide.one k.toOne k.flood

lemma graph (i : Tab D) : (pool A S T i).Graph (c.part T i) (Filled A S T) where
  total _ hu := k.tide.realize i.sub hu.1 hu.2
  add h g := by
    refine ⟨(c.rest S _).add_mem h.1 g.1,?_⟩
    rw [Pi.add_apply,add_sub_add_comm]
    exact Submodule.add_mem _ h.2 g.2
  smul r _ _ h := by
    refine ⟨(c.rest S _).smul_mem r h.1,?_⟩
    rw [Pi.smul_apply,← smul_sub]
    exact Submodule.smul_mem _ _ h.2
  zero _ _ _ _ h d := k.toOne.silent h.1 (sub_end (sub_flip h.2) d)

lemma carried (l : j ≤ i) {x y u} (a : Arrow T (Tab.inc l) x y)
    (h : Filled A S T u x) :
    Filled A S T (Cloud.gate X A l u) y := by
  refine ⟨(a.earlier k.le).silent j.sub i.ok.1 h.1,?_⟩
  unfold Cloud.gate
  split
  · rename_i ai
    refine sub_chain ?_ (sub_flip (c.of_sheet ((a A).outside ai)))
    rw [← map_sub]
    exact c.still_proj (Tab.inc l) ai h.2
  · rw [LinearMap.zero_apply,zero_sub,Submodule.neg_mem_iff]
    exact a.quiet_packed j.sub i.ok.1 ‹_› (fun _ ne => k.toOne.silent_else h.1 ne)

def filling : (c.pool A (S.seat A) (T.seat A)).Hom (c.concert T) where
  app i := (k.graph i).via
  map_res {j i} l z := by
    obtain ⟨u,hu,rfl⟩ := (pool A S T i).exists_cls z
    obtain ⟨x,hx,h⟩ := (k.graph i).total u hu
    obtain ⟨y,hy,a⟩ := (c.duet T l).total x hx
    rw [(k.graph i).via_cls hu hx h,c.cast l hx a]
    unfold Run.pool
    rw [Cloud.res _ _ l hu]
    exact (k.graph j).via_cls (Cloud.push
      (u := c.mist A _ _ ⊓ c.mist A _ _) l hu) hy (k.carried l a h)

lemma exact : Board.Exact k.filling (c.fade k.le) := by
  intro i
  change SES (k.graph i).via _
  refine ⟨(pool A S T i).inj (fun u hu => ?_),?_,k.tide.cover i⟩
  · obtain ⟨x,hx,h⟩ := (k.graph i).total u hu
    rw [(k.graph i).via_cls hu hx h,SQ.cls_eq_zero _ hx]
    exact fun z => sub_end h.2 (z A)
  · intro z
    constructor
    · obtain ⟨x,hx,rfl⟩ := (c.part T i).exists_cls z
      rw [c.fade_cls k.le hx,SQ.cls_eq_zero _ (Talk.earlier hx k.le)]
      intro s
      exact ⟨_,(k.graph i).via_cls ⟨k.toOne.kernel_wall i.sub hx s,s A⟩ hx ⟨s,by simp⟩⟩
    · rintro ⟨z,rfl⟩
      obtain ⟨u,hu,rfl⟩ := (pool A S T i).exists_cls z
      obtain ⟨x,hx,h⟩ := (k.graph i).total u hu
      rw [(k.graph i).via_cls hu hx h,c.fade_cls k.le hx,
        SQ.cls_eq_zero _ (Talk.earlier hx k.le)]
      exact h.1

end Rise

namespace Run

variable (c S i)

private def tailQ (s : Set (Pack D)) : SQ E.R (Verse X D i.face) where
  den := (c.part S i).den
  num :=
    { carrier := {x | Talk S x ∧ ∀ A ∈ s, x A ∈ c.mode S i.face A .all}
      zero_mem' := ⟨Talk.zero,fun _ _ => Submodule.zero_mem _⟩
      add_mem' hx hy := ⟨hx.1.add hy.1,fun A h => Submodule.add_mem _ (hx.2 A h) (hy.2 A h)⟩
      smul_mem' r _ hx := ⟨hx.1.smul r,fun A h => Submodule.smul_mem _ r (hx.2 A h)⟩ }

private lemma tail_next {s} (n : Segments.Next Set.univ s A) :
    E.length (c.tailQ S i s).ob =
    E.length (c.tailQ S i (insert A s)).ob + E.length ((c.shell A (S.seat A)).val i) := by
  let t := c.tailQ S i s
  let u := c.tailQ S i (insert A s)
  let v := (c.mist A (S.seat A) .all).quo (c.mist A (S.seat A) .wall) i
  let f : Verse X D i.face →ₗ[E.R] ambient X i.face := LinearMap.proj A
  have l : u ≤ t := ⟨fun _ hx => ⟨hx.1,fun B h => hx.2 B (.inr h)⟩,le_rfl⟩
  have r : t.Respects v f := ⟨fun _ hx =>
    (hx.1 A).wall i.sub (fun B lt => hx.2 B (n.pred trivial lt)),fun _ _ h => h A⟩
  suffices SES (SQ.incl l) (t.push v f r) from this.length
  refine ⟨SQ.incl_inj l (fun _ _ => id),?_,t.push_surj v f r ?_⟩
  · intro z
    constructor
    · obtain ⟨x,hx,rfl⟩ := t.exists_cls z
      rw [t.push_cls v f r hx,v.cls_eq_zero (r.num hx)]
      refine fun h => ⟨_,SQ.incl_cls l (x:=x) ⟨hx.1,?_⟩⟩
      rintro B (rfl|b)
      · exact h
      exact hx.2 B b
    · rintro ⟨z,rfl⟩
      obtain ⟨x,hx,rfl⟩ := u.exists_cls z
      rw [SQ.incl_cls l hx,t.push_cls v f r (l.1 hx),v.cls_eq_zero (r.num (l.1 hx))]
      exact hx.2 A (.inl rfl)
  · intro y hy
    obtain ⟨x,hx,p,h⟩ := start_measured i.sub hy
    refine ⟨x,⟨hx,fun B b => ?_⟩,sub_flip h⟩
    rw [p B (lt_of_not_ge (n.unless b))]
    exact Submodule.zero_mem _

lemma vertex_price :
    E.length ((c.concert S).val i) =
      ∑ A, E.length ((c.shell A (S.seat A)).val i) := by
  have ini : c.tailQ S i ∅ = c.part S i := by
    refine SQ.ext (Submodule.ext fun x => ⟨And.left,fun g => ⟨g,by simp⟩⟩) rfl
  have : Subsingleton (c.tailQ S i Set.univ).ob :=
    SQ.subsingleton_iff _ |>.mpr (fun _ hx A => hx.2 A trivial)
  simpa only [E.length_subsingleton (c.tailQ S i Set.univ).ob,zero_add,Set.Finite.toFinset_univ]
    using Segments.induct (α:=Pack D) Set.finite_univ
      (fun s => E.length (c.part S i).ob = E.length (c.tailQ S i s).ob +
        ∑ A ∈ s.toFinite.toFinset, E.length ((c.shell A (S.seat A)).val i))
      (by rw [Set.Finite.toFinset_empty]; simp; rw [ini])
      (fun s A n h => by
        rw [h,c.tail_next S i n,Set.Finite.toFinset_insert,
          Finset.sum_insert (by simpa only [Set.Finite.mem_toFinset] using n.fresh),add_assoc])

lemma concert_price (d : ∀ A, (c.shell A (S.seat A)).Dry) :
    (c.concert S).Dry ∧ (c.concert S).total.euler =
      ∑ A, (c.shell A (S.seat A)).total.euler :=
  Board.bill _ _ (fun A _ => d A) (c.vertex_price S)

end Run

end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello
