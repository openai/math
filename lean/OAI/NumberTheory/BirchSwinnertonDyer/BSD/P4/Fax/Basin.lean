module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Route
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Crossing
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Killed
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.WordFrame
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlot.QDetect

/-!
# Detection on sectors
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax
open _root_.CategoryTheory CategoryTheory P2 P3 SharedCat TopologicalSpace
section
variable {F : Level} {p : Nat.Primes}

lemma basins (P : Clopens (PhasePlace p) → Prop)
    (base : ∀ i : F.G, P (basin p i))
    (pair : ∀ (U V : Clopens _), Disjoint (U : Set (PhasePlace p)) (V : Set (PhasePlace p)) →
      P U → P V → P (U ⊔ V)) :
    P ⊤ := by
  classical
  let pile (s : Finset F.G) : Clopens (PhasePlace p) :=
    ⟨{z | F.res z.transport ∈ s}, (isClopen_discrete (s : Set F.G)).preimage
        (F.continuous_res.comp PhasePlace.continuous_transport)⟩
  rw [show ⊤ = pile Finset.univ by ext; simp [pile]]

  refine Finset.Nonempty.cons_induction (motive := fun s _ => P (pile s)) ?_ ?_ Finset.univ_nonempty
  · intro a
    simpa [pile,basin] using base a
  · intro a s h _ ih
    rw [show pile (s.cons a h) = basin p a ⊔ pile s by ext; simp [pile,basin]]
    refine pair _ _ (Set.disjoint_left.mpr ?_) (base a) ih
    exact fun z (e : F.res z.transport = a) hz => h (e ▸ hz)

abbrev mask (h : Cut ℝ) (U : Clopens (PhasePlace p)) : Cut Pole :=
  ⟨h.val • Pole.sector (.finite p) U, smul_nonneg h.2 (Pole.sector_nonneg _ _)⟩

lemma mask_pair (h : Cut ℝ) (U V : Clopens (PhasePlace p))
    (d : Disjoint (U : Set (PhasePlace p)) (V : Set (PhasePlace p))) :
    mask h U + mask h V = mask h (U ⊔ V) ∧ apart (mask h U).val (mask h V).val := by
  constructor
  · apply Subtype.ext
    change _ • _ + _ • _ = _ • _
    rw [← smul_add]
    congr 1
    ext x
    induction x using PlaceOver.lab_cases (.finite p) with
    | onLab x =>
      classical
      simp [Pole.sector_lab]
      change _ = @ite ℝ (x ∈ U ∨ x ∈ V) (Classical.propDecidable _) 1 0
      by_cases e : x ∈ U
      · have : x ∉ V := Set.disjoint_left.mp d e
        simp [e,this]
      · simp [e]
    | off x hx => simp [Pole.sector_off _ _ hx]
  · intro x

    induction x using PlaceOver.lab_cases (.finite p) with
    | onLab x =>
      by_cases e : x ∈ U
      · have : x ∉ V := Set.disjoint_left.mp d e
        right; simp [Pole.sector_lab,this]
      · left; simp [Pole.sector_lab,e]
    | off x hx => simp [Pole.sector_off _ _ hx]

end

namespace Page

variable {R : Realization} [R.World] {I : Type} [Finite I] [LinearOrder I]
  {ℓ : Nat.Primes} {S : Sense R ℓ I}
  {t : STw ℓ I} {x : Wrd I} {p : Page S} {X : Obj S.P}

abbrev head (v : Page S) (i : I) (q : Cut Pole) : Page S :=
  ⟨STw.ordPin ℓ i q :: v.ps⟩

lemma head_restr (v : Page S) (i : I) {a b : Cut Pole} (l : b ≤ a) :
    (v.head i a).Edge (v.head i b) :=
  S.restr_of_le fun _ e =>
    match List.mem_cons.mp e with
    | .inl e => ⟨_,List.mem_cons_self,e.symm ▸ OrderHomClass.mono (STw.ordPin ℓ i) l⟩
    | .inr k => ⟨_,List.mem_cons.mpr (.inr k),le_rfl⟩



lemma Edge.hom_eval {q : Page S} (e : p.Edge q) (t : STw ℓ I) (x : Wrd I) :
    (e.turn t).hom x =
      ((evaluation _ _).obj t ⋙ sections _ _).map (S.res x e) := by
  rw [Turn.hom,QSlot.Step.hom_eq_res]; rfl


def Fades (f : X ⟶ p.sec t x) (q : Page S) : Prop :=
  ∀ e : p.Edge q, f ≫ (e.turn t).hom x = 0

open scoped Cut

lemma fades_pair (v : Page S) (i : I) {a b c : Cut Pole}
    (eq : a+b=c) (d : apart a.val b.val) (f : X ⟶ p.sec t x)
    (l : Fades f (v.head i a)) (r : Fades f (v.head i b)) :
    Fades f (v.head i c) := by
  subst c
  intro e
  have go {q} (h : (v.head i (a+b)).Edge q) (w : Fades f q) :
      (f ≫ (e.turn t).hom x) ≫ (h.turn t).hom x = 0 ≫ (h.turn t).hom x := by
    rw [Category.assoc,Turn.hom_trans,Limits.zero_comp]
    exact w (e.trans h)
  have L := go (head_restr v i le_self_add) l
  have R' := go (head_restr v i le_add_self) r
  rw [Edge.hom_eval (head_restr v i le_self_add)] at L
  rw [Edge.hom_eval (head_restr v i le_add_self)] at R'
  exact QSlot.ext_pair ((evaluation _ _).obj t ⋙ sections _ _) (map_add _ _ _).symm
    (S.reg_of_acyclic x (S.acyclic_ordPin_pair x i d) (S.killed List.mem_cons_self)) (head_restr v i le_self_add x) (head_restr v i le_add_self x) L R'


lemma Fades.zero {f : X ⟶ p.sec t x} {q : Page S} (h : Fades f q)
    (e : p.Edge q) (e' : q.Edge p) : f = 0 := by
  simpa [Turn.hom_trans] using congrArg (· ≫ (e'.turn t).hom x) (h e)

end Page

namespace Route

variable {C : Context} {W : WX C} [Subsingleton W.α]
    {i j : W.I} {E : Cut Seam} (r : Route i j E) (m : Msg)
    (h : Cut ℝ) (w : W.Probe)

include r

abbrev sector (_ : Route i j E) (U : Clopens (PhasePlace m.p)) : Page w.sense :=
  Page.head ⟨[LegTwist.edgeCut i j E]⟩ i (mask h U)

lemma page_joint :
    ((r.joint m h).page w).ps = [LegTwist.edgeCut i j E,
      STw.ordPin w.p i (m.depthCut h)] := by

  change [(w.tw W.dial).cut _,(w.tw W.dial).cut _] = _
  rw [W.tw_edgeCut,W.tw_pinCut]; rfl

variable {U : Clopens (PhasePlace m.p)} {B : Cut Seam}

private lemma from_other (s : Route i j B)
    (k : w.sense.Killed (r.sector m h w U).ps (LegTwist.edgeCut i j B)) :
    ((s.joint m h).page w).Edge (r.sector m h w U) := by
  rw [Page.Edge,s.page_joint,w.sense.restr_cons,w.sense.restr_cons]
  refine ⟨k,(w.sense.killed List.mem_cons_self).mono
    (OrderHomClass.mono (STw.ordPin w.p i) ?_),w.sense.restr_nil _⟩
  exact smul_le_smul_of_nonneg_left (Pole.sector_le _ _) h.2

lemma clip (U) : ((r.joint m h).page w).Edge (r.sector m h w U) :=
  from_other r m h w r (w.sense.killed (.tail _ (.head _)))

private lemma unclip : (r.sector m h w ⊤).Edge ((r.joint m h).page w) := by
  rw [Page.Edge,r.page_joint]
  have eq : mask h (p := m.p) ⊤ = m.depthCut h :=
    Subtype.ext (by rw [mask]; simp)
  change w.sense.Restr [STw.ordPin w.p i (mask (p := m.p) h ⊤),_] _
  rw [eq]
  exact w.sense.restr (List.Perm.swap ..).subset


lemma cross (s : Route i j B) (e : Incidence.Bounds m.p U E B h) :
    ((s.joint m h).page w).Edge (r.sector m h w U) := by
  apply from_other
  have t := w.sense.killed_bounds_sector r.ne m.p E B r.compact s.compact h U
    (mask h U) rfl e
  exact t.res (w.sense.restr (List.Perm.swap ..).subset)

lemma sector_detect (F : Level) {X : Obj w.sense.P} {x : Wrd W.I} {t}
    (f : X ⟶ ((r.joint m h).page w).sec t x)
    (test : ∀ a : F.G, f ≫ ((r.clip m h w (basin m.p a)).turn t).hom x = 0) :
    f = 0 :=
  (basins (fun U => Page.Fades f (r.sector m h w U)) (fun a _ => test a)
    (fun _ _ d => Page.fades_pair _ _ (mask_pair h _ _ d).1 (mask_pair h _ _ d).2 f)).zero
      (r.clip m h w ⊤) (r.unclip m h w)

end Route
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax
