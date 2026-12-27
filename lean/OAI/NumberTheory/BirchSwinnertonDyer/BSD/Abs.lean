module
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Shade
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.TTb
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Txn.Rel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Marker


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Time
open CategoryTheory Limits
open SharedCat P2 Log

variable {α β I J : Type} {b : Budget α} {c : Budget β}

namespace Marker

variable (a d : Marker b.u) (x : I)

/-- The budgeted unary cut at axis x. -/
def atCut : Cut (TTb b I) := LegTwist.pinCut x ⟨a.pole,a.pole_nonneg⟩

lemma atCut_add : a.atCut x + d.atCut x = (a+d).atCut x :=
  Subtype.ext (map_add (LegTwist.unary x) a.pole d.pole).symm

lemma atCut_mono (h : a.pole ≤ d.pole) : a.atCut x ≤ d.atCut x :=
  (LegTwist.unary_le_unary ..).mpr h

lemma atCut_compl (U : α → Zone) :
    (a.cut U).atCut x + (a.cut fun i => (U i)ᶜ).atCut x = a.atCut x :=
  Subtype.ext ((map_add (LegTwist.unary x) _ _).symm.trans
    (congrArg _ (a.cut_compl U)))

lemma atCut_empty (U : α → Zone) (e : ∀ i t, t ∈ (a i).times → t ∉ U i) :
    (a.cut U).atCut x = 0 := by
  apply Subtype.ext
  suffices e' : (a.cut U).pole = 0 by simp [atCut,e']
  refine Ctrl.ext (funext fun i => ?_)
  change (U i).cut (a i) = 0
  refine le_antisymm ?_ ((U i).cut_nonneg (a.nonneg i))
  rintro (_|z)
  · simp
  rw [Zone.cut_inr]
  split
  · rename_i h
    exact le_of_not_gt (fun n => e i z.t ⟨_,n⟩ h)
  · exact le_rfl

lemma atCut_cut (U V : α → Zone) (h : ∀ i t, t ∈ U i → t ∈ V i) :
    (a.cut U).atCut x ≤ (a.cut V).atCut x := by
  rw [show U = fun i => U i ∩ V i from funext fun i =>
    Zone.ext fun t => (and_iff_left_of_imp (h i t)).symm, a.cut_inter]
  exact atCut_mono _ _ _ (cut_le _ _)

end Marker

section
variable {C D : Type*} [Category* C] [Category* D]

def MarkCRT (X : TTb b I ⥤ C) : Prop :=
  ∀ (x : I) (a d : Marker b.u), apart a.pole d.pole →
    CartSq X (a.atCut x) (d.atCut x)

variable [Preadditive C] [Preadditive D]

def Marked (X : TTb b I ⥤ C) (x : I) : Prop :=
  ∃ a : Marker b.u, QSlot.Killed X (a.atCut x)

def Paints {X : TTb b I ⥤ C} (x : I) (U : α → Zone) (e : X ⟶ X) : Prop :=
  ∀ a : Marker b.u, QSlot.Killed X (a.atCut x) →
    Shade ((a.cut U).atCut x) ((a.cut fun i => (U i)ᶜ).atCut x) e

open Classical in
/-- Absolute step projector. Use with `MarkCRT X` and `Marked X x`.
For every witnessing marker, it is the Shade projector of the
corresponding band. -/
@[no_expose] def paint (X : TTb b I ⥤ C) (x : I) (U : α → Zone) : X ⟶ X :=
  if h : ∃ e : X ⟶ X, Paints x U e then h.choose else 0

variable {X Y : TTb b I ⥤ C} {x : I} {a : Marker b.u}

lemma Marked.map (h : Marked X x) (K : C ⥤ D) [K.Additive] :
    Marked (X ⋙ K) x := by
  obtain ⟨a,h⟩ := h
  refine ⟨a,fun d => ?_⟩
  exact (congrArg K.map (h d)).trans (K.map_zero _ _)

lemma Marked.of_epi (h : Marked X x) (f : X ⟶ Y) [∀ d, Epi (f.app d)] :
    Marked Y x :=
  h.imp fun _ k => k.of_epi f

omit [Preadditive C] [Preadditive D] in
lemma MarkCRT.map (h : MarkCRT X) (K : C ⥤ D) [PreservesFiniteLimits K] :
    MarkCRT (X ⋙ K) :=
  fun x a b ap => (h x a b ap).map K

namespace MarkCRT
variable (h : MarkCRT X)
include h

omit [Preadditive C] in
lemma sq (x : I) (a d : Marker b.u) (U : α → Zone) :
    CartSq X ((a.cut U).atCut x) ((d.cut fun i => (U i)ᶜ).atCut x) :=
  h _ _ _ (a.cut_apart _ U)

private lemma ex (k : QSlot.Killed X (a.atCut x)) (U : α → Zone) :
    ∃ e : X ⟶ X, Shade ((a.cut U).atCut x) ((a.cut fun i => (U i)ᶜ).atCut x) e :=
  (h.sq _ _ _ _).exists_shade ((a.atCut_compl x U).symm ▸ k)

lemma shade (k : QSlot.Killed X (a.atCut x)) (U : α → Zone) :
    Shade ((a.cut U).atCut x) ((a.cut fun i => (U i)ᶜ).atCut x) (paint X x U) := by
  have hp : ∃ e : X ⟶ X, Paints x U e := by
    obtain ⟨e,he⟩ := h.ex k U
    refine ⟨e,fun d kd => ?_⟩
    obtain ⟨e',he'⟩ := h.ex kd U
    rwa [he.eq he' (h.sq _ _ _ _) (h.sq _ _ _ _)]
  rw [paint,_root_.dite_eq_left hp]
  exact hp.choose_spec _ k

lemma eq_paint (m : Marked X x) {e : X ⟶ X} {U : α → Zone}
    (t : Shade ((a.cut U).atCut x) ((a.cut fun i => (U i)ᶜ).atCut x) e) :
    e = paint X x U :=
  m.elim fun _ k => t.eq (h.shade k U) (h.sq _ _ _ _) (h.sq _ _ _ _)

@[reassoc] lemma natural (h' : MarkCRT Y)
    (m : Marked X x) (m' : Marked Y x) (U : α → Zone) (f : X ⟶ Y) :
    paint X x U ≫ f = f ≫ paint Y x U :=
  m.elim fun _ k => m'.elim fun _ k' =>
    (h.shade k U).natural (h'.shade k' U) (h'.sq _ _ _ _) (h'.sq _ _ _ _) f

@[reassoc] lemma central (m : Marked X x) (U : α → Zone) (f : X ⟶ X) :
    paint X x U ≫ f = f ≫ paint X x U :=
  h.natural h m m U f

lemma natural_sat (h' : MarkCRT Y) (m : Marked X x) (m' : Marked Y x)
    (U : α → Zone) {d} (f : Sat X Y d) :
    f.prepend (paint X x U) = f.append (paint Y x U) :=
  m.elim fun _ k => m'.elim fun _ k' =>
    (h.shade k U).natural_sat (h'.shade k' U) (h'.sq _ _ _ _) (h'.sq _ _ _ _) f

lemma paint_empty (k : QSlot.Killed X (a.atCut x))
    (U : α → Zone) (e : ∀ i t, t ∈ (a i).times → t ∉ U i) :
    paint X x U = 0 := by
  have z := h.shade k U
  rw [Marker.atCut_empty _ _ _ e] at z
  exact z.of_zero

variable (m : Marked X x)
include m

lemma paint_bot : paint X x (fun _ => ⊥) = 0 :=
  m.elim fun _ k => h.paint_empty k _ (fun _ _ _ => id)

lemma paint_top : paint X x (fun _ => ⊤) = 𝟙 X := by
  obtain ⟨a,k⟩ := m
  have z := h.shade k (fun _ => ⊤)
  rw [a.atCut_empty x (fun _ => (⊤ : Zone)ᶜ) (by simp)] at z
  exact z.of_zero_right

lemma paint_compl (U : α → Zone) :
    paint X x (fun i => (U i)ᶜ) = 𝟙 _ - paint X x U := by
  symm
  apply h.eq_paint (a := m.choose) m
  rw [show (fun i => (U i)ᶜᶜ) = U by ext; simp]
  exact (h.shade m.choose_spec U).flip

lemma paint_inter (U V : α → Zone) :
    paint X x (fun i => U i ∩ V i) = paint X x U ≫ paint X x V := by
  obtain ⟨a,k⟩ := id m
  symm
  apply h.eq_paint (a := a) m
  refine (h.shade k U).comp (h.shade k V) ?_
    (h.sq x a (a.cut U) V).symm (a.atCut_cut _ _ _ ?_) (a.atCut_cut _ _ _ ?_)
  · rw [show (fun i => U i ∩ V i) = (fun i => V i ∩ U i) from
      funext fun i => Zone.inter_comm ..,a.cut_inter,Marker.atCut_compl]
  · exact fun _ _ n q => n q.1
  · exact fun _ _ n q => n q.2

lemma map_paint (K : C ⥤ D) [K.Additive] [PreservesFiniteLimits K]
    (U : α → Zone) :
    Functor.whiskerRight (paint X x U) K = paint (X ⋙ K) x U :=
  (h.map K).eq_paint (m.map K) ((h.shade m.choose_spec U).map K)

end MarkCRT

end

section
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
variable {X : Sh I (TTb b I) C} {Y : Sh J (TTb c J) D} {x : I} {y : J}

private local instance (K : C ⥤ D) [PreservesFiniteLimits K] :
    PreservesFiniteLimits ((Functor.whiskeringRight (Chart I) C D).obj K) := by
  constructor; intro L _ _; infer_instance

lemma Marked.push (m : Marked X x) (K : C ⥤ D) [K.Additive] :
    Marked ((Sh.push K).obj X) x :=
  m.map ((Functor.whiskeringRight (Chart I) C D).obj K)

omit [Abelian D] in
lemma MarkCRT.push (h : MarkCRT X) (K : C ⥤ D) [PreservesFiniteLimits K] :
    MarkCRT ((Sh.push K).obj X) :=
  h.map ((Functor.whiskeringRight (Chart I) C D).obj K)

lemma MarkCRT.push_paint (h : MarkCRT X) (m : Marked X x)
    (K : C ⥤ D) [K.Additive] [PreservesFiniteLimits K] (U : α → Zone) :
    (Sh.push K).map (paint X x U) = paint ((Sh.push K).obj X) x U :=
  h.map_paint m ((Functor.whiskeringRight (Chart I) C D).obj K) U

lemma Marked.sections [Finite I] (m : Marked X x) : Marked (Γ X) x :=
  m.map (P2.sections I C)

lemma MarkCRT.sections [Finite I] (h : MarkCRT X) : MarkCRT (Γ X) :=
  h.map (P2.sections I C)

lemma MarkCRT.sections_paint [Finite I] (h : MarkCRT X) (m : Marked X x) (U : α → Zone) :
    Γmap (paint X x U) = paint (Γ X) x U :=
  h.map_paint m (P2.sections I C) U

variable [Finite I] [LinearOrder I] [Finite J] [LinearOrder J]
variable {K : C ⥤ D} [K.Additive]

section
variable {T U : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
  {τ : TMap T U} {F : Sh I T C} {G : Sh J U D}

/-- Shade projectors commute along a transaction (useful for other CRT
arguments also). -/
lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Txn.shade
    {p q : Cut T} {p' q' : Cut U} {e : F ⟶ F} {f : G ⟶ G}
    (S : Txn K τ F G) (h : Shade p q e) (k : Shade p' q' f)
    (s : CartSq G (τ.cut p) q') (t : CartSq G p' (τ.cut q)) :
    S.NatRel S e f :=
  fun _ => NatTrans.congr_app ((h.sections.map K).natural_tmap k.sections τ
    s.sections t.sections S.iso.hom) _
end

/-- The new marker times are still the old marker times at new indices.
No condition on being marking. -/
def Sync (τ : TMap (TTb b I) (TTb c J)) (r : β → α) (x : I) (y : J) : Prop :=
  ∀ a : Marker b.u, ∃ d : Marker c.u, ∀ U : α → Zone,
    τ.cut ((a.cut U).atCut x) = (d.cut (U ∘ r)).atCut y

omit [Finite I] [LinearOrder I] [Finite J] [LinearOrder J] in
lemma sync_of_reindex (τ : TMap (TTb b I) (TTb c J))
    (r : β → α) (hr : Bound.Lin c.u (b.u ∘ r))
    (h : ∀ a : Marker b.u,
      τ.cut (a.atCut x) = (a.reindex r hr).atCut y) :
    Sync τ r x y :=
  fun a => ⟨a.reindex r hr, fun _ => h _⟩

lemma MarkCRT.txn {τ : TMap (TTb b I) (TTb c J)} {r : β → α}
    (h : MarkCRT X) (k : MarkCRT Y) (m : Marked X x) (n : Marked Y y)
    (z : Sync τ r x y) (S : Txn K τ X Y) (U : α → Zone) :
    S.NatRel S (paint X x U) (paint Y y (U ∘ r)) := by
  obtain ⟨a,ma⟩ := m
  obtain ⟨e,ne⟩ := n
  obtain ⟨d,t⟩ := z a
  apply S.shade (h.shade ma U) (k.shade ne (U ∘ r)) <;> rw [t]
  · exact k.sq _ _ _ _
  · exact k.sq _ _ _ _

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Time
