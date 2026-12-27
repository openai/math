module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.PtDetect
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.PtHigh
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PtSlot
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PMat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Reps
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Obj.Vector
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.BiAdd.Change
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.QuotConc

/-!
# Vector comparison rules on matrix sheaves
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open _root_.CategoryTheory CategoryTheory Limits Filter BSD.SharedCat

variable {I J K : Type*} [Finite I] [LinearOrder I] [Finite J] [LinearOrder J]
variable [Finite K] [LinearOrder K]
variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {U : Type*} [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
variable {V : Type*} [AddCommGroup V] [Preorder V] [IsOrderedAddMonoid V]
variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
variable [Abelian C] [Abelian D] [Abelian E]

variable {A B H : Type}
variable [AddCommGroup A] [PartialOrder A]
variable [AddCommGroup B] [PartialOrder B]
variable [AddCommGroup H] [PartialOrder H]

variable [IsOrderedAddMonoid A] [IsDirectedOrder A]
variable [IsOrderedAddMonoid B] [IsDirectedOrder B]
variable [IsOrderedAddMonoid H] [IsDirectedOrder H]
universe h
variable {P Q R : Type*} [Category.{h} P] [Category.{h} Q] [Category.{h} R]
variable [Preadditive P] [Preadditive Q] [Preadditive R]
variable {r : RayData I A T} {s : RayData J B U} {t : RayData K H V}

section
variable {X : Sh I T (Obj P)} {Y : Sh J U D} {Z : Sh K V (Obj R)}
variable {ps : List (Cut T)}

omit [IsOrderedAddMonoid A] [IsDirectedOrder A] in
private theorem epi_high [IsOrderedAddMonoid A] [IsDirectedOrder A]
    {P : Type*} [Category.{h} P] [Preadditive P] {r : RayData I A T}
    {X : Sh I T (Obj P)} {ps : List (Cut T)} (hX : IsPMat r X) (hp : QSlot.Regular X ps) :
    ∀ᶠ x in r.high, Epi ((Γmap (QSlot.π X ps)).app x) := by
  exact hp.epi_high hX.conc_high

variable [HasVectors P] [HasVectors D]

omit [IsOrderedAddMonoid A] [IsDirectedOrder A] in
theorem IsPMat.spannedHigh [VectorSpan P] [VectorSpanned P] (hX : IsPMat r X) :
    r.SpannedHigh X :=
  hX.repr_high.mono fun _ => (Obj.spanned_iff _).mpr

theorem IsPMat.pt_slot (hX : IsPMat r X) (hp : QSlot.Regular X ps) :
    ∀ᶠ x in r.high, ∀ v : Vec ((Γ (QSlot X ps)).obj x),
      ∃ a : Pt X, a.ap (QSlot.π X ps) = ⟨x,v⟩ := by
  filter_upwards [epi_high hX hp] with x hx
  have : Projective (vunit (Obj P)) := inferInstanceAs <| Projective ((reps P).obj (vunit P))
  intro v
  let π := (Γmap (QSlot.π X ps)).app x
  have : Epi π := hx
  refine ⟨⟨x,Vec.mk (Projective.factorThru v.hom π)⟩, Pt.mk_eq_mk.mpr ?_⟩
  exact Vec.ext (Projective.factorThru_comp _ _)

namespace Pt

section
omit [LinearOrder J]

omit [IsOrderedAddMonoid A] [IsDirectedOrder A] [IsOrderedAddMonoid B] [IsDirectedOrder B]
  [LinearOrder I] in
lemma Flow.congr_deg [HasVectors C] {X' : Sh I T C} {f : Pt X' → Pt Y} (hf : Flow r s f)
    {x y : Pt X'} (h : x.deg = y.deg) : (f x).deg = (f y).deg := by
  obtain ⟨_,_,eq⟩ := hf.follows
  rw [eq,eq,h]

variable (hX : IsPMat r X) (hp : QSlot.Regular X ps) (hY : s.IsWeak Y)
variable {f g : Pt (QSlot X ps) → Pt Y} (hf : Flow r s f) (hg : Flow r s g)

include hX hp hY hf hg

theorem le_slot
    (h : ∀ a : Pt X, f (a.ap (QSlot.π X ps)) ≤ g (a.ap (QSlot.π X ps)))
    (x : Pt (QSlot X ps)) : f x ≤ g x := by
  refine le_high hY hf hg x ?_ ?_
  · have := deg_mono (h ⟨x.deg,0⟩)
    exact (hf.congr_deg (by rfl)).le.trans (this.trans (hg.congr_deg (by rfl)).le)
  · filter_upwards [hX.pt_slot hp] with _ hx
    intro v
    obtain ⟨a,e⟩ := hx v
    rw [← e]
    exact h a

theorem eq_slot
    (h : ∀ a : Pt X, f (a.ap (QSlot.π X ps)) = g (a.ap (QSlot.π X ps)))
    (x : Pt (QSlot X ps)) : f x = g x := by
  apply eq_of_le (le_slot hX hp hY hf hg (fun a => (h a).le) x)
  have := congrArg deg (h ⟨x.deg,0⟩)
  exact (hf.congr_deg (by rfl)).trans (this.trans (hg.congr_deg (by rfl)))

end
end Pt
end

section

variable [HasVectors C] [HasVectors D] [HasVectors E]
variable {F : C ⥤ D} {G : D ⥤ E} {K' : C ⥤ E}
variable [Vec.Push F] [Vec.Push G] [Vec.Push K']
variable {X : Sh I T C} {Y : Sh J U D} {Z : Sh K V E}

namespace Pt

section
omit [LinearOrder I] [LinearOrder J] [LinearOrder K]

/-- Expressions induced by morphisms on vectors, after a specified
coefficient change. This property lets us extend identities from a
spanning family. -/
def Linear (F : C ⥤ D) [Vec.Push F] (f : Pt X → Pt Y) : Prop :=
  ∀ d, ∃ e, ∃ k : F.obj ((Γ X).obj d) ⟶ (Γ Y).obj e,
    ∀ v, f ⟨d,v⟩ = ⟨e,(Vec.push F v).ap k⟩

namespace Linear
omit [AddCommGroup T] [IsOrderedAddMonoid T]

section
omit [AddCommGroup U] [IsOrderedAddMonoid U] [AddCommGroup V] [IsOrderedAddMonoid V]

variable {f : Pt X → Pt Y} {g : Pt Y → Pt Z}

theorem trans (hf : Linear F f) (hg : Linear G g) :
    letI := Vec.pushComp F G
    Linear (F ⋙ G) (fun x => g (f x)) := by
  let := Vec.pushComp F G
  intro d
  obtain ⟨e,k,h⟩ := hf d
  obtain ⟨e',k',h'⟩ := hg e
  exact ⟨e', G.map k ≫ k', fun v => by dsimp only; erw [h,h',Vec.push_comp,Vec.ap_comp, Vec.push_ap]⟩

theorem change (hf : Linear F f) {F' : C ⥤ D} [Vec.Push F'] (a : F' ⟶ F)
    (unit : (Vec.push F' Vec.one).ap (a.app _) = Vec.push F Vec.one) :
    Linear F' f := by
  intro d
  obtain ⟨e,k,h⟩ := hf d
  refine ⟨e,a.app _ ≫ k,fun v => ?_⟩
  rw [h, Vec.ap_comp, show v = Vec.one.ap v.hom by simp [Vec.ap_one],
    ← Vec.push_ap F', ← Vec.ap_comp (F'.map _), a.naturality, Vec.ap_comp, unit, Vec.push_ap]

theorem trans' (hf : Linear F f) (hg : Linear G g) (a : K' ⟶ F ⋙ G)
    (unit : (Vec.push K' Vec.one).ap (a.app _) = Vec.push G (Vec.push F Vec.one)) :
    Linear K' (fun x => g (f x)) := by
  let := Vec.pushComp F G
  exact (hf.trans hg).change a unit

theorem ap (hf : Linear F f) {Y' : Sh J U D} (g : Y ⟶ Y') :
    Linear F (fun x => (f x).ap g) := by
  intro d
  obtain ⟨e,k,h⟩ := hf d
  exact ⟨e,k ≫ (Γmap g).app _, fun v => by dsimp only; rw [h, Vec.ap_comp]; rfl⟩

end
variable {f : Pt X → Pt Y}
theorem sat (hf : Linear F f) {Y' : Sh J U D} {d : U} (g : Sat Y Y' d) :
    Linear F (fun x => g.pt (f x)) := by
  intro c
  obtain ⟨e,k,h⟩ := hf c
  exact ⟨_,k ≫ g.Γ.app _ _ le_rfl, fun v => by dsimp only; rw [h, Vec.ap_comp]; rfl⟩

theorem id :
    letI := Vec.pushId C
    Linear (𝟭 C) (fun x : Pt X => x) := by
  let := Vec.pushId C
  exact fun d => ⟨d,𝟙 _, fun v => by simp [Vec.push_id]⟩

end Linear
end
end Pt

theorem Txn.linear {τ : TMap T U} (S : Txn F τ X Y) :
    Pt.Linear F S.pt :=
  fun d => ⟨_,(S.app d).hom,fun _ => rfl⟩

variable {μ : BiAdd C D E} [Vec.Prod μ] {τ : TMap₂ T U V}

theorem Stack.linear_right (S : Stack μ τ X Y Z)
    (a : K' ⟶ μ.right (vunit D))
    (unit : (Vec.push K' Vec.one).ap (a.app _) = Vec.prod μ Vec.one Vec.one)
    (y : Pt Y) :
    Pt.Linear K' (fun x => S.pt x y) := by
  intro d
  refine ⟨_, a.app _ ≫ μ.map (𝟙 _) y.val.hom ≫ (S.app d y.deg).hom, fun v => ?_⟩
  simp only [pt, vec, Vec.ap_comp]
  have e : (Vec.push K' v).ap (a.app _) = Vec.prod μ v Vec.one := by
    rw [show v = Vec.one.ap v.hom by simp [Vec.ap_one], ← Vec.push_ap,
      ← Vec.ap_comp, a.naturality, Vec.ap_comp, unit]
    erw [Vec.prod_ap μ Vec.one Vec.one v.hom (𝟙 _), Vec.ap_id]
  erw [e, Vec.prod_ap, Vec.ap_id, Vec.ap_one, Vec.mk_hom]

theorem Stack.linear_left (S : Stack μ τ X Y Z)
    (a : G ⟶ μ.left (vunit C))
    (unit : (Vec.push G Vec.one).ap (a.app _) = Vec.prod μ Vec.one Vec.one)
    (x : Pt X) :
    Pt.Linear G (S.pt x) :=
  S.flip.linear_right a unit x

variable [VectorSpan C] [VectorSpan D]
variable [Vec.SpanPush F]

namespace Pt

omit [LinearOrder I] [LinearOrder J] [AddCommGroup T] [IsOrderedAddMonoid T] in
theorem Linear.le_span {f g : Pt X → Pt Y} (lf : Linear F f) (lg : Linear F g)
    (hY : s.IsWeak Y) (sy : s.SpannedHigh Y)
    {d} {p : Set (Vec ((Γ X).obj d))} (sp : Vec.Span p)
    (high : ∀ v ∈ p, f ⟨d,v⟩ ≤ g ⟨d,v⟩)
    (u) (deg : (f ⟨d,u⟩).deg ≤ (g ⟨d,u⟩).deg) :
    f ⟨d,u⟩ ≤ g ⟨d,u⟩ := by
  refine (Flow.id s).ge_of_high hY deg ?_
  obtain ⟨e,k,h⟩ := lf d
  obtain ⟨e',k',h'⟩ := lg d
  simp only [h,h'] at high deg ⊢
  filter_upwards [sy] with t ht
  intro hte
  have eq : k ≫ (Γ Y).map (homOfLE (deg.trans hte)) =
      k' ≫ (Γ Y).map (homOfLE hte) := by
    apply (sp.push F).ext ht
    rintro _ ⟨v,hv,rfl⟩
    rw [Vec.ap_comp, Vec.ap_comp]
    exact val_ap_of_le ((high v hv).trans (le_raise _ hte))
  exact ⟨deg.trans hte, by simpa using! congrArg ((Vec.push F u).ap) eq⟩

variable [VectorSpan E]
variable {X₀ : Sh I T E} {i : E ⥤ C} [Vec.Push i] [Vec.SpanPush i]
variable (q : Txn i (TMap.id T) X₀ X)
variable (sx : r.SpannedHigh X₀) (hY : s.IsWeak Y) (sy : s.SpannedHigh Y)
variable {f g : Pt X → Pt Y} (hf : Flow r s f) (lf : Linear F f)
variable (hg : Flow r s g) (lg : Linear F g)
include sx hY sy hf lf hg lg

omit [LinearOrder J]

theorem le_rebase (h : ∀ x, f (q.pt x) ≤ g (q.pt x))
    (x : Pt X) : f x ≤ g x := by
  have deg (z : Pt X) : (f z).deg ≤ (g z).deg := by
    have := deg_mono (h ⟨z.deg,0⟩)
    exact (hf.congr_deg (by rfl)).le.trans (this.trans (hg.congr_deg (by rfl)).le)
  refine le_high hY hf hg x (deg _) ?_
  filter_upwards [sx] with d hd
  intro u
  refine lf.le_span lg hY sy ((hd.push i).iso (q.app d)) ?_ _ (deg _)
  rintro _ ⟨_,⟨v,-,rfl⟩,rfl⟩
  exact h ⟨d,v⟩

theorem eq_rebase (h : ∀ x, f (q.pt x) = g (q.pt x))
    (x : Pt X) : f x = g x := by
  apply eq_of_le (le_rebase q sx hY sy hf lf hg lg (fun a => (h a).le) x)
  have := congrArg deg (h ⟨x.deg,0⟩)
  exact (hf.congr_deg (by rfl)).trans (this.trans (hg.congr_deg (by rfl)))

end Pt
end

/-! ### Universal realizations -/

open Obj

variable [HasVectors P] [HasVectors Q] [HasVectors R]
variable {F : P ⥤ Q} {G : Q ⥤ R} {H' : P ⥤ R}
variable [F.Additive] [G.Additive] [H'.Additive] [Vec.Push F] [Vec.Push G] [Vec.Push H']

lemma Obj.vec_reps_one : Vec.push (reps P) Vec.one = Vec.one := by
  exact Vec.ext ((reps P).map_id _)

omit [HasVectors P] [Vec.Push F] in
lemma Obj.vec_changeNat {F' : P ⥤ Q} [F'.Additive]
    (a : F' ⟶ F) {A : P} (v : Vec (F'.obj A)) :
    (Vec.push (reps Q) v).ap ((changeNat a).app ((reps P).obj A)) =
      Vec.push (reps Q) (v.ap (a.app A)) := by
  rw [← Vec.push_ap]
  rfl

lemma Obj.vec_change_one (F : P ⥤ Q) [F.Additive] [Vec.Push F] :
    Vec.push (change F) Vec.one = Vec.push (reps Q) (Vec.push F Vec.one) := by
  rw [← vec_change_reps]
  exact congrArg _ vec_reps_one.symm

lemma Obj.vec_day_one (μ : BiAdd P Q R) [Vec.Prod μ] :
    Vec.prod μ.day Vec.one Vec.one = Vec.push (reps R) (Vec.prod μ Vec.one Vec.one) := by
  rw [← vec_day_reps, vec_reps_one, vec_reps_one]

variable {X : Sh I T (Obj P)} {Y : Sh J U (Obj Q)} {Z : Sh K V (Obj R)}

omit [LinearOrder I] [LinearOrder J] [LinearOrder K] [AddCommGroup T] [IsOrderedAddMonoid T]
  [AddCommGroup U] [IsOrderedAddMonoid U] [AddCommGroup V] [IsOrderedAddMonoid V] in
theorem Pt.Linear.trans_change {f : Pt X → Pt Y} {g : Pt Y → Pt Z}
    (hf : Linear (Obj.change F) f) (hg : Linear (Obj.change G) g)
    (a : H' ⟶ F ⋙ G)
    (unit : (Vec.push H' Vec.one).ap (a.app _) = Vec.push G (Vec.push F Vec.one)) :
    Linear (Obj.change H') (fun x => g (f x)) := by
  refine hf.trans' hg (changeNat a) ?_
  erw [vec_change_one H', vec_change_one F, vec_change_reps, vec_changeNat, unit]


variable {μ : BiAdd P Q R} [Vec.Prod μ] {τ : TMap₂ T U V}

theorem Stack.linear_day_right (S : Stack μ.day τ X Y Z)
    (a : H' ⟶ μ.right (vunit Q))
    (unit : (Vec.push H' Vec.one).ap (a.app _) = Vec.prod μ Vec.one Vec.one)
    (y : Pt Y) :
    Pt.Linear (change H') (fun x => S.pt x y) := by
  refine S.linear_right (changeNat a ≫ (μ.dayRightReps _).inv) ?_ y
  have e : (Vec.push (change H') Vec.one).ap ((changeNat a).app ((reps P).obj (vunit P))) =
      Vec.prod μ.day Vec.one Vec.one := by
    erw [vec_change_one H', vec_changeNat, unit, vec_day_one]
  rw [NatTrans.comp_app, Vec.ap_comp]
  exact (Vec.ap_id _).trans e

theorem Stack.linear_day_left (S : Stack μ.day τ X Y Z)
    (a : G ⟶ μ.left (vunit P))
    (unit : (Vec.push G Vec.one).ap (a.app _) = Vec.prod μ Vec.one Vec.one)
    (x : Pt X) :
    Pt.Linear (change G) (S.pt x) := by
  refine S.linear_left (changeNat a ≫ (μ.dayLeftReps _).inv) ?_ x
  have e : (Vec.push (change G) Vec.one).ap ((changeNat a).app ((reps Q).obj (vunit Q))) =
      Vec.prod μ.day Vec.one Vec.one := by
    erw [vec_change_one G, vec_changeNat, unit, vec_day_one]

  rw [NatTrans.comp_app, Vec.ap_comp]
  exact (Vec.ap_id _).trans e

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
