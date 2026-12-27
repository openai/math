module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect.Pair
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Functor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Rank
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rx.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.TwistWidth

/-!
# Sharpness to inputs
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P2.Rect

open Log

attribute [local instance 2000] Preorder.smallCategory


open SharedCat Subobject

namespace Bridge

variable {C : Type*} [Category* C] [Abelian C] [Length C] [Length.Complete C]
  {C' : Type*} [Category* C'] [Abelian C'] [Length C'] [SubobjectComplete C']
  {W : PairSheet C} {c : ℝ} {V : Net (Bool → Pole) C'}
  {F : C ⥤ C'} [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  (e : pairNet V ≅ W.toFunctor ⋙ F)
  {D : Pole × Pole}

private def castIso (D) : F.obj (W.obj D) ≅ V.obj (pairBox D) := e.symm.app D

private def castSub (S : Subobject (W.obj D)) : Subobject (V.obj (pairBox D)) :=
  (S.fmap F).push (castIso e D).hom

private theorem castMono {C : Type*} [Category* C] [Abelian C] [Length C] [Length.Complete C]
    {C' : Type*} [Category* C'] [Abelian C'] [Length C'] [SubobjectComplete C']
    {W : PairSheet C} {V : Net (Bool → Pole) C'}
    {F : C ⥤ C'} [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (e : pairNet V ≅ W.toFunctor ⋙ F) {D : Pole × Pole} : Monotone (castSub e (D := D)) :=
  fun _ _ h => push_mono _ (fmap_mono F h)

private theorem castSup {C : Type*} [Category* C] [Abelian C] [Length C] [Length.Complete C]
    {C' : Type*} [Category* C'] [Abelian C'] [Length C'] [SubobjectComplete C']
    {W : PairSheet C} {V : Net (Bool → Pole) C'}
    {F : C ⥤ C'} [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (e : pairNet V ≅ W.toFunctor ⋙ F) {D : Pole × Pole}
    (S T : Subobject (W.obj D)) :
    castSub e (S ⊔ T) = castSub e S ⊔ castSub e T := by
  let := F.additive_of_preserves_binary_products
  unfold castSub; rw [fmap_sup,push_sup]

private theorem castSize {C : Type*} [Category* C] [Abelian C] [Length C] [Length.Complete C]
    {C' : Type*} [Category* C'] [Abelian C'] [Length C'] [SubobjectComplete C']
    {W : PairSheet C} {V : Net (Bool → Pole) C'}
    {F : C ⥤ C'} [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (e : pairNet V ≅ W.toFunctor ⋙ F) {D : Pole × Pole}
    (S : Subobject (W.obj D)) (d)
    (s : ∀ X, len (F.obj X) = d * len X) :
    size (castSub e S) = d * size S := by
  rw [castSub,size_push_of_mono,fmap_eq_mk,size_mk,s]; rfl

private theorem castCut {C : Type*} [Category* C] [Abelian C] [Length C] [Length.Complete C]
    {C' : Type*} [Category* C'] [Abelian C'] [Length C'] [SubobjectComplete C']
    {W : PairSheet C} {V : Net (Bool → Pole) C'}
    {F : C ⥤ C'} [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (e : pairNet V ≅ W.toFunctor ⋙ F) {D : Pole × Pole}
    {E} (h : E ≤ D) (i : Bool) {a : Pole} (ha : 0 ≤ a)
    (eq : pairBox E = lower (pairBox D) i a) :
    castSub e (W.cut h) = cut V (pairBox D) i ha := by
  have v : F.map (W.incl h) ≫ (castIso e D).hom =
      (castIso e E).hom ≫ V.go (pairBox_mono h) := e.inv.naturality (homOfLE h)
  rw [castSub,W.cut_eq_image,fmap_image,← image_comp,v,image_comp_epi,cut]
  exact (show ∀ {X Y} (_ : X = Y) {u : X ≤ pairBox D} {v : Y ≤ pairBox D},
    imageSubobject (V.go u) = imageSubobject (V.go v) from by rintro _ _ rfl; intros; rfl) eq

private theorem castX {a : Pole} (ha : 0 ≤ a) :
    castSub e (W.lower D (a,0)) = cut V (pairBox D) false ha := by
  rw [W.lower_eq_cut D (a,0) ⟨ha,le_rfl⟩]
  exact castCut e _ _ _ (by funext i; cases i <;> simp)

private theorem castY {b : Pole} (hb : 0 ≤ b) :
    castSub e (W.lower D (0,b)) = cut V (pairBox D) true hb := by
  rw [W.lower_eq_cut D (0,b) ⟨le_rfl,hb⟩]
  exact castCut e _ _ _ (by funext i; cases i <;> simp)

private theorem castVanish (p : Profile) :
    castSub e (W.vanish D p) ≤ pairKernel V (pairBox D) false true p := by
  refine le_pairKernel.mpr fun x y h => (castMono e (W.vanish_le_test D h)).trans ?_
  rw [PairSheet.test,PairSheet.testOn,castSup,castX e x.nonneg,castY e y.nonneg, test]

include e in
private theorem k (h : W.IsSharp c) (d) (s : ∀ X, len (F.obj X) = d * len X) :
    PairK 0 (d*c) V false true := by
  intro B p hp hn
  obtain ⟨D,rfl⟩ : ∃ D, pairBox D = B := ⟨_, pairBox_bool B⟩
  refine le_trans ?_ (size_mono (castVanish e p))
  rw [castSize e _ d s, h.nullLength hp p.smooth hn, ← mul_assoc]
  rw [vol, finprod_eq_prod_of_fintype,Fintype.prod_bool,mul_comm (_⁺)]
  simp
  rw [Seam.mass_rev,Seam.mass_eq]
  simp [sub_eq_add_neg]

private def rx : Challenge → Rx
  | .edge p => .ofSeam p
  | .unary a _ => .ofX a

private theorem castKernel (p : Challenge) :
    castSub e (W.kernel D (rx p)) ≤ challengeKernel V (pairBox D) false true p := by
  cases p with
  | edge p => rw [rx,W.kernel_ofSeam]; exact castVanish e p
  | unary a ha =>
    rw [rx,W.kernel_eq, challengeKernel, ← castX e ha]
    exact castMono e (by simp)


include e in
private theorem prop (h : W.IsSharp c) {p q : Challenge} {g} (hg : 0 ≤ g)
    (s : (rx p).Split (rx q) g) :
    ∃ θ, Propagates 0 V false true p q hg θ := by
  obtain ⟨θ,k⟩ := eventually_wideRects.mp (h.guardRule s)
  refine ⟨θ,fun B => ?_⟩
  obtain ⟨D,rfl⟩ : ∃ D, pairBox D = B := ⟨_, pairBox_bool B⟩
  intro u v
  rw [← castY e hg]
  refine (castMono e (k D (by simpa using u) (by simpa using v))).trans ?_
  rw [castSup]
  exact sup_le_sup (castKernel e p) (castKernel e q)

private theorem edgeGood {s : Cut Seam} (hs : edge s.val) : (Rx.ofSeam s.val).Good :=
  ⟨(Rx.ofSeam_nonneg _).mpr s.2,by simp,s.val.smooth,hs⟩

include e in
theorem sharper (h : W.IsSharp c) (d) (s : ∀ X, len (F.obj X) = d * len X) :
    Sharp (d*c) V where
  pairK := k e h d s
  edges {s t g} hs ht ha cost := by
    refine prop e h _ ⟨edgeGood hs,edgeGood ht,rfl,rfl,?_,(Seam.costEdges_pole ..).mp cost⟩
    have l : s.val.toProfile ⊓ t.val.toProfile = 0 := by
      apply Profile.ext; intro z
      change s.val z ⊓ t.val z = 0
      rcases ha z with hz|hz
      · rw [hz]; exact inf_eq_left.mpr (t.2 z)
      · rw [hz]; exact inf_eq_right.mpr (s.2 z)
    rw [rx,rx,← Rx.ofSeam_inf,l]; simp
  pin {s p g} hs cost := by
    obtain ⟨h₀,hp,cost⟩ := (Seam.costPin_pole ..).mp cost
    have gp : (Rx.ofX p.val).Good := ⟨by simpa, by simpa, by simp, by simp⟩
    refine prop e h _ ⟨edgeGood hs,gp,rfl,rfl,?_,cost⟩
    have : 0 ≤ s.val.toProfile := s.2
    rw [rx,rx]
    apply Rx.ext <;> simp [this,h₀]

end Bridge
end BSD.P2.Rect

end OAI.NumberTheory.BirchSwinnertonDyer
