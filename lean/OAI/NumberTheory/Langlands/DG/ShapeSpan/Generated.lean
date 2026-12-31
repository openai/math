module

public import OAI.NumberTheory.Langlands.DG.Shape

/-!
# Verifying shape axioms on a spanning family

General descent lemma to check coassociativity and conilpotence.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

open PreShape

/-- Exhibits a preshape as spanned by images of shapes. -/
structure ShapeSpan where
  L : PreShape
  I : Type
  K : I → Shape
  f (i) : Hom (K i).toPreShape L
  vertex {P : L.Obj → Prop} : (∀ i x, P ((f i).obj x)) → ∀ a, P a
  span {motive : ∀ a b, L.edge a b → Prop} {a b} (z : L.edge a b)
    (zero : ∀ a b, motive a b 0)
    (gen : ∀ i x y (w : (K i).edge x y), motive _ _ ((f i).map w))
    (add : ∀ a b x y, motive a b x → motive a b y → motive a b (x+y)) : motive a b z
  eps_deg {a b n} (h : n ≠ 0) {x : L.edge a b} : Deg n x → L.eps x = 0

namespace ShapeSpan

variable (S : ShapeSpan)

theorem coassoc : S.L.Coassoc := by
  intro a b V _ _ u v g h hu hv hgh z
  induction a,b,z using S.span with
  | zero => rw [LinearMap.map_zero,LinearMap.map_zero,LinearMap.map_zero]
  | add _ _ _ _ hx hy =>
    rw [LinearMap.map_add,LinearMap.map_add,LinearMap.map_add,
      hx u v g h hu hv hgh, hy u v g h hu hv hgh]
  | gen i x y w =>
    rw [Hom.map_delta]
    refine (S.K i).coassoc (u ∘ₗ (S.f i).duoMap) (v ∘ₗ (S.f i).duoMap)
      (fun j => (g _).compl₁₂ (S.f i).duoMap (S.f i).map.val)
      (fun k => (h _).compl₁₂ (S.f i).map.val (S.f i).duoMap) ?_ ?_ ?_ w
    · intros
      rw [LinearMap.comp_apply,HomData.duoMap_join,hu,Hom.map_delta]
      rfl
    · intros
      rw [LinearMap.comp_apply,HomData.duoMap_join,hv,Hom.map_delta]
      rfl
    · intros
      rw [LinearMap.compl₁₂_apply,LinearMap.compl₁₂_apply,HomData.duoMap_join,
        HomData.duoMap_join,hgh]

theorem map_reduced {K L} (f : Hom K L) {x y} (z : K.edge x y) :
    L.reduced (f.map z) = f.duoMap (K.reduced z) := by
  simp only [reduced, LinearMap.sub_apply, LinearMap.flip_apply]
  rw [LinearMap.map_sub,LinearMap.map_sub,HomData.duoMap_join,HomData.duoMap_join,
    Hom.map_point,Hom.map_point,Hom.map_delta]

theorem map_span {K L} (f : Hom K L) (R : ∀ a b, Submodule ℚ (L.edge a b)) (x y) :
    K.reducedSpan (fun _ _ => (R _ _).comap f.map.val) x y ≤
      (L.reducedSpan R _ _).comap f.duoMap := by
  rw [reducedSpan, Submodule.span_le]
  rintro _ ⟨j,s,hs,t,ht,n,m,hn,hm,h1,h2,rfl⟩
  rw [SetLike.mem_coe,Submodule.mem_comap,HomData.duoMap_join,reducedSpan]
  exact Submodule.subset_span ⟨_,_,hs,_,ht,_,_,f.map.deg hn,f.map.deg hm,
    (f.map_eps _).trans h1,(f.map_eps _).trans h2,rfl⟩

open Classical in
def base (a b) : S.L.edge a b :=
  if h : a=b then by subst b; exact S.L.point a else 0

theorem conil : S.L.Conil := by
  intro R hR
  have localStep (i x y) (z : (S.K i).edge x y) (hz : (S.K i).eps z = 0) :
      (S.f i).map z ∈ R _ _ := by
    refine (S.K i).conil (fun _ _ => (R _ _).comap (S.f i).map.val) ?_ _ _ _ hz
    intro a b n w hw hw0 h
    exact hR _ _ _ _ ((S.f i).map.deg hw) (((S.f i).map_eps _).trans hw0)
      (by rw [map_reduced]; exact map_span (S.f i) R a b h)
  have globalStep (a b) (z : S.L.edge a b) :
      z - S.L.eps z • S.base a b ∈ R a b := by
    induction a,b,z using S.span with
    | zero => simp
    | add _ _ _ _ hx hy =>
      rw [map_add,add_smul,add_sub_add_comm]
      exact add_mem hx hy
    | gen i x y w =>
      rw [Hom.map_eps]
      by_cases h : x = y
      · subst y
        rw [show S.base _ _ = S.L.point ((S.f i).obj x) by rw [base,dite_eq_left rfl],
          ← Hom.map_point,← map_smul,← map_sub]
        exact localStep i _ _ _ (by rw [map_sub,map_smul,Shape.eps_point,smul_eq_mul,
          mul_one,sub_self])
      · rw [(S.K i).eps_off h,zero_smul,sub_zero]
        exact localStep i _ _ _ ((S.K i).eps_off h _)
  intro a b z hz
  have := globalStep a b z
  rwa [hz,zero_smul,sub_zero] at this

inductive Mark : ∀ {a b}, S.L.edge a b → Prop
  | gen (i) {x y} {z : (S.K i).edge x y} (h : (S.K i).marked z) : Mark ((S.f i).map z)

abbrev shape : Shape where
  toPreShape := S.L
  deg_point := by
    refine S.vertex ?_
    intro i x
    rw [← Hom.map_point]
    exact (S.f i).map.deg ((S.K i).deg_point x)
  d_point := by
    refine S.vertex ?_
    intro i x
    rw [← Hom.map_point,Chain.d,Shape.d_point,map_zero]
  eps_point := by
    refine S.vertex ?_
    intro i x
    rw [← Hom.map_point,Hom.map_eps,Shape.eps_point]
  delta_point := by
    refine S.vertex ?_
    intro i x
    rw [← Hom.map_point,Hom.map_delta,Shape.delta_point,HomData.duoMap_join]
  eps_deg := S.eps_deg
  eps_off {a b} h z := by
    induction a,b,z using S.span with
    | zero => rw [map_zero]
    | add _ _ _ _ hx hy => rw [map_add,hx h,hy h,add_zero]
    | gen i x y w =>
      exact ((S.f i).map_eps w).trans ((S.K i).eps_off (fun e => h (congrArg _ e)) _)
  eps_d {a b} z := by
    induction a,b,z using S.span with
    | zero => rw [map_zero,map_zero]
    | add _ _ _ _ hx hy => rw [map_add,map_add,hx,hy,add_zero]
    | gen => rw [Chain.d,Hom.map_eps,Shape.eps_d]
  coassoc := S.coassoc
  conil := S.conil
  marked := S.Mark
  arrow h := by
    obtain ⟨i,h⟩ := h
    obtain ⟨hd,hz,he,ha⟩ := (S.K i).arrow h
    exact {
      deg := (S.f i).map.deg hd
      d := by rw [Chain.d,hz,map_zero]
      eps := ((S.f i).map_eps _).trans he
      delta := by
        rw [Hom.map_delta,ha,LinearMap.map_add,HomData.duoMap_join,HomData.duoMap_join,
          Hom.map_point,Hom.map_point]
    }

end ShapeSpan
end OAI.NumberTheory.Langlands.DG
