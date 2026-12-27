module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.RSub

/-!
# Layers on resolutions

Compatibility of resolution and global hypersections with subquotients.
`RLayer`, `RΓLayer` go from the resolved layer to the layer on the resolution;
they are bijective and characterized by their action on projections.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

open Filter Topology
namespace Sheaf

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {K L : Type} [CommRing K] [CommRing L] {i j : ℤ}
  {A : Sheaf X} {x : X}
  {A' D D' E : Sheaf X} {B B' : Sheaf Y} {C C' : Sheaf Z}
  {f : CMap Y X} {g : CMap Z Y}

private theorem epi_bijective {M N T : DG} (v : N.Hom T)
    (f : M.Hom N) (g : M.Hom T)
    (e : ∀ x, v (f x) = g x)
    (sf : Function.Surjective f) (sg : Function.Surjective g)
    (h : ∀ x, g x = 0 → f x = 0) :
    Function.Bijective v := by
  refine ⟨(injective_iff_map_eq_zero _).mpr ?_,?_⟩
  · intro y
    obtain ⟨x,rfl⟩ := sf y
    rw [e]; exact h x
  · intro t
    obtain ⟨x,rfl⟩ := sg t
    exact ⟨_,e x⟩

private theorem epi_linear {M N T : DG}
    [Module K M] [Module K N] [Module K T] (v : N.Hom T)
    {f : M.Hom N} {g : M.Hom T}
    (hf : f.Linear K) (hg : g.Linear K)
    (sf : Function.Surjective f) (e : ∀ x, v (f x) = g x) :
    v.Linear K := by
  intro k y
  obtain ⟨x,rfl⟩ := sf y
  change v ((RingHom.id K) k • f x) = _
  rw [← hf k x, e,e]
  exact hg k x

namespace Sub
variable (s t : A.Sub)

theorem mkQ_R_eq_zero {a} :
    s.mkQ.R x a = 0 ↔ a ∈ s.R x := by rw [R_eq_ker]; rfl

theorem π_R_eq_zero {a} :
    (s.π t).R x a = 0 ↔ s.ι.R x a ∈ t.R x := by
  rw [π,mkQ_R_eq_zero,R_comap]; rfl

def RQuot : s.Quot.R.Hom s.R.Quot :=
  s.mkQ.R.desc s.R.mkQ s.surjective_mkQ.R
    (fun _ _ h => s.R.mkQ_eq_zero.mpr ((s.mkQ_R_eq_zero).mp h))

def RLayer : (s.layer t).R.Hom (s.R.layer t.R) :=
  (s.π t).R.desc ((s.R.π t.R).comp s.RComparison) (s.surjective_π t).R
    (fun y a h => (s.R.π_eq_zero t.R (a:=s.RComparison y a)).mpr ((s.π_R_eq_zero t).mp h))

@[simp] theorem RQuot_mkQ (a) :
    s.RQuot.here x (s.mkQ.R.here x a) = s.R.mkQ x a := by
  exact Map.desc_apply ..

@[simp] theorem RLayer_π (a) :
    (s.RLayer t).here x ((s.π t).R.here x a) =
      s.R.π t.R x (s.RComparison x a) := by
  exact Map.desc_apply ..

theorem RQuot_bijective : s.RQuot.Bijective :=
  fun x => epi_bijective _ _ _ s.RQuot_mkQ (s.surjective_mkQ.R x)
    (s.R.surjective_mkQ x) (fun _ h => s.mkQ_R_eq_zero.mpr (s.R.mkQ_eq_zero.mp h))

theorem RLayer_bijective : (s.RLayer t).Bijective :=
  fun x => epi_bijective _ _ ((s.R.π t.R x).comp (s.RComparison x))
    (s.RLayer_π t) ((s.surjective_π t).R x)
    ((s.R.surjective_π t.R x).comp (s.RComparison_bijective x).2)
    (fun _ h => (s.π_R_eq_zero t).mpr ((s.R.π_eq_zero t.R).mp h))

section
variable (K) [∀ x, Module K (A.stalk x)] [A.Linear K] [s.Linear K] [t.Linear K]

theorem RQuot_linear : s.RQuot.Linear K :=
  fun x => epi_linear _ ((s.mkQ_linear K).R x) (s.R.mkQ_linear K x)
    (s.surjective_mkQ.R x) s.RQuot_mkQ

theorem RLayer_linear : (s.RLayer t).Linear K := by
  intro x
  have hg := (s.R.π_linear K t.R x).comp (s.RComparison_linear K x)
  exact epi_linear _ ((s.π_linear K t).R x) hg
    ((s.surjective_π t).R x) (s.RLayer_π t)

end

theorem mkQ_RΓ_eq_zero {a} :
    s.mkQ.RΓ a = 0 ↔ a ∈ s.RΓ := by rw [RΓ_eq_ker]; rfl

theorem π_RΓ_eq_zero {a} :
    (s.π t).RΓ a = 0 ↔ s.ι.RΓ a ∈ t.RΓ := by
  rw [π,mkQ_RΓ_eq_zero,RΓ_comap]; rfl

def RΓQuot : s.Quot.RΓ.Hom s.RΓ.Quot :=
  s.mkQ.RΓ.desc s.RΓ.mkQ s.surjective_mkQ.RΓ
    (fun _ h => s.RΓ.mkQ_eq_zero.mpr (s.mkQ_RΓ_eq_zero.mp h))

def RΓLayer : (s.layer t).RΓ.Hom (s.RΓ.layer t.RΓ) :=
  (s.π t).RΓ.desc ((s.RΓ.π t.RΓ).comp s.RΓComparison) (s.surjective_π t).RΓ
    (fun a h => (s.RΓ.π_eq_zero t.RΓ (x:=s.RΓComparison a)).mpr ((s.π_RΓ_eq_zero t).mp h))

@[simp] theorem RΓQuot_mkQ (a) :
    s.RΓQuot (s.mkQ.RΓ a) = s.RΓ.mkQ a := by
  exact DG.Hom.desc_apply ..

@[simp] theorem RΓLayer_π (a) :
    s.RΓLayer t ((s.π t).RΓ a) = s.RΓ.π t.RΓ (s.RΓComparison a) := by
  exact DG.Hom.desc_apply ..

theorem RΓQuot_bijective : Function.Bijective s.RΓQuot :=
  epi_bijective _ _ _ s.RΓQuot_mkQ s.surjective_mkQ.RΓ
    s.RΓ.surjective_mkQ (fun _ h => s.mkQ_RΓ_eq_zero.mpr (s.RΓ.mkQ_eq_zero.mp h))

theorem RΓLayer_bijective : Function.Bijective (s.RΓLayer t) :=
  epi_bijective _ _ ((s.RΓ.π t.RΓ).comp s.RΓComparison)
    (s.RΓLayer_π t) (s.surjective_π t).RΓ
    ((s.RΓ.surjective_π t.RΓ).comp s.RΓComparison_bijective.2)
    (fun _ h => (s.π_RΓ_eq_zero t).mpr ((s.RΓ.π_eq_zero t.RΓ).mp h))

section
variable (K) [∀ x, Module K (A.stalk x)] [A.Linear K] [s.Linear K] [t.Linear K]

theorem RΓQuot_linear : s.RΓQuot.Linear K :=
  epi_linear _ (s.mkQ_linear K).RΓ (s.RΓ.mkQ_linear K)
    s.surjective_mkQ.RΓ s.RΓQuot_mkQ

theorem RΓLayer_linear : (s.RΓLayer t).Linear K := by
  have hg := (s.RΓ.π_linear t.RΓ K).comp (s.RΓComparison_linear K)
  exact epi_linear _ (s.π_linear K t).RΓ hg
    (s.surjective_π t).RΓ (s.RΓLayer_π t)

end

end Sub

namespace Map.Maps
variable {s s' : A.Sub} {t t' : B.Sub} {u : A.Map f B i}

theorem RComparison (h : u.Maps s t) (y a) :
    t.RComparison y ((u.subMap s t h).R y a) =
      u.R.subMap s.R t.R h.R y (s.RComparison (f y) a) :=
  Subtype.ext (h.R_subMap y a)

theorem RΓComparison (h : u.Maps s t) (a) :
    t.RΓComparison ((u.subMap s t h).RΓ a) =
      u.RΓ.restrict s.RΓ t.RΓ h.RΓ (s.RΓComparison a) :=
  Subtype.ext (Sheaf.Γ.ext fun y => h.R_subMap y _)

theorem R_inf (h : u.Maps (s ⊓ s') t) : u.R.Maps (s.R ⊓ s'.R) t.R := by
  rw [← Sub.R_inf]
  exact h.R

theorem RΓ_inf (h : u.Maps (s ⊓ s') t) :
    ∀ a ∈ s.RΓ, a ∈ s'.RΓ → u.RΓ a ∈ t.RΓ :=
  fun _ m m' y => h.R_inf y _ ⟨m _,m' _⟩

theorem R_mapQ_mkQ (h : u.Maps s t) (y a) :
    (u.mapQ s t h).R y (s.mkQ.R (f y) a) = t.mkQ.R y (u.R y a) :=
  (R_square (u:=u) (v:=t.mkQ) (u':=s.mkQ) (v':=u.mapQ s t h)
    (fun _ _ => (u.mapQ_mkQ _ _ _ _ _).symm) y a).symm

theorem R_layer_π (h : u.Maps s t) (k : u.Maps (s ⊓ s') t') (y a) :
    (u.layer s s' t t' h k).R y ((s.π s').R (f y) a) =
      (t.π t').R y ((u.subMap s t h).R y a) :=
  (R_square (u:=u.subMap s t h) (v:=t.π t') (u':=s.π s') (v':=u.layer s s' t t' h k)
    (fun _ _ => (u.layer_π ..).symm) y a).symm

theorem RΓ_mapQ_mkQ (h : u.Maps s t) (a) :
    (u.mapQ s t h).RΓ (s.mkQ.RΓ a) = t.mkQ.RΓ (u.RΓ a) :=
  Sheaf.Γ.ext fun y => h.R_mapQ_mkQ y _

theorem RΓ_layer_π (h : u.Maps s t) (k : u.Maps (s ⊓ s') t') (a) :
    (u.layer s s' t t' h k).RΓ ((s.π s').RΓ a) =
      (t.π t').RΓ ((u.subMap s t h).RΓ a) :=
  Sheaf.Γ.ext fun y => h.R_layer_π k y _

theorem RQuot (h : u.Maps s t) (y a) :
    t.RQuot y ((u.mapQ s t h).R y a) =
      u.R.mapQ s.R t.R h.R y (s.RQuot (f y) a) := by
  obtain ⟨a,rfl⟩ := s.surjective_mkQ.R (f y) a
  rw [h.R_mapQ_mkQ,t.RQuot_mkQ,s.RQuot_mkQ,mapQ_mkQ]

theorem RLayer (h : u.Maps s t) (k : u.Maps (s ⊓ s') t') (y a) :
    t.RLayer t' y ((u.layer s s' t t' h k).R y a) =
      u.R.layer s.R s'.R t.R t'.R h.R k.R_inf y (s.RLayer s' (f y) a) := by
  obtain ⟨a,rfl⟩ := (s.surjective_π s').R (f y) a
  rw [h.R_layer_π,t.RLayer_π,s.RLayer_π,layer_π,h.RComparison]

theorem RΓQuot (h : u.Maps s t) (a) :
    t.RΓQuot ((u.mapQ s t h).RΓ a) =
      u.RΓ.mapQ s.RΓ t.RΓ h.RΓ (s.RΓQuot a) := by
  obtain ⟨a,rfl⟩ := s.surjective_mkQ.RΓ a
  rw [h.RΓ_mapQ_mkQ,t.RΓQuot_mkQ,s.RΓQuot_mkQ,DG.Hom.mapQ_mkQ]

theorem RΓLayer (h : u.Maps s t) (k : u.Maps (s ⊓ s') t') (a) :
    t.RΓLayer t' ((u.layer s s' t t' h k).RΓ a) =
      u.RΓ.layer s.RΓ s'.RΓ t.RΓ t'.RΓ h.RΓ k.RΓ_inf (s.RΓLayer s' a) := by
  obtain ⟨a,rfl⟩ := (s.surjective_π s').RΓ a
  rw [h.RΓ_layer_π,t.RΓLayer_π,s.RΓLayer_π,DG.Hom.layer_π,h.RΓComparison]

end Map.Maps

namespace Sub
variable (s t : A.Sub)

theorem maps_η : A.η.Maps s s.R := fun _ _ => η_mem_R.mpr

theorem maps_η_inf : A.η.Maps (s ⊓ t) t.R :=
  fun _ _ h => η_mem_R.mpr h.2

theorem RComparison_η (a) :
    s.RComparison x (s.sheaf.η x a) = A.η.subMap s s.R s.maps_η x a :=
  Subtype.ext (s.ι.R_η x a)

theorem RQuot_η (a) :
    s.RQuot x (s.Quot.η x a) = A.η.mapQ s s.R s.maps_η x a := by
  obtain ⟨a,rfl⟩ := s.surjective_mkQ x a
  rw [← s.mkQ.R_η x a,RQuot_mkQ,Map.mapQ_mkQ]

theorem RLayer_η (a) :
    s.RLayer t x ((s.layer t).η x a) =
      A.η.layer s t s.R t.R s.maps_η (s.maps_η_inf t) x a := by
  obtain ⟨a,rfl⟩ := s.surjective_π t x a
  rw [← (s.π t).R_η x a,RLayer_π,Map.layer_π,RComparison_η]

theorem RΓComparison_eval (x : X) (w : s.sheaf.RΓ) :
    (A.R.eval x).restrict s.RΓ (s.R x) (fun _ h => h x) (s.RΓComparison w) =
      s.RComparison x (w x) := rfl

theorem RΓQuot_eval (x : X) (w : s.Quot.RΓ) :
    (A.R.eval x).mapQ s.RΓ (s.R x) (fun _ h => h x) (s.RΓQuot w) =
      s.RQuot x (w x) := by
  obtain ⟨a,rfl⟩ := s.surjective_mkQ.RΓ w
  rw [RΓQuot_mkQ,DG.Hom.mapQ_mkQ]
  exact (s.RQuot_mkQ (a x)).symm

theorem RΓLayer_eval (x : X) (w : (s.layer t).RΓ) :
    (A.R.eval x).layer s.RΓ t.RΓ (s.R x) (t.R x)
      (fun _ h => h x) (fun _ _ h => h x) (s.RΓLayer t w) =
      s.RLayer t x (w x) := by
  obtain ⟨a,rfl⟩ := (s.surjective_π t).RΓ w
  rw [RΓLayer_π,DG.Hom.layer_π,RΓComparison_eval]
  exact (s.RLayer_π t (a x)).symm

end Sub

end Sheaf
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
