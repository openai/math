module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.RLayer
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.Pair.RPair

/-!
# Pairings on resolved subobjects and layers
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

open Filter Topology
namespace Sheaf

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {K L : Type} [CommRing K] [CommRing L] {i j : ℤ}
  {A : Sheaf X} {x : X}
  {A' D D' E : Sheaf X} {B B' : Sheaf Y} {C C' : Sheaf Z}
  {f : CMap Y X} {g : CMap Z Y}

namespace Pair

variable {s s' : A.Sub} {t t' : D.Sub} {u u' : E.Sub}
  {p : A.Pair D E}

theorem Maps.R_subPair (h : p.Maps s t u) (x a b) :
    u.ι.R x ((p.subPair s t u h).R x a b) =
      p.R x (s.ι.R x a) (t.ι.R x b) :=
  (p.subPair s t u h).R_natural₀ p s.ι t.ι u.ι (fun _ _ _ => rfl) x a b

theorem Maps.RΓ_subPair (h : p.Maps s t u) (a b) :
    u.ι.RΓ ((p.subPair s t u h).RΓ a b) =
      p.RΓ (s.ι.RΓ a) (t.ι.RΓ b) :=
  Sheaf.Γ.ext fun x => h.R_subPair x _ _

theorem Maps.R (h : p.Maps s t u) : p.R.Maps s.R t.R u.R := by
  rintro x _ ⟨a,rfl⟩ _ ⟨b,rfl⟩
  exact ⟨_,h.R_subPair x a b⟩

theorem Maps.RΓ (h : p.Maps s t u) :
    ∀ a ∈ s.RΓ, ∀ b ∈ t.RΓ, p.RΓ a b ∈ u.RΓ :=
  fun _ m _ n x => h.R x _ (m x) _ (n x)

@[simp] theorem maps_R : p.R.Maps s.R t.R u.R ↔ p.Maps s t u := by
  refine ⟨fun h x a m b n => Sub.η_mem_R.mp ?_, Maps.R⟩
  rw [← p.R_η]
  exact h x _ (Sub.η_mem_R.mpr m) _ (Sub.η_mem_R.mpr n)

theorem maps_RΓ :
    (∀ a ∈ s.RΓ, ∀ b ∈ t.RΓ, p.RΓ a b ∈ u.RΓ) ↔ p.Maps s t u := by
  refine ⟨fun h => maps_R.mp (fun x a m b n => ?_), Maps.RΓ⟩
  rw [← Sub.map_eval_RΓ] at m n
  obtain ⟨a,m,rfl⟩ := m
  obtain ⟨b,n,rfl⟩ := n
  exact h a m b n x

namespace Maps

theorem RComparison (h : p.Maps s t u) (x a b) :
    u.RComparison x ((p.subPair s t u h).R x a b) =
      p.R.subPair s.R t.R u.R h.R x (s.RComparison x a) (t.RComparison x b) :=
  Subtype.ext (h.R_subPair x a b)

theorem RΓComparison (h : p.Maps s t u) (a b) :
    u.RΓComparison ((p.subPair s t u h).RΓ a b) =
      p.RΓ.restrict s.RΓ t.RΓ u.RΓ h.RΓ (s.RΓComparison a) (t.RΓComparison b) :=
  Subtype.ext (h.RΓ_subPair a b)

theorem R_inf_left (h : p.Maps (s ⊓ s') t u) :
    p.R.Maps (s.R ⊓ s'.R) t.R u.R := by
  rw [← Sub.R_inf]; exact h.R

theorem R_inf_right (h : p.Maps s (t ⊓ t') u) :
    p.R.Maps s.R (t.R ⊓ t'.R) u.R := by
  rw [← Sub.R_inf]; exact h.R

theorem RΓ_inf_left (h : p.Maps (s ⊓ s') t u) :
    ∀ a ∈ s.RΓ, ∀ b ∈ t.RΓ, a ∈ s'.RΓ → p.RΓ a b ∈ u.RΓ :=
  fun _ m _ n e x => h.R_inf_left x _ ⟨m x,e x⟩ _ (n x)

theorem RΓ_inf_right (h : p.Maps s (t ⊓ t') u) :
    ∀ a ∈ s.RΓ, ∀ b ∈ t.RΓ, b ∈ t'.RΓ → p.RΓ a b ∈ u.RΓ :=
  fun _ m _ n e x => h.R_inf_right x _ (m x) _ ⟨n x,e x⟩

variable (h : p.Maps s t u) (l : p.Maps (s ⊓ s') t u') (r : p.Maps s (t ⊓ t') u')

theorem R_layer_π (x a b) :
    (p.layer s s' t t' u u' h l r).R x ((s.π s').R x a) ((t.π t').R x b) =
      (u.π u').R x ((p.subPair s t u h).R x a b) :=
  ((p.subPair s t u h).R_natural₀ (p.layer s s' t t' u u' h l r)
    (s.π s') (t.π t') (u.π u') (fun _ _ _ => (p.layer_π ..).symm) x a b).symm

theorem RΓ_layer_π (a b) :
    (p.layer s s' t t' u u' h l r).RΓ ((s.π s').RΓ a) ((t.π t').RΓ b) =
      (u.π u').RΓ ((p.subPair s t u h).RΓ a b) :=
  Sheaf.Γ.ext fun x => h.R_layer_π l r x _ _

theorem RLayer (x a b) :
    u.RLayer u' x ((p.layer s s' t t' u u' h l r).R x a b) =
      p.R.layer s.R s'.R t.R t'.R u.R u'.R h.R l.R_inf_left r.R_inf_right x
        (s.RLayer s' x a) (t.RLayer t' x b) := by
  obtain ⟨a,rfl⟩ := (s.surjective_π s').R x a
  obtain ⟨b,rfl⟩ := (t.surjective_π t').R x b
  rw [R_layer_π,u.RLayer_π,s.RLayer_π,t.RLayer_π,layer_π,h.RComparison]

theorem RΓLayer (a b) :
    u.RΓLayer u' ((p.layer s s' t t' u u' h l r).RΓ a b) =
      p.RΓ.layer s.RΓ s'.RΓ t.RΓ t'.RΓ u.RΓ u'.RΓ h.RΓ l.RΓ_inf_left r.RΓ_inf_right
        (s.RΓLayer s' a) (t.RΓLayer t' b) := by
  obtain ⟨a,rfl⟩ := (s.surjective_π s').RΓ a
  obtain ⟨b,rfl⟩ := (t.surjective_π t').RΓ b
  rw [RΓ_layer_π,u.RΓLayer_π,s.RΓLayer_π,t.RΓLayer_π,DG.Pair.layer_π,h.RΓComparison]

end Maps

section

variable (p) (l : ∀ x, ∀ a ∈ s x, ∀ b, p x a b ∈ u x)
  (r : ∀ x a, ∀ b ∈ t x, p x a b ∈ u x)

include l in
theorem R_maps_left : ∀ x, ∀ a ∈ s.R x, ∀ b, p.R x a b ∈ u.R x := by
  have g := (show p.Maps s ⊤ u from fun x _ m _ _ => l x _ m _).R
  rw [Sub.R_top] at g
  exact fun x _ m _ => g x _ m _ trivial

include r in
theorem R_maps_right : ∀ x a, ∀ b ∈ t.R x, p.R x a b ∈ u.R x := by
  have g := (show p.Maps ⊤ t u from fun x _ _ => r x _).R
  rw [Sub.R_top] at g
  exact fun x _ => g x _ trivial

include l in
theorem RΓ_maps_left : ∀ a ∈ s.RΓ, ∀ b, p.RΓ a b ∈ u.RΓ :=
  fun _ m _ x => p.R_maps_left l x _ (m x) _

include r in
theorem RΓ_maps_right : ∀ a, ∀ b ∈ t.RΓ, p.RΓ a b ∈ u.RΓ :=
  fun _ _ m x => p.R_maps_right r x _ _ (m x)

theorem R_mapQ_mkQ (x a b) :
    (p.mapQ s t u l r).R x (s.mkQ.R x a) (t.mkQ.R x b) =
      u.mkQ.R x (p.R x a b) :=
  (p.R_natural₀ (p.mapQ s t u l r) s.mkQ t.mkQ u.mkQ
    (fun _ _ _ => (p.mapQ_mkQ ..).symm) x a b).symm

theorem RΓ_mapQ_mkQ (a b) :
    (p.mapQ s t u l r).RΓ (s.mkQ.RΓ a) (t.mkQ.RΓ b) =
      u.mkQ.RΓ (p.RΓ a b) :=
  Sheaf.Γ.ext fun x => p.R_mapQ_mkQ l r x _ _

theorem RQuot (x a b) :
    u.RQuot x ((p.mapQ s t u l r).R x a b) =
      p.R.mapQ s.R t.R u.R (p.R_maps_left l) (p.R_maps_right r) x
        (s.RQuot x a) (t.RQuot x b) := by
  obtain ⟨a,rfl⟩ := s.surjective_mkQ.R x a
  obtain ⟨b,rfl⟩ := t.surjective_mkQ.R x b
  rw [R_mapQ_mkQ,u.RQuot_mkQ,s.RQuot_mkQ,t.RQuot_mkQ,mapQ_mkQ]

theorem RΓQuot (a b) :
    u.RΓQuot ((p.mapQ s t u l r).RΓ a b) =
      p.RΓ.mapQ s.RΓ t.RΓ u.RΓ (p.RΓ_maps_left l) (p.RΓ_maps_right r)
        (s.RΓQuot a) (t.RΓQuot b) := by
  obtain ⟨a,rfl⟩ := s.surjective_mkQ.RΓ a
  obtain ⟨b,rfl⟩ := t.surjective_mkQ.RΓ b
  rw [RΓ_mapQ_mkQ,u.RΓQuot_mkQ,s.RΓQuot_mkQ,t.RΓQuot_mkQ,DG.Pair.mapQ_mkQ]

end

end Pair

end Sheaf
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
