module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.VB.Linear

/-! # The direct sum -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Plate BSD.Common BSD.Common.Sch CategoryTheory Filter Topology Function
namespace BSD.P6.PathMark

namespace VB
open CategoryTheory Limits
variable {X Y Z : QP ℚ} {E F G : VB X}


/-- Direct sum of two ribbons is a ribbon. -/
@[instance_reducible]
def pairRule (E F : VB X) : Rule X (fun x => E.fiber x × F.fiber x) where
  Valid v x := E.Valid (fun y => (v y).1) x ∧ F.Valid (fun y => (v y).2) x
  event h := (E.fabric.event h.1).and (F.fabric.event h.2)
  cong h e := ⟨E.fabric.cong h.1 (e.mono fun _ p => congrArg _ p),
    F.fabric.cong h.2 (e.mono fun _ p => congrArg _ p)⟩
  zero _ := ⟨E.fabric.zero _, F.fabric.zero _⟩
  add h k := ⟨E.fabric.add h.1 k.1, F.fabric.add h.2 k.2⟩
  smul g h := ⟨E.fabric.smul g h.1, F.fabric.smul g h.2⟩

theorem ribbon_pair (E F : VB X) : (pairRule E F).fabric.Ribbon := by
  intro x
  obtain ⟨I, _, s, hs⟩ := E.ribbon x
  obtain ⟨J, _, t, ht⟩ := F.ribbon x
  refine ⟨I ⊕ J, inferInstance,
    Sum.elim (fun i y => (s i y, 0)) (fun j y => (0, t j y)), ?_⟩
  filter_upwards [hs, ht] with y hy ky
  refine Fabric.ribbonBasis ⟨?_, ?_⟩ (hy.basis.prod ky.basis) ?_
  · rintro (i | j)
    · exact ⟨hy.valid i, F.fabric.zero _⟩
    · exact ⟨E.fabric.zero _, ky.valid j⟩
  · intro v hv
    obtain ⟨a, ha, ea⟩ := hy.spans hv.1
    obtain ⟨b, hb, eb⟩ := ky.spans hv.2
    refine ⟨Sum.elim a b, fun i => ?_, ?_⟩
    · cases i
      · exact ha _
      · exact hb _
    filter_upwards [ea,eb] with z ez fz
    rw [Fintype.sum_sum_type]
    change (∑ i, a i z • (s i z, (0 : F.fiber z))) +
      (∑ j, b j z • ((0 : E.fiber z), t j z)) = _
    apply Prod.ext
    · simpa [Prod.fst_sum] using ez
    · simpa [Prod.snd_sum] using fz
  · intro i
    refine (Module.Basis.prod_apply hy.basis ky.basis i).trans ?_
    cases i <;> simp

@[instance_reducible]
def prod (E F : VB X) : VB X where
  fiber x := E.fiber x × F.fiber x
  rule u := pairRule (E.pull u) (F.pull u)
  ribbon_rule _ := ribbon_pair _ _
  change_rule u v := by exact fun h => ⟨E.change_rule u v h.1, F.change_rule u v h.2⟩

section
variable (E F)

theorem pull_prod (u : Y ⟶ X) : (E.prod F).pull u = (E.pull u).prod (F.pull u) := rfl

def inl : E ⟶ E.prod F :=
  ⟨fun _ => LinearMap.inl ℂ _ _, fun h => ⟨h,F.fabric.zero _⟩⟩

def inr : F ⟶ E.prod F :=
  ⟨fun _ => LinearMap.inr ℂ _ _, fun h => ⟨E.fabric.zero _,h⟩⟩

def fst : E.prod F ⟶ E :=
  ⟨fun _ => LinearMap.fst ℂ _ _, fun h => h.1⟩

def snd : E.prod F ⟶ F :=
  ⟨fun _ => LinearMap.snd ℂ _ _, fun h => h.2⟩

@[simp] theorem inl_fst : inl E F ≫ fst E F = 𝟙 _ := rfl
@[simp] theorem inr_snd : inr E F ≫ snd E F = 𝟙 _ := rfl
@[simp] theorem inl_snd : inl E F ≫ snd E F = 0 := rfl
@[simp] theorem inr_fst : inr E F ≫ fst E F = 0 := rfl

theorem prod_sum : (fst E F ≫ inl E F) + (snd E F ≫ inr E F) = 𝟙 _ :=
  hom_ext fun _ v => Prod.ext (add_zero v.1) (zero_add v.2)

theorem short_prod : Short (inl E F) (snd E F) :=
  short_split rfl _ _ (inl_fst ..) (inr_snd ..) (prod_sum ..)

@[simp] theorem rank_prod (x) : (E.prod F).rank x = E.rank x + F.rank x :=
  (short_prod E F).rank x

end

theorem valid_prod {v : (E.prod F).Raw} {x} :
    (E.prod F).Valid v x ↔ E.Valid (fun y => (v y).1) x ∧ F.Valid (fun y => (v y).2) x :=
  Iff.rfl

theorem Rank.prod {r s} (h : E.Rank r) (k : F.Rank s) : (E.prod F).Rank (r+s) :=
  fun _ => by rw [rank_prod, h, k]

def prodLift (f : G ⟶ E) (g : G ⟶ F) : G ⟶ E.prod F :=
  ⟨fun x => (f.atPt x).prod (g.atPt x), fun h => ⟨f.valid' h, g.valid' h⟩⟩

def prodDesc (f : E ⟶ G) (g : F ⟶ G) : E.prod F ⟶ G :=
  (fst E F ≫ f) + (snd E F ≫ g)

@[simp] theorem prodLift_fst (f : G ⟶ E) (g : G ⟶ F) : prodLift f g ≫ fst E F = f := rfl
@[simp] theorem prodLift_snd (f : G ⟶ E) (g : G ⟶ F) : prodLift f g ≫ snd E F = g := rfl

@[simp] theorem inl_prodDesc (f : E ⟶ G) (g : F ⟶ G) : inl E F ≫ prodDesc f g = f := by
  simp [prodDesc, ← Category.assoc]
@[simp] theorem inr_prodDesc (f : E ⟶ G) (g : F ⟶ G) : inr E F ≫ prodDesc f g = g := by
  simp [prodDesc, ← Category.assoc]

theorem prod_ext {f g : G ⟶ E.prod F} (h : f ≫ fst E F = g ≫ fst E F)
    (k : f ≫ snd E F = g ≫ snd E F) : f = g :=
  congrArg₂ prodLift h k

theorem in_ext {f g : E.prod F ⟶ G} (h : inl E F ≫ f = inl E F ≫ g)
    (k : inr E F ≫ f = inr E F ≫ g) : f = g := by
  rw [← Category.id_comp f, ← Category.id_comp g, ← prod_sum]
  simp [h,k]

variable {E' F' : VB X}

/-- Product of arrows. -/
def Hom.prod (f : E ⟶ E') (g : F ⟶ F') : E.prod F ⟶ E'.prod F' :=
  prodLift (fst E F ≫ f) (snd E F ≫ g)

@[simp] theorem prod_fst (f : E ⟶ E') (g : F ⟶ F') :
    f.prod g ≫ fst _ _ = fst _ _ ≫ f := rfl
@[simp] theorem prod_snd (f : E ⟶ E') (g : F ⟶ F') :
    f.prod g ≫ snd _ _ = snd _ _ ≫ g := rfl

@[simp] theorem inl_prod (f : E ⟶ E') (g : F ⟶ F') :
    inl _ _ ≫ f.prod g = f ≫ inl _ _ :=
  hom_ext fun x _ => Prod.ext rfl (map_zero (g.atPt x))

@[simp] theorem inr_prod (f : E ⟶ E') (g : F ⟶ F') :
    inr _ _ ≫ f.prod g = g ≫ inr _ _ :=
  hom_ext fun x _ => Prod.ext (map_zero (f.atPt x)) rfl

@[instance_reducible]
def prodF (X) : VB X × VB X ⥤ VB X where
  obj p := p.1.prod p.2
  map f := f.1.prod f.2
  map_id _ := rfl
  map_comp _ _ := rfl

def inlNat (X) : CategoryTheory.Prod.fst _ _ ⟶ prodF X where
  app _ := inl _ _
  naturality _ _ _ := (inl_prod ..).symm

def inrNat (X) : CategoryTheory.Prod.snd _ _ ⟶ prodF X where
  app _ := inr _ _
  naturality _ _ _ := (inr_prod ..).symm

def fstNat (X) : prodF X ⟶ CategoryTheory.Prod.fst _ _ where
  app _ := fst _ _
  naturality _ _ _ := rfl

def sndNat (X) : prodF X ⟶ CategoryTheory.Prod.snd _ _ where
  app _ := snd _ _
  naturality _ _ _ := rfl

def prodIso (e : E ≅ E') (f : F ≅ F') : E.prod F ≅ E'.prod F' :=
  (prodF X).mapIso (e.prod f)

/-! ### Split SES -/

variable {i : E ⟶ F} {p : F ⟶ G}

/-- A section gives an iso. -/
theorem Short.isIso_prodDesc (h : Short i p) (s : G ⟶ F) (hs : s ≫ p = 𝟙 _) :
    IsIso (prodDesc i s) := by
  apply isIso_of_bijective
  intro x
  rw [Bijective, LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    ((rank_prod E G x).trans (h.rank x).symm), and_self]
  intro v
  let w := p.atPt x v
  have eq : p.atPt x (s.atPt x w) = w := congrArg (fun f => Hom.atPt f x w) hs
  have kv : p.atPt x (v - s.atPt x w) = 0 := by rw [map_sub,eq]; exact sub_self _
  obtain ⟨u,ku⟩ := (h.exact x _).mp kv
  exact ⟨(u,w), eq_sub_iff_add_eq.mp ku⟩

theorem Short.retract (h : Short i p) (s : G ⟶ F) (hs : s ≫ p = 𝟙 _) :
    ∃ f, i ≫ f = 𝟙 _ ∧ s ≫ f = 0 ∧ (f ≫ i) + (p ≫ s) = 𝟙 _ := by
  have := h.isIso_prodDesc s hs
  let f := inv (prodDesc i s) ≫ fst _ _
  have hf : prodDesc i s ≫ f = fst _ _ := by simp [f]
  have hp : prodDesc i s ≫ p = snd _ _ := in_ext
    (by rw [← Category.assoc, inl_prodDesc, h.zero, inl_snd])
    (by rw [← Category.assoc, inr_prodDesc, hs, inr_snd])
  refine ⟨f, ?_, ?_, ?_⟩
  · rw [← inl_prodDesc i s, Category.assoc, hf, inl_fst]
  · rw [← inr_prodDesc i s, Category.assoc, hf, inr_fst]
  · rw [← cancel_epi (prodDesc i s), Preadditive.comp_add, ← Category.assoc, hf,
      ← Category.assoc _ p, hp, Category.comp_id]
    rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.VB
