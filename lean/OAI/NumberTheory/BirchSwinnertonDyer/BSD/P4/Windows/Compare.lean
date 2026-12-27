module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Towers
public import OAI.NumberTheory.BirchSwinnertonDyer.FiberKernel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.HomologyLimit.Homology
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.TowerFinite

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits _root_.CochainComplex CochainComplex _root_.HomologicalComplex HomologicalComplex Opposite
open BSD SharedCat
namespace BSD.P4.Windows

variable {P : Probe.{0}}

abbrev K (P : Probe.{0}) := CochainComplex P.RAb ℤ

structure Ladder (p : ℕ) (X : K P) where
  band : ℕᵒᵖ ⥤ K P
  π : (Functor.const _).obj X ⟶ band
  lim : IsLimit (Cone.mk X π)
  small n i : ((band.obj (op n)).X i).entropy ≠ ⊤
  killed n : p^n • 𝟙 (band.obj (op n)) = 0

open mappingFiber

def red (a : ℕ) : K P ⥤ K P where
  obj X := mappingFiber (a • 𝟙 X)
  map f := mappingFiber.map _ _ f f (by simp)
  map_id := by simp
  map_comp f g := by rw [← mappingFiber.map_comp]


private lemma nat {X Y : K P} (a : ℕ) (f : X ⟶ Y) :
    f ≫ (a • 𝟙 Y) = (a • 𝟙 X) ≫ f := by simp

set_option backward.isDefEq.respectTransparency false in
private lemma preserves_red (F : ℕᵒᵖ ⥤ K P) (a : ℕ) : PreservesLimit F (red a) := by
  constructor
  intro t ht
  refine ⟨isLimitOfEval _ _ (fun i ↦ ?_)⟩
  let j := i-1
  have hj : j + 1 = i := sub_add_cancel ..
  let h k := isLimitOfPreserves (eval _ _ k) ht
  let α : (F ⋙ red a) ⋙ eval _ _ i ⟶ F ⋙ eval _ _ i :=
    { app := fun _ ↦ fst _ i
      naturality := fun _ _ _ ↦ map_f_fst (h := by simp) .. }
  let β : (F ⋙ red a) ⋙ eval _ _ i ⟶ F ⋙ eval _ _ j :=
    { app := fun _ ↦ snd _ i j hj
      naturality := fun _ _ _ ↦ map_f_snd (h := by simp) .. }
  refine ⟨fun s ↦ liftX (a • 𝟙 t.pt) i j hj
    ((h i).lift ((Cone.postcompose α).obj s))
    ((h j).lift ((Cone.postcompose β).obj s)), ?_, ?_⟩
  · intro s m
    change _ ≫ (mappingFiber.map _ _ (t.π.app m) (t.π.app m) (nat _ _)).f i = _
    apply mappingFiber.hom_ext _ j hj
    · erw [Category.assoc, map_f_fst, liftX_fst_assoc]
      exact (h i).fac _ m
    · erw [Category.assoc, map_f_snd, liftX_snd_assoc]
      exact (h j).fac _ m
  · intro s u hu
    apply mappingFiber.hom_ext _ j hj
    · rw [liftX_fst]
      apply (h i).hom_ext
      intro m
      rw [(h i).fac, Category.assoc]
      change _ = s.π.app m ≫ _
      rw [← hu, Category.assoc]
      exact congrArg (u ≫ ·) (map_f_fst (h := by simp) ..).symm
    · rw [liftX_snd]
      apply (h j).hom_ext
      intro m
      rw [(h j).fac, Category.assoc]
      change _ = s.π.app m ≫ _
      rw [← hu, Category.assoc]
      exact congrArg (u ≫ ·) (map_f_snd (h := by simp) ..).symm

private lemma small_H (A : K P) (i : ℤ) (h : elen (A.X i) ≠ ⊤) :
    elen (A.homology i) ≠ ⊤ :=
  ne_top_of_le_ne_top h
    ((elen_le_of_epi (A.homologyπ i)).trans (elen_le_of_mono (A.iCycles i)))

private lemma preserves_H [P.Saturated] (A : ℕᵒᵖ ⥤ K P)
    (small : ∀ m i, elen ((A.obj (op m)).X i) ≠ ⊤) (i : ℤ) :
    PreservesLimit A (homologyFunctor _ _ i) :=
  HomologyLimit.preserves_of_acyclic i A (j := i-1) (sub_add_cancel ..)
    (fun j ↦ Tower.acyclic_of_finite (fun m ↦ small m j))
    (Tower.acyclic_of_finite (fun m ↦ small_H _ _ (small m _)))

namespace Ladder

variable {p : ℕ} {X Y : K P}

/-- The map into a constant tower (on the tail from `n` onwards)
has an inverse as a pro-map: at `m` the arrow `g` makes both triangles commute. -/
def Constant {F : ℕᵒᵖ ⥤ P.RAb} {n : ℕ} {Z : P.RAb} (f : F.obj (op n) ⟶ Z) : Prop :=
  ∀ m (h : n ≤ m), ∃ (k : ℕ) (s : m ≤ k) (g : Z ⟶ F.obj (op m)),
    g ≫ F.map (homOfLE h).op ≫ f = 𝟙 Z ∧
    F.map (homOfLE (h.trans s)).op ≫ f ≫ g = F.map (homOfLE s).op


set_option backward.isDefEq.respectTransparency false in
private lemma Constant.iso [P.Saturated] {F : ℕᵒᵖ ⥤ P.RAb} {n : ℕ} {Z : P.RAb}
    {f : F.obj (op n) ⟶ Z} (h : Constant f) {t : Cone F} (ht : IsLimit t)
    (small : ∀ m, elen (F.obj (op m)) ≠ ⊤) :
    IsIso (t.π.app (op n) ≫ f) := by
  have : Epi (limit.π F (op n) ≫ f) := by
    rw [← Subobject.image_eq_top_iff, (Tower.tame_of_finite F small).image_π_post]
    apply top_le_iff.mp
    refine le_iInf fun j ↦ (Subobject.image_eq_top_iff.mpr ?_).ge
    obtain ⟨_,_,_,a,_⟩ := h j j.prop
    exact epi_of_epi_fac a
  have : Epi ((limit.cone F).π.app (op n) ≫ f) := this
  have := epi_of_epi_fac (ht.fac_assoc (limit.cone F) (op n) f)
  have : Mono (t.π.app (op n) ≫ f) := by
    constructor
    intro A x y e
    apply ht.hom_ext
    rintro ⟨m⟩
    rw [← t.w (homOfLE (le_max_right n m)).op]
    obtain ⟨k,s,g,_,eq⟩ := h (max n m) (le_max_left ..)
    rw [← t.w (homOfLE s).op, ← eq]
    simp only [Category.assoc, Cone.w_assoc]
    simpa only [Category.assoc] using
      e =≫ g ≫ F.map (homOfLE (le_max_right n m)).op
  exact isIso_of_mono_of_epi _

def pull (L : Ladder p X) {m n : ℕ} (h : n ≤ m) :=
  L.band.map (homOfLE h).op

abbrev page (L : Ladder p X) (n) := L.band.obj (op n)


variable (L : Ladder p X)

abbrev look (n : ℕ) (u : Y ⟶ L.page n) :
    (red (p^n)).obj Y ⟶ loop (L.page n) :=
  cokernelMap _ u (by rw [← nat, L.killed, comp_zero])

@[reassoc]
lemma look_pre {W : K P} (n) (u : Y ⟶ L.page n) (a : W ⟶ Y) :
    (red (p^n)).map a ≫ L.look n u = L.look n (a ≫ u) := by
  change mappingFiber.map _ _ _ _ (nat (p^n) a) ≫ mappingFiber.map _ _ 0 u _ = _
  rw [← mappingFiber.map_comp, comp_zero]

def Resolved : Prop :=
  ∀ n i, Constant (F := (L.band ⋙ red (p^n)) ⋙ homologyFunctor _ _ i) (n := n)
    (homologyMap (L.look n (𝟙 _)) i)


abbrev project (n : ℕ) : X ⟶ L.page n := L.π.app (op n)

lemma compare [P.Saturated] (r : L.Resolved) (n : ℕ) :
    QuasiIso (L.look n (L.project n)) := by
  let F : ℕᵒᵖ ⥤ K P := L.band ⋙ red (p^n)
  have s (m i) : elen ((F.obj (op m)).X i) ≠ ⊤ := by
    change elen ((L.page m).X i ⊞ (L.page m).X (i-1)) ≠ ⊤
    rw [elen_biprod]
    exact ENNReal.add_ne_top.mpr ⟨L.small _ _, L.small _ _⟩
  constructor
  intro i
  rw [quasiIsoAt_iff_isIso_homologyMap, ← Category.comp_id (L.project n),
    ← look_pre, homologyMap_comp]
  have := preserves_H F s i
  have := preserves_red L.band (p^n)
  exact (r n i).iso (isLimitOfPreserves (homologyFunctor _ _ i)
    (isLimitOfPreserves (red (p^n)) L.lim))
    (fun m ↦ small_H (F.obj (op m)) i (s m i))

lemma mod_small [P.Saturated] (r : L.Resolved) (n : ℕ) (e : X ⟶ Y)
    (h : IsSES (p^n • 𝟙 X) e) (i : ℤ) :
    elen (Y.homology i) ≠ ⊤ := by
  let d := h.desc (L.project n) (by rw [← nat, L.killed, comp_zero])
  have hd : e ≫ d = L.project n := h.g_desc ..
  have : QuasiIso d := by
    rw [← quasiIso_loopMap_iff]
    have := quasiIso_cokernelMap _ _ h
    have : QuasiIso (cokernelMap _ _ h.zero ≫ loopMap d) := by
      simp only [cokernelMap, loopMap, ← mappingFiber.map_comp, zero_comp, hd]
      exact L.compare r n
    exact quasiIso_of_comp_left (cokernelMap _ _ h.zero) _
  exact ne_top_of_le_ne_top (small_H _ _ (L.small n i)) (elen_le_of_mono (homologyMap d i))


variable (L' : Ladder p Y)

lemma quasi [P.Saturated] (f : X ⟶ Y) (s : L.band ⟶ L'.band)
    (qs : ∀ m, QuasiIso (s.app m)) (w : ∀ m, L.π.app m ≫ s.app m = f ≫ L'.π.app m) :
    QuasiIso f := by
  constructor
  intro i
  rw [quasiIsoAt_iff_isIso_homologyMap]
  let H := homologyFunctor P.RAb (.up ℤ) i
  have := preserves_H L.band L.small i
  have := preserves_H L'.band L'.small i
  let : IsIso (Functor.whiskerRight s H) :=
    (NatTrans.isIso_iff_isIso_app _).mpr fun m ↦
      inferInstanceAs (IsIso (homologyMap (s.app m) i))
  let h := (IsLimit.postcomposeHomEquiv (asIso (Functor.whiskerRight s H)) _).symm
    (isLimitOfPreserves H L.lim)
  let h' := isLimitOfPreserves H L'.lim
  have : homologyMap f i = (h.conePointUniqueUpToIso h').hom := by
    refine h'.hom_ext fun m ↦ ?_
    erw [h.conePointUniqueUpToIso_hom_comp h']
    exact (homologyMap_comp _ _ _).symm.trans ((congrArg (fun a ↦ homologyMap a i) (w m).symm).trans
      (homologyMap_comp _ _ _))
  rw [this]
  infer_instance


private lemma Constant.transfer {F G : ℕᵒᵖ ⥤ P.RAb} {n} {A B : P.RAb}
    {f : F.obj (op n) ⟶ A} {g : G.obj (op n) ⟶ B} (hg : Constant g)
    (u : F ⟶ G) (v : A ⟶ B) (w : u.app (op n) ≫ g = f ≫ v)
    (hu : ∀ m, IsIso (u.app m)) (hv : IsIso v) : Constant f := by
  intro m h
  obtain ⟨k,s,a,ha,hb⟩ := hg m h
  refine ⟨k,s,v ≫ a ≫ inv (u.app _), ?_, ?_⟩
  · rw [← cancel_mono v]
    simp only [Category.assoc, ← w, u.naturality_assoc, IsIso.inv_hom_id_assoc,
      ha, Category.comp_id, Category.id_comp]
  · rw [← cancel_mono (u.app _)]
    simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    rw [← Category.assoc f, ← w, Category.assoc, u.naturality_assoc, hb, u.naturality]

lemma transfer (r : L'.Resolved) (s : L.band ⟶ L'.band)
    (qs : ∀ m, QuasiIso (s.app m)) :
    L.Resolved := by
  intro n i
  refine (r n i).transfer
    (Functor.whiskerRight (Functor.whiskerRight s (red (p^n))) (homologyFunctor _ _ i))
    (homologyMap (loopMap (s.app (op n))) i) ?_ ?_ ?_
  · change homologyMap ((red _).map (s.app _)) i ≫ _ = _
    erw [← homologyMap_comp, ← homologyMap_comp, L'.look_pre, Category.comp_id]
    unfold look cokernelMap loopMap
    erw [← mappingFiber.map_comp, zero_comp]
    simp only [page, Category.id_comp]
  · intro m
    have : QuasiIso ((red (p^n)).map (s.app m)) := by
      change QuasiIso (mappingFiber.map _ _ _ _ (nat _ _))
      infer_instance
    exact inferInstanceAs (IsIso (homologyMap ((red (p^n)).map (s.app m)) i))
  · have := (quasiIso_loopMap_iff _).mpr (qs (op n))
    exact inferInstanceAs (IsIso (homologyMap (loopMap (s.app (op n))) i))

set_option backward.isDefEq.respectTransparency false in
lemma resolve (split : ∀ n m (h : n ≤ m), ∃ (k : ℕ) (s : m ≤ k) (A B : K P)
    (a : L.page k ⟶ A) (b : A ⟶ L.page k) (c : L.page k ⟶ B) (d : B ⟶ L.page n)
    (t : A ⟶ L.page m),
    Epi a ∧ a ≫ b = p^n • 𝟙 _ ∧ IsSES b c ∧ QuasiIso d ∧ c ≫ d = L.pull (h.trans s) ∧
    a ≫ t = L.pull s) :
    L.Resolved := by
  intro n i m h
  obtain ⟨k,s,A,B,a,b,c,d,t,ea,ab,hbc,qd,cd,at'⟩ := split n m h
  let R := red (P := P) (p^n)
  let u : R.obj (L.page k) ⟶ mappingFiber b :=
    mappingFiber.map _ _ a (𝟙 _) (by rw [ab, Category.comp_id])
  let v : mappingFiber b ⟶ R.obj (L.page m) :=
    mappingFiber.map _ _ t (L.pull s) (by
      rw [← cancel_epi a, ← Category.assoc, at', nat, ← Category.assoc, ab])
  let w : mappingFiber b ⟶ loop (L.page n) :=
    cokernelMap _ _ hbc.zero ≫ loopMap d
  have : QuasiIso w := by
    have := quasiIso_cokernelMap _ _ hbc
    have := (quasiIso_loopMap_iff _).mpr qd
    unfold w; infer_instance
  have uv : u ≫ v = R.map (L.pull s) := by
    simp only [u,v, R, red, ← mappingFiber.map_comp, at', Category.id_comp]
  have z : v ≫ L.look n (L.pull h) = w := by
    have : L.pull s ≫ L.pull h = L.pull (h.trans s) := by
      unfold pull
      rw [← Functor.map_comp]
      rfl
    simp only [v, w, look, cokernelMap, ← mappingFiber.map_comp, comp_zero,
      zero_comp, this, cd]
  refine ⟨k,s, inv (homologyMap w i) ≫ homologyMap v i, ?_, ?_⟩
  · change _ ≫ homologyMap ((red _).map (L.pull h)) i ≫ _ = _
    erw [Category.assoc, ← homologyMap_comp _ (L.look _ _), L.look_pre, Category.comp_id,
      ← homologyMap_comp, z, IsIso.inv_hom_id]
  · have fac : L.look n (L.pull (h.trans s)) = u ≫ w := by
      simp only [u, w, look, cokernelMap, ← mappingFiber.map_comp, zero_comp,
        comp_zero, Category.id_comp,cd]
    change homologyMap ((red _).map (L.pull (h.trans s))) i ≫ _ = _
    erw [← homologyMap_comp_assoc, L.look_pre, Category.comp_id, fac, homologyMap_comp_assoc,
      IsIso.hom_inv_id_assoc, ← homologyMap_comp, uv]
    rfl

end Ladder
end BSD.P4.Windows

end OAI.NumberTheory.BirchSwinnertonDyer
