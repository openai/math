module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato.Cabinet.Page
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences

/-!
# Exact sequences in the abelian sheaf category
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato.Cabinet

open CategoryTheory Limits Abelian
open Nat (Primes)

variable {p : Primes} {A B' C : AbSite p} {X Y : Site p}

abbrev Sec (A : AbSite p) (X : Site p) : Type := A.obj.obj (.op X)

abbrev sectionsFunctor (X : Site p) : AbSite p ⥤ AddCommGrpCat.{0} :=
  sheafToPresheaf (J p) AddCommGrpCat ⋙ (evaluation _ _).obj (.op X)

def applyAt (f : A ⟶ B') : Sec A X →+ Sec B' X :=
  (f.hom.app (.op X)).hom

def restrictTo (i : Y ⟶ X) : Sec A X →+ Sec A Y :=
  (A.obj.map i.op).hom

lemma app_comp (f : A ⟶ B') (g : B' ⟶ C) (s : Sec A X) :
    applyAt (f ≫ g) s = applyAt g (applyAt f s) := rfl

lemma app_zero (s : Sec A X) : applyAt (0 : A ⟶ B') s = 0 := rfl

lemma app_res (f : A ⟶ B') (i : Y ⟶ X) (s : Sec A X) :
    applyAt f (restrictTo i s) = restrictTo i (applyAt f s) :=
  ConcreteCategory.congr_hom (f.hom.naturality i.op) s

lemma app_ext {f g : A ⟶ B'} (h : ∀ X (s : Sec A X), applyAt f s = applyAt g s) :
    f = g := by ext; exact h _ _

lemma app_inj (f : A ⟶ B') [Mono f] : Function.Injective (applyAt (X := X) f) :=
  (AddCommGrpCat.mono_iff_injective ((sectionsFunctor X).map f)).mp inferInstance

lemma mono_of_inj (f : A ⟶ B') (h : ∀ X, Function.Injective (applyAt (X := X) f)) :
    Mono f :=
  ⟨fun _ _ e => app_ext fun X _ => h X (by rw [← app_comp, ← app_comp, e])⟩

lemma epi_of_surj (f : A ⟶ B') (h : ∀ X, Function.Surjective (applyAt (X := X) f)) :
    Epi f := by
  refine ⟨fun _ _ e => app_ext fun X s => ?_⟩
  obtain ⟨t,rfl⟩ := h X s
  rw [← app_comp, ← app_comp, e]

lemma epi_of_local (f : A ⟶ B')
    (h : ∀ X (s : Sec B' X), ∀ q, q ≠ p → ∀ x : P X, B q x →
      ∃ (Y : Site p) (i : Y ⟶ X) (y : P Y), B q y ∧ pmap i y = x ∧
        ∃ t, applyAt f t = restrictTo i s) : Epi f := by
  have : Sheaf.IsLocallySurjective f := by
    constructor
    intro X s
    refine cover_of_b _ (fun q hq x hx => ?_)
    obtain ⟨Y,i,y,hy,e,ht⟩ := h _ s q hq x hx
    exact ⟨Y,i,ht,y,hy,e⟩
  exact Sheaf.epi_of_isLocallySurjective f

lemma app_kernel (g : B' ⟶ C) (s : Sec (kernel g) X) :
    applyAt g (applyAt (kernel.ι g) s) = 0 := by
  rw [← app_comp,kernel.condition,app_zero]

lemma exists_kernel (g : B' ⟶ C) {s : Sec B' X} (h : applyAt g s = 0) :
    ∃ t, applyAt (kernel.ι g) t = s :=
  (ShortComplex.ab_exact_iff _).mp
    ((ShortComplex.kernelSequence_exact g).map_of_mono_of_preservesKernel (sectionsFunctor X)
      inferInstance inferInstance) s h

lemma through_kernel (g : B' ⟶ C) {T : Type} [AddCommGroup T] (k : T →+ Sec B' X)
    (h : ∀ t, applyAt g (k t) = 0) :
    ∃ j : T →+ Sec (kernel g) X, ∀ t, applyAt (kernel.ι g) (j t) = k t := by
  choose j hj using fun t => exists_kernel g (h t)
  exact ⟨.mk' j (fun _ _ => app_inj (kernel.ι g) (by rw [hj,map_add,map_add,hj,hj])),hj⟩

lemma exact_of_app (S : ShortComplex (AbSite p))
    (h : ∀ X (s : Sec S.X₂ X), applyAt S.g s = 0 → ∃ t, applyAt S.f t = s) :
    S.Exact := by
  refine S.exact_iff_epi_kernel_lift.mpr (epi_of_surj _ fun X s => ?_)
  obtain ⟨t,ht⟩ := h X _ (app_kernel _ s)
  exact ⟨t, app_inj (kernel.ι S.g) (by rw [← app_comp,kernel.lift_ι,ht])⟩

abbrev Global (A : AbSite p) := Sec A (root p)
abbrev Coh (A : AbSite p) (n : ℕ) : Type := A.H n

def EmptyAt (A : AbSite p) (n : ℕ) : Prop := Subsingleton (Coh A n)
def Quiet (A : AbSite p) : Prop := ∀ n, EmptyAt A (n+1)

lemma quiet_injective (A : AbSite p) [Injective A] : Quiet A :=
  fun n => by unfold EmptyAt; infer_instance

lemma empty_of_zero {n : ℕ} (h : ∀ x : Coh A n, x = 0) : EmptyAt A n :=
  ⟨fun _ _ => (h _).trans (h _).symm⟩

lemma quiet_of_retract (f : A ⟶ B') (g : B' ⟶ A) (e : f ≫ g = 𝟙 A) (h : Quiet B') : Quiet A := by
  refine fun n => empty_of_zero fun x => ?_
  rw [← Sheaf.H.map_id_apply x, ← e, Sheaf.H.map_comp_apply, (h n).elim (Sheaf.H.map f _ x) 0,
    map_zero]

section

variable {S T : ShortComplex (AbSite p)} (hS : S.ShortExact) (hT : T.ShortExact) {n : ℕ}

def shift : Coh S.X₃ n →+ Coh S.X₁ (n+1) := hS.extClass.postcomp _ rfl

lemma shift_apply (x : Coh S.X₃ n) : shift hS x = x.comp hS.extClass rfl := rfl

lemma shift_surj (h : EmptyAt S.X₂ (n+1)) : Function.Surjective (shift (n := n) hS) :=
  fun x => Ext.covariant_sequence_exact₁ _ hS x (h.elim _ _) rfl

lemma shift_zero (x : Coh S.X₃ n) :
    shift hS x = 0 ↔ ∃ y, Sheaf.H.map S.g n y = x := by
  constructor
  · exact Ext.covariant_sequence_exact₃ _ hS x rfl
  · rintro ⟨y,rfl⟩
    rw [Sheaf.H.map_apply, shift_apply, Ext.comp_assoc _ _ _ _ (zero_add 1) rfl,
      hS.comp_extClass, Ext.comp_zero]

lemma shift_inj (h : EmptyAt S.X₂ n) : Function.Injective (shift (n := n) hS) := by
  refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
  obtain ⟨y,rfl⟩ := (shift_zero hS x).mp hx
  rw [h.elim y 0, map_zero]

lemma shift_natural (f : S ⟶ T) (x : Coh S.X₃ n) :
    Sheaf.H.map f.τ₁ _ (shift hS x) = shift hT (Sheaf.H.map f.τ₃ _ x) := by
  rw [Sheaf.H.map_apply, Sheaf.H.map_apply, shift_apply, shift_apply,
    Ext.comp_assoc _ _ _ _ (add_zero 1) rfl, hS.extClass_naturality hT f,
    Ext.comp_assoc _ (Ext.mk₀ f.τ₃) _ _ (zero_add 1) rfl]

def boundary : Global S.X₃ →+ Coh S.X₁ 1 :=
  (shift hS).comp (Sheaf.H.equiv₀ _ (rootTerminal p)).symm.toAddMonoidHom

lemma boundary_surj (h : Quiet S.X₂) : Function.Surjective (boundary hS) :=
  (shift_surj hS (h 0)).comp (Sheaf.H.equiv₀ _ (rootTerminal p)).symm.surjective

lemma boundary_apply (x : Global S.X₃) :
    boundary hS x = shift hS ((Sheaf.H.equiv₀ _ (rootTerminal p)).symm x) := rfl

lemma boundary_zero (x : Global S.X₃) :
    boundary hS x = 0 ↔ ∃ y, applyAt S.g y = x := by
  rw [boundary_apply,shift_zero]
  constructor
  · rintro ⟨y,hy⟩
    have e := Sheaf.H.equiv₀_naturality (rootTerminal p) S.g y
    rw [hy,AddEquiv.apply_symm_apply] at e
    exact ⟨_,e⟩
  · rintro ⟨y,rfl⟩
    exact ⟨_,Sheaf.H.equiv₀_symm_naturality (rootTerminal p) S.g y⟩

lemma boundary_natural (f : S ⟶ T) (x : Global S.X₃) :
    Sheaf.H.map f.τ₁ _ (boundary hS x) = boundary hT (applyAt f.τ₃ x) := by
  rw [boundary_apply, boundary_apply, shift_natural hS hT f, Sheaf.H.equiv₀_symm_naturality]
  rfl

end

/-! ### Abstract two-step resolution -/

/-- A resolution E → I → J → Q with I and J acyclic. -/
structure Spine (p : Primes) where
  E : AbSite p
  I : AbSite p
  J : AbSite p
  Q : AbSite p
  f : E ⟶ I
  d : I ⟶ J
  g : J ⟶ Q
  fd : f ≫ d = 0
  dg : d ≫ g = 0
  mono : Mono f
  exact (X : Site p) (s : Sec I X) : applyAt d s = 0 → ∃ t, applyAt f t = s
  lift (X : Site p) (s : Sec J X) : applyAt g s = 0 → ∀ q, q ≠ p → ∀ x : P X, B q x →
    ∃ (Y : Site p) (i : Y ⟶ X) (y : P Y), B q y ∧ pmap i y = x ∧
        ∃ t, applyAt d t = restrictTo i s
  epi : Epi g
  quietI : Quiet I
  quietJ : Quiet J

namespace Spine

variable (s t : Spine p)

abbrev i := kernel.ι s.g

abbrev lo : ShortComplex (AbSite p) where
  f := s.f
  g := kernel.lift s.g s.d s.dg
  zero := by rw [← cancel_mono s.i, Category.assoc, kernel.lift_ι, s.fd, zero_comp]

abbrev hi := ShortComplex.kernelSequence s.g

lemma proj : s.lo.g ≫ s.i = s.d := kernel.lift_ι ..

lemma proj_app (u : Sec s.I X) : applyAt s.i (applyAt s.lo.g u) = applyAt s.d u := by
  rw [← app_comp, s.proj]

lemma low : s.lo.ShortExact where
  exact := exact_of_app _ (fun X u h => s.exact _ _ (by rw [← proj_app,h,map_zero]))
  mono_f := s.mono
  epi_g := epi_of_local _ (by
    intro X u q hq x hx
    obtain ⟨Y,i,y,hy,e,v,hv⟩ := s.lift _ _ (app_kernel s.g u) q hq x hx
    refine ⟨Y,i,y,hy,e,v,app_inj s.i ?_⟩
    rw [proj_app, app_res]
    exact hv)

lemma high : s.hi.ShortExact where
  exact := ShortComplex.kernelSequence_exact _
  epi_g := s.epi

def top : Global s.Q →+ Coh s.E 2 := (shift s.low).comp (boundary s.high)

lemma top_apply (x : Global s.Q) :
    s.top x = shift s.low (boundary s.high x) := rfl

lemma top_surj : Function.Surjective s.top :=
  (shift_surj s.low (s.quietI 1)).comp (boundary_surj s.high s.quietJ)

lemma top_zero (x : Global s.Q) : s.top x = 0 ↔ ∃ t, applyAt s.g t = x :=
  ((map_eq_zero_iff _ (shift_inj s.low (s.quietI 0)))).trans (boundary_zero s.high x)

/-- Graph of the map on cycles at J. -/
def Names (u : Global s.J) (x : Coh s.E 1) : Prop :=
  ∃ b, applyAt s.i b = u ∧ boundary s.low b = x

lemma via_names {T : Type} [AddCommGroup T] (k : T →+ Global s.J)
    (h : ∀ z, applyAt s.g (k z) = 0) :
    ∃ j : T →+ Coh s.E 1, ∀ z, s.Names (k z) (j z) := by
  obtain ⟨a,ha⟩ := through_kernel s.g k h
  exact ⟨(boundary s.low).comp a,fun z => ⟨_,ha z,rfl⟩⟩

lemma names_surj (x : Coh s.E 1) : ∃ u, applyAt s.g u = 0 ∧ s.Names u x := by
  obtain ⟨b,rfl⟩ := boundary_surj s.low s.quietI x
  exact ⟨_,app_kernel _ b,_,rfl,rfl⟩

structure Change where
  e : s.E ⟶ t.E
  a : s.I ⟶ t.I
  b : s.J ⟶ t.J
  c : s.Q ⟶ t.Q
  ef : e ≫ t.f = s.f ≫ a
  ad : a ≫ t.d = s.d ≫ b
  bg : b ≫ t.g = s.g ≫ c

variable {s t} {u : Global s.J} {x y : Coh s.E 1}

lemma Names.unique (h : s.Names u x) (h' : s.Names u y) : x = y := by
  obtain ⟨b,rfl,rfl⟩ := h
  obtain ⟨b',e,rfl⟩ := h'
  rw [app_inj s.i e]

lemma Names.zero (h : s.Names u x) : x = 0 ↔ ∃ v, applyAt s.d v = u := by
  obtain ⟨b,rfl,rfl⟩ := h
  rw [boundary_zero]
  exact exists_congr fun v => (app_inj s.i).eq_iff.symm.trans (by rw [proj_app])

lemma names_sequence (s : Spine p) {T : ShortComplex (AbSite p)} (h : T.ShortExact)
    (e : T.X₁ ⟶ s.E) (a : T.X₂ ⟶ s.I) (b : T.X₃ ⟶ s.J)
    (ef : e ≫ s.f = T.f ≫ a)
    (ad : a ≫ s.d = T.g ≫ b)
    (bg : b ≫ s.g = 0) (v : Global T.X₃) :
    s.Names (applyAt b v) (Sheaf.H.map e 1 (boundary h v)) := by
  let m : T ⟶ s.lo := ShortComplex.homMk e a (kernel.lift s.g b bg) ef (by
    rw [← cancel_mono s.i, Category.assoc, s.proj, Category.assoc, kernel.lift_ι, ad])
  refine ⟨_, ?_, (boundary_natural h s.low m v).symm⟩
  have hi : m.τ₃ ≫ s.i = b := kernel.lift_ι ..
  rw [← app_comp,hi]

variable (m : Change s t)

lemma Names.change (h : s.Names u x) :
    t.Names (applyAt m.b u) (Sheaf.H.map m.e 1 x) := by
  obtain ⟨b,rfl,rfl⟩ := h
  rw [← app_comp]
  refine t.names_sequence s.low m.e m.a _ m.ef ?_ ?_ b
  · rw [m.ad, ← Category.assoc, proj]
  · rw [Category.assoc, m.bg, ← Category.assoc, kernel.condition, zero_comp]

lemma Change.natural (v : Global s.Q) :
    Sheaf.H.map m.e 2 (s.top v) = t.top (applyAt m.c v) := by
  let k := kernel.lift t.g (s.i ≫ m.b)
    (by rw [Category.assoc,m.bg, ← Category.assoc,kernel.condition,zero_comp])
  have ki : k ≫ t.i = s.i ≫ m.b := kernel.lift_ι ..
  let f : s.lo ⟶ t.lo := ShortComplex.homMk m.e m.a k m.ef (by
    rw [← cancel_mono t.i,Category.assoc,t.proj,m.ad,Category.assoc,ki,
      ← Category.assoc,s.proj])
  let g : s.hi ⟶ t.hi := ShortComplex.homMk k m.b m.c ki m.bg
  rw [top_apply, top_apply]
  exact (shift_natural _ _ f _).trans
    (congrArg (shift t.low) (boundary_natural s.high t.high g v))

end Spine

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato.Cabinet
