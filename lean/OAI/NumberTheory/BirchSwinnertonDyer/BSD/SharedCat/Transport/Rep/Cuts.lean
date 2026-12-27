module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.TransportDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Quotient
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Opposite

/-!
# Transport of cuts
-/

@[expose] public section

noncomputable section

universe w v u v' u'

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Transport.Rep

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

variable {I : Type w} {C : I → Type u} {D : Type u'}
variable [∀ i, Category.{v} (C i)] [∀ i, Abelian (C i)]
variable [Category.{v'} D] [Abelian D]
variable {R : Transport C D}
variable {X Y Z : ∀ i, C i} {A B E : D}
variable {x : R.Rep X A} {y : R.Rep Y B} {z : R.Rep Z E}
variable {f f' : ∀ i, X i ⟶ Y i} {a a' : A ⟶ B}
variable {g : ∀ i, Y i ⟶ Z i} {b : B ⟶ E}
variable {S S' : ∀ i, Subobject (X i)} {T T' : Subobject A}

open Subobject

lemma Sub.unique (h : x.Sub S T) (h' : x.Sub S T') : T = T' :=
  h.eq.symm.trans h'.eq

lemma Sub.eq_of (h : x.Sub S T) (h' : x.Sub S' T') (e : ∀ i, S i = S' i) :
    T = T' :=
  h.unique ((funext e).symm ▸ h')

lemma Sub.congr (h : x.Sub S T) (e : ∀ i, S i = S' i) : x.Sub S' T :=
  funext e ▸ h

lemma Sub.le (h : x.Sub S T) (h' : x.Sub S' T') (e : ∀ i, S i ≤ S' i) :
    T ≤ T' := by
  rw [← h.eq, ← h'.eq, cut_def, cut_def]
  exact push_mono _ (fmap_mono _ (x.liftSub.monotone e))

lemma top (x : R.Rep X A) : x.Sub (fun _ => ⊤) ⊤ := by
  rw [sub_iff, cut_def]
  change ((x.liftSub ⊤).fmap _).push _ = _
  simp
  rw [push_top, image_eq_top_iff]
  infer_instance

lemma bot (x : R.Rep X A) : x.Sub (fun _ => ⊥) ⊥ := by
  rw [sub_iff, cut_def]
  change ((x.liftSub ⊥).fmap _).push _ = _
  simp

lemma Sub.sup (h : x.Sub S T) (h' : x.Sub S' T') :
    x.Sub (fun i => S i ⊔ S' i) (T ⊔ T') := by
  rw [sub_iff, ← h.eq, ← h'.eq, cut_def, cut_def, cut_def]
  change ((x.liftSub (S ⊔ S')).fmap _).push _ = _
  rw [map_sup, fmap_sup, push_sup]

lemma Sub.finset_sup {J : Type*} (s : Finset J)
    {S : J → ∀ i, Subobject (X i)} {T : J → Subobject A}
    (h : ∀ j ∈ s, x.Sub (S j) (T j)) :
    x.Sub (fun i => s.sup fun j => S j i) (s.sup T) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using x.bot
  | insert j s _ ih =>
    simp only [Finset.sup_insert]
    exact (h j (Finset.mem_insert_self ..)).sup
      (ih (fun k hk => h k (Finset.mem_insert_of_mem hk)))

lemma Sub.inf (h : x.Sub S T) (h' : x.Sub S' T') :
    x.Sub (fun i => S i ⊓ S' i) (T ⊓ T') := by
  rw [sub_iff, ← h.eq, ← h'.eq, cut_def, cut_def, cut_def]
  change ((x.liftSub (S ⊓ S')).fmap _).push _ = _
  rw [map_inf, fmap_inf, push_inf]

lemma Sub.finset_inf {J : Type*} (s : Finset J)
    {S : J → ∀ i, Subobject (X i)} {T : J → Subobject A}
    (h : ∀ j ∈ s, x.Sub (S j) (T j)) :
    x.Sub (fun i => s.inf fun j => S j i) (s.inf T) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using x.top
  | insert j s _ ih =>
    simp only [Finset.inf_insert]
    exact (h j (Finset.mem_insert_self ..)).inf
      (ih (fun k hk => h k (Finset.mem_insert_of_mem hk)))

lemma eval_liftSub (x : R.Rep X A) (S : ∀ i, Subobject (X i)) :
    (x.liftSub S).ambient.evalPi = S :=
  x.liftSub.symm_apply_apply S

lemma Sub.push (h : x.Sub S T) (k : x.Hom y f a) :
    y.Sub (fun i => (S i).push (f i)) (T.push a) := by
  have e : y.liftSub (fun i => (S i).push (f i)) = (x.liftSub S).push (x.liftHom y f) := by
    apply y.liftSub.symm.injective
    rw [OrderIso.symm_apply_apply, liftSub_symm, ambient_push]
    funext i
    rw [evalPi_push, eval_liftSub]
    rfl
  rw [sub_iff, ← h.eq, cut_def, cut_def, e, fmap_push, ← push_comp, k.comm, push_comp]

lemma Sub.pull {S : ∀ i, Subobject (Y i)} {T : Subobject B}
    (h : y.Sub S T) (k : x.Hom y f a) :
    x.Sub (fun i => (S i).pull (f i)) (T.pull a) := by
  have e : x.liftSub (fun i => (S i).pull (f i)) = (y.liftSub S).pull (x.liftHom y f) := by
    apply x.liftSub.symm.injective
    rw [OrderIso.symm_apply_apply, liftSub_symm, ambient_pull]
    funext i
    rw [evalPi_pull, eval_liftSub]
    rfl
  rw [sub_iff, ← h.eq, ← k.eq, cut_def, cut_def, e, fmap_pull, push_iso, push_iso, map_def]
  simp [← pull_comp]

lemma Hom.image (h : x.Hom y f a) :
    y.Sub (fun i => imageSubobject (f i)) (imageSubobject a) := by
  simpa only [push_top] using x.top.push h

lemma Hom.kernel (h : x.Hom y f a) :
    x.Sub (fun i => kernelSubobject (f i)) (kernelSubobject a) := by
  simpa only [pull_bot] using y.bot.pull h

lemma Hom.subobject (h : x.Hom y f a) [∀ i, Mono (f i)] [Mono a] :
    y.Sub (fun i => Subobject.mk (f i)) (Subobject.mk a) := by
  simpa only [imageSubobject_mono] using h.image

lemma Sub.disjoint (h : x.Sub S T) (h' : x.Sub S' T')
    (d : ∀ i, Disjoint (S i) (S' i)) : Disjoint T T' :=
  _root_.disjoint_iff.mpr ((h.inf h').eq_of x.bot (fun i => (d i).eq_bot))

lemma Sub.codisjoint (h : x.Sub S T) (h' : x.Sub S' T')
    (d : ∀ i, Codisjoint (S i) (S' i)) : Codisjoint T T' :=
  codisjoint_iff.mpr ((h.sup h').eq_of x.top (fun i => (d i).eq_top))

lemma Sub.isCompl (h : x.Sub S T) (h' : x.Sub S' T')
    (d : ∀ i, IsCompl (S i) (S' i)) : IsCompl T T' :=
  ⟨h.disjoint h' (fun i => (d i).disjoint), h.codisjoint h' (fun i => (d i).codisjoint)⟩

lemma Sub.trans (h : x.Sub S T) (e : A ≅ B) :
    (x.trans e).Sub S (T.push e.hom) := by
  simpa using h.push (x.hom_trans e)

/-! ### Changing representatives using monos and epis -/

private lemma epiIso {X Y Z : D} (p : X ⟶ Y) (q : X ⟶ Z) [Epi p] [Epi q]
    (h : kernelSubobject p = kernelSubobject q) :
    ∃ e : Y ≅ Z, p ≫ e.hom = q := by
  have k : Subobject.mk q.op = Subobject.mk p.op := by
    rw [← imageSubobject_mono, ← imageSubobject_mono, ← opp_kernel, ← opp_kernel, h]
  exact ⟨(isoOfMkEqMk _ _ k).unop, Quiver.Hom.op_inj (ofMkLEMk_comp k.le)⟩

lemma exists_of_mono_aux (x : R.Rep X E) [Mono (x.map y f)] [Mono a]
    (h : y.Sub (fun i => imageSubobject (f i)) (imageSubobject a)) :
    ∃ z : R.Rep X A, z.Hom y f a := by
  have q := (x.hom_map y f).image.unique h
  rw [imageSubobject_mono, imageSubobject_mono] at q
  let e := isoOfMkEqMk _ _ q
  have ke : e.hom ≫ a = x.map y f := ofMkLEMk_comp q.le
  exact ⟨x.trans e, of_epi_comp (x.hom_trans e) (by rw [ke]; simpa using x.hom_map y f)⟩

lemma exists_of_epi_aux (y : R.Rep Y E) [Epi (x.map y f)] [Epi a]
    (h : x.Sub (fun i => kernelSubobject (f i)) (kernelSubobject a)) :
    ∃ z : R.Rep Y B, x.Hom z f a := by
  obtain ⟨e, rfl⟩ := epiIso _ _ ((x.hom_map y f).kernel.unique h)
  exact ⟨_, (x.hom_map y f).trans_right e⟩

section Mono

variable (y) (f) [∀ i, Mono (f i)] (a) [Mono a]
  (h : y.Sub (fun i => imageSubobject (f i)) (imageSubobject a))

include h in
lemma exists_of_mono : ∃ x : R.Rep X A, x.Hom y f a := by
  have : Mono (show X ⟶ Y from f) := (Pi.mono_iff _).mpr inferInstance
  exact exists_of_mono_aux (R.canon X (R.P.prop_of_mono (show X ⟶ Y from f) y.property)) h

/-- Represent the source of a mono by a family of monos, given that the images match. -/
def ofMono : R.Rep X A :=
  (y.exists_of_mono f a h).choose

lemma hom_ofMono : (y.ofMono f a h).Hom y f a :=
  (y.exists_of_mono f a h).choose_spec

end Mono

section Epi

variable (x) (f) [∀ i, Epi (f i)] (a) [Epi a]
  (h : x.Sub (fun i => kernelSubobject (f i)) (kernelSubobject a))

include h in
lemma exists_of_epi : ∃ y : R.Rep Y B, x.Hom y f a := by
  have : Epi (show X ⟶ Y from f) := (Pi.epi_iff _).mpr inferInstance
  exact exists_of_epi_aux (R.canon Y (R.P.prop_of_epi (show X ⟶ Y from f) x.property)) h

/-- Represent the target of an epi by a family of epis, given that the kernels match. -/
def ofEpi : R.Rep Y B :=
  (x.exists_of_epi f a h).choose

lemma hom_ofEpi : x.Hom (x.ofEpi f a h) f a :=
  (x.exists_of_epi f a h).choose_spec

end Epi

/-- Underlying object of a cut. -/
def Sub.obj (h : x.Sub S T) : R.Rep (fun i => ↑(S i)) T :=
  x.ofMono (fun i => (S i).arrow) T.arrow (by simpa only [image_arrow] using h)

lemma Sub.arrow (h : x.Sub S T) : h.obj.Hom x (fun i => (S i).arrow) T.arrow :=
  x.hom_ofMono ..

/-- Quotient. -/
def Sub.quot (h : x.Sub S T) : R.Rep (fun i => (S i).quot) T.quot :=
  x.ofEpi (fun i => (S i).proj) T.proj (by simpa only [kernel_proj] using h)

lemma Sub.proj (h : x.Sub S T) : x.Hom h.quot (fun i => (S i).proj) T.proj :=
  x.hom_ofEpi ..

lemma Sub.ofLE (h : x.Sub S T) (k : x.Sub S' T') (le : ∀ i, S i ≤ S' i) :
    h.obj.Hom k.obj (fun i => ofLE _ _ (le i)) (ofLE _ _ (h.le k le)) := by
  apply of_comp_mono k.arrow
  simpa using h.arrow

lemma Sub.quotOfLE (h : x.Sub S T) (k : x.Sub S' T') (le : ∀ i, S i ≤ S' i) :
    h.quot.Hom k.quot (fun i => quotOfLE (le i)) (quotOfLE (h.le k le)) := by
  apply of_epi_comp h.proj
  simp only [Subobject.proj_quotOfLE]
  exact k.proj

variable {W : ∀ i, Subobject (Y i)} {V : Subobject B}

lemma Hom.subRestrict (hf : x.Hom y f a) (h : x.Sub S T) (k : y.Sub W V)
    (le : ∀ i, (S i).push (f i) ≤ W i) :
    h.obj.Hom k.obj (fun i => subRestrict (f i) (le i))
      (subRestrict a ((h.push hf).le k le)) := by
  apply of_comp_mono k.arrow
  simpa only [subRestrict_arrow] using h.arrow.comp hf

lemma Hom.quotMap (hf : x.Hom y f a) (h : x.Sub S T) (k : y.Sub W V)
    (le : ∀ i, (S i).push (f i) ≤ W i) :
    h.quot.Hom k.quot (fun i => quotMap (f i) (le i))
      (quotMap a ((h.push hf).le k le)) := by
  apply of_epi_comp h.proj
  simpa only [proj_quotMap] using hf.comp k.proj

def Hom.ker (h : x.Hom y f a) : R.Rep (fun i => Limits.kernel (f i)) (Limits.kernel a) :=
  x.ofMono (fun i => kernel.ι (f i)) (kernel.ι a) (by
    simp only [imageSubobject_mono]
    exact h.kernel)

lemma Hom.kernel_ι (h : x.Hom y f a) :
    h.ker.Hom x (fun i => kernel.ι (f i)) (kernel.ι a) :=
  x.hom_ofMono ..

private lemma kc {D : Type*} [Category* D] [Abelian D] {X Y : D} (f : X ⟶ Y) :
    kernelSubobject (cokernel.π f) = imageSubobject f :=
  ((ShortComplex.exact_iff_image_eq_kernel _).mp (ShortComplex.exact_cokernel f)).symm

def Hom.coker (h : x.Hom y f a) : R.Rep (fun i => cokernel (f i)) (cokernel a) :=
  y.ofEpi (fun i => cokernel.π (f i)) (cokernel.π a) (by simpa only [kc] using h.image)

lemma Hom.cokernel_π (h : x.Hom y f a) :
    y.Hom h.coker (fun i => cokernel.π (f i)) (cokernel.π a) :=
  y.hom_ofEpi ..

def Hom.im (h : x.Hom y f a) : R.Rep (fun i => Limits.image (f i)) (Limits.image a) :=
  y.ofMono (fun i => image.ι (f i)) (image.ι a) (by
    simp only [imageSubobject_mono]
    exact h.image)

lemma Hom.image_ι (h : x.Hom y f a) :
    h.im.Hom y (fun i => image.ι (f i)) (image.ι a) :=
  y.hom_ofMono ..

lemma Hom.factorThruImage (h : x.Hom y f a) :
    x.Hom h.im (fun i => factorThruImage (f i)) (factorThruImage a) := by
  apply of_comp_mono h.image_ι
  simpa

lemma Hom.exact (h : x.Hom y f a) (k : y.Hom z g b)
    (hf : ∀ i, imageSubobject (f i) = kernelSubobject (g i)) :
    imageSubobject a = kernelSubobject b :=
  h.image.eq_of k.kernel hf

lemma isZero (x : R.Rep X A) (h : ∀ i, IsZero (X i)) : IsZero A :=
  (IsZero.iff_id_eq_zero _).mpr (x.id.eq_of (x.zero x)
    (fun i => (IsZero.iff_id_eq_zero _).mp (h i)))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Transport.Rep
