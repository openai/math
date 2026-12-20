module
public import OAI.NumberTheory.BSD.RADCOM.EC.H.Divisor
public import OAI.NumberTheory.BSD.RADCOM.EC.H.Pull
public import OAI.NumberTheory.BSD.RADCOM.EC.H.LES
public import OAI.NumberTheory.BSD.RADCOM.EC.AG.Split
import OAI.NumberTheory.BSD.RADCOM.EC.H.BoundaryLES
import OAI.NumberTheory.BSD.RADCOM.EC.AG.AffineBundle

/-!
# Exact sequences

* `Bundle.ChartSES.les` — long exact sequence from chartwise
  short exactness.
* `Bundle.les` — for a short exact sequence of bundles.
* `Line.les` — for restriction to a Cartier divisor.
* `...Family` versions for families of maps.

For a direct treatment of section-level division (separate proof and
less dependencies), see also `OAI.NumberTheory.BSD.RADCOM.EC.AG.Divide`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.RADCOM.AG

open CategoryTheory Space Function

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
variable {X Y Z : Space A}
variable {m p q : Type} [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p]
  [Fintype q] [DecidableEq q]
variable {ι κ : Type}


lemma exact_transfer {M N P M' N' P' : Type*} [Zero P] [Zero P']
    {f : M → N} {g : N → P} {f' : M' → N'} {g' : N' → P'} (h : Exact f' g')
    {a : M → M'} {b : N → N'} {c : P → P'}
    (ha : Surjective a) (hb : Injective b) (hc : Injective c)
    (hf : ∀ x, f' (a x) = b (f x)) (hg : ∀ y, g' (b y) = c (g y))
    (hz : c 0 = 0) : Exact f g := by
  intro y
  rw [←hc.eq_iff,←hg,hz,h]
  constructor
  · rintro ⟨x',hx⟩
    obtain ⟨x,rfl⟩ := ha x'
    rw [hf] at hx
    exact ⟨x,hb hx⟩
  · rintro ⟨x,rfl⟩
    exact ⟨a x,hf x⟩

namespace Bundle

variable {V : Bundle X m} {P : Bundle X p} {a : Matrix p m X.Fn}
variable {ha : a ∈ V.hom P}

section Family

variable {W : ι → Space A} {u : ∀ i, W i ⟶ X}
variable {Q : ∀ i, Bundle (W i) q} {b : ∀ i, Matrix q p (W i).Fn}
variable {hb : ∀ i, b i ∈ (P.pull (u i)).hom (Q i)}

lemma ChartSESFamily.les [X.Admissible] (e : ChartSESFamily ha u hb) :
    LES (Hmap ha) (HpreFamily u hb) (boundaryFamily ha u hb) :=
  e.les_core

lemma ChartSESFamily.les_pull [X.Admissible]
    (e : ChartSESFamily ha u (fun i => (P.pull (u i)).one_mem)) :
    LES (Hmap ha) (fun n => LinearMap.pi fun i => P.Hpull (u i) n)
      (boundaryPullFamily ha u) := by
  have eq : HpreFamily u (fun i => (P.pull (u i)).one_mem) =
      (fun n => LinearMap.pi fun i => P.Hpull (u i) n) :=
    funext fun _ => LinearMap.ext fun _ => funext fun _ => Hmap_one _
  rw [←eq]
  exact e.les

end Family

section Single

variable {Q : Bundle Y q} {b : Matrix q p Y.Fn} {u : Y ⟶ X}
variable {hb : b ∈ (P.pull u).hom Q}

lemma ChartSES.family (e : ChartSES ha u hb) :
    ChartSESFamily ha (W := fun _ : Unit => Y) (Q := fun _ => Q) (b := fun _ => b)
      (fun _ => u) (fun _ => hb) where
  affine _ := e.affine
  injective := e.injective
  exact {U} h z := by
    rw [←e.exact h z]
    exact ⟨fun k => congrFun k (),fun k => funext fun _ => k⟩
  surjective {U} h z := by
    obtain ⟨d,k⟩ := e.surjective h (z ())
    exact ⟨d,funext fun _ => k⟩

lemma ChartSES.of_family
    (e : ChartSESFamily ha (W := fun _ : Unit => Y) (Q := fun _ => Q) (b := fun _ => b)
      (fun _ => u) (fun _ => hb)) :
    ChartSES ha u hb where
  affine := e.affine ()
  injective := e.injective
  exact {U} h z := by
    rw [←e.exact h z]
    exact ⟨fun k => funext fun _ => k,fun k => congrFun k ()⟩
  surjective {U} h z := by
    obtain ⟨d,k⟩ := e.surjective h (fun _ => z)
    exact ⟨d,congrFun k ()⟩

lemma ChartSES.les [X.Admissible] (e : ChartSES ha u hb) :
    LES (Hmap ha) (fun n => (Hmap hb n).comp (P.Hpull u n)) (boundary ha u hb) :=
  e.family.les.transport (fun _ => LinearMap.id) (fun _ => LinearMap.id)
    (fun _ => LinearMap.proj ())
    (fun _ => bijective_id) (fun _ => bijective_id)
    (fun _ => ⟨fun _ _ eq => funext fun _ => eq,fun x => ⟨fun _ => x,rfl⟩⟩)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

lemma ChartSES.les_pull [X.Admissible] (e : ChartSES ha u (P.pull u).one_mem) :
    LES (Hmap ha) (P.Hpull u) (boundaryPull ha u) := by
  have eq : (fun n => (Hmap (P.pull u).one_mem n).comp (P.Hpull u n)) = P.Hpull u :=
    funext fun _ => LinearMap.ext fun _ => Hmap_one _
  rw [←eq]
  exact e.les

end Single

section Short

variable {Q : Bundle X q} {b : Matrix q p X.Fn}

lemma ChartSES.of_split (ha : a ∈ V.hom P) (hb : b ∈ P.hom Q) (h : Mat.Split a b) :
    ChartSES ha (𝟙 X) hb where
  affine := .id X
  injective {U} _ := Γmap_injective (comap_mem U.ι ha) (h.mono.map _)
  exact {U} _ := (Γmap_exact (comap_mem U.ι ha) (comap_mem U.ι hb) (h.map _) : _)
  surjective {U} k := (Γmap_surjective k.affine (comap_mem U.ι hb) (h.epi.map _) : _)

lemma les [X.Admissible] (ha : a ∈ V.hom P) (hb : b ∈ P.hom Q) (h : Mat.Split a b) :
    LES (Hmap ha) (Hmap hb) (delta ha hb) := by
  have eq : (fun n => (Hmap hb n).comp (P.Hpull (𝟙 X) n)) = Hmap hb := by
    funext n
    exact LinearMap.ext fun x => congrArg (Hmap hb n) (P.Hpull_id x)
  rw [←eq]
  exact (ChartSES.of_split ha hb h).les

end Short

lemma ChartSES.of_divisor {P : Bundle X m} {u : Y ⟶ X} {L : Line X} {s : X.Fn}
    (ha : s • 1 ∈ V.hom P) (h : Divisor s u)
    (hs : s ∈ L.sects) (e : V.twist L = P) :
    ChartSES ha u (P.pull u).one_mem :=
  .of_family (.of_divisor ha h.family hs e)

end Bundle

namespace Line

variable {L M : Line X} {s : X.Fn}

lemma chartSES (hs : s ∈ (M-L).sects) {u : Y ⟶ X} (h : Divisor s u) :
    Bundle.ChartSES (bundle_hom hs) u (M.bundle.pull u).one_mem :=
  .of_family (chartSESFamily hs h.family)

lemma les [X.Admissible] (hs : s ∈ (M-L).sects) {u : Y ⟶ X} (h : Divisor s u) :
    LES (Hmap hs) (M.Hpull u) (boundary hs u) :=
  (chartSES hs h).les_pull

lemma lesFamily [X.Admissible] (hs : s ∈ (M-L).sects)
    {W : ι → Space A} {u : ∀ i, W i ⟶ X} (h : DivisorFamily s u) :
    LES (Hmap hs) (fun n => LinearMap.pi fun i => M.Hpull (u i) n) (boundaryFamily hs u) :=
  (chartSESFamily hs h).les_pull

lemma Γmap_injective_of_cartier (hs : s ∈ (M-L).sects) (h : X.Cartier s) :
    Injective (Γmap hs) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  have k : s * z.val = 0 := congrArg Subtype.val hz
  apply L.sectsEquiv.injective
  rw [map_zero]
  apply Subtype.ext
  exact Bundle.eq_zero_of_cartier h (L.sectsEquiv z).property (Matrix.ext fun _ _ => k)

variable [X.Admissible]

lemma exact_divisor (hs : s ∈ (M-L).sects) {u : Y ⟶ X} (h : Divisor s u) :
    Exact (Γmap hs) (M.Γpull u) :=
  have := (h.chartAffine hs).admissible
  exact_transfer ((les hs h).exact_b 0)
    L.toH0_bijective.2 M.toH0_bijective.1 (M.pull u).toH0_bijective.1
    (Hmap_toH0 hs) (M.Hpull_toH0 u) (map_zero _)

lemma Γpull_surjective_of_divisor (hs : s ∈ (M-L).sects) {u : Y ⟶ X}
    (h : Divisor s u) (k : Subsingleton (L.H 1)) : Surjective (M.Γpull u) := by
  have := (h.chartAffine hs).admissible
  intro t
  obtain ⟨z,hz⟩ := ((les hs h).exact_c 0 ((M.pull u).toH0 t)).mp (k.elim _ _)
  obtain ⟨r,rfl⟩ := M.toH0_bijective.2 z
  exact ⟨r,(M.pull u).toH0_bijective.1 ((M.Hpull_toH0 u r).symm.trans hz)⟩

end Line
end OAI.NumberTheory.BSD.RADCOM.AG
