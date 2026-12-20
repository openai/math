module
public import OAI.NumberTheory.BSD.RADCOM.EC.H.Groups

/-!
# Raw representatives of Čech cohomology

It is often convenient to give representatives simply as pointwise data.
This also avoids costly comparisons of terms involving definitionally
equal bundles: the raw data do not depend on the bundle.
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

namespace Cech

variable {T : ι → X.Sub} {S : κ → X.Sub}
variable {V : Bundle X m} {W : Bundle X p} {n : ℕ}

/-- Raw data of an `n`-cochain. -/
abbrev Raw (T : ι → X.Sub) (m : Type) (n : ℕ) :=
  ∀ w : Word ι (n+1), ∀ ⦃R⦄ (x : X R), meet T w x → Matrix m Unit R

/-- Read a cochain as raw data. -/
def read (d : (complex V T).obj n) : Raw T m n :=
  fun w _ x h => (d w).val.map (Fn.eval (X := (meet T w).space) ⟨x,h⟩)

lemma cochain_ext {d e : (complex V T).obj n}
    (h : ∀ w, ∀ {R} (x : X R) hx, read d w x hx = read e w x hx) :
    d = e :=
  funext fun w => Subtype.ext (Mat.fn_ext fun z => h w z.1 z.2)

lemma read_injective : Injective (read (V := V) (T := T) (n := n)) :=
  fun _ _ h => cochain_ext fun _ _ _ _ => by rw [h]

section

variable (d : (complex V T).obj n)

lemma read_ref {g : κ → ι} (h : Refines S T g)
    (w : Word κ (n+1)) {R} (x : X R) (hx : meet S w x) :
    read ((cxRef V h).f n d) w x hx = read d (g ∘ w) x (h.meet_le w x hx) := rfl

variable (w : Word ι (n+1))

lemma read_pull (u : Y ⟶ X) {R} (y : Y R) (hy : meet (pull T u) w y) :
    read ((cxPull V T u).f n d) w y hy = read d w (u y) hy := rfl

lemma read_base (φ : A →+* B) {R} (x : X.base φ R) (hx : meet (base T φ) w x) :
    read ((cxBase V T φ).f n d) w x hx = read d w (R := R.restrict φ) x hx := rfl

variable {R} (x : X R) (hx : meet T w x)

lemma read_map {a : Matrix p m X.Fn} (ha : a ∈ V.hom W) :
    read ((cxMap T ha).f n d) w x hx = a.map (Fn.eval x) * read d w x hx :=
  Matrix.map_mul (f := Fn.eval (X := (meet T w).space) ⟨x,hx⟩)
    (L := a.map (meet T w).ι.comap) (M := (d w).val)

lemma read_zero : read (0 : (complex V T).obj n) w x hx = 0 := rfl

lemma read_add (e : (complex V T).obj n) :
    read (d+e) w x hx = read d w x hx + read e w x hx := rfl

lemma read_neg : read (-d) w x hx = - read d w x hx := rfl

lemma read_sub (e : (complex V T).obj n) :
    read (d-e) w x hx = read d w x hx - read e w x hx := rfl

lemma read_smul (a : A) : read (a • d) w x hx = a • read d w x hx := rfl

end

lemma ref_cl {g : κ → ι} (h : Refines S T g) (z : (complex V T).Z n) :
    cRef V h n (cl V T n z) = cl _ _ _ ((cxRef V h).z n z) := by
  rw [cRef_eq, trans_cl]

lemma pull_cl (u : Y ⟶ X) (z : (complex V T).Z n) :
    cPull V T u n (cl V T n z) = cl _ _ _ ((cxPull V T u).z n z) := by
  rw [cPull_eq, trans_cl]

lemma base_cl (φ : A →+* B) (z : (complex V T).Z n) :
    cBase V T φ n (cl V T n z) = cl _ _ _ ((cxBase V T φ).z n z) := by
  rw [cBase_eq, trans_cl]

lemma map_cl {a : Matrix p m X.Fn} (ha : a ∈ V.hom W) (z : (complex V T).Z n) :
    cMap T ha n (cl V T n z) = cl _ _ _ ((cxMap T ha).z n z) := by
  rw [cMap_eq, trans_cl]

/-- Raw data represent a cohomology class, i.e. are the pointwise values of
some representative Čech cocycle. -/
def Rep (x : HC V T n) (d : Raw T m n) : Prop :=
  ∃ z, cl V T n z = x ∧ read z.val = d

lemma exists_rep (x : HC V T n) : ∃ d, Rep x d := by
  obtain ⟨z,rfl⟩ := cl_surj x
  exact ⟨_,z,rfl,rfl⟩

namespace Rep

variable {x y : HC V T n} {d e : Raw T m n}

lemma unique (hx : Rep x d) (hy : Rep y d) : x = y := by
  obtain ⟨_,rfl,rfl⟩ := hx; obtain ⟨_,rfl,h⟩ := hy
  exact congrArg _ (Subtype.ext (read_injective h.symm))

lemma ext (hx : Rep x d) (hy : Rep y e)
    (h : ∀ w, ∀ ⦃R⦄ (z : X R) hz, d w z hz = e w z hz) : x = y :=
  have he : d = e := by funext w R z hz; exact h w z hz
  hx.unique (he ▸ hy)

lemma cl (z : (complex V T).Z n) : Rep (cl _ _ _ z) (read z.val) := ⟨z,rfl,rfl⟩

lemma cSection (T : ι → X.Sub) (s : V.sects) :
    Rep (cSection V T s) (fun _ _ x _ => s.val.map (Fn.eval x)) :=
  ⟨zSection V T s,(cSection_eq _).symm,rfl⟩

lemma zero : Rep (0 : HC V T n) (fun _ _ _ _ => 0) := ⟨0,map_zero _,rfl⟩

lemma add (hx : Rep x d) (hy : Rep y e) :
    Rep (x+y) (fun w _ z hz => d w z hz + e w z hz) := by
  obtain ⟨zx,rfl,rfl⟩ := hx; obtain ⟨zy,rfl,rfl⟩ := hy
  exact ⟨zx + zy,map_add ..,rfl⟩

lemma smul (hx : Rep x d) (a : A) :
    Rep (a • x) (fun w _ z hz => a • d w z hz) := by
  obtain ⟨zx,rfl,rfl⟩ := hx
  exact ⟨a • zx,map_smul ..,rfl⟩

lemma ref (hx : Rep x d) {g : κ → ι} (h : Refines S T g) :
    Rep (cRef V h n x) (fun w _ z hz => d (g ∘ w) z (h.meet_le w z hz)) := by
  obtain ⟨zx,rfl,rfl⟩ := hx
  exact ⟨_,(ref_cl _ _).symm,rfl⟩

lemma pull (hx : Rep x d) (u : Y ⟶ X) :
    Rep (cPull V T u n x) (fun w _ z hz => d w (u z) hz) := by
  obtain ⟨zx,rfl,rfl⟩ := hx
  exact ⟨_,(pull_cl _ _).symm,rfl⟩

lemma base (hx : Rep x d) (φ : A →+* B) :
    Rep (cBase V T φ n x) (fun w R z hz => d w (R := R.restrict φ) z hz) := by
  obtain ⟨zx,rfl,rfl⟩ := hx
  exact ⟨_,(base_cl _ _).symm,rfl⟩

lemma map (hx : Rep x d) {a : Matrix p m X.Fn} (ha : a ∈ V.hom W) :
    Rep (cMap T ha n x) (fun w _ z hz => a.map (Fn.eval z) * d w z hz) := by
  obtain ⟨zx,rfl,rfl⟩ := hx
  refine ⟨_,(map_cl _ _).symm,?_⟩
  funext w R z hz
  exact read_map zx.1 w z hz ha

end Rep

section Functor

variable {g : κ → ι} (h : Refines S T g)

lemma ref_section (s : V.sects) :
    cRef V h 0 (cSection V T s) = cSection V S s :=
  ((Rep.cSection T s).ref h).unique (Rep.cSection S s)

lemma pull_section (u : Y ⟶ X) (s : V.sects) :
    cPull V T u 0 (cSection V T s) = cSection _ _ (V.Γpull u s) :=
  ((Rep.cSection T s).pull u).unique (Rep.cSection _ _)

lemma base_section (φ : A →+* B) (s : V.sects) :
    cBase V T φ 0 (cSection V T s) = cSection _ _ (V.Γbase φ s) :=
  ((Rep.cSection T s).base φ).unique (Rep.cSection _ _)

variable {a : Matrix p m X.Fn} (ha : a ∈ V.hom W)

lemma map_section (s : V.sects) :
    cMap T ha 0 (cSection V T s) = cSection _ _ (Bundle.Γmap ha s) :=
  ((Rep.cSection T s).map ha).ext (Rep.cSection _ _) fun _ _ z _ =>
    (Matrix.map_mul (f := Fn.eval z) (L := a) (M := s.val)).symm

lemma ref_id (x : HC V T n) : cRef V (.refl T) n x = x := by
  obtain ⟨_,hx⟩ := exists_rep x
  exact (hx.ref _).unique hx

lemma ref_ref {ρ : Type} {R : ρ → X.Sub} {f : ρ → κ} (k : Refines R S f) (x : HC V T n) :
    cRef V k n (cRef V h n x) = cRef V (h.comp k) n x := by
  obtain ⟨_,hx⟩ := exists_rep x
  exact ((hx.ref h).ref k).unique (hx.ref _)

lemma pull_ref (u : Y ⟶ X) (x : HC V T n) :
    cPull V S u n (cRef V h n x) = cRef _ (h.pull u) n (cPull V T u n x) := by
  obtain ⟨_,hx⟩ := exists_rep x
  exact ((hx.ref h).pull u).unique ((hx.pull u).ref _)

lemma base_ref (φ : A →+* B) (x : HC V T n) :
    cBase V S φ n (cRef V h n x) = cRef _ (h.base φ) n (cBase V T φ n x) := by
  obtain ⟨_,hx⟩ := exists_rep x
  exact ((hx.ref h).base φ).unique ((hx.base φ).ref _)

lemma map_ref (x : HC V T n) :
    cMap S ha n (cRef V h n x) = cRef W h n (cMap T ha n x) := by
  obtain ⟨_,hx⟩ := exists_rep x
  exact ((hx.ref h).map ha).unique ((hx.map ha).ref _)

lemma pull_id (x : HC V T n) : cPull V T (𝟙 X) n x = x := by
  obtain ⟨_,hx⟩ := exists_rep x
  exact (hx.pull _).unique hx

lemma pull_pull (u : Y ⟶ X) (v : Z ⟶ Y) (x : HC V T n) :
    cPull _ _ v n (cPull V T u n x) = cPull V T (v ≫ u) n x := by
  obtain ⟨_,hx⟩ := exists_rep x
  exact ((hx.pull u).pull v).unique (hx.pull (v ≫ u))

lemma base_id (x : HC V T n) : cBase V T (.id A) n x = x := by
  obtain ⟨_,hx⟩ := exists_rep x
  exact (hx.base (.id A)).unique hx

lemma base_base (φ : A →+* B) (ψ : B →+* C) (x : HC V T n) :
    cBase _ _ ψ n (cBase V T φ n x) = cBase V T (ψ.comp φ) n x := by
  obtain ⟨_,hx⟩ := exists_rep x
  exact ((hx.base φ).base ψ).unique (hx.base (ψ.comp φ))

lemma base_pull (φ : A →+* B) (u : Y ⟶ X) (x : HC V T n) :
    cBase _ _ φ n (cPull V T u n x) = cPull _ _ (u.base φ) n (cBase V T φ n x) := by
  obtain ⟨_,hx⟩ := exists_rep x
  exact ((hx.pull u).base φ).unique ((hx.base φ).pull (u.base φ))

lemma pull_map (u : Y ⟶ X) (x : HC V T n) :
    cPull W T u n (cMap T ha n x) =
      cMap _ (Bundle.comap_mem u ha) n (cPull V T u n x) := by
  obtain ⟨_,hx⟩ := exists_rep x
  exact ((hx.map ha).pull u).unique ((hx.pull u).map (Bundle.comap_mem u ha))

lemma base_map (φ : A →+* B) (x : HC V T n) :
    cBase W T φ n (cMap T ha n x) =
      cMap _ (Bundle.extend_mem φ ha) n (cBase V T φ n x) := by
  obtain ⟨_,hx⟩ := exists_rep x
  exact ((hx.map ha).base φ).unique ((hx.base φ).map (Bundle.extend_mem φ ha))

lemma cMap_one (x : HC V T n) : cMap T V.one_mem n x = x := by
  obtain ⟨_,hx⟩ := exists_rep x
  exact (hx.map _).ext hx (fun _ _ _ _ => by rw [Mat.map_one,Matrix.one_mul])

lemma cMap_mul {U : Bundle X q} {b : Matrix q p X.Fn} (hb : b ∈ W.hom U)
    (x : HC V T n) :
    cMap T (Bundle.mul_mem hb ha) n x = cMap T hb n (cMap T ha n x) := by
  obtain ⟨_,hx⟩ := exists_rep x
  exact (hx.map _).ext ((hx.map ha).map hb)
    (fun _ _ _ _ => by rw [Matrix.map_mul, Matrix.mul_assoc])

lemma cMap_add {b : Matrix p m X.Fn} (hb : b ∈ V.hom W) (x : HC V T n) :
    cMap T ((V.hom W).add_mem ha hb) n x = cMap T ha n x + cMap T hb n x := by
  obtain ⟨_,hx⟩ := exists_rep x
  exact (hx.map _).ext ((hx.map ha).add (hx.map hb))
    (fun _ _ _ _ => by rw [Mat.map_add, Matrix.add_mul])

lemma cMap_smul (r : A) (x : HC V T n) :
    cMap T ((V.hom W).smul_of_tower_mem r ha) n x = r • cMap T ha n x := by
  obtain ⟨_,hx⟩ := exists_rep x
  exact (hx.map _).ext ((hx.map ha).smul r) (fun _ _ z _ => by
    rw [show (r • a).map (Fn.eval z) = r • a.map (Fn.eval z) from rfl, Matrix.smul_mul])

end Functor

end Cech
end OAI.NumberTheory.BSD.RADCOM.AG
