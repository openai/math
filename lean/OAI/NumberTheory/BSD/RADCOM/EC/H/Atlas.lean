module
public import OAI.NumberTheory.BSD.RADCOM.EC.H.Basic
public import OAI.NumberTheory.BSD.RADCOM.EC.AG.Spec

/-!
# Admissible spaces and ample covers

A space is admissible if it admits a finite cover by affine basic
(nonvanishing of a line section) subspaces. A line has the ample cover
property if there is such a cover using only sections of positive multiples
of that line.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.RADCOM.AG
open CategoryTheory Space
variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C] {X Y : Space A}

namespace Space

namespace Sub

/-- Map of a preimage to the original subspace. -/
def pullHom (U : X.Sub) (f : Y ⟶ X) : (U.pull f).space ⟶ U.space :=
  U.lift ((U.pull f).ι ≫ f) (fun x => x.2)

@[simp] lemma pullHom_apply (U : X.Sub) (f : Y ⟶ X) {R} (x : (U.pull f).space R) :
    U.pullHom f x = ⟨f x.1, x.2⟩ := rfl

def pullIso (U : X.Sub) (e : Y ≅ X) : (U.pull e.hom).space ≅ U.space where
  hom := U.pullHom e.hom
  inv := (U.pull e.hom).lift (U.ι ≫ e.inv) (fun x => show U (e.hom (e.inv x.1)) by
    rw [hom_inv_apply]; exact x.2)
  hom_inv_id := Hom.ext _ _ (fun x => Subtype.ext (inv_hom_apply e x.1))
  inv_hom_id := Hom.ext _ _ (fun x => Subtype.ext (hom_inv_apply e x.1))

@[simp] lemma pullIso_hom (U : X.Sub) (e : Y ≅ X) :
    (U.pullIso e).hom = U.pullHom e.hom := rfl

def isoOfEq (U V : X.Sub) (h : U = V) : U.space ≅ V.space where
  hom := U.incl V h.le
  inv := V.incl U h.ge
  hom_inv_id := rfl
  inv_hom_id := rfl

def isoOfTop {U : X.Sub} (h : U = ⊤) : U.space ≅ X where
  hom := U.ι
  inv := U.lift (𝟙 X) (fun _ => h.ge _ trivial)
  hom_inv_id := rfl
  inv_hom_id := rfl

@[simp] lemma isoOfTop_hom {U : X.Sub} (h : U = ⊤) :
    (isoOfTop h).hom = U.ι := rfl

def topIso (X : Space A) : (⊤ : X.Sub).space ≅ X := isoOfTop rfl

def infIso (U V : X.Sub) : (U ⊓ V).space ≅ (V.pull U.ι).space where
  hom := (V.pull U.ι).lift ((U ⊓ V).incl U inf_le_left) (fun x => x.2.2)
  inv := (U ⊓ V).lift ((V.pull U.ι).ι ≫ U.ι) (fun x => ⟨x.1.2, x.2⟩)
  hom_inv_id := rfl
  inv_hom_id := rfl

@[simp] lemma infIso_hom_apply (U V : X.Sub) {R} (x : (U ⊓ V).space R) :
    (U.infIso V).hom x = ⟨⟨x.1,x.2.1⟩,x.2.2⟩ := rfl

@[simp] lemma infIso_inv_apply (U V : X.Sub) {R} (x : (V.pull U.ι).space R) :
    (U.infIso V).inv x = ⟨x.1.1,x.1.2,x.2⟩ := rfl

def swapIso (U V : X.Sub) : (V.pull U.ι).space ≅ (U.pull V.ι).space :=
  (U.infIso V).symm ≪≫ isoOfEq _ _ (inf_comm ..) ≪≫ V.infIso U

/-- An affine-basic chart. -/
structure IsChart (U : X.Sub) : Prop where
  basic : U.Basic
  affine : U.space.IsAffine

lemma IsChart.top (h : X.IsAffine) : (⊤ : X.Sub).IsChart :=
  ⟨.top,h.of_iso (topIso X).symm⟩

end Sub

variable {ι : Type}

/-- Finite cover by affine-basic charts. -/
structure Atlas (T : ι → X.Sub) : Prop extends BasicCover T where
  affine i : (T i).space.IsAffine

/-- A space admitting an atlas. -/
class Admissible (X : Space A) : Prop where
  exists_atlas : ∃ (ι : Type) (T : ι → X.Sub), Atlas T

variable {T : ι → X.Sub}

lemma Atlas.chart (h : Atlas T) (i : ι) : (T i).IsChart :=
  ⟨h.basic i, h.affine i⟩

lemma Atlas.of_charts [Finite ι] (h : ∀ i, (T i).IsChart) (hc : Covers T) : Atlas T :=
  ⟨⟨inferInstance, fun i => (h i).basic, hc⟩, fun i => (h i).affine⟩

lemma Atlas.admissible (h : Atlas T) : X.Admissible := ⟨ι,T,h⟩

lemma Atlas.top [Finite ι] [Nonempty ι] (h : X.IsAffine) :
    Atlas (fun _ : ι => (⊤ : X.Sub)) :=
  .of_charts (fun _ => .top h) .top

lemma IsAffine.admissible (h : X.IsAffine) : X.Admissible :=
  (Atlas.top (ι := Unit) h).admissible

instance instPtAdmissible : (pt A).Admissible := (IsAffine.pt A).admissible
instance instSpecAdmissible [Algebra A B] : (Spec A B).Admissible := (IsAffine.spec A B).admissible

variable {Y' : Space B} {φ : A →+* B}

/-- Preimage of every affine-basic chart is affine (thus an affine-basic chart). -/
def ChartAffine (f : Y' ⟶ X.base φ) : Prop :=
  ∀ ⦃U : X.Sub⦄, U.IsChart → ((U.base φ).pull f).space.IsAffine

/-- Fixed-base version of `ChartAffine`. -/
def ChartAffine' (f : Y ⟶ X) : Prop :=
  ChartAffine (φ := RingHom.id A) f

lemma ChartAffine'.iff (f : Y ⟶ X) : ChartAffine' f ↔
    ∀ ⦃U : X.Sub⦄, U.IsChart → (U.pull f).space.IsAffine := .rfl

lemma Sub.IsChart.pre {U : X.Sub} (h : U.IsChart) {f : Y' ⟶ X.base φ}
    (hf : ChartAffine f) : ((U.base φ).pull f).IsChart :=
  ⟨(h.basic.base φ).pull f,hf h⟩

lemma Sub.IsChart.pull {U : X.Sub} (h : U.IsChart) {f : Y ⟶ X}
    (hf : ChartAffine' f) : (U.pull f).IsChart :=
  ⟨h.basic.pull f,hf h⟩

lemma Atlas.pre (h : Atlas T) {f : Y' ⟶ X.base φ}
    (hf : ChartAffine f) : Atlas (fun i => ((T i).base φ).pull f) :=
  ⟨(h.toBasicCover.base φ).pull f, fun i => hf (h.chart i)⟩

lemma Atlas.pull (h : Atlas T) {f : Y ⟶ X}
    (hf : ChartAffine' f) : Atlas (fun i => (T i).pull f) :=
  h.pre hf

lemma ChartAffine.comp {f : Y' ⟶ X.base φ} {ψ : B →+* C} {Z : Space C}
    {g : Z ⟶ Y'.base ψ} (hf : ChartAffine f) (hg : ChartAffine g) :
    ChartAffine (φ := ψ.comp φ) (g ≫ f.base ψ) :=
  fun _ h => hg (h.pre hf)

lemma ChartAffine'.comp {f : Y ⟶ X} {Z : Space A}
    {g : Z ⟶ Y} (hf : ChartAffine' f) (hg : ChartAffine' g) :
    ChartAffine' (g ≫ f) :=
  fun _ h => hg (h.pull hf)

lemma ChartAffine'.iso (e : Y ≅ X) : ChartAffine' e.hom :=
  fun U h => h.affine.of_iso (U.pullIso e).symm

lemma ChartAffine'.id (X : Space A) : ChartAffine' (𝟙 X) := .iso (.refl _)

lemma ChartAffine.admissible [h : X.Admissible] {f : Y' ⟶ X.base φ}
    (hf : ChartAffine f) : Y'.Admissible := by
  obtain ⟨_,_,hT⟩ := h.exists_atlas
  exact (hT.pre hf).admissible

lemma ChartAffine'.admissible [X.Admissible] {f : Y ⟶ X}
    (hf : ChartAffine' f) : Y.Admissible :=
  ChartAffine.admissible hf

lemma Admissible.of_iso [X.Admissible] (e : X ≅ Y) : Y.Admissible :=
  (ChartAffine'.iso e.symm).admissible

end Space

namespace Line

/-- A nonvanishing locus for a positive multiple. -/
def Opens (L : Line X) (U : X.Sub) : Prop :=
  ∃ (n : ℕ), 0 < n ∧ ∃ (s : X.Fn) (hs : s ∈ (n • L).sects), U = (n • L).D hs

/-- There is an atlas by nonvanishing loci for positive multiples. -/
def AmpleCover (L : Line X) : Prop :=
  ∃ (ι : Type) (T : ι → X.Sub), Atlas T ∧ ∀ i, L.Opens (T i)

variable {L : Line X} {U : X.Sub}

lemma opens_D (L : Line X) {s : X.Fn} (hs : s ∈ L.sects) : L.Opens (L.D hs) :=
  ⟨1,one_pos,s,by rwa [one_smul],Sub.ext (fun _ => .rfl)⟩

lemma Opens.top_zero : (0 : Line X).Opens ⊤ :=
  D_one (X := X) ▸ opens_D _ one_mem

lemma Opens.basic (h : L.Opens U) : U.Basic := by
  obtain ⟨_,_,_,hs,rfl⟩ := h; exact basic_D _ hs

lemma Opens.pull (h : L.Opens U) (f : Y ⟶ X) : (L.pull f).Opens (U.pull f) := by
  obtain ⟨n,hn,s,hs,rfl⟩ := h
  exact ⟨n,hn,f.comap s,by rw [← pull_nsmul]; exact comap_mem _ f hs,rfl⟩

lemma Opens.base (h : L.Opens U) (φ : A →+* B) : (L.base φ).Opens (U.base φ) := by
  obtain ⟨n,hn,s,hs,rfl⟩ := h
  exact ⟨n,hn,X.extend φ s,by rw [← base_nsmul]; exact extend_mem _ φ hs,rfl⟩

lemma Opens.nsmul (h : L.Opens U) {m : ℕ} (hm : 0 < m) : (m • L).Opens U := by
  obtain ⟨n,hn,s,hs,rfl⟩ := h
  exact ⟨n,hn,s ^ m,by rw [smul_comm]; exact pow_mem hs m, (D_pow hs hm.ne').symm⟩

lemma Opens.of_nsmul {m : ℕ} (h : (m • L).Opens U) (hm : 0 < m) : L.Opens U := by
  obtain ⟨n,hn,s,hs,rfl⟩ := h
  exact ⟨n*m,Nat.mul_pos hn hm,s,by rwa [mul_smul],rfl⟩

lemma Opens.add (h : L.Opens U) {M : Line X} {V : X.Sub} (k : M.Opens V) :
    (L+M).Opens (U ⊓ V) := by
  obtain ⟨m,hm,s,hs,rfl⟩ := h; obtain ⟨n,hn,t,ht,rfl⟩ := k
  refine ⟨m*n,Nat.mul_pos hm hn,s^n*t^m,by
    rw [smul_add,mul_smul,mul_smul,smul_comm m n L]
    exact mul_mem (pow_mem hs n) (pow_mem ht m), ?_⟩
  rw [← D_pow hs hn.ne', ← D_pow ht hm.ne', ← D_mul]
  rfl

lemma Opens.inf (h : L.Opens U) {V : X.Sub} (k : L.Opens V) : L.Opens (U ⊓ V) := by
  apply Opens.of_nsmul (m := 2) _ (by decide)
  rw [two_smul]
  exact h.add k

namespace AmpleCover

lemma admissible (h : L.AmpleCover) : X.Admissible := by
  obtain ⟨_,_,hT,_⟩ := h; exact hT.admissible

lemma mk {ι : Type} [Finite ι] (T : ι → X.Sub) (h : Covers T)
    (ha : ∀ i, (T i).space.IsAffine) (ho : ∀ i, L.Opens (T i)) : L.AmpleCover :=
  ⟨ι,T,⟨⟨inferInstance, fun i => (ho i).basic,h⟩,ha⟩,ho⟩

lemma affine_zero (h : X.IsAffine) : (0 : Line X).AmpleCover :=
  ⟨Unit, _, Atlas.top h, fun _ => .top_zero⟩

lemma pre (h : L.AmpleCover) {Y' : Space B} {φ : A →+* B} {f : Y' ⟶ X.base φ}
    (hf : ChartAffine f) : ((L.base φ).pull f).AmpleCover := by
  obtain ⟨_,_,hT,ho⟩ := h
  exact ⟨_,_,hT.pre hf, fun i => ((ho i).base φ).pull f⟩

lemma pull (h : L.AmpleCover) {f : Y ⟶ X}
    (hf : ChartAffine' f) : (L.pull f).AmpleCover :=
  by exact h.pre (φ := RingHom.id A) (f := f) hf

lemma mono (h : L.AmpleCover) {M : Line X}
    (k : ∀ U, L.Opens U → M.Opens U) : M.AmpleCover := by
  obtain ⟨_,_,hT,ho⟩ := h; exact ⟨_,_,hT, fun i => k _ (ho i)⟩

lemma nsmul (h : L.AmpleCover) {m : ℕ} (hm : 0 < m) : (m • L).AmpleCover :=
  h.mono fun _ k => k.nsmul hm

lemma of_nsmul {m : ℕ} (h : (m • L).AmpleCover) (hm : 0 < m) : L.AmpleCover :=
  h.mono fun _ k => k.of_nsmul hm

end AmpleCover
end Line
end OAI.NumberTheory.BSD.RADCOM.AG
