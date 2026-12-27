module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Gallery
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Mat.Map
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Atlantic.Atlantic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.Lat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RibbonSize

/-!
# The archive, fixed cutoff

Real archimedean realization of Laurent and quotient objects,
on `Atlantic` over `Raw W.A` (`Ocean W`). Formula for maps
on Y via projection from Laurent, and compatibility of galleries
with the finite-place band maps.

This will be used for

* archimedean realization of arithmetic meromorphic systems
  (`Shore`) after cutoff inversion,
* direct description of fixed-cutoff operations including those used
  with transfer padding.

Zero cutoff means *log* cutoff 0, i.e. cutoff 1, throughout.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

/-! ## Literal galleries -/

namespace BSD

namespace Depth.Mat

variable {C : Type*} [Category* C] [Preadditive C]
    {X Y : DSeq C}

/-- Mask for some coordinate subset. -/
structure Marks (m : Mat X X) (p : X.ι → Prop) : Prop where
  yes (y) {x} (h : p x) : m y x = id X y x
  no (y) {x} (h : ¬p x) : m y x = 0

namespace Marks

variable {m n : Mat X X} {p q : X.ι → Prop} (h : m.Marks p)

lemma id (X : DSeq C) : (Mat.id X).Marks (fun _ => True) :=
  ⟨fun _ _ _ => rfl, fun _ _ h => (h trivial).elim⟩

lemma zero : Marks (0 : Mat X X) (fun _ => False) :=
  ⟨fun _ _ h => h.elim, fun _ _ _ => rfl⟩

include h

lemma congr {q} (e : ∀ x, p x ↔ q x) : m.Marks q :=
  (show p = q from funext fun x => propext (e x)) ▸ h

lemma unique (g : n.Marks p) : m = n := by
  ext y x
  by_cases hx : p x
  · rw [h.yes y hx,g.yes y hx]
  · rw [h.no y hx,g.no y hx]

lemma yes' (x) {y} (hy : p y) : m y x = Mat.id X y x := by
  by_cases hx : p x
  · exact h.yes _ hx
  rw [h.no y hx,id_ne (show y ≠ x by rintro rfl; exact hx hy)]

lemma no' (x) {y} (hy : ¬p y) : m y x = 0 := by
  by_cases hx : p x
  · rw [h.yes y hx,id_ne (show y ≠ x by rintro rfl; exact hy hx)]
  · exact h.no _ hx

lemma sub (g : n.Marks q) (hle : ∀ x, q x → p x) :
    (m-n).Marks (fun x => p x ∧ ¬q x) where
  yes y _ hx := by rw [sub_apply,h.yes y hx.1,g.no y hx.2,sub_zero]
  no y x hx := by
    by_cases hq : q x
    · rw [sub_apply,h.yes y (hle x hq),g.yes y hq,sub_self]
    · rw [sub_apply,h.no y (fun hp => hx ⟨hp,hq⟩),g.no y hq,sub_self]

lemma map {D : Type*} [Category* D] [Preadditive D] (F : C ⥤ D) [F.Additive] :
    (m.map F).Marks p where
  yes y _ hx := by rw [← Mat.map_id,map_apply,h.yes y hx]; rfl
  no y _ hx := by rw [map_apply,h.no y hx,F.map_zero]

variable [∀ a b : C, TopologicalSpace (a ⟶ b)]

lemma left_yes (f : Mat X Y) (y) {x} (hx : p x) : m.comp f y x = f y x :=
    calc m.comp f y x = (Mat.id X).comp f y x := by
           simp only [comp_apply,h.yes _ hx]
         _ = _ := by rw [id_comp]

lemma left_no (f : Mat X Y) (y) {x} (hx : ¬p x) : m.comp f y x = 0 := by
  simp [comp_apply,h.no _ hx]

lemma right_yes (f : Mat Y X) (x) {y} (hy : p y) : f.comp m y x = f y x :=
    calc f.comp m y x = f.comp (Mat.id X) y x := by
           simp only [comp_apply,h.yes' _ hy]
         _ = _ := by rw [comp_id]

lemma right_no (f : Mat Y X) (x) {y} (hy : ¬p y) : f.comp m y x = 0 := by
  simp [comp_apply,h.no' _ hy]

lemma comp (g : n.Marks q) : (m.comp n).Marks (fun x => p x ∧ q x) where
  yes y _ hx := by rw [h.left_yes n y hx.1,g.yes y hx.2]
  no y x hx := by
    by_cases hp : p x
    · rw [h.left_yes n y hp,g.no y (fun hq => hx ⟨hp,hq⟩)]
    · rw [h.left_no n y hp]

omit h in
lemma allows_iff {k l : ℤ} {n : Mat Y Y}
    (h : m.Marks (fun x => k ≤ X.d x)) (g : n.Marks (fun y => l ≤ Y.d y)) {f : Mat X Y} :
    f.Allows k l ↔ m.comp (f.comp n) = m.comp f := by
  constructor
  · intro e
    ext y x
    by_cases hx : k ≤ X.d x
    · rw [h.left_yes _ y hx,h.left_yes _ y hx]
      by_cases hy : l ≤ Y.d y
      · rw [g.right_yes _ _ hy]
      · rw [g.right_no _ _ hy,e.eq_zero hx (lt_of_not_ge hy)]
    · rw [h.left_no _ _ hx,h.left_no _ _ hx]
  · intro e
    apply Allows.of_zero
    intro y x hx hy
    rw [← h.left_yes f y hx,← e,h.left_yes _ y hx,g.right_no _ x hy.not_ge]

end Marks
end Depth.Mat

namespace P4.Gallery

open Depth

variable {C O : Type*} [Category* C] [Preadditive C]
    [∀ a b : C, TopologicalSpace (a ⟶ b)]
    {S : MatSystem C O} [S.Law] {X Y : S.Cat}

/-- Tails in a gallery correspond literally to depth. -/
def Flush (G : Gallery X) : Prop :=
  ∀ i, (G.tail i).mat.Marks (fun x => i ≤ X.d x)

namespace Flush

variable {G : Gallery X} {H : Gallery Y} {f : X ⟶ Y}

lemma sends_iff (g : G.Flush) (h : H.Flush) {i j} :
    G.Sends H f i j ↔ f.mat.Allows i j := by
  rw [Sends, (g i).allows_iff (h j)]
  exact ⟨fun e => congrArg MatSystem.Hom.mat e,fun e => MatSystem.hom_ext e⟩

lemma nondec_iff (g : G.Flush) (h : H.Flush) :
    f.mat.Nondec ↔ ∀ i, G.Sends H f i i := by
  simp only [g.sends_iff h]
  exact ⟨fun e _ _ _ hn hx => hx.trans (e hn),
    fun e _ x hn => e (X.d x) hn le_rfl⟩

lemma read_write (g : G.Flush) (i j : ℤ) :
    (G.read i j ≫ G.write i j).mat.Marks (fun x => i ≤ X.d x ∧ X.d x < j) := by
  rw [Gallery.read_write,MatSystem.mat_sub]
  exact ((g i).sub (g _) (fun _ e => (le_max_left ..).trans e)).congr fun _ => by omega

end Flush
end P4.Gallery
end BSD

namespace BSD
open Depth

variable {C : Type*} [Category* C] [Preadditive C] [RankCat C]
    {T : TameSys C} [T.Law] [T.RankComplete]

namespace Depth.RCat

variable {r : Regime} (X : RCat T r)

lemma mask_marks (p) : (X.mask p).mat.Marks p where
  yes := X.mask_apply p
  no := X.mask_apply_zero p

@[reassoc]
lemma mask_ge_comp (i j) :
    X.mask (X.ge i) ≫ X.mask (X.ge j) = X.mask (X.ge (max i j)) := by
  rw [mask_comp]
  exact congrArg X.mask (funext fun _ => propext max_le_iff.symm)

lemma mask_mid (i j) :
    X.mask (X.mid i j) = X.mask (X.ge i) - X.mask (X.ge (max i j)) := by
  have e : X.mid i j = X.mid i (max i j) := by
    funext x
    apply propext
    unfold mid
    omega
  rw [e]
  exact eq_sub_iff_add_eq.mpr (X.middle_tail_add (le_max_left ..))

end Depth.RCat

namespace P4.Atlantic

open Wide
variable {V : Type} {o : V} {h : V → ℝ} {P : Pack C} [T.Packs P]
    [T.AllObj] [T.AllMap] {A B : Atlantic o h T P} {v : V}


/-- Reading bands in the arithmetic depth category. -/
@[instance_reducible]
def gallery (A : Atlantic o h T P) (v) : Gallery (A.LA v) where
  tail i := (A.LA v).mask ((A.LA v).ge i)
  B i j := (RCat.core T .L).obj ((A.band v).B i j)
  read := A.bandProj v
  write := A.bandIncl v
  tail_tail := (A.LA v).mask_ge_comp
  read_write i j := by rw [bandProj_incl,RCat.mask_mid]
  write_read := A.bandIncl_proj v

lemma flush (A : Atlantic o h T P) (v) : (A.gallery v).Flush :=
  fun _ => (A.LA v).mask_marks _

variable {i j k l : ℤ} (f : A ⟶ B)

lemma Hom.local_sends (hv : v ≠ o)
    (lo : (f.finiteMap v hv).Allows i k) :
    (A.gallery v).Sends (B.gallery v) (f.localMap v) i k :=
  ((A.flush v).sends_iff (B.flush v)).mpr
    ((f.finite_allows hv).mp lo)

lemma Hom.local_reads (hv : v ≠ o)
    (lo : (f.finiteMap v hv).Allows i k) (hi : (f.finiteMap v hv).Allows j l) :
    Gallery.Reads (A.gallery v) (B.gallery v) (f.localMap v)
      (i := i) (j := j) (k := k) (l := l)
      ((RCat.core T .L).map ((f.finiteMap v hv).app lo hi)) :=
  ⟨f.local_sends hv lo,f.local_sends hv hi,f.local_app hv lo hi⟩

end P4.Atlantic

end BSD

/-! ## Realization -/

namespace BSD.P4.OpenPort

open CategoryTheory Depth P3.Vol Log Wide

variable {P : Probe} [P.Saturated]

/-- Integral archimedean realization in depth. -/
abbrev lit (W : Lat P) : RCat W.tameA .L ⥤ PropCat (Ban ℝ P) :=
  W.visibleA.propFunctor

abbrev litCore (W : Lat P) : Raw W.A ⥤ PropCat (Ban ℝ P) :=
  RCat.core _ _ ⋙ lit W

local notation "Places" => Place ℚ
local notation "∞ₚ" => (Place.infinite () : Places)

/-- Atlantic objects at a cutoff. -/
abbrev Ocean (W : Lat P) :=
  Atlantic ∞ₚ Place.sizeR W.tameA (Raw.pack W.A)

variable {W : Lat P} {A B D : Ocean W} {s : Finset Places} {a b c : Pole Places}

abbrev litL (A : Ocean W) (v : Places) : PropCat (Ban ℝ P) :=
  (lit W).obj (A.LA v)

abbrev litY (A : Ocean W) (s : Finset Places) (a : Pole Places) (hs : ∞ₚ ∈ s) :
    PropCat (Ban ℝ P) :=
  (lit W).obj (A.Y s a hs)

lemma litY_nonneg (A : Ocean W) (s a hs) :
    (litY A s a hs).toShape.Nonneg :=
  (A.model s a hs).Y_nonneg

def litLMap (v) (f : A ⟶ B) : litL A v ⟶ litL B v :=
  (lit W).map (f.localMap v)

def litYMap (s : Finset Places) (a b) (hs : ∞ₚ ∈ s) (f : A ⟶ B) :
    litY A s a hs ⟶ litY B s b hs :=
  (lit W).map (f.actY s a b hs)

def litProj (A : Ocean W) (s : Finset Places) (a) (hs : ∞ₚ ∈ s) (v : s) :
    litL A v ⟶ litY A s a hs :=
  (lit W).map (RCat.σι (fun v : s => A.LA v) v ≫ A.proj s a hs)

def litSec (A : Ocean W) (s : Finset Places) (a) (hs : ∞ₚ ∈ s) (v : s) :
    litY A s a hs ⟶ litL A v :=
  (lit W).map (A.sec s a hs ≫ RCat.σπ _ v)

lemma litSec_proj (A : Ocean W) (s : Finset Places) (a) (hs : ∞ₚ ∈ s) :
    ∑ v : s, litSec A s a hs v ≫ litProj A s a hs v = 𝟙 _ := by
  simp only [litSec,litProj,← Functor.map_comp,← Functor.map_sum]
  simp_rw [Category.assoc,← Category.assoc (RCat.σπ (fun v : s => A.LA v) _)]
  rw [← Preadditive.comp_sum,← Preadditive.sum_comp, RCat.sigma_total,
    Category.id_comp, A.sec_proj,(lit W).map_id]

lemma litProj_ext {hs : ∞ₚ ∈ s} {X} {f g : litY A s a hs ⟶ X}
    (h : ∀ v : s, litProj A s a hs v ≫ f = litProj A s a hs v ≫ g) :
    f = g := by
  rw [← Category.id_comp f,← Category.id_comp g,← litSec_proj,
    Preadditive.sum_comp,Preadditive.sum_comp]
  simp_rw [Category.assoc,h]

lemma litY_sum (s : Finset Places) (a b) (hs : ∞ₚ ∈ s) (f : A ⟶ B) :
    litYMap s a b hs f =
      ∑ v : s, litSec A s a hs v ≫ litLMap v f ≫ litProj B s b hs v := by
  simp only [litSec,litProj,litLMap,← Functor.map_comp,← Functor.map_sum]
  simp_rw [← f.σι_locals_assoc, Category.assoc,
    ← Category.assoc (RCat.σπ (fun v : s => A.LA v) _)]
  rw [← Preadditive.comp_sum,← Preadditive.sum_comp, RCat.sigma_total,Category.id_comp]
  rfl

section
variable (v : Places)

@[simp]
lemma litLMap_id (A : Ocean W) : litLMap v (𝟙 A) = 𝟙 _ :=
  (lit W).map_id _

@[reassoc]
lemma litLMap_comp (f : A ⟶ B) (g : B ⟶ D) :
    litLMap v (f ≫ g) = litLMap v f ≫ litLMap v g :=
  (lit W).map_comp _ _

@[simp]
lemma litLMap_zero : litLMap v (0 : A ⟶ B) = 0 :=
  (lit W).map_zero _ _

lemma litLMap_add (f g : A ⟶ B) : litLMap v (f+g) = litLMap v f + litLMap v g :=
  (lit W).map_add

end

section
variable (s a b) (hs : ∞ₚ ∈ s)

@[simp]
lemma litYMap_id (A : Ocean W) : litYMap s a a hs (𝟙 A) = 𝟙 _ := by simp [litYMap]

@[simp]
lemma litYMap_zero : litYMap s a b hs (0 : A ⟶ B) = 0 := by simp [litYMap]

lemma litYMap_add (f g : A ⟶ B) :
    litYMap s a b hs (f+g) = litYMap s a b hs f + litYMap s a b hs g := by
  rw [litYMap,Atlantic.Hom.actY_add,Functor.map_add]
  rfl

variable {s a b} {f : A ⟶ B}

@[reassoc]
lemma litProj_map (hf : f.AllowsOff s a b) (v : s) :
    litProj A s a hs v ≫ litYMap s a b hs f =
      litLMap v f ≫ litProj B s b hs v := by
  simp only [litProj,litYMap,litLMap,← Functor.map_comp]
  rw [Category.assoc,f.proj_actY hs hf,f.σι_locals_assoc]

@[reassoc]
lemma litYMap_comp (hf : f.AllowsOff s a b) (c) (g : D ⟶ A) :
    litYMap s c a hs g ≫ litYMap s a b hs f = litYMap s c b hs (g ≫ f) := by
  simp only [litYMap,← Functor.map_comp]
  rw [f.actY_comp c hs hf]

end

/-- Tails in the fixed-cutoff Laurent objects. -/
abbrev litGallery (A : Ocean W) (v) : Gallery (litL A v) :=
  (A.gallery v).map (lit W)

/-- Bands at depth zero. -/
abbrev litBand (A : Ocean W) (v : Places) (i j : ℤ) : PropCat (Ban ℝ P) :=
  (litCore W).obj ((A.band v).B i j)

lemma litBand_eq (A : Ocean W) (v i j) : litBand A v i j = (litGallery A v).B i j := rfl

lemma litBand_zero (A : Ocean W) (v i j x) : (litBand A v i j).d x = 0 := rfl

lemma litGallery_flush (A : Ocean W) (v) : (litGallery A v).Flush :=
  fun i => (A.flush v i).map _

variable {v : Places} (hv : v ≠ ∞ₚ) {f : A ⟶ B} {i j k l : ℤ}

lemma litLMap_sends (lo : (f.finiteMap v hv).Allows i k) :
    (litGallery A v).Sends (litGallery B v) (litLMap v f) i k :=
  (f.local_sends hv lo).map _

lemma litLMap_allows (lo : (f.finiteMap v hv).Allows i k) :
    (litLMap v f).mat.Allows i k :=
  ((litGallery_flush A v).sends_iff (litGallery_flush B v)).mp
    (litLMap_sends hv lo)

lemma litLMap_reads (lo : (f.finiteMap v hv).Allows i k) (hi : (f.finiteMap v hv).Allows j l) :
    Gallery.Reads (litGallery A v) (litGallery B v) (litLMap v f)
      (i := i) (j := j) (k := k) (l := l)
      ((litCore W).map ((f.finiteMap v hv).app lo hi)) :=
  (f.local_reads hv lo hi).map _

/-! ### Tails -/

section

variable {C D : Type*} [Category* C] [Preadditive C] [Category* D] [Preadditive D]
    {X Y : DSeq C} {m : Mat X Y}

lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Mat.LevelId.push (h : m.LevelId) (F : C ⥤ D) [F.Additive] :
    (m.map F).LevelId := by
  intro y x
  rcases h y x with e | ⟨a,b,e⟩
  · left; rw [Mat.map_apply,e,F.map_zero]
  · right
    exact ⟨a,congrArg F.obj b,by rw [Mat.map_apply,e,eqToHom_map]⟩

end

section
variable (A : Ocean W) (v : Places)

/-- The tail at i (all depths ≥ i). -/
abbrev litTail (i : ℤ) : PropCat (Ban ℝ P) :=
  (lit W).obj ((A.LA v).tail i)

lemma litTail_depth (i x) : i ≤ (litTail A v i).d x := x.2

def tailIn (i) : litTail A v i ⟶ litL A v :=
  (lit W).map ((A.LA v).incl _)

def tailOut (i) : litL A v ⟶ litTail A v i :=
  (lit W).map ((A.LA v).proj _)

lemma tailIn_level (i) : (tailIn A v i).mat.LevelId :=
  ((A.LA v).incl_level _).push _

lemma tailOut_level (i) : (tailOut A v i).mat.LevelId :=
  ((A.LA v).proj_level _).push _

@[reassoc (attr := simp)]
lemma tailIn_out (i) : tailIn A v i ≫ tailOut A v i = 𝟙 _ := by
  rw [tailIn,tailOut,← Functor.map_comp,RCat.incl_proj,(lit W).map_id]

@[reassoc (attr := simp)]
lemma tailOut_in (i) : tailOut A v i ≫ tailIn A v i = (litGallery A v).tail i := by
  rw [tailOut,tailIn,← Functor.map_comp]
  rfl

@[reassoc (attr := simp)]
lemma tailIn_tail (i) : tailIn A v i ≫ (litGallery A v).tail i = tailIn A v i := by
  rw [← tailOut_in,tailIn_out_assoc]

instance (i) : Mono (tailIn A v i) :=
  ⟨fun f g e => by simpa using congrArg (· ≫ tailOut A v i) e⟩

end

end BSD.P4.OpenPort

end OAI.NumberTheory.BirchSwinnertonDyer
