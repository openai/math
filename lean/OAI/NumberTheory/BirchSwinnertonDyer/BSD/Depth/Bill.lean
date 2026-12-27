module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Literal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Flow

/-!
# Single bills, literal maps, and prefix calculus in MixedCat
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth
open CategoryTheory _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound P3.Vol

variable {I J : Type} {u v K : I → ℝ}

variable {C : Type*} [Category* C] [Preadditive C] [CostCat C]

lemma DSeq.Tame.mixed_drop {X Y : I → DSeq C} {f : ∀ i, X i ⟶ Y i}
    (h : Tame (tameSys C) u f) {p} (hp : Poly u p) (hd : ∀ i, (f i).Drop (p i)) :
    MixedWt u (fun _ => Label.basic) 0 fun i => (f i).mat := by
  refine ⟨h.source.format,h.target.format,.const ..,?_⟩
  let M := MEntry X Y
  let w := fun e : M => |Entry.param u e| + |(e.dx : ℝ)⁻|
  have hv : Poly w (Entry.param u) := (Poly.refl _).of_le' fun _ =>
    le_add_of_nonneg_right (abs_nonneg _)
  have hx : Poly w (fun e => (e.dx : ℝ)⁻) := (Poly.refl _).of_le' fun _ =>
    le_add_of_nonneg_left (abs_nonneg _)
  have hs := hx.add (((hp.comp Entry.i).mono (Entry.poly u)).mono hv).abs
  intro P
  let r := Subtype.val (p := fun e : M => f e.i e.y e.x ≠ 0)
  apply WSys.Good.weight (r := fun _ => ())
  apply WSys.Good.of_support r (fun i hi => ⟨⟨i,hi⟩,rfl⟩)
  apply of_weight
  have hy : Poly (fun i => w (r i)) (fun i => ((r i).dy : ℝ)⁻) :=
    (hs.comp r).of_le' fun i => by
      have hi : ((r i).dx : ℝ) - (r i).dy ≤ p (r i).i := hd _ i.property
      rw [abs_of_nonneg (negPart_nonneg _), negPart_def]
      refine max_le ?_ (add_nonneg (negPart_nonneg _) (abs_nonneg _))
      linarith [neg_le_negPart ((r i).dx : ℝ),le_abs_self (p (r i).i)]
  exact (((h.pwt_drop hp hd).entries.weight.mono hv).reindex r).of_le_add (hy.growth P)
    fun _ => (sub_add_cancel ..).symm.le


def Label.rate (k : ℝ) := Label.single 0 (max 1 k) (zero_lt_one.trans_le (le_max_left ..))

@[simp] lemma Label.rate_one : Label.rate 1 = Label.basic := by simp [rate,basic]
lemma Label.basic_le_rate (k) : Label.basic ≤ Label.rate k :=
  ⟨le_rfl,le_rfl,le_max_left ..⟩

@[simp] lemma Label.rate_mul (k) : Label.rate k * Label.rate k = Label.rate k := by
  ext <;> simp [rate]

lemma Label.rate_mono {x y : ℝ} (h : x ≤ y) : Label.rate x ≤ Label.rate y :=
  ⟨le_rfl,le_rfl,max_le_max le_rfl h⟩

lemma Regular.rate (h : Moderate u K) : Regular u (fun i => Label.rate (K i)) :=
  ⟨.const ..,.const ..,h.ell.of_le' fun i => by
    change |Real.log (max 1 (K i))| ≤ Real.log (1 + |K i|)
    rw [abs_of_nonneg (Real.log_nonneg (le_max_left ..))]
    apply Real.log_le_log (by positivity)
    exact max_le (le_add_of_nonneg_right (abs_nonneg _)) (by linarith [le_abs_self (K i)])⟩

def Bill (u K : I → ℝ) {X Y : I → MixedCat C} (f : ∀ i, X i ⟶ Y i) : Prop :=
  MixedWt u (fun i => Label.rate (K i)) 0 fun i => (f i).mat

namespace Bill
variable {X Y Z : I → MixedCat C} {f g : ∀ i, X i ⟶ Y i}

lemma weight (h : Bill u K f) :
    MixedWt u (fun i => Label.rate (K i)) 0 fun i => (f i).mat := h
lemma congr (h : Bill u K f) (e : ∀ i, f i = g i) : Bill u K g := funext e ▸ h
lemma one : Bill u 1 f ↔ MixedWt u (fun _ => Label.basic) 0 fun i => (f i).mat := by
  simp [Bill]


lemma flow_const {k : ℝ} (h : Bill u (fun _ => k) f) : Flow X Y u f :=
  ⟨_,.const _ (Label.rate k),h⟩
lemma flow (h : Bill u 1 f) : Flow X Y u f := flow_const h
lemma source (h : Bill u K f) : Format u (fun i => (X i).seq.toShape) := h.weight.source
lemma target (h : Bill u K f) : Format u (fun i => (Y i).seq.toShape) := h.weight.target

variable [Linear ℝ C] [CostLinear ℝ C]

lemma mono (h : Bill u K f) (hv : Poly v u) : Bill v K f := h.weight.mono hv
lemma reindex (h : Bill u K f) (e : J → I) :
    Bill (fun j => u (e j)) (fun j => K (e j)) (fun j => f (e j)) :=
  h.weight.reindex e

lemma loosen {L} (h : Bill u K f) (hl : Moderate u L) (hle : ∀ i, K i ≤ L i) :
    Bill u L f :=
  h.weight.weaken (.rate hl) fun i => Label.rate_mono (hle i)

lemma up (h : Bill u 1 f) (hk : Moderate u K) : Bill u K f :=
  (one.mp h).weaken (.rate hk) fun _ => Label.basic_le_rate _


lemma id (hx : Format u (fun i => (X i).seq.toShape)) :
    Bill u 1 (fun i => 𝟙 (X i)) := one.mpr (MixedWt.id hx)

lemma zero (hx : Format u (fun i => (X i).seq.toShape))
    (hy : Format u (fun i => (Y i).seq.toShape)) :
    Bill u 1 (fun i => (0 : X i ⟶ Y i)) := one.mpr (MixedWt.zero hx hy (.const ..))

lemma add (h : Bill u K f) (k : Bill u K g) :
    Bill u K (fun i => f i + g i) := h.weight.add k.weight

lemma neg (h : Bill u K f) : Bill u K (fun i => -f i) := h.weight.neg

lemma sub (h : Bill u K f) (k : Bill u K g) :
    Bill u K (fun i => f i - g i) := (h.add k.neg).congr fun _ => (sub_eq_add_neg ..).symm

lemma comp {g : ∀ i, Y i ⟶ Z i} (h : Bill u K f) (k : Bill u K g) :
    Bill u K (fun i => f i ≫ g i) := by
  simpa using! h.weight.comp k.weight

end Bill

open DSeq

def MActs {X Y : DSeq C} (f : X ⟶ Y) : Prop := ∃ l, MixedBound l f.mat

abbrev MActs.arrow {X Y : DSeq C} {f : X ⟶ Y} (h : MActs f) :
    X.mixed ⟶ Y.mixed := ⟨f.mat,h⟩

lemma viaMixed {X Y : DSeq C} {f g : X ⟶ Y} (e : f = g) {hf : MActs f} {hg : MActs g} :
    hf.arrow = hg.arrow := by cases e; rfl

variable [Linear ℝ C] [CostLinear ℝ C]


lemma MixedWt.macts {X Y : I → DSeq C} {f : ∀ i, X i ⟶ Y i} {l w}
    (h : MixedWt u l w fun i => (f i).mat) (i : I) : MActs (f i) := ⟨_,h.bound i⟩

lemma DSeq.Tame.macts {X Y : I → DSeq C} {f : ∀ i, X i ⟶ Y i}
    (h : Tame (tameSys C) u f) (i : I) {d} (hd : (f i).Drop d) :
    MActs (f i) := by
  have hi := h.test (w:=fun _ : Unit => 0) (fun _ => i) (.const _ _)
  exact (hi.mixed_drop (.const _ d) (fun _ => hd)).macts ()


namespace MActs
lemma coreMap {X Y : C} {f : X ⟶ Y} (h : P3.Vol.Tame f) :
    MActs (coreMap f) := by
  have t : DSeq.Tame (tameSys C) 0 (fun _ : Unit => DSeq.coreMap f) :=
    .coreMap trivial trivial h
  exact t.macts () (coreMap_drop _)

omit [Linear ℝ C] [CostLinear ℝ C] in
private lemma obj (X : DSeq C) : RSeq (tameSys C) X := ⟨.const ..,trivial⟩

lemma level {X Y : DSeq C} {f : X ⟶ Y} (h : f.LevelId) : MActs f :=
  (DSeq.Tame.level (obj X) (obj Y) (fun _ => h)).macts () h.drop

variable (X : DSeq C) (p : X.ι → Prop)
lemma incl : MActs (X.incl p) := level (X.incl_level p)
lemma proj : MActs (X.proj p) := level (X.proj_level p)
lemma mask : MActs (X.mask p) := level (X.mask_level p)
lemma ιCore (i) : MActs (X.ιCore i) :=
  (DSeq.Tame.ιCore (obj X) (fun _ => i) (.const ..)).macts () (X.ιCore_drop i)
lemma πCore (i) : MActs (X.πCore i) :=
  (DSeq.Tame.πCore (obj X) (fun _ => i) (.const ..)).macts () (X.πCore_drop i)

variable {I : Type} [Finite I] (A : I → DSeq C)
lemma σι (i) : MActs (σι A i) := level (σι_level A i)
lemma σπ (i) : MActs (σπ A i) := level (σπ_level A i)

end MActs

namespace MixedCat

variable {X Y : DSeq C} {A : C}

theorem comp_core_apply (f : X.mixed ⟶ (core A).mixed)
    (g : (core A).mixed ⟶ Y.mixed) (y x) :
    (f ≫ g) y x = f () x ≫ g y () :=
  (f.hasSum g y x).unique (hasSum_single () (by rintro ⟨⟩ h; exact (h rfl).elim))

lemma ιCore_comp (i) (f : X.mixed ⟶ Y.mixed) (y u) :
    ((MActs.ιCore X i).arrow ≫ f) y u = f y i := by
  apply ((MActs.ιCore X i).arrow.hasSum f y u).unique
  change HasSum (fun x => Mat.id X x i ≫ f y x) _
  convert hasSum_single i _
  · simp
  · intro x h; simp [h]

lemma ιCore_ext {f g : X.mixed ⟶ Y.mixed}
    (h : ∀ i, (MActs.ιCore X i).arrow ≫ f = (MActs.ιCore X i).arrow ≫ g) :
    f = g := by
  ext i j
  rw [← ιCore_comp j f i (), ← ιCore_comp j g i (), h]

end MixedCat

namespace MixedCat

variable (X : MixedCat C) (p : X.seq.ι → Prop)

def cutMask : X ⟶ X := (MActs.mask X.seq p).arrow
abbrev cutIncl : (X.seq.restr p).mixed ⟶ X := (MActs.incl X.seq p).arrow
abbrev cutProj : X ⟶ (X.seq.restr p).mixed := (MActs.proj X.seq p).arrow

@[reassoc] lemma cutIncl_proj : X.cutIncl p ≫ X.cutProj p = 𝟙 _ :=
  viaMixed (X.seq.incl_proj p)

@[reassoc] lemma cutProj_incl : X.cutProj p ≫ X.cutIncl p = X.cutMask p := rfl

abbrev late (m : ℤ) := X.cutMask (X.seq.ge m)
abbrev early (m : ℤ) := X.cutMask (X.seq.lt m)
abbrev tailIncl (m : ℤ) := X.cutIncl (X.seq.ge m)
abbrev tailProj (m : ℤ) := X.cutProj (X.seq.ge m)
lemma late_early (m : ℤ) : X.late m + X.early m = 𝟙 X := viaMixed (X.seq.tail_head_add m)

variable {X} {Y Z : MixedCat C} {m n : ℤ}

lemma throughIncl {f : X ⟶ Y} (p : Y.seq.ι → Prop)
    (h : ∀ y x, ¬ p y → f y x = 0) : f ≫ Y.cutMask p = f := by
  ext y x
  have e : HasSum (fun z => f z x ≫ Mat.id Y.seq y z) (f y x) := by
    convert hasSum_single y _
    · simp
    · intro z h; simp [Ne.symm h]
  apply (f.hasSum _ y x).unique
  convert e using 2 with z

  by_cases hz : p z
  · rw [← Y.seq.mask_apply p y hz]; rfl
  · rw [h z x hz, Limits.zero_comp, Limits.zero_comp]

lemma cutProj_apply (p : Y.seq.ι → Prop) (f : X ⟶ Y) (y x) :
    (f ≫ Y.cutProj p) y x = f y.val x := by
  apply (f.hasSum _ y x).unique
  change HasSum (fun z => f z x ≫ Mat.id Y.seq y.val z) _
  convert hasSum_single y.val _
  · simp
  · intro z h; simp [Ne.symm h]

def Above (m : ℤ) (f : X ⟶ Y) : Prop := ∀ ⦃y⦄ x, Y.seq.d y < m → f y x = 0
def Forward (m n : ℤ) (f : X ⟶ Y) : Prop :=
  ∀ ⦃y x⦄, m ≤ X.seq.d x → Y.seq.d y < n → f y x = 0

def Through (m : ℤ) (f g : X ⟶ Y) : Prop := Above m (f - g)

variable {f g : X ⟶ Y}

namespace Above
omit [Linear ℝ C] [CostLinear ℝ C] in
lemma forward (h : Above n f) (m) : Forward m n f := fun _ _ _ => h _
omit [Linear ℝ C] [CostLinear ℝ C] in
lemma mono (h : Above n f) (e : m ≤ n) : Above m f :=
  fun _ x p => h x (p.trans_le e)
lemma add (h : Above m f) (k : Above m g) : Above m (f + g) := fun y x p => by
  change f y x + g y x = _
  rw [h x p,k x p,add_zero]

lemma pre (h : Above m f) (r : Z ⟶ X) : Above m (r ≫ f) := fun y z p => by
  apply (r.hasSum f y z).unique
  simp [fun x => h x p]


lemma post (h : Above m f) {r : Y ⟶ Z} (k : Forward m n r) :
    Above n (f ≫ r) := fun z x p => by
  apply (f.hasSum r z x).unique
  convert hasSum_zero (α := X.seq.obj x ⟶ Z.seq.obj z) (β := Y.seq.ι) using 2 with y
  rcases lt_or_ge (Y.seq.d y) m with q | q
  · rw [h x q, Limits.zero_comp]
  · rw [k q p, Limits.comp_zero]

lemma tailIncl (X : MixedCat C) (m) : Above m (X.tailIncl m) := fun x y p => by
  change Mat.id X.seq x y.val = _
  simp [show x ≠ y.val from fun e => p.not_ge (e.symm ▸ y.property)]

lemma late (X : MixedCat C) (m) : Above m (X.late m) := (tailIncl X m).pre (X.tailProj m)

@[reassoc] lemma post_late (h : Above m f) : f ≫ Y.late m = f :=
  throughIncl _ fun _ x p => h x (not_le.mp p)

@[reassoc] lemma post_early (h : Above m f) : f ≫ Y.early m = 0 := by
  have e : f ≫ (Y.late m + Y.early m) = f := by rw [late_early, Category.comp_id]
  rwa [Preadditive.comp_add,h.post_late,add_eq_left] at e

end Above

lemma above_iff : Above m f ↔ f ≫ Y.early m = 0 := by
  refine ⟨Above.post_early,fun h => ?_⟩
  rw [← Category.comp_id f, ← Y.late_early m, Preadditive.comp_add, h, add_zero]
  exact (Above.late ..).pre _


lemma through_iff : Through m f g ↔ f ≫ Y.early m = g ≫ Y.early m := by
  rw [Through,above_iff,Preadditive.sub_comp,sub_eq_zero]

namespace Through

lemma early (h : Through m f g) : f ≫ Y.early m = g ≫ Y.early m := through_iff.mp h
lemma above (h : Through m f g) : Above m (f - g) := h
lemma entry (h : Through m f g) {y} (x) (p : Y.seq.d y < m) : f y x = g y x :=
  sub_eq_zero.mp (h.above x p)

lemma mono (h : Through n f g) (e : m ≤ n) : Through m f g := h.above.mono e
lemma refl (m) (f : X ⟶ Y) : Through m f f := through_iff.mpr rfl
lemma symm (h : Through m f g) : Through m g f := through_iff.mpr h.early.symm
lemma trans {r} (h : Through m f g) (k : Through m g r) : Through m f r :=
  through_iff.mpr (h.early.trans k.early)
lemma add {r s : X ⟶ Y} (h : Through m f g) (k : Through m r s) :
    Through m (f + r) (g + s) := through_iff.mpr (by
  rw [Preadditive.add_comp,Preadditive.add_comp,h.early,k.early])

lemma pre (h : Through m f g) (r : Z ⟶ X) :
    Through m (r ≫ f) (r ≫ g) := through_iff.mpr (by
  rw [Category.assoc,Category.assoc,h.early])

lemma post (h : Through m f g) {r : Y ⟶ Z} (k : Forward m n r) :
    Through n (f ≫ r) (g ≫ r) := by
  rw [Through,← Preadditive.sub_comp]; exact h.above.post k

end Through


omit [Linear ℝ C] [CostLinear ℝ C] in
lemma Forward.zero (h : Forward m n f) (pos : ∀ x, m ≤ X.seq.d x) :
    Above n f := fun _ x => h (pos x)
end MixedCat

variable {A : I → MixedCat C}
lemma Bill.mask (hx : Format u (fun i => (A i).seq.toShape)) (p : ∀ i, (A i).seq.ι → Prop) :
    Bill u 1 (fun i => (A i).cutMask (p i)) := by
  have tx : RTame (tameSys C) u (fun i => (A i).seq) := ⟨hx,trivial⟩
  exact one.mpr ((DSeq.Tame.mask tx p).mixed_drop (.const ..) (fun i => DSeq.mask_drop ..))

lemma Bill.tailProj (hx : Format u (fun i => (A i).seq.toShape)) (m : I → ℤ) :
    Bill u 1 (fun i => (A i).tailProj (m i)) := by
  have tx : RTame (tameSys C) u (fun i => (A i).seq) := ⟨hx,trivial⟩
  exact one.mpr ((DSeq.Tame.proj tx (fun i => (A i).seq.ge (m i))).mixed_drop (.const ..)
    (fun i => DSeq.proj_drop ..))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth
