module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Reach
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Pack


@[expose] public section
noncomputable section

universe v u₀

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Bound

namespace BSD.P4.Wide

variable {V I : Type} {C : Type u₀} [Category.{v} C] [Preadditive C]

/-- Finite list covers the principal parts. -/
def Covers (s : Finset V) (a b : Pole V) : Prop := ∀ ⦃v⦄, v ∉ s → b v ≤ a v

theorem changes_covers (a b : Pole V) : Covers (changes a b) a b :=
  fun _ hv => (not_ne_iff.mp (mt mem_changes.mpr hv)).ge

section
variable (X : Wide V C) (P : Pack C) (s : Finset V)

/-- The part at a place. -/
abbrev part (a b : Pole V) (v : V) := (X.localData v).B (-b v) (-a v)

abbrev mixParts (a b : Pole V) := P.sum (fun v : s => X.part a b v)

def readAll (a) {b} (hb : X.High b) : X.E b ⟶ X.mixParts P s a b :=
  P.lift fun v => X.read v _ hb le_rfl

@[reassoc (attr := simp)]
theorem readAll_π (a) {b} (hb : X.High b) (v : s) :
    X.readAll P s a hb ≫ P.π _ v = X.read v _ hb le_rfl :=
  P.lift_π ..

open Classical in
def projPart (a b) (v : V) : X.mixParts P s a b ⟶ X.part a b v :=
  if h : v ∈ s then P.π (fun w : s => X.part a b w) ⟨v,h⟩ else 0

variable {s} {a b : Pole V}

@[reassoc]
theorem readAll_projPart (hb : X.High b) (hs : Covers s a b) (v : V) :
    X.readAll P s a hb ≫ X.projPart P s a b v = X.read v _ hb le_rfl := by
  by_cases hv : v ∈ s
  · rw [projPart, _root_.dite_eq_left hv, readAll_π]
  · exact ((X.localData v).empty (neg_le_neg (hs hv))).eq_of_tgt ..

variable (s)

@[reassoc (attr := simp)]
theorem inc_readAll (ha : X.High a) (ab : a ≤ b) :
    X.inc ha ab ≫ X.readAll P s a (ha.mono ab) = 0 := by
  apply P.π_ext
  intro
  rw [Category.assoc, readAll_π, X.inc_read, X.short_read _ _ _ le_rfl, Limits.zero_comp]

theorem readAll_kernel (ha : X.High a) (ab : a ≤ b) (hs : Covers s a b)
    {Z : C} (f : Z ⟶ X.E b) (h : f ≫ X.readAll P s a (ha.mono ab) = 0) :
    ∃ g, g ≫ X.inc ha ab = f :=
  X.inc_kernel ha ab f fun v => by
    rw [← X.readAll_projPart P _ hs, ← Category.assoc,h,Limits.zero_comp]

variable {c d : Pole V}

/-- Transition on principal parts. -/
def partsTr (ac : a ≤ c) (bd : b ≤ d) : X.mixParts P s a b ⟶ X.mixParts P s c d :=
  P.lift fun v => P.π _ v ≫ (X.localData v).tr (neg_le_neg (bd v)) (neg_le_neg (ac v))

@[reassoc (attr := simp)]
theorem partsTr_π (ac : a ≤ c) (bd : b ≤ d) (v : s) :
    X.partsTr P s ac bd ≫ P.π _ v =
    P.π _ v ≫ (X.localData v).tr (neg_le_neg (bd v)) (neg_le_neg (ac v)) :=
  P.lift_π ..

@[reassoc]
theorem readAll_partsTr (hb : X.High b) (ac : a ≤ c) (bd : b ≤ d) :
    X.readAll P s a hb ≫ X.partsTr P s ac bd =
    X.inc hb bd ≫ X.readAll P s c (hb.mono bd) := by
  apply P.π_ext; simp

end

namespace Frame
variable {X : Wide V C} (F : X.Frame)
variable {a b : Pole V}

/-- Lift just one principal part from v: bump v only, then include. -/
def column (ha : X.High a) (ab : a ≤ b) (v : V) : X.part a b v ⟶ X.E b :=
  (F.bump' ha (Bump.update (ab v)) (by rw [update_self_apply]) rfl).s ≫
    X.inc (ha.mono (Bump.update (ab v)).le) (update_le ab le_rfl)

@[reassoc (attr := simp)]
theorem column_read (ha : X.High a) (ab : a ≤ b) (v : V) :
    F.column ha ab v ≫ X.read v (-a v) (ha.mono ab) le_rfl = 𝟙 _ := by
  rw [column, Category.assoc, X.inc_read]
  exact (F.bump' ha _ _ _).s_p

@[reassoc (attr := simp)]
theorem column_read_ne (ha : X.High a) (ab : a ≤ b) {v w : V} (hne : v ≠ w) :
    F.column ha ab v ≫ X.read w (-a w) (ha.mono ab) le_rfl = 0 := by
  rw [column, Category.assoc, X.inc_read, X.short_read _ w, Limits.comp_zero]
  rw [update_of_ne _ _ hne.symm]

variable (P : Pack C)

/-- Independent column lifts. -/
def columns (s : Finset V) (ha : X.High a) (ab : a ≤ b) :
    X.mixParts P s a b ⟶ X.E b :=
  P.desc fun v => F.column ha ab v

@[reassoc (attr := simp)]
theorem ι_columns (s : Finset V) (ha : X.High a) (ab : a ≤ b) (v : s) :
    P.ι _ v ≫ F.columns P s ha ab = F.column ha ab v :=
  P.ι_desc ..

@[reassoc (attr := simp)]
theorem columns_readAll (s : Finset V) (ha : X.High a) (ab : a ≤ b) :
    F.columns P s ha ab ≫ X.readAll P s a (ha.mono ab) = 𝟙 _ := by
  apply P.ι_ext; intro v
  apply P.π_ext; intro w
  by_cases h : v = w
  · subst w; simp
  · simp [h, show v.val ≠ w.val from fun h' => h (Subtype.ext h')]

def bumpAll [Nonempty V] (s : Finset V) (ha : X.High a) (ab : a ≤ b) (hs : Covers s a b) :
    Splitting (X.inc ha ab) (X.readAll P s a (ha.mono ab)) :=
  Splitting.adjust (F.pull ha ab (Classical.arbitrary _)).retraction (F.columns P s ha ab)
    (F.pull ..).id (F.columns_readAll ..) (X.inc_readAll ..)
    (X.readAll_kernel _ _ _ _ hs)

end Frame

/-! ### Mixed detection

Raise a to high c using v; raise b to d = b ⊔ c. The c-d sequence
has columns as section. We recover sections at d from (i) principal
parts of d down to c, (ii) a reading at v down to a. Indeed (ii)
gives a retraction onto sections at c. Here is the abstract recovery
identity we will use. -/

section
variable {A B D U V' W : C} {i : A ⟶ B} {p : B ⟶ D}
open Preadditive

theorem Splitting.reconstruct (t : Splitting i p) (g : B ⟶ A)
    (h : i ≫ g = 𝟙 _) :
    g ≫ i + p ≫ t.s ≫ (𝟙 _ - g ≫ i) = 𝟙 B := by
  have e : i ≫ (𝟙 _ - g ≫ i) = 0 := by
    rw [comp_sub, ← Category.assoc, h]; simp
  rw [t.factor_p _ e]
  abel

/-- From u : U → B we want to recover U after a packet f : U → W.
The packet can recover principal parts p, as well as an auxiliary
read r which sees the subobject A. -/
def Splitting.recover (t : Splitting i p)
    {u : U ⟶ B} (mu : SplitMono u)
    {f : U ⟶ W}
    (r : B ⟶ V') (mr : SplitMono (i ≫ r))
    (q : W ⟶ D) (hq : f ≫ q = u ≫ p)
    (s : W ⟶ V') (hs : f ≫ s = u ≫ r) :
    SplitMono f :=
  ⟨(s ≫ mr.retraction ≫ i +
      q ≫ t.s ≫ (𝟙 _ - (r ≫ mr.retraction) ≫ i)) ≫ mu.retraction,
    by
      rw [← Category.assoc, comp_add]
      simp only [← Category.assoc,hs,hq]
      simp only [Category.assoc]
      rw [← comp_add]
      have ht := t.reconstruct (r ≫ mr.retraction) (by rw [← Category.assoc, mr.id])
      simp only [Category.assoc] at ht
      rw [ht,Category.comp_id,mu.id]⟩

end

theorem Covers.raise {s : Finset V} {a b c : Pole V} (hs : Covers s a b)
    (ac : a ≤ c) : Covers s c (b ⊔ c) :=
  fun _ hv => sup_le ((hs hv).trans (ac _)) le_rfl

namespace Frame

variable {X : Wide V C} (F : X.Frame) (P : Pack C) {a b c d : Pole V} {v : V}

def detectVia (ha : X.Low a) (hc : X.High c) (ac : Bump v a c) (cd : c ≤ d) :
    SplitMono (X.inc hc cd ≫ X.read v (-a v) (hc.mono cd) le_rfl) :=
  ⟨((F.band v).suffix (neg_le_neg (cd v)) _).retraction ≫ (F.detect ha hc ac).retraction, by
    rw [X.inc_read, ← X.read_tr v hc le_rfl (neg_le_neg (cd v)) (le_refl (-a v)),
        Category.assoc, SplitMono.id_assoc, SplitMono.id]⟩

def detectAllVia [Nonempty V] (s : Finset V) (ha : X.Low a) (hb : X.High b)
    (hs : Covers s a b) (hc : X.High c) (ac : Bump v a c) :
    SplitMono (X.readAll P s a hb) :=
  let bd : b ≤ b ⊔ c := le_sup_left
  (F.bumpAll P s hc le_sup_right (hs.raise ac.le)).recover (F.pull hb bd v)
    _ (F.detectVia ha hc ac le_sup_right)
    (X.partsTr P s ac.le bd) (X.readAll_partsTr ..)
    (X.projPart P s a b v ≫ (X.localData v).tr (neg_le_neg (bd v)) le_rfl)
    (by rw [← Category.assoc, X.readAll_projPart _ _ hs, X.read_tr, X.inc_read])

def detectAll [Nonempty V] (s : Finset V) (ha : X.Low a) (hb : X.High b)
    (hs : Covers s a b) : SplitMono (X.readAll P s a hb) :=
  F.detectAllVia P s ha hb hs (raiseTo_deg ..) (raiseTo_bump _ _ (Classical.arbitrary _))

end Frame

/-! ### Tameness -/

variable {T : TameSys C} {h : V → ℝ} {u : I → ℝ}
variable {X : I → Wide V C}
variable {a b c d : I → Pole V} {s : I → Finset V} {v : I → V}

theorem SmallPole.changes (ma : SmallPole h u a) (mb : SmallPole h u b) :
    SmallSet h u (fun i => changes (a i) (b i)) := (ma.sub mb).support

theorem SmallSet.natCard (ms : SmallSet h u s) : Moderate u (fun i => Nat.card (s i)) :=
  ms.card.congr (by simp [Nat.card_eq_fintype_card])

theorem SmallSet.joint (ms : SmallSet h u s) :
    Moderate (fun x : Σ i, s i => u x.1) (fun x => h x.2) :=
  (ms.comp Sigma.fst).mem (fun x => x.2.2)

namespace Tame
variable (hX : Tame T h u X)
include hX

theorem part (ms : SmallSet h u s) (ma : SmallPole h u a) (mb : SmallPole h u b) :
    T.GoodObj (fun x : Σ i, s i => u x.1) (fun x => (X x.1).part (a x.1) (b x.1) x.2) :=
  ((hX.reindex Sigma.fst).here.band ms.joint).B
    ((mb.comp Sigma.fst).eval _).neg ((ma.comp Sigma.fst).eval _).neg

variable (P : Pack C) [T.Packs P]
  (ms : SmallSet h u s) (ma : SmallPole h u a) (mb : SmallPole h u b)
include ms ma mb
open TameSys

theorem mixParts : T.GoodObj u (fun i => (X i).mixParts P (s i) (a i) (b i)) :=
  Packs.sum ms.natCard (hX.part ms ma mb)

variable [T.Law]

theorem readAll (hb : ∀ i, (X i).High (b i)) :
    T.GoodMap u (fun i => (X i).readAll P (s i) (a i) (hb i)) :=
  Packs.lift ms.natCard (hX.part ms ma mb)
    ((hX.reindex Sigma.fst).here.read ms.joint (mb.comp Sigma.fst)
      ((mb.comp Sigma.fst).eval _).neg ((ma.comp Sigma.fst).eval _).neg
      (fun _ => hb _) (fun _ => le_rfl))

theorem projPart (v : I → V) : T.GoodMap u (fun i => (X i).projPart P (s i) (a i) (b i) (v i)) := by
  apply GoodMap.glue (fun i => v i ∈ s i)
  · exact ((Packs.π (P:=P) (X := fun i v => (X i).part (a i) (b i) (v : s i))
      ms.natCard (hX.part ms ma mb)).reindex
      (fun i : {i // v i ∈ s i} => ⟨i,⟨v i,i.2⟩⟩)).congr (fun i => by rw [Wide.projPart,_root_.dite_eq_left i.2])
  · exact GoodMap.zero.congr fun i => by rw [Wide.projPart,_root_.dite_eq_right i.2]

theorem partsTr (mc : SmallPole h u c) (md : SmallPole h u d)
    (ac : ∀ i, a i ≤ c i) (bd : ∀ i, b i ≤ d i) :
    T.GoodMap u (fun i => (X i).partsTr P (s i) (ac i) (bd i)) :=
  Packs.lift ms.natCard (hX.part ms mc md)
    ((Packs.π (P:=P) (X := fun i v => (X i).part (a i) (b i) (v : s i))
      ms.natCard (hX.part ms ma mb)).comp
      (((hX.reindex Sigma.fst).here.band ms.joint).tr
        ((mb.comp Sigma.fst).eval _).neg ((ma.comp Sigma.fst).eval _).neg
        ((md.comp Sigma.fst).eval _).neg ((mc.comp Sigma.fst).eval _).neg _ _))

end Tame

namespace Frame.Tame

variable {F : ∀ i, (X i).Frame} [T.Law] (hF : Frame.Tame T h u F)
include hF

theorem column (mv : Moderate u (fun i => h (v i)))
    (ma : SmallPole h u a) (mb : SmallPole h u b)
    (ha : ∀ i, (X i).High (a i)) (ab : ∀ i, a i ≤ b i) :
    T.GoodMap u (fun i => (F i).column (ha i) (ab i) (v i)) :=
  have mc := ma.update mv (mb.eval v)
  (hF.here.bump' mv ma mc ha _ _ _).s.comp (hF.obj.here.inc mc mb _ _)

variable (P : Pack C) [T.Packs P]
  (ms : SmallSet h u s) (ma : SmallPole h u a) (mb : SmallPole h u b)
include ms ma mb

theorem columns (ha : ∀ i, (X i).High (a i)) (ab : ∀ i, a i ≤ b i) :
    T.GoodMap u (fun i => (F i).columns P (s i) (ha i) (ab i)) :=
  TameSys.Packs.desc ms.natCard (hF.obj.part ms ma mb)
    ((hF.reindex Sigma.fst).column ms.joint (ma.comp Sigma.fst)
      (mb.comp Sigma.fst) _ _)

variable [Nonempty V]

theorem bumpAll (ha : ∀ i, (X i).High (a i)) (ab : ∀ i, a i ≤ b i)
    (hs : ∀ i, Covers (s i) (a i) (b i)) :
    Splitting.Tame T u (fun i => (F i).bumpAll P (s i) (ha i) (ab i) (hs i)) :=
  have gs := hF.columns P ms ma mb ha ab
  have hb := fun i => (ha i).mono (ab i)
  ⟨((hF.obj.here.E mb hb).id.sub ((hF.obj.readAll P ms ma mb hb).comp gs)).comp
    (hF.pull (v := fun _ => Classical.arbitrary _) (Moderate.const ..) ma mb ha ab),gs⟩

theorem detectAllVia (mv : Moderate u (fun i => h (v i))) (mc : SmallPole h u c)
    (ha : ∀ i, (X i).Low (a i)) (hb : ∀ i, (X i).High (b i))
    (hs : ∀ i, Covers (s i) (a i) (b i))
    (hc : ∀ i, (X i).High (c i)) (ac : ∀ i, Bump (v i) (a i) (c i)) :
    T.GoodMap u (fun i =>
      ((F i).detectAllVia P (s i) (ha i) (hb i) (hs i) (hc i) (ac i)).retraction) := by
  have md := mb.sup mc
  have hd (i) := (hb i).mono (show b i ≤ b i ⊔ c i from le_sup_left)
  have tq := hF.obj.partsTr P ms ma mb mc md (fun i => (ac i).le) (fun _ => le_sup_left)
  have ti := hF.obj.here.inc mc md hc (fun _ => le_sup_right)

  have k := (md.eval v).neg
  have l := (ma.eval v).neg
  have tr := hF.obj.here.read mv md k l hd (fun _ => le_rfl)
  have ts := (hF.obj.projPart P ms ma mb v).comp
    ((hF.obj.here.band mv).tr (mb.eval v).neg l k l
      (fun i => neg_le_neg (show b i (v i) ≤ b i (v i) ⊔ c i (v i) from le_sup_left))
      (fun _ => le_rfl))
  have mr := ((hF.band mv).suffix (mc.eval v).neg l k
    (fun i => neg_le_neg (show c i (v i) ≤ b i (v i) ⊔ c i (v i) from le_sup_right))).comp
    (hF.here.detect mv ma mc ha hc ac)
  exact ((ts.comp (mr.comp ti)).add
    (tq.comp ((hF.columns P ms mc md hc (fun _ => le_sup_right)).comp
      ((hF.obj.here.E md hd).id.sub ((tr.comp mr).comp ti))))).comp
      (hF.pull mv mb md hb (fun _ => le_sup_left))

theorem detectAll (ha : ∀ i, (X i).Low (a i)) (hb : ∀ i, (X i).High (b i))
    (hs : ∀ i, Covers (s i) (a i) (b i)) :
    T.GoodMap u (fun i => ((F i).detectAll P (s i) (ha i) (hb i) (hs i)).retraction) :=
  have mv := Moderate.const u (h (Classical.arbitrary V))
  hF.detectAllVia P ms ma mb mv (ma.raiseTo hF.obj.here.ceil mv) ha hb hs
    (fun _ => raiseTo_deg ..) (fun _ => raiseTo_bump ..)

end Frame.Tame
end BSD.P4.Wide

end OAI.NumberTheory.BirchSwinnertonDyer
