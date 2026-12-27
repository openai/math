module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Change
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PMat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.QuotConc
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Motion.Seal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Motion.Desk
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Sat.Sat
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Bump
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PMatOps


/-!
## High slot extension

For a fixed window of axes we extend the mobility license for wide sections
to slots (high twists here), by regular cokernel presentations.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public noncomputable section

open _root_.CategoryTheory CategoryTheory Limits
open BSD.P2 BSD.SharedCat

namespace BSD.P4.Motion

open scoped Entries

variable {d : Type}

abbrev budget : Log.Budget Unit := ⟨0, 0⟩
abbrev Local (d : Type) := TTb budget d
abbrev localRays (d : Type) := TTb.rays budget d

abbrev seat (d : Type) : TMap (TT d) (Local d) :=
  LegTwist.constMap (Log.Budget.light_finite _)

/-- Word and ordered cuts (in active displayed offsets). -/
@[ext]
structure Tray (d : Type) where
  w : Wrd d
  ps : List (Cut (TT d))

@[instance_reducible] def plainTray (w : Wrd d) : Tray d := ⟨w, []⟩

variable (d) [Fintype d] [LinearOrder d]
variable (J : Type) (P C : Type*) [Category.{0} P] [Category.{0} C]
  [Preadditive P] [Preadditive C]

/-- A line uses one system of sheaves and one evaluation on them, varying
only the placement. -/
structure Line extends Desk d where
  scale : J → toDesk.Scale
  X : Wrd d → Sh d (Local d) (Obj P)
  read : P ⥤ C
  [add : read.Additive]
  pm {w ps} : QSlot.Regular (X w) ps → IsPMat (localRays d) (QSlot (X w) ps)
  repped {w ps D} : QSlot.Regular (X w) ps → Concentrated (QSlot (X w) ps) D →
    (reps P).essImage ((Γ (QSlot (X w) ps)).obj D)
  wide {w} {D : TT d} :
    D.twist.WideWith (toDesk.tax w D) → Concentrated (X w) (seat d D)

attribute [instance] Line.add

variable {d J P C}

namespace Line

variable (l : Line d J P C)

abbrev rdr := Obj.change l.read

@[instance_reducible] def posn (i : J) : TMap (TT d) (Local d) :=
  (l.scale i).posn.trans (seat d)

abbrev word (i : J) (w) := (l.scale i).word w

@[instance_reducible] def cuts (i : J) (ps : List (Cut (TT d))) :=
  ps.map (l.posn i).cut

@[instance_reducible] def ambient (i : J) (w) := l.X (l.word i w)

@[instance_reducible] def slot (i : J) (t : Tray d) :=
  QSlot (l.ambient i t.w) (l.cuts i t.ps)

structure Nice (t : Tray d) : Prop where
  voice : l.Voice t.w
  cuts : ∀ p ∈ t.ps, l.Notch p
  reg : ∀ i, QSlot.Regular (l.ambient i t.w) (l.cuts i t.ps)

@[instance_reducible]
def secs (t : Tray d) : TT d ⥤ Samples J C where
  obj D i := l.rdr.obj ((Γ (l.slot i t)).obj (l.posn i D))
  map h i := l.rdr.map ((Γ (l.slot i t)).map ((l.posn i).functor.map h))

  map_id _ := funext fun i =>
    ((l.posn i).functor ⋙ Γ (l.slot i t) ⋙ l.rdr).map_id _
  map_comp _ _ := funext fun i =>
    ((l.posn i).functor ⋙ Γ (l.slot i t) ⋙ l.rdr).map_comp _ _

@[instance_reducible] def sec (t : Tray d) (D) := (l.secs t).obj D
@[instance_reducible] def up (t : Tray d) {D E} (h : D ≤ E) :
    l.sec t D ⟶ l.sec t E := (l.secs t).map (homOfLE h)

structure Good (t : Tray d) (D : TT d) : Prop extends l.Nice t where
  top : l.Top D
  conc : ∀ i, Concentrated (l.slot i t) (l.posn i D)

structure High (t : Tray d) (D : TT d) : Prop extends l.Nice t where
  top : l.Top D
  clear : Corners t.ps D (l.Clear t.w)

@[instance_reducible] def sheet (w : Wrd d) (D : TT d) : Samples J C :=
  fun i => l.rdr.obj ((Γ (l.ambient i w)).obj (l.posn i D))

@[instance_reducible] def lift (w : Wrd d) {D E} (h : D ≤ E) :
    l.sheet w D ⟶ l.sheet w E :=
  fun i => l.rdr.map ((Γ (l.ambient i w)).map ((l.posn i).functor.map (homOfLE h)))

@[instance_reducible] def drop (t : Tray d) (D : TT d) : l.sheet t.w D ⟶ l.sec t D :=
  fun i => l.rdr.map ((Γmap (QSlot.π _ (l.cuts i t.ps))).app _)

lemma drop_up (t : Tray d) {D E} (h : D ≤ E) :
    l.drop t D ≫ l.up t h = l.lift t.w h ≫ l.drop t E := by
  funext i
  change l.rdr.map _ ≫ l.rdr.map _ = l.rdr.map _ ≫ l.rdr.map _
  rw [← Functor.map_comp, ← Functor.map_comp, NatTrans.naturality]
  rfl

private lemma corner (i : J) (w) (hw : l.Voice w)
    (ps : List (Cut (TT d))) (hp : ∀ p ∈ ps, l.Notch p)
    {D} (hd : l.Focus D) (hc : Corners ps D (l.Clear w)) :
    Corners (l.cuts i ps) (l.posn i D) (Concentrated (l.ambient i w)) := by
  induction ps generalizing D with
  | nil =>
    exact Corners.nil.mpr (l.wide ((l.scale i).wide hd hw.active hc.self))
  | cons p ps ih =>
    have ht (q) (h : q ∈ ps) := hp q (List.mem_cons_of_mem _ h)
    obtain ⟨h, g⟩ := (Corners.cons p).mp hc
    refine (Corners.cons _).mpr ⟨ih ht hd h, ?_⟩
    have eq : l.posn i (D - p.val) = l.posn i D - ((l.posn i).cut p).val :=
      TMap.sub _ _ _
    rw [← eq]
    exact ih ht (hd.sub (hp p (by simp)).focus) g

variable {l} {t : Tray d} {D : TT d}

lemma High.good (h : l.High t D) : l.Good t D :=
  ⟨h.toNice, h.top, fun i => (h.reg i).concentrated
    (l.corner i _ h.voice _ h.cuts h.top.focus h.clear)⟩

lemma Good.rep (h : l.Good t D) : Rep (l.sec t D) :=
  fun i => Obj.repr_change _ (l.repped (h.reg i) (h.conc i))

open Filter

lemma Nice.eventually_high (h : l.Nice t) (hd : l.Top D) :
    ∀ᶠ s in atTop, ∀ c, l.High t (D + l.rays.bump c s) := by
  rw [eventually_all]
  intro c
  have a : ∀ᶠ D in l.rays.high, l.Clear t.w D :=
    l.rays.eventually_high.mpr fun _ _ => l.eventually_clear ..
  filter_upwards [l.rays.eventually_high.mp (RayData.corners_high t.ps a) D c]
    with s hs
  exact ⟨h, hd.add (l.top_bump ..), hs⟩

attribute [local instance] Abelian.hasFiniteBiproducts

section

open QSlot

local instance {α : Type} (l : List α) : Finite {p // p ∈ l} := l.finite_toSet
variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
variable {T U : Type} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]

private lemma projector (R : A ⥤ B) [R.Additive] [PreservesFiniteLimits R]
    [PreservesFiniteColimits R] (f : TMap T U) (F : U ⥤ A) {ps : List (Cut T)} {x : T}
    {Y : A} {a : F.obj (f x) ⟶ Y} (h : IsProjection F (ps.map f.cut) a) :
    ExactPair (biproduct.desc fun p : {p // p ∈ ps} =>
      R.map (F.map (homOfLE (f.monotone (sub_le_self x p.1.2))))) (R.map a) := by

  let b := biproduct.desc fun p : {p // p ∈ ps} =>
    F.map (homOfLE (f.monotone (sub_le_self x p.1.2)))
  have iff {Z : A} (k : F.obj (f x) ⟶ Z) : b ≫ k = 0 ↔ Kills F (ps.map f.cut) k := by
    have dec (p : Cut T) : f (x - p.val) = f x - (f.cut p).val := f.sub ..
    have eq (p : Cut T) : F.map (homOfLE (f.monotone (sub_le_self x p.2))) =
        F.map (eqToHom (dec p)) ≫ inc F (f.cut p) (f x) := by
      unfold inc
      rw [← F.map_comp]
      rfl
    constructor
    · intro hk q hq
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
      rw [← cancel_epi (F.map (eqToHom (dec p))), ← Category.assoc, ← eq, comp_zero]
      simpa [b] using biproduct.ι _ (⟨p, hp⟩ : {p // p ∈ ps}) ≫= hk
    · intro hk
      refine biproduct.hom_ext' _ _ fun p => ?_
      rw [comp_zero, biproduct.ι_desc_assoc, eq, Category.assoc,
        hk _ (List.mem_map_of_mem p.2), comp_zero]
  have := h.epi
  have pair : ExactPair b a := .of_isCokernel ((iff _).mpr h.kills)
    (CokernelCofork.IsColimit.ofπ' _ _ fun k hk =>
      let v := h.factors k ((iff _).mp hk)
      ⟨v.choose, v.choose_spec⟩)
  refine (pair.map R).of_iso (R.mapBiproduct _) (Iso.refl _) (Iso.refl _) ?_ (by simp)
  erw [← Iso.eq_inv_comp, Iso.refl_hom, Category.comp_id,
    biproduct.mapBiproduct_inv_map_desc]

end

lemma High.project (h : l.High t D) (i : J) :
    QSlot.IsProjection (Γ (l.ambient i t.w)) (l.cuts i t.ps)
      ((Γmap (QSlot.π _ (l.cuts i t.ps))).app (l.posn i D)) :=
  (h.reg i).isProjection (l.corner i _ h.voice _ h.cuts h.top.focus h.clear)

lemma High.epi (h : l.High t D) (i) : Epi (l.drop t D i) :=
  have := (h.project i).epi
  l.rdr.map_epi _

/-- Input for the slot-extension rule.
On a single lowering we need *some* seal to witness portability;
it need not even be fixed independently. -/
structure Press (l : Line d J P C) {M : Type*} [Category* M] [Preadditive M]
    (F : M ⥤ Samples J C) where
  mirror : Mirror F
  field {w D} (hw : l.Voice w) (hd : l.Top D) (hc : l.Clear w D) :
    Seal F (l.sheet w D)
  lift {w D E} (hw : l.Voice w) (hd : l.Top D) (hc : l.Clear w D)
    (he : l.Top E) (hk : l.Clear w E) (h : D ≤ E) :
    (field hw hd hc).OK (field hw he hk) (l.lift w h)
  notch {w D} (hw : l.Voice w) (hd : l.Top D) (hc : l.Clear w D)
      (p) (hp : l.Notch p) (hk : l.Clear w (D - p.val)) :
    ∃ x, Seal.OK x (field hw hd hc) (l.lift w (sub_le_self _ p.2))

variable {M : Type*} [Category* M] [Preadditive M] [HasFiniteBiproducts M]
  {F : M ⥤ Samples J C}

namespace Press

variable (p : Press l F)

abbrev bed (h : l.High t D) := p.field h.voice h.top h.clear.self

lemma cover (h : l.High t D) : ∃ x, (p.bed h).OK x (l.drop t D) := by
  have : Finite {q // q ∈ t.ps} := t.ps.finite_toSet
  choose y hy using fun q : {q // q ∈ t.ps} =>
    p.notch h.voice h.top h.clear.self q.1 (h.cuts q.1 q.2) (h.clear.of_mem q.2)
  refine exists_seal_cokernel p.mirror y hy h.good.rep h.epi fun i => ?_
  exact projector l.rdr (l.posn i) _ (h.project i)

def high (h : l.High t D) : Seal F (l.sec t D) :=
  (p.cover h).choose

lemma release (h : l.High t D) : (p.bed h).OK (p.high h) (l.drop t D) :=
  (p.cover h).choose_spec

lemma up (h : l.High t D) {E} (k : l.High t E) (e : D ≤ E) :
    (p.high h).OK (p.high k) (l.up t e) := by
  apply (p.release h).epi p.mirror h.epi
  rw [l.drop_up]
  exact (p.lift h.voice h.top _ k.top _ _).comp (p.release k)

lemma ok_of_release (h : l.High t D) {X : Samples J C} {x : Seal F X}
    {f : l.sec t D ⟶ X} (hf : (p.bed h).OK x (l.drop t D ≫ f)) :
    (p.high h).OK x f :=
  (p.release h).epi p.mirror h.epi hf

lemma ok_descend (h : l.High t D) {t' : Tray d} {E} (k : l.High t' E)
    {f : l.sec t D ⟶ l.sec t' E} {g : l.sheet t.w D ⟶ l.sheet t'.w E}
    (hg : (p.bed h).OK (p.bed k) g)
    (hf : l.drop t D ≫ f = g ≫ l.drop t' E) :
    (p.high h).OK (p.high k) f :=
  p.ok_of_release h ((hg.comp (p.release k)).of_eq hf.symm)

lemma ok_projection {w ps qs} (h : l.High ⟨w, ps⟩ D) {E} (k : l.High ⟨w, qs⟩ E)
    (e : D ≤ E) {f : l.sec ⟨w, ps⟩ D ⟶ l.sec ⟨w, qs⟩ E}
    (hf : l.drop _ _ ≫ f = l.lift w e ≫ l.drop ⟨w, qs⟩ E) :
    (p.high h).OK (p.high k) f :=
  p.ok_descend h k (p.lift h.voice h.top _ k.top _ e) hf

end Press
end Line
end BSD.P4.Motion

end

/-!
## The extension from high to low concentrated slots

A recovered finite diagram by projection on charts. No assumption that
the low sections have themselves already been obtained by a regular
quotient of lifted sections.
-/

@[expose] public noncomputable section

open _root_.CategoryTheory CategoryTheory Limits
open BSD.P2 BSD.SharedCat

namespace BSD.P4.Motion.Line

open scoped Entries

variable {d : Type} [Fintype d] [LinearOrder d]
variable {J : Type} {P C : Type*} [Category.{0} P] [Category.{0} C]
  [Preadditive P] [Preadditive C]

variable (l : Line d J P C)

abbrev bump (c : Chart d) (s : ℝ) := l.rays.bump c s

lemma le_bump (D : TT d) (c : Chart d) {s : ℝ} (hs : 0 ≤ s) : D ≤ D + l.bump c s :=
  le_add_of_nonneg_right (map_nonneg _ hs)

def bDiag (D : TT d) {s : ℝ} (hs : 0 ≤ s) : Chart d ⥤ TT d :=
  Monotone.functor (f := fun c => D + l.bump c s)
    (fun _ _ h => add_le_add_right (l.rays.bump_mono h hs) D)

variable {l} {t t' : Tray d} {D E : TT d}

lemma Nice.pullbacks (h : l.Nice t) (i : J) :
    l.rays.Pullbacks (l.secs t ⋙ Pi.eval (fun _ : J => Obj C) i) := by
  have p := (l.pm (h.reg i)).toIsWeak.pullbacks
  exact (p.map l.rdr).precomp ((l.scale i).rays.trans (LegTwist.constMap_rays _))

lemma Nice.recovers (h : l.Nice t) (D) {s : ℝ} (hs : 0 ≤ s) :
    Recovers (l.bDiag D hs ⋙ l.secs t) (fun c => l.up t (l.le_bump D c hs)) := by
  apply Motion.recovers _ _ (fun _ _ e => ((l.secs t).map_comp
    (homOfLE (l.le_bump D _ hs)) ((l.bDiag D hs).map e)).symm)
  intro i
  exact (h.pullbacks i).isLimit_bump D ⟨s, hs⟩

open Filter

variable {M : Type*} [Category* M] [Preadditive M] [HasFiniteBiproducts M]
  {F : M ⥤ Samples J C}

namespace Press

variable (p : Press l F)

theorem develops (h : l.Good t D) :
    ∃ x, ∀ᶠ s in atTop, ∀ (hs : 0 ≤ s) c (k : l.High t (D + l.bump c s)),
      Seal.OK x (p.high k) (l.up t (l.le_bump D c hs)) := by
  obtain ⟨s, hs, H⟩ := ((eventually_ge_atTop 0).and (h.toNice.eventually_high h.top)).exists
  obtain ⟨x, hx⟩ := (h.toNice.recovers D hs).seal p.mirror (fun c => p.high (H c))
    (fun _ _ e => p.up _ _ ((l.bDiag D hs).map e).le) h.rep
  refine ⟨x, (eventually_ge_atTop s).mono fun s' g g' c k => ?_⟩
  exact ((hx c).comp (p.up (H c) k
    (add_le_add le_rfl ((l.rays.bump c).monotone' g)))).of_eq ((l.secs t).map_comp ..).symm

def «seal» (h : l.Good t D) : Seal F (l.sec t D) :=
  (p.develops h).choose

lemma goes (h : l.Good t D) :
    ∀ᶠ s in atTop, ∀ (hs : 0 ≤ s) c (k : l.High t (D + l.bump c s)),
      (p.seal h).OK (p.high k) (l.up t (l.le_bump D c hs)) :=
  (p.develops h).choose_spec

lemma of_bump {X} {x : Seal F X} (h : l.Good t D) {f : X ⟶ l.sec t D}
    (hf : ∀ᶠ s in atTop, ∀ (hs : 0 ≤ s) c (k : l.High t (D + l.bump c s)),
      x.OK (p.high k) (f ≫ l.up t (l.le_bump D c hs))) :
    x.OK (p.seal h) f := by
  obtain ⟨s, hs, H, hup, hf⟩ := ((eventually_ge_atTop 0).and (
    (h.toNice.eventually_high h.top).and ((p.goes h).and hf))).exists
  exact JointMono.cancel p.mirror (fun c => p.high (H c))
    (h.toNice.recovers D hs).2.1 (fun c => hup hs c _) (fun c => hf hs c _)

lemma to_seal (h : l.High t D) : (p.high h).OK (p.seal h.good) (𝟙 _) := by
  apply p.of_bump h.good
  exact Eventually.of_forall fun _ _ _ k =>
    (p.up h k _).of_eq (Category.id_comp _).symm

lemma to_high (h : l.High t D) : (p.seal h.good).OK (p.high h) (𝟙 _) :=
  (p.to_seal h).inv p.mirror.toScene (e := Iso.refl _)

lemma glide (h : l.Good t D) (h' : l.Good t' E)
    {f : l.sec t D ⟶ l.sec t' E}
    (hf : ∀ᶠ s in atTop, ∀ (hs : 0 ≤ s) c
      (k : l.High t (D + l.bump c s)) (k' : l.High t' (E + l.bump c s)),
      ∃ g, (p.high k).OK (p.high k') g ∧
        f ≫ l.up t' (l.le_bump E c hs) = l.up t (l.le_bump D c hs) ≫ g) :
    (p.seal h).OK (p.seal h') f := by
  apply p.of_bump h'
  filter_upwards [hf, p.goes h, h.toNice.eventually_high h.top] with s hf hup H hs c k'
  obtain ⟨g, hg, e⟩ := hf hs c (H c) k'
  rw [e]
  exact (hup hs c _).comp hg

lemma up_seal (h : l.Good t D) (k : l.Good t E) (e : D ≤ E) :
    (p.seal h).OK (p.seal k) (l.up t e) := by
  apply p.glide h k
  exact Eventually.of_forall fun _ _ _ a b =>
    ⟨_, p.up a b (add_le_add e le_rfl),
      by simp only [Line.up, ← Functor.map_comp]; rfl⟩

end Press

/-! ### Saturated family operations -/

variable (l)

structure Bus (t t' : Tray d) where
  fee : J → Local d
  sat : ∀ i, Sat (l.slot i t) (l.slot i t') (fee i)

variable {l}

namespace Bus

variable (f : l.Bus t t')

def Paid (D E : TT d) : Prop :=
  ∀ i, l.posn i D + f.fee i ≤ l.posn i E

@[instance_reducible]
def read (h : f.Paid D E) : l.sec t D ⟶ l.sec t' E :=
  fun i => l.rdr.map ((f.sat i).Γ.app _ _ (h i))

variable {f}

lemma Paid.add (h : f.Paid D E) (w) : f.Paid (D + w) (E + w) := by
  intro i
  rw [TMap.add, TMap.add, add_right_comm]
  exact add_le_add_left (h i) _

lemma Paid.trans (h : f.Paid D E) {Z} (k : E ≤ Z) : f.Paid D Z :=
  fun i => (h i).trans ((l.posn i).monotone k)

lemma goes (h : f.Paid D E) {A B} (k : f.Paid A B) (a : D ≤ A) (b : E ≤ B) :
    f.read h ≫ l.up t' b = l.up t a ≫ f.read k := by
  funext i
  change l.rdr.map _ ≫ l.rdr.map _ = l.rdr.map _ ≫ l.rdr.map _
  rw [← Functor.map_comp, ← Functor.map_comp, Sat.post, Sat.pre]

lemma post (h : f.Paid D E) {Z} (k : E ≤ Z) :
    f.read h ≫ l.up t' k = f.read (h.trans k) := by
  funext i
  change l.rdr.map _ ≫ l.rdr.map _ = l.rdr.map _
  rw [← Functor.map_comp, Sat.post]

end Bus

namespace Press

variable {p : Press l F}
variable {f : l.Bus t t'} {hp : f.Paid D E}

/-- The bump-portability test for a saturated arrow at fixed endpoints. -/
def Safe (p : Press l F) (hp : f.Paid D E) :=
  ∀ᶠ s in atTop, ∀ c
    (h : l.High t (D + l.bump c s)) (k : l.High t' (E + l.bump c s)),
    (p.high h).OK (p.high k) (f.read (hp.add _))

lemma Safe.ok (hf : p.Safe hp) (h : l.Good t D) (k : l.Good t' E) :
    (p.seal h).OK (p.seal k) (f.read hp) := by
  apply p.glide h k
  filter_upwards [hf] with s hs _ c a b
  exact ⟨_, hs c a b, Bus.goes _ _ _ _⟩

def Clears (l : Line d J P C) (t : Tray d) {E Z : TT d} (k : E ≤ Z) :=
  ∀ i (U), Mono ((l.slot i t).map
    (homOfLE (add_le_add_left ((l.posn i).monotone k) U)))

lemma Clears.mono {E Z} {k : E ≤ Z} (h : Clears l t k) (i) (w) :
    Mono ((l.up t (add_le_add_left k w)) i) := by
  have : Mono ((l.slot i t).map
      (homOfLE ((l.posn i).monotone (add_le_add_left k w)))) := by
    have hh := (l.posn i).monotone (add_le_add_left k w)
    change Mono ((l.slot i t).map (homOfLE hh))
    revert hh
    rw [TMap.add, TMap.add]
    exact fun _ => h i _
  exact l.rdr.map_mono ((sections d _).map ((l.slot i t).map
    (homOfLE ((l.posn i).monotone (add_le_add_left k w)))))

lemma Safe.cancel {Z} (n : l.Nice t') (z : l.Top Z) {k : E ≤ Z}
    (hf : p.Safe (hp.trans k)) (m : Clears l t' k) : p.Safe hp := by
  unfold Safe at *
  filter_upwards [hf, n.eventually_high z] with s hf hz c a b
  apply (p.up b (hz c) (add_le_add_left k _)).mono p.mirror (fun i => m.mono i _)
  rw [Bus.post]
  exact hf c _ _

end Press

variable {w v : Wrd d} {ps qs us vs : List (Cut (TT d))}

/-- Along a change of cuts, same word. -/
structure Transfer (l : Line d J P C) (w : Wrd d) (ps qs : List (Cut (TT d))) where
  map : ∀ i, l.slot i ⟨w, ps⟩ ⟶ l.slot i ⟨w, qs⟩
  comm : ∀ i, QSlot.π _ _ ≫ map i = QSlot.π (l.ambient i w) (l.cuts i qs)

@[instance_reducible]
def Transfer.read (g : Transfer l w ps qs) (D) :
    l.sec ⟨w, ps⟩ D ⟶ l.sec ⟨w, qs⟩ D :=
  fun i => l.rdr.map ((Γmap (g.map i)).app _)

lemma Transfer.read_comm (g : Transfer l w ps qs) (D) :
    l.drop ⟨w, ps⟩ D ≫ g.read D = l.drop ⟨w, qs⟩ D := by
  funext i
  change l.rdr.map _ ≫ l.rdr.map _ = l.rdr.map _
  rw [← Functor.map_comp, ← NatTrans.comp_app, ← Γmap_comp, g.comm]

lemma Transfer.ok (g : Transfer l w ps qs) (p : Press l F)
    (h : l.High ⟨w, ps⟩ D) (k : l.High ⟨w, qs⟩ D) :
    (p.high h).OK (p.high k) (g.read D) :=
  p.ok_of_release h ((p.release k).of_eq (g.read_comm D).symm)

/-- The arrow factors on precomposing from the ambient, via simpler slots.
Typical case: `g` has *one* cut for both source and target, an edge.
Example: a root-switch on a star, by transport on that edge and then
passing to the target slot. -/
def Bus.Routes (f : Bus l ⟨w, ps⟩ ⟨v, qs⟩)
    (g : Bus l ⟨w, us⟩ ⟨v, vs⟩) (τ : Transfer l v vs qs) :=
  ∀ i X Y hf hg,
    (QSlot.π _ _).app X ≫ (f.sat i).app X Y hf =
    (QSlot.π (l.ambient i w) _).app X ≫ (g.sat i).app X Y hg ≫ (τ.map i).app Y

namespace Bus

variable {f : Bus l ⟨w, ps⟩ ⟨v, qs⟩}
    {g : Bus l ⟨w, us⟩ ⟨v, vs⟩} {τ : Transfer l v vs qs}

lemma Routes.eq (r : f.Routes g τ) (hf : f.Paid D E) (hg : g.Paid D E) :
    l.drop ⟨w, ps⟩ D ≫ f.read hf =
      l.drop ⟨w, us⟩ D ≫ g.read hg ≫ τ.read E := by
  funext i
  change l.rdr.map _ ≫ l.rdr.map _ = l.rdr.map _ ≫ l.rdr.map _ ≫ l.rdr.map _
  simp only [← Functor.map_comp]

  have e := congrArg (sections d _).map (r i _ _ (hf i) (hg i))
  simp only [Functor.map_comp] at e
  exact congrArg l.rdr.map e

lemma Routes.safe {p : Press l F} (r : f.Routes g τ)
    (x : l.Nice ⟨w, us⟩) (y : l.Nice ⟨v, vs⟩)
    (d : l.Top D) (e : l.Top E)
    {hg : g.Paid D E} (h : p.Safe hg) (hf : f.Paid D E) :
    p.Safe hf := by
  unfold Press.Safe at *
  filter_upwards [x.eventually_high d, y.eventually_high e, h] with s k k' h c a b
  exact p.ok_of_release a (((p.release (k c)).comp
    ((h c _ _).comp (τ.ok p (k' c) b))).of_eq (r.eq _ _).symm)

end Bus

end BSD.P4.Motion.Line

end
end OAI.NumberTheory.BirchSwinnertonDyer
