module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wake.Cross
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wake.Emblem
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sharp.Nominal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wake.Region
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wake.Arch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Graph.Propagation
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Canvas.Swatch.Criterion
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.StdD.Tower

/-!
# Arithmetic-complex side of the zigzag; conclusion of comparison
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Category _root_.HomologicalComplex HomologicalComplex

namespace BSD.P4.Wake

/-!
## Connect arithmetic computation to recurrence
-/

section

open Graph Canvas SharedCat Rect Shore Sharp P3.Vol Roc

variable (B : Basin) {p : Site} {M : Type} (W : Swatch p M)

/-- Extend Q → Ind Q. -/
abbrev rise := Tunnel.std (C := B.seabed) Ind.yoneda

abbrev trail (fl : Flooring p.cfg) := (nominal B W).sketch (fl := fl)

abbrev AR (fl : Flooring p.cfg) (s : Set ℝ) [Fintype M] : Emblem M (PIP.const.obj (fuel B)) :=
  banner (trail B W fl) s

abbrev light [Fintype M] (A : Emblem M (PIP.const.obj (fuel B))) : Emblem M (fire B) :=
  (A.push (rise B).pip).via ((rise B).basePIP.app _).symm

open scoped TopWeight

def glazeIso : B.ash B.thermal ≅ adeles B ⋙ Ind.yoneda :=
  Functor.isoWhiskerLeft (Log.Raw.baseChange B.R.W.aqΛ)
    (B.R.W.evalJΛCoreNatIso .H)

def verticalGlaze :
    ((nominal B W).ink.post (rise B).base) ⟶ (B.warm W).ink :=
  (standard B W).ink.whisker (glazeIso B).inv

private abbrev touch :=
  (Lat.evalJCoreIso (B.R.W.evalA.obj (Nest.wick B))).inv

private lemma touch_left :
    touch B = (verticalGlaze B W).app .base :=
  rfl

private lemma melt_touch : (melt B).hom = PIP.const.map (touch B) :=
  let I : B.swept ⥤ PIP B.swept := PIP.const
  let f := ((seedTunnel I).app (Nest.tune B Empty).oil).inv
  (f ≫= (tunnel I).map_id _).trans (comp_id _)

private lemma flare_melt :
    (flare B W).hom = (melt B).hom :=
  have w : B.seaWax B.thermal W = 𝟙 B.heatMark :=
    (congrArg Pro.const.map (B.wickToMint_id _)).trans (Pro.const.map_id _)
  ((melt B).hom ≫= w).trans (comp_id _)

-- Keep defeq costs down: the two mapped arrows visibly agree,
-- but their suppressed domain/codomain arguments involve
-- large defeqs across stages of the zigzag.
private lemma map_heq {C D : Type*} [Category* C] [Category* D]
    (F : C ⥤ D) {X Y U V : C} (f : X ⟶ Y) (g : U ⟶ V)
    (s : X = U) (t : Y = V) (h : f ≍ g) : F.map f ≍ F.map g := by
  subst s t
  cases eq_of_heq h
  rfl

lemma glaze_fuel :
    PIP.const.map ((verticalGlaze B W).app .base) = (flare B W).hom :=
  (eq_of_heq (map_heq PIP.const ((verticalGlaze B W).app .base) (touch B)
    rfl rfl (heq_of_eq (touch_left B W)).symm)).trans
    ((flare_melt B W).trans (melt_touch B)).symm

variable [Fintype M]

def glow :
    (light B (AR B W p.cfg.topWeight (Set.range B.axis))).Stroke (port B W) := by
  have : IsIso (verticalGlaze B W) :=
    View.isIso ((standard B W).ink.whisker (glazeIso B).inv) fun a => by
      rw [View.whisker_app]
      infer_instance
  exact goes_over ((nominal B W).restrict B.range_axis_subset) (B.warm W)
    (rise B) (verticalGlaze B W) (Clear.of_isIso _ (verticalGlaze B W)) (flare B W) (glaze_fuel B W)

end

/-!
## Before adjoining marks
-/

section

open Graph Canvas SharedCat Rect Shore Sharp

variable (B : Basin) {p : Site} {M : Type} (W : Swatch p M)

abbrev blank : Swatch p Empty :=
  ⟨W.Y,Empty.elim,W.main,W.unit,fun m => m.elim⟩

open StdD
variable [Fintype M] (fl : Flooring p.cfg) (S : Set ℝ)

lemma Emblem.iso_incl {C : Type*} [Category* C] [Abelian C] {L : C} [IsEmpty M]
    (X : Emblem M L) : IsIso X.incl := by
  refine @Hom.isIso_of_components _ _ _ _ _ _ _ _ ?_
  intro n
  rcases lt_trichotomy n 0 with h | rfl | h
  · exact ⟨0,(X.below n h.le).eq_of_src ..,(X.neg n h).eq_of_src ..⟩
  · exact ⟨0,(X.below 0 le_rfl).eq_of_src ..,X.labels.col_ext (isEmptyElim)⟩
  exact X.isIso_incl_f n h

/-- Arithmetic fiber before marks is the fiber for the empty list. -/
def vacant : (AR B W fl S).K ≅ (trail B (blank W) fl).chain S :=
  @asIso _ _ _ _ _ (AR B (blank W) fl S).iso_incl

@[reassoc]
lemma vacant_shrink {v : Set ℝ} (l : v ⊆ S) :
    (vacant B W fl S).hom ≫ (trail B (blank W) fl).shrink l =
      FaceBig.res _ l ≫ (vacant B W fl v).hom :=
  (trail B (blank W) fl).shrink_incl l

section
variable {p' : Cfg} {s : Set ℝ} {C : Type*} [Category* C] [Abelian C]
variable (X : Paint p' M s C) {fl' : Flooring p'}
variable {g : Flooring p'} (h : fl' ≤ g)

abbrev vmove (h : fl' ≤ g) :
    (banner (X.sketch (fl := fl')) S).K ⟶ (banner (X.sketch (fl := g)) S).K :=
  FaceBig.over (𝟭 _) (Set.Subset.refl _) (X.raise h).v

lemma vm_carries :
    (banner (X.sketch (fl := fl')) S).carries (banner (X.sketch (fl := g)) S) (vmove S X h) := by
  rw [Emblem.carries_iff]
  intro i
  let Y := X.sketch (fl := fl')
  change (𝟭 _).map (Y.slot i) ≫ (𝟭 _).map (Y.marked S).col ≫ _ = _
  erw [(X.raise h).column (Set.Subset.refl S),
    (X.raise h).pad_slot_assoc, X.raise_b, id_comp]
  rfl

end

variable {g : Flooring p.cfg} (h : fl ≤ g)

lemma vz : vmove S (nominal B W) h = vmove S (nominal B (blank W)) h :=
  congrArg (FaceBig.over _ _) (eq_of_heq ((nominal B W).raise_v_heq h _ rfl))

lemma vacant_raise :
    (vacant B W fl S).hom ≫ (nominal B (blank W)).raiseAt h S =
      vmove S (nominal B W) h ≫ (vacant (fl := g) B W S).hom := by
  rw [vz]
  exact ((nominal B (blank W)).raise h).chain_incl _

local notation "carry" => send (Tunnel.pip (rise B))
abbrev starPoint (i : M) :=
  (light B (AR B W fl S)).tap i ≫ homologyMap ((carry).map (vacant B W fl S).hom) 1

lemma via_preserves {C : Type*} [Category* C] [Abelian C]
    {L L' : C} {x y : Emblem M L} {f : x.K ⟶ y.K}
    (c : x.carries y f) (e : L' ≅ L) :
    (x.via e).carries (y.via e) f := by
  intro i
  erw [Emblem.via_tap_assoc, Emblem.via_tap, c i]

lemma flow {T : Set ℝ} (i : M)
    {r : (AR B W fl S).K ⟶ (AR (fl := g) B W T).K}
    (c : (AR B W fl S).carries (AR (fl := g) B W T) r)
    {s : (trail B (blank W) fl).chain S ⟶ (trail (fl := g) B (blank W)).chain T}
    (e : (vacant B W fl S).hom ≫ s = r ≫ (vacant (fl := g) B W T).hom) :
    starPoint B W fl S i ≫ homologyMap ((carry).map s) 1 =
      starPoint (fl := g) B W T i := by
  rw [starPoint, starPoint, assoc, ← homologyMap_comp, ← (carry).map_comp,
    e, (carry).map_comp, homologyMap_comp, ← assoc]
  exact via_preserves (push_carries c (rise B).pip) _ i =≫ _

/-- The arithmetic mark on a block, expressed in the empty-list complex
via the canonical `vacant` iso. -/
def spark (i : M) : Point (rise B) fl (nominal B (blank W)) (fire B) where
  x S := starPoint B W fl S i
  shrink l := flow B W fl _ i (banner_shrink l) (vacant_shrink B W fl _ l)

lemma spark_raise (i : M) :
    (spark B W fl i).x S ≫
        homologyMap ((carry).map ((nominal B (blank W)).raiseAt h S)) 1 =
      (spark (fl := g) B W i).x S :=
  flow B W fl S i (vm_carries S _ h) (vacant_raise B W fl S h)

end


section

open Graph Canvas SharedCat Rect Shore StdD Sharp
open scoped TopWeight

variable {B : Basin} {p : Site} {M : Type} [Fintype M] {W : Swatch p M}
variable {s : Soundings} {h : B.Bout W.Y s p.S} {k : Cargo W h}

/-- Our passage out of recurrence. -/
abbrev Walk (W : Swatch p M) (h : B.Bout W.Y s p.S) (k : Cargo W h) :=
  Overlay (redHot W h k) (light B (AR B W p.cfg.topWeight (Set.range B.axis)))

/-- The zigzag of strokes (positive complexes with markers), converted
to derived isomorphisms before and after augmenting. -/
def passage (t : Ticket W h) (k : Cargo W h) : Walk W h k :=
  (Overlay.ofStroke (toRed t k)).symm.trans
    ((Overlay.ofStroke (toPort t)).trans (Overlay.ofStroke (glow B W)).symm)

variable (e : Walk W h k)

attribute [local instance] comp_preservesFiniteLimits comp_preservesFiniteColimits

lemma flueFF (B : Basin) : BddFF (flue (rise B)) := indFF.comp pipFF

local notation "carry" => send (Tunnel.pip (rise B))
local notation "S₀" => Set.range B.axis

lemma sequence_infinite (B : Basin) : (Set.range B.axis).Infinite :=
  Set.infinite_range_of_injective B.axis.injective

def markedTop :
    Arch (rise B) p.cfg.topWeight (red W h k).plus (nominal B W) :=
  Arch.enlarge B.range_axis_subset (sequence_infinite B)
    (locD.mapIso ((red W h k).pushIso B.flue) ≪≫
    e.marked ≪≫
    (locD.mapIso ((AR B W p.cfg.topWeight S₀).pushIso (rise B).pip)).symm)
    inferInstance

def plainTop :
    Arch (rise B) p.cfg.topWeight (red W h k).K (nominal B (blank W)) :=
  Arch.enlarge B.range_axis_subset (sequence_infinite B)
    (e.plain ≪≫ locD.mapIso ((carry).mapIso (vacant B W p.cfg.topWeight S₀)))
    ((red W h k).K.isGE_of_ge 0 1 (by decide))

theorem top_arrives (i : M) :
    (spark B W p.cfg.topWeight i).arrives (plainTop e) ((redHot W h k).tap i) := by
  refine Point.spread _ _ B.range_axis_subset (sequence_infinite B) ?_
  rw [plainTop, Arch.enlarge_block, Iso.trans_hom, coh_comp, ← assoc]
  rw [Functor.mapIso_hom, coh_map]
  exact e.carries i =≫ _

def markedArch :=
  (markedTop e).descend p.cfg.bottomWeight_le B.model.infinite_axes

def plainArch :=
  (plainTop e).descend p.cfg.bottomWeight_le B.model.infinite_axes

theorem mark_arrives (i : M) :
    (spark (fl := p.cfg.bottomWeight) B W i).arrives (plainArch e) ((redHot W h k).tap i) :=
  Point.lower _ _ _ _ (top_arrives e i) B.model.infinite_axes (spark_raise B W _ _ _ i)

end


open Graph Canvas SharedCat StdD Sharp Shore Rect P3.Vol

attribute [local instance] Abelian.hasFiniteBiproducts
attribute [local instance] comp_preservesFiniteLimits comp_preservesFiniteColimits

variable {B : Basin} {p : Site} {M : Type} [Fintype M] {W : Swatch p M}
variable {s : Soundings} {h : B.Bout W.Y s p.S} {k : Cargo W h}
variable (e : Walk W h k)

def start (B : Basin) (n : ℤ) :=
  (Finset.range ((max 1 n + 3).toNat)).map B.axis

lemma start_subset (B : Basin) (n : ℤ) :
    ↑(start B n) ⊆ B.model.axes := by
  intro _ h
  obtain ⟨_,_,rfl⟩ := Finset.mem_map.mp (show _ ∈ start B n from h)
  exact B.live _

lemma start_big (B : Basin) (n : ℤ) :
    max 1 n + 3 ≤ (start B n).card := by
  rw [start, Finset.card_map, Finset.card_range]; omega

def toMatrix (A : B.toContext.District) (n : ℤ) :
    (red W h k).plus.homology n ≅ (W.system B).hw B.R.stock A n :=
  (markedTop e).compare (flueFF B) p.cfg.bottomWeight_le (aboardDistrict W A)
    (nominal_cofaces (fl := p.cfg.topWeight) W) (start_subset B n) (start_big B n)

/-- The local good-mark hypothesis of global ascent. -/
def localGood (ℓ : Nat.Primes) (k : Cargo W h) :=
  ((send (QForm.realizeFunctor B.R.sat (.finite ℓ))).obj (red W h k).plus).Acyclic

def clear (B : Basin) (W : Swatch p M) (A : B.toContext.District) : Prop :=
  ∀ n, IsZero ((W.system B).hw B.R.stock A n)

include e

private lemma generic {ℓ : Nat.Primes} (g : localGood ℓ k) (A : B.toContext.District) (n : ℤ) :
    QForm.rank ((W.system B).hw B.R.stock A n) = 0 := by
  apply (QForm.rank_eq_zero_realize _ (.finite ℓ)).mpr
  let F := QForm.realizeFunctor B.R.sat (.finite ℓ)
  exact (g n).isZero_homology.of_iso
    ((red W h k).plus.mapHomologyIso F n ≪≫ F.mapIso (toMatrix e A n)).symm

/-- Fullness test on recurrence ↔ zero on matrices-B. -/
lemma full_iff (A : B.toContext.District) :
    (red W h k).plus.Acyclic ↔ clear B W A := by
  refine forall_congr' fun i => (exactAt_iff_isZero_homology ..).trans ?_
  exact ⟨(·.of_iso (toMatrix e A i).symm), (·.of_iso (toMatrix e A i))⟩

theorem full {ℓ : Nat.Primes} (g : localGood ℓ k) :
    (red W h k).plus.Acyclic ∧ TrueMarks B W := by
  obtain ⟨v, _, hv, hv'⟩ :=
    (Set.infinite_univ (α := B.toContext.Supply)).exists_subset_countable_infinite
  let A : B.toContext.District := ⟨v,hv,hv'⟩
  have z := W.criterion B ⟨A, generic e g A⟩ (B.path W) A
  exact ⟨(full_iff e A).mpr z, matrix_zero W A z⟩

omit e

lemma music (k : Cargo W h) :
    (k.lyric (Nest.tune B M)).Sonorous ↔ (red W h k).plus.Acyclic :=
  (k.sonorous_iff _).trans (good_marks k _)

lemma localGood_iff (k : Cargo W h) (ℓ : Nat.Primes) (f) :
    (((k.lyric (Nest.tune B M)).send (Lat.realizeFunctor B.R.sat (.finite ℓ)) f).Heard)
      ↔ localGood ℓ k := by
  let F := QForm.realizeFunctor B.R.sat (.finite ℓ)
  let z := (Nest.tune B M).rack.image (rational B.R.sat)
  exact (k.hear (Nest.tune B M) (.finite ℓ) f).trans
    (score_acyclic z (k.lead_cycle (Nest.tune B M)) F k.d_zero)

variable {Y : Primary} {Q : Quorum B Y M} {h : Q.Call s p.S} (k : h.Load)

theorem local_global (a b c) (ℓ : Nat.Primes) (g : (k.whistle ℓ).Heard) :
    k.verse.Sonorous ∧ TrueMarks B (⟨Y,Q.ms,a,b,c⟩ : Swatch p M) := by
  let W : Swatch p M := ⟨Y,Q.ms,a,b,c⟩
  let K : Cargo W h.toBout := k
  obtain ⟨t⟩ := has_ticket W h.toBout
  obtain ⟨x,y⟩ := full (passage t K) ((localGood_iff K ℓ (Q.pitch ℓ)).mp g)
  exact ⟨(music K).mpr x, y⟩

theorem sonorous_impl {S : Finset Nat.Primes} {h : Q.Call s S}
    (k : h.Load) (ℓ : Nat.Primes) (g : (k.whistle ℓ).Heard) : k.verse.Sonorous :=
  let W := Swatch.create Y Q.ms S h.guard h.entry h.entries
  (local_global (p := Swatch.site Y Q.ms S h.guard) (h := h) k W.main W.unit W.extra ℓ g).1

end BSD.P4.Wake

end OAI.NumberTheory.BirchSwinnertonDyer
