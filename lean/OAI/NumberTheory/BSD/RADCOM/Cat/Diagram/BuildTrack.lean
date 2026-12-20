module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Diagram.BuildRaw
public import OAI.NumberTheory.BSD.RADCOM.Cat.Builder.RawAPI

/-!
# Building the sheet of diagrams: tracing arrows
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.DiagramBuilder

open Table Ob Arr
variable {C : Sheet} {N : Net}

@[instance_reducible] def cat (C : Sheet) (N : Net) := (raw C N).sheet
def ob (X : D C N) : (cat C N).Ob := X
def lab (X : (cat C N).Ob) : D C N := X
def obj (X : (cat C N).Ob) := (lab X).val.obj


variable {X Y Z : (cat C N).Ob} {a b : (cat C N).Arr} {f g : N.V → C.Arr}


/-- Coordinates of a cut, at one object. -/
def cuts (X : (cat C N).Ob) (U : (cat C N).Cut) : N.V → C.Cut :=
  (show ∃ V, Good ((raw C N).piece (lab X) U) V from (raw C N).piece_good ..).choose

lemma good_cuts (X : (cat C N).Ob) (U : (cat C N).Cut) :
    Good ((raw C N).piece (lab X) U) (cuts X U) :=
  (show ∃ V, Good ((raw C N).piece (lab X) U) V from (raw C N).piece_good ..).choose_spec

lemma cut_cuts (X : (cat C N).Ob) (U) : (lab X).val.IsCut (cuts X U) :=
  (good_cuts X U).cut

lemma cuts_ext {U V : (cat C N).Cut} (hu : U ≤ X.full) (hv : V ≤ X.full)
    (e : cuts X U = cuts X V) : U = V := by
  refine ((raw C N).cut_piece_of_le (A := lab X) hu).symm.trans
    (Eq.trans ((raw C N).cut_congr ?_) ((raw C N).cut_piece_of_le (A := lab X) hv))
  exact (good_cuts X U).inj (e.symm ▸ good_cuts X V)

lemma cuts_bot (X : (cat C N).Ob) : cuts X ⊥ = fun _ => ⊥ := by
  apply (good_cuts X ⊥).unique
  rw [(raw C N).piece_bot]
  exact Good.bot _

lemma cuts_full (X : (cat C N).Ob) : cuts X X.full = fun i => (obj X i).full := by
  apply (good_cuts X X.full).unique
  rw [show (raw C N).piece (lab X) X.full = ⊤ from (raw C N).piece_full (lab X)]
  exact Good.top _

structure Track (a : (cat C N).Arr) (X Y : (cat C N).Ob) (f : N.V → C.Arr) : Prop where
  on : a :ₒ X ⟶ Y
  wire : Wire ((raw C N).hom (lab X) (lab Y) a) f

def arr (X Y : (cat C N).Ob) (h : (lab X).val.IsHom (lab Y).val f) : (cat C N).Arr :=
  (raw C N).wireArr (encode h) ⟨_, wire_encode h⟩

lemma track_arr (h : (lab X).val.IsHom (lab Y).val f) :
    Track (arr X Y h) X Y f where
  on := ⟨rfl,rfl⟩
  wire := by
    unfold arr Builder.Raw.wireArr
    rw [(raw C N).hom_arrow]
    exact wire_encode h

namespace Track

variable (ha : Track a X Y f)

lemma via {u : E (lab X) →+ E (lab Y)} (hu : (raw C N).Admits u)
    (w : Wire u f) : Track ((raw C N).arrow u hu) X Y f where
  on := ⟨rfl,rfl⟩
  wire := by rw [(raw C N).hom_arrow]; exact w

lemma id (X : (cat C N).Ob) :
    Track X.id X X fun i => (obj X i).id :=
  via ((raw C N).admits_id (lab X)) (Wire.id _)

lemma fst (X Y : (cat C N).Ob) :
    Track (X.fst Y) (X ⊞ Y) X fun i => (obj X i).fst (obj Y i) :=
  via ((raw C N).admits_wire ((raw C N).fst_wire (lab X) (lab Y)))
    ⟨(lab X).property.isHom_fst (lab Y).property, fun _ _ => rfl⟩

lemma snd (X Y : (cat C N).Ob) :
    Track (X.snd Y) (X ⊞ Y) Y fun i => (obj X i).snd (obj Y i) :=
  via ((raw C N).admits_wire ((raw C N).snd_wire (lab X) (lab Y)))
    ⟨(lab X).property.isHom_snd (lab Y).property, fun _ _ => rfl⟩

include ha

lemma hom : (lab X).val.IsHom (lab Y).val f := ha.wire.hom

lemma typed (i) : f i :ₒ obj X i ⟶ obj Y i := ha.hom.on i

lemma eq : a = (raw C N).arrow _ ((raw C N).admits_hom (lab X) (lab Y) a) :=
  ((raw C N).arrow_hom_of_on ha.on).symm

lemma add (hb : Track b X Y g) : Track (a + b) X Y (fun i => f i + g i) := by
  rw [ha.eq, hb.eq, ← (raw C N).arrow_add]
  exact via _ (ha.wire.add hb.wire)

lemma comp (hb : Track b Z X g) : Track (a ⊚ b) Z Y (fun i => f i ⊚ g i) := by
  rw [ha.eq, hb.eq, ← (raw C N).arrow_comp]
  exact via _ (ha.wire.comp hb.wire)

lemma unique (hb : Track a X Y g) : f = g := by
  funext i
  apply (ha.typed i).ext (hb.typed i)
  intro z hz
  obtain ⟨x,rfl⟩ := lift (X := lab X) i hz
  rw [← ha.wire.eq, ← hb.wire.eq]

lemma inj (hb : Track b X Y f) : a = b := by
  rw [ha.eq, hb.eq]
  apply (raw C N).arrow_congr
  exact AddMonoidHom.ext fun x => funext fun i => Subtype.ext
    ((ha.wire.eq x i).trans (hb.wire.eq x i).symm)

lemma cuts_map (U) : cuts Y (a.map U) = fun i => (f i).map (cuts X U i) := by
  apply (good_cuts _ _).unique
  rw [(raw C N).piece_map (A := lab X) (B := lab Y) ha.on]
  exact (good_cuts _ _).map ha.wire

lemma cuts_comap (U) : cuts X (a.comap U) = fun i => (f i).comap (cuts Y U i) := by
  apply (good_cuts _ _).unique
  rw [(raw C N).piece_comap (A := lab X) (B := lab Y) ha.on]
  exact (good_cuts _ _).comap ha.wire

lemma cuts_im : cuts Y a.im = fun i => (f i).im := by
  simp only [im, ha.cuts_map, ha.on.src, cuts_full, fun i => (ha.typed i).src]

lemma cuts_ker : cuts X a.ker = fun i => (f i).ker := by
  simp only [ker, ha.cuts_comap, cuts_bot]

lemma mono_iff : a.Mono ↔ ∀ i, (f i).Mono := by
  have := ha.on
  calc
    _ ↔ cuts X a.ker = cuts X ⊥ := ⟨fun h => congrArg (cuts X) h,
      cuts_ext (by wt) bot_le⟩
    _ ↔ _ := by rw [ha.cuts_ker, cuts_bot]; exact funext_iff

lemma epi_iff : a.Epi ↔ ∀ i, (f i).Epi := by
  have := ha.on
  simp only [Epi, ha.on.tgt, fun i => (ha.typed i).tgt]
  calc
    _ ↔ cuts Y a.im = cuts Y Y.full := ⟨fun h => congrArg (cuts Y) h,
      cuts_ext (by wt) le_rfl⟩
    _ ↔ _ := by rw [ha.cuts_im, cuts_full]; exact funext_iff

lemma iso_iff : a.Iso ↔ ∀ i, (f i).Iso := by
  simp only [Iso, ha.mono_iff, ha.epi_iff, forall_and]

end Track

end OAI.NumberTheory.BSD.RADCOM.Sheet.DiagramBuilder
