module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Diagram.Basic
public import OAI.NumberTheory.BSD.RADCOM.Cat.Builder.Raw

/-!
# Building the sheet of diagrams: raw data
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.DiagramBuilder

open Table Ob Arr
variable {C : Sheet} {N : Net}

abbrev D (C : Sheet) (N : Net) := {X : C.Table N // X.Valid}

variable {X Y : D C N} {f : N.V → C.Arr} {U : N.V → C.Cut}

def plus (X Y : D C N) : D C N :=
  ⟨X.val ⊞ Y.val, X.property.plus Y.property⟩

def empty (C : Sheet) (N : Net) : D C N :=
  ⟨0, fun _ => ⟨rfl,rfl⟩⟩

abbrev E (X : D C N) := ∀ i, (X.val.obj i).full.sg

lemma emem (x : E X) (i) : (x i).val ∈ (X.val.obj i).full := (x i).property

lemma lift (i) {z} (hz : z ∈ (X.val.obj i).full) :
    ∃ x : E X, (x i).val = z := by
  classical
  exact ⟨Function.update 0 i ⟨z, hz⟩, by simp⟩

def pair (X Y : D C N) : E X × E Y ≃+ E (plus X Y) where
  toFun z i := ⟨(X.val.obj i).zip (Y.val.obj i) (z.1 i).val (z.2 i).val,
    zip_mem (X.val.obj i) (Y.val.obj i) _ _⟩
  invFun p :=
    (fun i => ⟨(X.val.obj i).fst (Y.val.obj i) (p i).val, fst_mem ..⟩,
     fun i => ⟨(X.val.obj i).snd (Y.val.obj i) (p i).val, snd_mem ..⟩)
  left_inv z := by
    apply Prod.ext
    · funext i; apply Subtype.ext
      dsimp
      rw [fst_zip, id_apply (emem ..)]
    · funext i; apply Subtype.ext
      dsimp
      rw [snd_zip, id_apply (emem ..)]
  right_inv p := by
    funext i; apply Subtype.ext
    exact unzip (emem p i)
  map_add' z z' := by
    funext i; apply Subtype.ext
    exact zip_add _ _ (z.1 i).val (z'.1 i).val (z.2 i).val (z'.2 i).val

structure Wire (g : E X →+ E Y) (f : N.V → C.Arr) : Prop where
  hom : X.val.IsHom Y.val f
  eq (x : E X) (i) : (g x i).val = f i (x i).val

structure Good (S : AddSubgroup (E X)) (U : N.V → C.Cut) : Prop where
  cut : X.val.IsCut U
  mem (x : E X) : x ∈ S ↔ ∀ i, (x i).val ∈ U i

def encode (h : X.val.IsHom Y.val f) : E X →+ E Y where
  toFun x i := ⟨f i (x i).val, by
    change _ ∈ (Y.val.obj i).full
    have := h.on i
    wt⟩
  map_zero' := funext fun i => Subtype.ext (map_zero (f i).run)
  map_add' _ _ := funext fun i => Subtype.ext (map_add (f i).run ..)

lemma wire_encode (h : X.val.IsHom Y.val f) : Wire (encode h) f := ⟨h, fun _ _ => rfl⟩

lemma Wire.id (X : D C N) :
    Wire (AddMonoidHom.id (E X)) (fun i => (X.val.obj i).id) where
  hom := X.property.isHom_id
  eq x i := (id_apply (emem x i)).symm

lemma Wire.comp {Z : D C N} {a : E Y →+ E Z} {b : E X →+ E Y} {g}
    (ha : Wire a f) (hb : Wire b g) : Wire (a.comp b) (fun i => f i ⊚ g i) where
  hom := ha.hom.comp hb.hom
  eq x i := by rw [AddMonoidHom.comp_apply, ha.eq, hb.eq, comp_apply]

lemma Wire.add {a b : E X →+ E Y} {g} (ha : Wire a f) (hb : Wire b g) :
    Wire (a + b) (fun i => f i + g i) where
  hom := ha.hom.add hb.hom
  eq x i := by rw [add_apply (ha.hom.par hb.hom i), ← ha.eq, ← hb.eq]; rfl

def wires (X Y : D C N) : AddSubgroup (E X →+ E Y) where
  carrier := {g | ∃ f, Wire g f}
  zero_mem' := ⟨_, X.property.isHom_zero Y.property, fun _ _ => rfl⟩
  add_mem' := by rintro _ _ ⟨_, ha⟩ ⟨_, hb⟩; exact ⟨_, ha.add hb⟩
  neg_mem' := by
    rintro a ⟨f, h⟩
    exact ⟨_, h.hom.neg, fun x i => congrArg Neg.neg (h.eq x i)⟩

namespace Good

variable {S : AddSubgroup (E X)} {T : AddSubgroup (E Y)} {g : E X →+ E Y}

lemma top (X : D C N) : Good (⊤ : AddSubgroup (E X)) (fun i => (X.val.obj i).full) where
  cut := X.property.isCut_full
  mem x := ⟨fun _ => emem x, fun _ => trivial⟩

lemma bot (X : D C N) : Good (⊥ : AddSubgroup (E X)) (fun _ => ⊥) where
  cut := isCut_bot _
  mem x := by
    rw [AddSubgroup.mem_bot]
    constructor
    · rintro rfl i; exact Cut.zero_mem _
    · intro h; exact funext fun i => Subtype.ext (Cut.mem_bot.mp (h i))

lemma map (h : Good S U) (w : Wire g f) :
    Good (S.map g) (fun i => (f i).map (U i)) where
  cut := h.cut.map w.hom
  mem x := by
    constructor
    · rintro ⟨y, hy, rfl⟩ i
      exact ⟨_, (h.mem _).mp hy i, (w.eq y i).symm⟩
    · intro hx
      change ∀ i, ∃ z ∈ U i, f i z = (x i).val at hx
      choose y hy ey using hx
      exact ⟨fun i => ⟨y i, h.cut.le i (hy i)⟩, (h.mem _).mpr hy,
        funext fun i => Subtype.ext ((w.eq _ i).trans (ey i))⟩

lemma comap (h : Good T U) (w : Wire g f) :
    Good (T.comap g) (fun i => (f i).comap (U i)) where
  cut := h.cut.comap w.hom X.property
  mem x := by
    have hm i : (x i).val ∈ (f i).src.full := (w.hom.on i).src.symm ▸ emem x i
    simp [h.mem, w.eq, mem_comap, hm]

lemma proj_mem (h : Good S U) (i z) :
    z ∈ U i ↔ ∃ x ∈ S, (x i).val = z := by
  classical
  constructor
  · intro hz
    refine ⟨Function.update 0 i ⟨z, h.cut.le i hz⟩, (h.mem _).mpr fun j => ?_, by simp⟩
    by_cases e : j = i
    · subst j; simpa
    · simp [Function.update_of_ne e]
  · rintro ⟨x,hx,rfl⟩; exact (h.mem x).mp hx i

lemma unique {V} (h : Good S U) (k : Good S V) : U = V :=
  funext fun i => Cut.ext fun z => (h.proj_mem i z).trans (k.proj_mem i z).symm

lemma inj {S' : AddSubgroup (E X)} (h : Good S U) (k : Good S' U) : S = S' :=
  AddSubgroup.ext fun x => (h.mem x).trans (k.mem x).symm

end Good

def raw (C : Sheet) (N : Net) : Builder.Raw (D C N) E where
  zero := empty C N
  plus := plus
  pair := pair
  wire := wires
  good S := ∃ U, Good S U

  zero_subsingleton := by
    have e (i) (x : E (empty C N)) : (x i).val = 0 := by
      simpa using (show (x i).val ∈ (0 : C.Ob).full from emem x i)
    exact ⟨fun x y => funext fun i => Subtype.ext ((e i x).trans (e i y).symm)⟩
  wire_id X := ⟨_, Wire.id X⟩
  wire_comp := by
    rintro _ _ _ _ _ ⟨_, ha⟩ ⟨_, hb⟩
    exact ⟨_, ha.comp hb⟩
  wire_inl X Y :=
    ⟨_, X.property.isHom_inl Y.property, fun _ i =>
      zip_zero_right (X.val.obj i) (Y.val.obj i) _⟩
  wire_inr X Y :=
    ⟨_, X.property.isHom_inr Y.property, fun _ i =>
      zip_zero_left (X.val.obj i) (Y.val.obj i) _⟩
  wire_fst X Y := ⟨_, X.property.isHom_fst Y.property, fun _ _ => rfl⟩
  wire_snd X Y := ⟨_, X.property.isHom_snd Y.property, fun _ _ => rfl⟩

  good_top X := ⟨_, Good.top X⟩
  good_bot X := ⟨_, Good.bot X⟩
  good_inf := by
    rintro _ _ _ ⟨_, h⟩ ⟨_, k⟩
    refine ⟨_, h.cut.inf k.cut, fun x => ?_⟩
    simp [h.mem, k.mem, forall_and]
  good_map := by
    rintro _ _ _ _ ⟨_, w⟩ ⟨_, h⟩
    exact ⟨_, h.map w⟩
  good_comap := by
    rintro _ _ _ _ ⟨_, w⟩ ⟨_, h⟩
    exact ⟨_, h.comap w⟩

end OAI.NumberTheory.BSD.RADCOM.Sheet.DiagramBuilder
