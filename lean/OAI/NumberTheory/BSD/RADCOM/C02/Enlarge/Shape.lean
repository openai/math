module
public import OAI.NumberTheory.BSD.RADCOM.C02.Mark

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Enlarge
open OAI.NumberTheory.HeckeWeil.G Layout

namespace Exp

variable {τ : Type}

/-- Multiplicity words. -/
abbrev Words (D : τ → Slots) (L : Layout τ) := L.Letters (fun t => D t)

open scoped Classical in
/-- Multiplicity word slots. -/
abbrev seeds (D : τ → Slots) (L : Layout τ) : Slots := Slots.of (Words D L)

abbrev assignments (L : Layout τ) : Slots := Slots.of (L.Hom L)

/-- Permute multiplicity words. -/
abbrev carry (D : τ → Slots) {L M : Layout τ} (h : L.Hom M) :
    Words D L ≃ Words D M :=
  h.relabel _

variable {F : Frame}

abbrev Encoding (A : F) (I : Type) (B : F) :=
  ∀ ω, F.L A ω × I ≃ F.L B ω

def Encoding.standard [Copies F] (A : F) (I : Slots) :
    Encoding A I (A ▣ F.copy I) :=
  fun ω => ((Equiv.refl _).prodCongr (F.write I ω)).trans F.pack

def Encoding.unit (A : F) (I : Type) [Subsingleton I] [Nonempty I] :
    Encoding A I A :=
  fun _ =>
  { toFun := Prod.fst
    invFun := fun a => (a, Classical.choice inferInstance)
    left_inv := fun _ => Prod.ext rfl (Subsingleton.elim ..)
    right_inv := fun _ => rfl }

def Encoding.prepend (C : F) {A B : F} {I : Type} (e : Encoding A I B) :
    Encoding (C ▣ A) I (C ▣ B) :=
  fun ω =>
    (F.pack.symm.prodCongr (Equiv.refl _)).trans <|
      (Equiv.prodAssoc ..).trans <|
        ((Equiv.refl _).prodCongr (e ω)).trans F.pack

/-- Physical metadata. Special base constructor for strict inclusion of F. -/
inductive Stamp (D : τ → Slots) (row : F) :
    Option (Layout τ) → F → F → Type 1
  | plain : Stamp D row none row row
  | decorated {L spine phys} (index : Encoding row (assignments L) spine)
      (place : Encoding spine (Words D L) phys) :
      Stamp D row (some L) spine phys

structure Reg (F : Frame) (D : τ → Slots) where
  row : F
  decor : Option (Layout τ)
  spine : F
  phys : F
  stamp : Stamp D row decor spine phys

variable {D : τ → Slots}

@[instance_reducible] def layOf : Option (Layout τ) → Layout τ
  | none => empty
  | some L => L

abbrev Reg.lay (A : Reg F D) : Layout τ := layOf A.decor

instance : Subsingleton (Hom (empty (τ := τ)) empty) :=
  ⟨fun _ _ => Hom.ext _ _ (fun x => Empty.elim x)⟩

instance : Subsingleton (Words D empty) :=
  ⟨fun _ _ => funext (fun x => Empty.elim x)⟩

def Reg.index : (A : Reg F D) → Encoding A.row (assignments A.lay) A.spine
  | ⟨_,_,_,_, .plain⟩ => .unit _ (Hom empty empty)
  | ⟨_,_,_,_, .decorated e _⟩ => e

def Reg.place : (A : Reg F D) → Encoding A.spine (Words D A.lay) A.phys
  | ⟨_,_,_,_, .plain⟩ => .unit _ (Words D empty)
  | ⟨_,_,_,_, .decorated _ e⟩ => e

abbrev Reg.plain (D : τ → Slots) (A : F) : Reg F D := ⟨A,none,A,A,.plain⟩

@[instance_reducible] def prependStamp (A : F) {B : F} {m spine phys}
    (s : Stamp D B m spine phys) :
    Stamp D (A ▣ B) m (A ▣ spine) (A ▣ phys) :=
  match s with
  | .plain => .plain
  | .decorated e f => .decorated (e.prepend A) (f.prepend A)

@[instance_reducible] def appendLeft (m : Option (Layout τ)) (n : Option (Layout τ)) :
    Option (Layout τ) :=
  match m with
  | none => n
  | some L => some (L ++ₗ layOf n)

variable [Copies F]

@[instance_reducible] def productData (a : F) (B : Reg F D) :
    (m : Option (Layout τ)) → Σ spine phys,
      Stamp D (a ▣ B.row) (appendLeft m B.decor) spine phys
  | none => ⟨_,_, prependStamp a B.stamp⟩
  | some L => ⟨_,_, .decorated (.standard _ (assignments (L ++ₗ B.lay)))
                      (.standard _ (seeds D (L ++ₗ B.lay)))⟩

@[instance_reducible] def box (A B : Reg F D) : Reg F D :=
  let p := productData A.row B A.decor
  ⟨A.row ▣ B.row, appendLeft A.decor B.decor, p.1, p.2.1, p.2.2⟩

def appendChart : (m n : Option (Layout τ)) →
    Hom (layOf m ++ₗ layOf n) (layOf (appendLeft m n))
  | none, _ => .left _
  | some _, _ => .refl _

def chart (A B : Reg F D) : Hom (A.lay ++ₗ B.lay) (box A B).lay :=
  appendChart A.decor B.decor

open Mark (Bits bit_faithful)

abbrev Label (A : Reg F D) (ω : F.Ω) :=
  F.L A.row ω × Bits A.lay

structure Gate (A B : Reg F D) where
  row : A.row ⟶ᵍ B.row
  reindex : (ω : F.Ω) → F.L A.row ω → Hom A.lay B.lay

variable {A B C E : Reg F D}

def Gate.eval (g : Gate A B) (ω : F.Ω) : Label A ω ≃ Label B ω where
  toFun x := (F.eval g.row ω x.1, (g.reindex ω x.1).relabel _ x.2)
  invFun y :=
    let a := (F.eval g.row ω).symm y.1
    (a, ((g.reindex ω a).relabel _).symm y.2)
  left_inv := by intro; simp
  right_inv := by intro; simp

def Gate.symm (g : Gate A B) : Gate B A :=
  ⟨g.row⁻¹ᵍ, fun ω b => (g.reindex ω ((F.eval g.row ω).symm b)).symm⟩

def gatePack (ω : F.Ω) : Label A ω × Label B ω ≃ Label (box A B) ω :=
  (Equiv.prodProdProdComm ..).trans
    (F.pack.prodCongr ((pack ..).trans ((chart A B).relabel _)))

omit [Copies F] in
lemma eval_apply (g : Gate A B) (ω : F.Ω) (x : Label A ω) :
    g.eval ω x = (F.eval g.row ω x.1, (g.reindex ω x.1).relabel _ x.2) := rfl

lemma pack_apply (ω : F.Ω) (x : Label A ω) (y : Label B ω) :
    gatePack ω (x,y) =
      (F.pack (x.1,y.1), (chart A B).relabel _ (pack _ _ _ (x.2, y.2))) := rfl

def Gate.parallel (g : Gate A B) (h : Gate C E) :
    Gate (box A C) (box B E) where
  row := g.row ⊠ᵍ h.row
  reindex ω x :=
    let p : F.L A.row ω × F.L C.row ω := F.pack.symm x
    ((chart A C).symm.trans ((g.reindex ω p.1).append (h.reindex ω p.2))).trans
      (chart B E)

def swap (A B : Reg F D) : Gate (box A B) (box B A) where
  row := F.swap ..
  reindex _ _ := ((chart A B).symm.trans (.swap ..)).trans (chart B A)

def assoc (A B C : Reg F D) :
    Gate (box (box A B) C) (box A (box B C)) where
  row := F.assoc ..
  reindex _ _ :=
    (chart _ _).symm.trans <|
    ((chart A B).symm.append (.refl _)).trans <|
    (Hom.assoc ..).trans <|
    ((Hom.refl _).append (chart B C)).trans <|
    chart _ _

def unitor (A : Reg F D) : Gate (box A (.plain D F.unit)) A where
  row := F.unitor _
  reindex _ _ := (chart _ _).symm.trans (.right _)

omit [Copies F] in
lemma faithful (g h : Gate A B)
    (e : ∀ ω x, g.eval ω x = h.eval ω x) : g = h := by
  have e₁ : g.row = h.row := F.faithful fun ω x =>
    congrArg Prod.fst (e ω (x, fun _ => false))
  have e₂ : g.reindex = h.reindex := by
    funext ω x
    exact bit_faithful _ _ (fun b => congrArg Prod.snd (e ω (x,b)))
  cases g; cases h; congr

@[simp] lemma box_row (A B : Reg F D) :
    (box A B).row = A.row ▣ B.row := rfl

omit [Copies F] in
lemma plain_lay (A : F) : (Reg.plain D A).lay = empty := rfl

/-- Expanded frame. -/
@[instance_reducible] def frame (F : Frame) [Copies F] (D : τ → Slots) : Frame where
  Reg := Reg F D
  box := box
  unit := .plain D F.unit
  Gate := Gate
  Ω := F.Ω
  L := Label
  ne _ _ := by infer_instance
  sub _ := by change Subsingleton (_ × (Empty → Bool)); infer_instance
  pack := gatePack _
  eval := Gate.eval
  faithful := faithful _ _
  id _ := ⟨F.id _, fun _ _ => .refl _⟩
  inv := Gate.symm
  seq g h := ⟨g.row ≫ᵍ h.row,
    fun ω x => (g.reindex ω x).trans (h.reindex ω (F.eval g.row ω x))⟩
  par := Gate.parallel
  swap := swap
  assoc := assoc
  unitor := unitor
  eval_id := by simp [eval_apply]
  eval_inv g ω := by ext x : 1; simp [Gate.symm, Gate.eval, F.eval_inv]
  eval_seq := by simp [eval_apply]
  eval_par := by simp [eval_apply, pack_apply, Gate.parallel]
  eval_swap := by simp [eval_apply, pack_apply, swap]
  eval_assoc := by simp [eval_apply, pack_apply, assoc]
  eval_unitor := by
    simp [eval_apply, pack_apply, unitor]
    intros; rfl

abbrev plain (D : τ → Slots) (A : F) : frame F D := Reg.plain D A

abbrev plainGate (D : τ → Slots) {A B : F} (g : A ⟶ᵍ B) :
    plain D A ⟶ᵍ plain D B :=
  ⟨g, fun _ _ => Hom.refl empty⟩

lemma pack_left_plain (A : F) (B : (frame F D)) (ω : F.Ω)
    (x : (frame F D).L (plain D A) ω) (y : (frame F D).L B ω) :
    (frame F D).pack (x,y) = (F.pack (x.1,y.1), y.2) := rfl

lemma eval (A B : (frame F D)) (g : A ⟶ᵍ B) (ω : (frame F D).Ω) (x : (frame F D).L A ω) :
    (frame F D).eval g ω x = (F.eval g.row ω x.1, (g.reindex ω x.1).relabel _ x.2) := rfl

def write (I : Slots) (ω : F.Ω) : I ≃ (frame F D).L (plain D (F.copy I)) ω where
  toFun i := (F.write I ω i, fun _ => false)
  invFun x := (F.write I ω).symm x.1
  left_inv := by intro; simp
  right_inv := by intro; exact Prod.ext ((F.write I ω).apply_symm_apply _)
                    (funext fun i => Empty.elim i)

def control (I : Slots) {A B : (frame F D)} (g : I → (A ⟶ᵍ B)) :
    (plain D (F.copy I) ▣ A) ⟶ᵍ (plain D (F.copy I) ▣ B) :=
  ⟨F.ctrl I (fun i => (g i).row), fun ω x =>
    let a : F.L (F.copy I) ω × F.L A.row ω := F.pack.symm x
    (g ((F.write I ω).symm a.1)).reindex ω a.2⟩

instance : Copies (frame F D) where
  copy I := plain D (F.copy I)
  write I ω := Exp.write (F := F) (D := D) I ω
  perm I J e := plainGate D (F.perm I J e)
  eval_perm I J e ω i := by
    apply Prod.ext
    · exact F.eval_perm I J e ω i
    · exact funext fun p => Empty.elim p
  fuse I J := plainGate D (F.fuse I J)
  eval_fuse I J ω i j := by
    apply Prod.ext
    · exact F.eval_fuse I J ω i j
    · exact funext fun p => Empty.elim p
  ctrl I {A B} g := control (F := F) (D := D) (A := A) (B := B) I g
  eval_ctrl I {A B} g ω i a := by
    apply Prod.ext
    · exact F.eval_ctrl I (fun j => (g j).row) ω i a.1
    · let p : F.L (F.copy I) ω × F.L A.row ω :=
        F.pack.symm (F.pack (F.write I ω i, a.1))
      change ((g ((F.write I ω).symm p.1)).reindex ω p.2).relabel _ a.2 =
        ((g i).reindex ω a.1).relabel _ a.2
      simp [p]

lemma plain_ext {A B : F} (g h : plain D A ⟶ᵍ plain D B) (e : g.row = h.row) :
    g = h := by
  cases g; cases h
  congr
  funext ω a
  exact Subsingleton.elim (α := Hom (empty (τ := τ)) empty) _ _

/-- Extend a recoding by plain inclusion. -/
abbrev extend (D : τ → Slots) {G : Frame} (r : Recode G F) :
    Recode G (frame F D) where
  obj A := plain D (r A)
  map g := plainGate D (r.map g)
  zip A B := plainGate D (r.zip A B)
  start := plainGate D r.start
  map_id A := plain_ext _ _ (r.map_id A)
  map_seq g h := plain_ext _ _ (r.map_seq g h)
  zip_par g h := plain_ext _ _ (r.zip_par g h)
  zip_swap A B := plain_ext _ _ (r.zip_swap A B)
  zip_assoc A B C := plain_ext _ _ (r.zip_assoc A B C)
  zip_unitor A := plain_ext _ _ (r.zip_unitor A)

/-- Layout identification, viewing a gate at one label. -/
def pick {A B : frame F D} (g : A ⟶ᵍ B) : A.lay.Hom B.lay :=
  g.reindex (Classical.choice F.axes) (Classical.choice inferInstance)

lemma index_plain (A : F) (B : frame F D) (ω : F.Ω)
    (a : F.L A ω) (b : F.L B.row ω) (h : assignments B.lay) :
    (plain D A ▣ B).index ω (F.pack (a,b), h) =
      F.pack (a, B.index ω (b,h)) := by
  obtain ⟨_,_,_,_,s⟩ := B
  cases s with
  | plain => rfl
  | decorated e f =>
    change e.prepend A ω (F.pack (a,b), h) = F.pack (a, e ω (b,h))
    simp [Encoding.prepend]

lemma place_plain (A : F) (B : frame F D) (ω : F.Ω)
    (a : F.L A ω) (b : F.L B.spine ω) (w : Words D B.lay) :
    (plain D A ▣ B).place ω (F.pack (a,b), w) =
      F.pack (a, B.place ω (b,w)) := by
  obtain ⟨_,_,_,_,s⟩ := B
  cases s with
  | plain => rfl
  | decorated e f =>
    change f.prepend A ω (F.pack (a,b), w) = F.pack (a, f ω (b,w))
    simp [Encoding.prepend]

end Exp
end OAI.NumberTheory.BSD.RADCOM.Enlarge
