module
public import OAI.NumberTheory.BSD.RADCOM.C02.Enlarge.Shape

/-!
# Display tokens

At a physical row, the token gives:
* logical row,
* assignment (physical layout to logical layout),
* seed slot (word on physical layout).

`Along`: given physical layout permutation and logical gate,
tokens match up. A key observation for tensoring is that if product
tokens match over the identity logical gate, the physical layout
permutation splits.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Enlarge

open OAI.NumberTheory.HeckeWeil G AR Mark Layout
variable {F : Frame} {τ : Type}
local notation "𝓡" => Mark.frame F τ
open Exp
variable [Copies F] {D : τ → Slots}
variable {X Y Z U : Exp.frame F D}
local notation "𝓔" => Exp.frame F D

variable {L L' M M' N : Layout τ} {ω : F.Ω}

/-- Key to spine. -/
abbrev Key (X : 𝓔) (L : Layout τ) (ω : F.Ω) := F.L X.row ω × Hom L X.lay

structure Token (X : 𝓔) (L : Layout τ) (ω : F.Ω) where
  key : Key X L ω
  word : Words D L

def Token.emit (x : Token X L ω) (u : Bits L) : (𝓔).L X ω :=
  (x.key.1, x.key.2.relabel _ u)

lemma Token.ext_emit {x y : Token X L ω}
    (he : ∀ u, x.emit u = y.emit u) (hw : x.word = y.word) : x = y := by
  have hr := congrArg Prod.fst (he fun _ => false)
  have hk : x.key = y.key := Prod.ext
    hr
    (bit_faithful _ _ fun u => congrArg Prod.snd (he u))
  cases x; cases y; congr

/-- Tokens match up under logical gate and physical layout permutation. -/
structure Along (g : X ⟶ᵍ Y) (h : Hom L M) (x : Token X L ω) (y : Token Y M ω) : Prop where
  emits : ∀ u, (𝓔).eval g ω (x.emit u) = y.emit (h.relabel _ u)
  words : h.relabel _ x.word = y.word

namespace Along

variable {x : Token X L ω} {y : Token Y M ω} {z : Token Z N ω}
  {g : X ⟶ᵍ Y} {j : Y ⟶ᵍ Z} {h : Hom L M} {k : Hom M N}

lemma refl (x : Token X L ω) : Along ((𝓔).id X) (.refl L) x x :=
  ⟨by simp, rfl⟩

lemma trans (a : Along g h x y) (b : Along j k y z) :
    Along (g ≫ᵍ j) (h.trans k) x z :=
  ⟨by simp [a.emits, b.emits], by simp [a.words, b.words]⟩

lemma symm (a : Along g h x y) : Along g⁻¹ᵍ h.symm y x := by
  constructor
  · intro v
    obtain ⟨u,rfl⟩ := (h.relabel _).surjective v
    rw [← a.emits]; simp
  · rw [← a.words]; simp

lemma uniq {y' : Token Y M ω} (a : Along g h x y) (b : Along g h x y') :
    y = y' := by
  refine Token.ext_emit ?_ (a.words.symm.trans b.words)
  intro v
  obtain ⟨u,rfl⟩ := (h.relabel _).surjective v
  rw [← a.emits, b.emits]

/-- For logical identity the physical permutation is forced. -/
lemma forced {x' : Token X M ω} (a : Along ((𝓔).id X) h x x') :
    h = x.key.2.trans x'.key.2.symm := by
  apply bit_faithful
  intro u
  have e := a.emits u
  rw [Frame.eval_id] at e
  have e' : x.key.2.relabel _ u = x'.key.2.relabel _ (h.relabel _ u) :=
    congrArg Prod.snd e
  simp [bitMap, e']

end Along

section motion

/-- Corresponding keys. -/
def turn (g : X ⟶ᵍ Y) (h : Hom L M) :
    Key X L ω ≃ Key Y M ω where
  toFun a := (F.eval g.row ω a.1, h.symm.trans (a.2.trans (g.reindex ω a.1)))
  invFun b :=
    let r := (F.eval g.row ω).symm b.1
    (r, h.trans (b.2.trans (g.reindex ω r).symm))
  left_inv a := by
    apply Prod.ext
    · simp
    · apply Hom.ext; simp
  right_inv b := by
    apply Prod.ext
    · simp
    · apply Hom.ext; simp

lemma turn_id (h : Hom L M) (a : Key X L ω) :
    turn ((𝓔).id X) h a = (a.1, h.symm.trans a.2) :=
  Prod.ext (F.eval_id ..) rfl

lemma along_turn (g : X ⟶ᵍ Y) (h : Hom L M) (a : Key X L ω) (w : Words D L) :
    Along g h (Token.mk a w) (Token.mk (turn g h a) (h.relabel _ w)) := by
  refine ⟨fun u => ?_, rfl⟩
  simp [Token.emit, turn, Exp.eval]

end motion

def Key.zip (a : Key X L ω) (b : Key Y M ω) : Key (X ▣ Y) (L ++ₗ M) ω :=
  (F.pack (a.1,b.1), (a.2.append b.2).trans (chart X Y))

def Token.zip (x : Token X L ω) (y : Token Y M ω) :
    Token (X ▣ Y) (L ++ₗ M) ω :=
  ⟨Key.zip x.key y.key, pack L M _ (x.word, y.word)⟩

@[simp] lemma Token.emit_zip (x : Token X L ω) (y : Token Y M ω)
    (u : Bits L) (v : Bits M) :
    (x.zip y).emit (pack L M _ (u,v)) = (𝓔).pack (x.emit u, y.emit v) := by
  simp only [emit, zip, Key.zip, Hom.relabel_trans, Equiv.trans_apply, Hom.relabel_append]
  rfl

@[simp] lemma Token.word_zip (x : Token X L ω) (y : Token Y M ω) :
    (x.zip y).word = pack L M _ (x.word, y.word) := rfl

namespace Along

lemma zip_iff {g : X ⟶ᵍ U} {j : Y ⟶ᵍ Z} {h : Hom L L'} {k : Hom M M'}
    {x : Token X L ω} {y : Token Y M ω} {u : Token U L' ω} {z : Token Z M' ω} :
    Along (g ⊠ᵍ j) (h.append k) (x.zip y) (u.zip z) ↔
      Along g h x u ∧ Along j k y z := by
  constructor
  · rintro ⟨e,w⟩
    rw [Layout.forall_pack] at e
    simp at e w
    exact ⟨⟨fun a => (e a default).1,w.1⟩,⟨fun b => (e default b).2,w.2⟩⟩
  · rintro ⟨a,b⟩
    constructor
    · rw [Layout.forall_pack]
      simp [a.emits, b.emits]
    · simp [a.words, b.words]

lemma split {x : Token X L ω} {y : Token Y M ω} {x' : Token X L' ω} {y' : Token Y M' ω}
    {f : Hom (L ++ₗ M) (L' ++ₗ M')}
    (a : Along ((𝓔).id _) f (x.zip y) (x'.zip y')) :
    ∃ h k, Along ((𝓔).id _) h x x' ∧ Along ((𝓔).id _) k y y' ∧ f = h.append k := by
  let h := x.key.2.trans x'.key.2.symm
  let k := y.key.2.trans y'.key.2.symm
  have e : f = h.append k := by
    rw [a.forced]
    apply Hom.ext
    rintro (_|_) <;> simp [Token.zip, Key.zip, h, k]
  rw [e, ← Frame.par_id, zip_iff] at a
  exact ⟨h,k,a.1,a.2,e⟩

lemma swap (x : Token X L ω) (y : Token Y M ω) :
    Along ((𝓔).swap ..) (.swap ..) (x.zip y) (y.zip x) := by
  constructor
  · rw [Layout.forall_pack]; simp
  · simp

lemma assoc (x : Token X L ω) (y : Token Y M ω) (z : Token Z N ω) :
    Along ((𝓔).assoc ..) (.assoc ..) ((x.zip y).zip z) (x.zip (y.zip z)) := by
  constructor
  · rw [Layout.forall_pack, Layout.forall_pack]
    simp
  · simp

end Along

lemma Token.zip_inj {x x' : Token X L ω} {y y' : Token Y M ω}
    (e : x.zip y = x'.zip y') : x = x' ∧ y = y' := by
  have h := Along.zip_iff.mpr ⟨Along.refl x, Along.refl y⟩
  conv_rhs at h => rw [e]
  rw [Along.zip_iff] at h
  exact ⟨(Along.refl x).uniq h.1, (Along.refl y).uniq h.2⟩

section plain
variable {A B : F}

def plainToken (D : τ → Slots) (a : F.L A ω) : Token (plain D A) empty ω :=
  ⟨(a, Hom.refl _), fun i => Empty.elim i⟩

def plainLab (D : τ → Slots) (a : F.L A ω) :
    (Exp.frame F D).L (plain D A) ω :=
  (a, fun _ => false)

lemma plain_emit (a : F.L A ω) (u) :
    (plainToken D a).emit u = plainLab D a :=
  Prod.ext rfl (funext fun i => Empty.elim i)

lemma plain_pack_lab (a : F.L A ω) (b : F.L B ω) :
    plainLab D (F.pack (a,b)) = (𝓔).pack (plainLab D a, plainLab D b) := rfl

lemma plain_along (g : A ⟶ᵍ B) (a : F.L A ω) :
    Along (plainGate D g) (.refl empty) (plainToken D a) (plainToken D (F.eval g ω a)) :=
  ⟨fun _ => rfl, rfl⟩

def Token.pre (x : Token X L ω) (a : F.L A ω) :
    Token (plain D A ▣ X) L ω :=
  ⟨(F.pack (a,x.key.1), x.key.2), x.word⟩

lemma Token.emit_pre (x : Token X L ω) (a : F.L A ω) (u) :
    (x.pre a).emit u = (𝓔).pack (plainLab D a, x.emit u) := rfl

lemma Token.word_pre (x : Token X L ω) (a : F.L A ω) :
    (x.pre a).word = x.word := rfl

namespace Along

lemma unitor (x : Token X L ω) (a : F.L F.unit ω) :
    Along ((𝓔).unitor _) (.right _) (x.zip (plainToken D a)) x := by
  constructor
  · rw [Layout.forall_pack]
    simp
  · simp

lemma left (x : Token X L ω) (a : F.L A ω) :
    Along ((𝓔).id _) (.left _) ((plainToken D a).zip x) (x.pre a) := by
  constructor
  · rw [Layout.forall_pack]
    simp [Token.emit_pre, plain_emit]
  · simp [Token.word_pre]

lemma pre_assoc (x : Token X L ω) (a : F.L A ω) (b : F.L B ω) :
    Along ((𝓔).assoc (plain D A) (plain D B) X) (.refl _)
      (x.pre (F.pack (a,b))) ((x.pre b).pre a) := by
  constructor
  · intro u
    exact (𝓔).eval_assoc (plain D A) (plain D B) X ω (plainLab D a)
      (plainLab D b) (x.emit u)
  · rfl

lemma zip_pre (x : Token X L ω) (y : Token Y M ω) (a : F.L A ω) :
    Along ((𝓔).assoc (plain D A) X Y) (.refl _)
      ((x.pre a).zip y) ((x.zip y).pre a) := by
  constructor
  · rw [Layout.forall_pack]; simp [Token.emit_pre]
  · rfl

variable {x : Token X L ω} {y : Token Y M ω}
  {g : X ⟶ᵍ Y} {h : Hom L M}

lemma pre (q : Along g h x y) (f : A ⟶ᵍ B) (a : F.L A ω) :
    Along (plainGate D f ⊠ᵍ g) h (x.pre a) (y.pre (F.eval f ω a)) := by
  refine ⟨?_, q.words⟩
  intro u
  rw [Token.emit_pre, Token.emit_pre, Frame.eval_par, q.emits]
  rfl

lemma prefix_id (q : Along g h x y) (a : F.L A ω) :
    Along ((𝓔).id (plain D A) ⊠ᵍ g) h (x.pre a) (y.pre a) := by
  have t := q.pre (F.id A) a
  rw [Frame.eval_id] at t
  exact t

lemma pre_same {x' : Token X M ω} (q : Along ((𝓔).id X) h x x') (a : F.L A ω) :
    Along ((𝓔).id _) h (x.pre a) (x'.pre a) :=
  Frame.par_id (plain D A) X ▸ q.prefix_id a

lemma ctrl (I : Slots) (f : I → (X ⟶ᵍ Y)) (i : I) (q : Along (f i) h x y) :
    Along ((𝓔).ctrl I f) h (x.pre (F.write I ω i)) (y.pre (F.write I ω i)) := by
  refine ⟨?_, q.words⟩
  intro u
  rw [Token.emit_pre, Token.emit_pre, ← q.emits]
  exact (𝓔).eval_ctrl I f ω i (x.emit u)

end Along

lemma Token.pre_inj {x x' : Token X L ω} {a a' : F.L A ω}
    (e : x.pre a = x'.pre a') : a = a' ∧ x = x' := by
  cases x; cases x'
  simp [Token.pre] at e
  have h := Prod.mk.inj (F.pack.injective e.1.1)
  exact ⟨h.1, Token.mk.injEq .. |>.mpr ⟨Prod.ext h.2 e.1.2, e.2⟩⟩

end plain

end OAI.NumberTheory.BSD.RADCOM.Enlarge
