module

public import OAI.NumberTheory.BSD.C10.Local.Sites
public import OAI.NumberTheory.BSD.C08.Slot.Core
public import OAI.NumberTheory.BSD.Cat.Sq
import OAI.NumberTheory.BSD.C10.Local.Basic
import OAI.NumberTheory.BSD.C08.Slot.Canonical
import OAI.NumberTheory.BSD.C08.Slot.Action
import OAI.NumberTheory.BSD.Cat.Grid.Complete
import OAI.NumberTheory.BSD.Cat.Grid.IntervalTens
import OAI.NumberTheory.BSD.Cat.Mat.Biproduct

@[expose] public noncomputable section
set_option autoImplicit false
namespace OAI.NumberTheory.BSD.C11.Startup

open C10 ShaFiniteness Stage Stage.Obj

/-- A coordinate face. The extension `full` is specified so one can match
a prescribed embedding on cubes, regardless of its definitional form. -/
structure Face (I A : Type) where
  embed : A ↪ I
  frozen : {i // i ∉ Set.range embed} → Θ
  full : (A → Θ) → I → Θ
  full_keep (θ a) : full θ (embed a) = θ a
  full_freeze (θ i) : full θ i.val = frozen i

namespace Face

def refl (I : Type) : Face I I where
  embed := .refl I
  frozen i := (i.property ⟨i.1, rfl⟩).elim
  full := id
  full_keep _ _ := rfl
  full_freeze _ i := (i.property ⟨i.1, rfl⟩).elim

variable {I A : Type} (d : Face I A)

abbrev More := {i // i ∉ Set.range d.embed}

open Classical in
/-- Case split on coordinates. -/
lemma cover (i : I) : (∃ a, d.embed a = i) ∨ ∃ m : d.More, m.val = i :=
  if h : ∃ a, d.embed a = i then .inl h else .inr ⟨⟨i, h⟩, rfl⟩

variable {C : Stage} [C.Tensor]

/-- Let an external factor ride along the splitting and reassociate. -/
def grow {Y K F : C.Obj} (e : Y ≅ₒ K ⊗ₒ F) (E : C.Obj) :
    Y ⊗ₒ E ≅ₒ K ⊗ₒ (F ⊗ₒ E) :=
  (e.tens (.refl _)).trans (K.assoc F E)

variable (s : Sites C)

def tagged {x : Θ} {Y : C.Obj} (p : Slot (s.H x) Y) : Σ u : Θ, Slot (s.H u) Y :=
  ⟨x, p⟩

variable [Slot.Core C] [Finite I] [Finite A]

/-- Split the tensor into kept and frozen tensors with wires matched
(after tensoring with any external coefficient). -/
lemma split_exists {ξ : I → Θ} {θ : A → Θ} {η : d.More → Θ}
    (hθ : (fun a => ξ (d.embed a)) = θ)
    (hη : (fun i => ξ i.val) = η) :
    ∃ e : s.host ξ ≅ₒ s.ambient θ (s.host η),
      (∀ E a,
        tagged s ((Slot.iso (grow e E)).comp (s.slot ξ E (d.embed a))) =
          tagged s (s.slot θ _ a)) ∧
      ∀ E (m : d.More),
        tagged s ((Slot.iso (grow e E)).comp (s.slot ξ E m)) =
          tagged s ((s.outside θ _).comp (s.slot η E m)) := by
  subst θ η
  let X := fun i => s.H (ξ i)
  let u := Slot.injectIso X d.embed
  refine ⟨u.symm, fun E a => ?_, fun E m => ?_⟩
  · apply congrArg (tagged s)
    have left : (Slot.iso u.symm).comp (Slot.single X (d.embed a)) =
        (Slot.left _ _).comp (Slot.single (fun a => X (d.embed a)) a) := by
      apply Slot.iso_comp_injective u
      rw [Slot.iso_comp_symm_assoc, ← Slot.comp_assoc, Slot.iso_comp_left,
        ← Slot.inject_eq, Slot.inject_comp_single]
    dsimp only [Sites.slot, Sites.ambient, Sites.host]
    rw [grow, Slot.iso_trans, Slot.iso_tens, Slot.comp_assoc,
      Slot.tens_comp_left_assoc, left, Slot.iso_assoc_comp_ll_assoc]
  · apply congrArg (tagged s)
    have right : (Slot.iso u.symm).comp (Slot.single X m.val) =
        (Slot.right _ _).comp (Slot.single (fun m : d.More => X m) m) := by
      apply Slot.iso_comp_injective u
      rw [Slot.iso_comp_symm_assoc]
      let p i := i ∈ Set.range d.embed
      let g : A ≃ {i // p i} := Equiv.ofInjective _ d.embed.injective
      let v := tensorEquiv g (fun i => X i.val)
      change _ = (Slot.iso ((v.tens (.refl _)).trans (tensorSubtype p X).symm)).comp
        ((Slot.right _ _).comp (Slot.single (fun m : d.More => X m) m))
      rw [Slot.iso_trans, Slot.comp_assoc, Slot.iso_tens, Slot.tens_comp_right_assoc,
        Slot.iso_refl, Slot.id_comp, Slot.iso_tensorSubtype_symm_comp_neg]
    dsimp only [Sites.slot, Sites.outside, Sites.ambient, Sites.host]
    rw [grow, Slot.iso_trans, Slot.iso_tens, Slot.comp_assoc,
      Slot.tens_comp_left_assoc, right, Slot.iso_assoc_comp_lr_assoc]

abbrev ice (E : C.Obj) := s.ambient d.frozen E

variable (θ : A → Θ)

/-- Split into kept sites and frozen sites. -/
def split : s.host (d.full θ) ≅ₒ s.ambient θ (s.host d.frozen) :=
  (d.split_exists s (funext (d.full_keep θ)) (funext (d.full_freeze θ))).choose

def chart (E : C.Obj) :
    s.ambient (d.full θ) E ≅ₒ s.ambient θ (d.ice s E) :=
  grow (d.split s θ) E

lemma tag_keep (E : C.Obj) (a : A) :
    tagged s ((Slot.iso (d.chart s θ E)).comp (s.slot (d.full θ) E (d.embed a))) =
      tagged s (s.slot θ _ a) :=
  (d.split_exists s (funext (d.full_keep θ))
    (funext (d.full_freeze θ))).choose_spec.1 E a

lemma tag_freeze (E : C.Obj) (m : d.More) :
    tagged s ((Slot.iso (d.chart s θ E)).comp (s.slot (d.full θ) E m)) =
      tagged s ((s.outside θ _).comp (s.slot d.frozen E m)) :=
  (d.split_exists s (funext (d.full_keep θ))
    (funext (d.full_freeze θ))).choose_spec.2 E m

end Face

/-! ## Cylinders

Either endpoint on a pair; or top/bottom. These express the boundaries of the
atoms in the pair recording experiment (three possible outcomes).
-/

inductive Tip
  | top
  | bot
  | point (b : Bool)

namespace Tip

variable {C : Stage} [C.Tensor] (s : Sites C)

def value (x y : Θ) : Tip → (s.H x ⊗ₒ s.H y).Cut
  | top => ⊤
  | bot => ⊥
  | point b => s.endpoint b x y

variable {x y : Θ} {X Y : C.Obj}

def put (c : Tip) (p : Slot (s.H x) X) (q : Slot (s.H y) X) : X.Cut :=
  match c with
  | top => ⊤
  | bot => ⊥
  | point b => s.pairCut b p q

variable (c : Tip)

lemma put_eq {p : Slot (s.H x) X} {q : Slot (s.H y) X} (h : p.Apart q) :
    c.put s p q = (p.pair q h).cut (c.value s x y) := by
  cases c with
  | point b => exact s.pairCut_of_apart b h
  | top => exact (p.pair q h).cut_top.symm
  | bot => exact (p.pair q h).cut_bot.symm

lemma put_congr {x' y' : Θ} {p : Slot (s.H x) X} {q : Slot (s.H y) X}
    {p' : Slot (s.H x') X} {q' : Slot (s.H y') X}
    (hp : Face.tagged s p = Face.tagged s p') (hq : Face.tagged s q = Face.tagged s q') :
    c.put s p q = c.put s p' q' :=
  congrArg₂ (fun a b : Σ u, Slot (s.H u) X => c.put s a.2 b.2) hp hq

variable {I : Type} [Finite I]

def pair (E : C.Obj) (i j : I) (θ : I → Θ) : (s.ambient θ E).Cut :=
  c.put s (s.slot θ E i) (s.slot θ E j)

def basePair (i j : I) (θ : I → Θ) : (s.host θ).Cut :=
  c.put s (Slot.single (fun i => s.H (θ i)) i) (Slot.single (fun i => s.H (θ i)) j)

lemma adm_pair (E : C.Obj) {i j : I} (h : i ≠ j) :
    s.Adm (c.pair s E i j) := by
  cases c with
  | point b => exact Sites.Adm.pair b E h
  | top => exact Sites.Adm.top
  | bot => exact Sites.Adm.bot

lemma adm_left (E : C.Obj) (i : I) (q : Slot (s.H y) E) :
    s.Adm (fun θ => c.put s (s.slot θ E i) ((s.outside θ E).comp q)) := by
  cases c with
  | point b => exact Sites.Adm.left b i q
  | top => exact Sites.Adm.top
  | bot => exact Sites.Adm.bot

lemma adm_right (E : C.Obj) (j : I) (p : Slot (s.H x) E) :
    s.Adm (fun θ => c.put s ((s.outside θ E).comp p) (s.slot θ E j)) := by
  cases c with
  | point b => exact Sites.Adm.right b j p
  | top => exact Sites.Adm.top
  | bot => exact Sites.Adm.bot

variable [Slot.Core C] [C.TensorVol] [C.Strict]

lemma cut_put (f : Slot X Y) {p : Slot (s.H x) X} {q : Slot (s.H y) X} (h : p.Apart q) :
    f.cut (c.put s p q) = c.put s (f.comp p) (f.comp q) := by
  rw [c.put_eq s h, ← Slot.comp_cut, Slot.comp_pair, ← put_eq]

lemma pair_eq (E : C.Obj) {i j : I} (h : i ≠ j) (θ : I → Θ) :
    c.pair s E i j θ = c.basePair s i j θ ⊗ₛ ⊤ := by
  rw [← Slot.left_cut]
  have ha := (Slot.joint_single (fun i => s.H (θ i))).apart h
  exact (c.cut_put s (Slot.left _ E) ha).symm

omit [C.TensorVol] [C.Strict] in
lemma slotApart (E : C.Obj) (θ : I → Θ) {i j : I} (h : i ≠ j) :
    (s.slot θ E i).Apart (s.slot θ E j) :=
  ((Slot.joint_single (fun i => s.H (θ i))).apart h).post (Slot.left _ E)

end Tip

namespace Face

variable {C : Stage} [C.Tensor] [Slot.Core C]
  {I A : Type} [Finite I] [Finite A]
  (d : Face I A) (s : Sites C)

/-- Cylinder in face coordinates. -/
def pair (E : C.Obj) (c : Tip) (i j : I) :
    s.Family A (d.ice s E) :=
  fun θ => (d.chart s θ E).hom.map (c.pair s E i j (d.full θ))

variable [C.TensorVol] [C.Strict]

lemma pair_put (E : C.Obj) (c : Tip) {i j : I} (h : i ≠ j) (θ : A → Θ) :
    d.pair s E c i j θ =
      c.put s ((Slot.iso (d.chart s θ E)).comp (s.slot (d.full θ) E i))
        ((Slot.iso (d.chart s θ E)).comp (s.slot (d.full θ) E j)) := by
  rw [pair, Tip.pair, ← Slot.iso_cut, c.cut_put s _ (Tip.slotApart s E _ h)]

lemma pair_keep (E : C.Obj) (c : Tip) {a b : A} (h : a ≠ b) (θ : A → Θ) :
    d.pair s E c (d.embed a) (d.embed b) θ = c.pair s (d.ice s E) a b θ := by
  rw [pair_put d s E c (d.embed.injective.ne h)]
  exact c.put_congr s (d.tag_keep s θ E a) (d.tag_keep s θ E b)

lemma pair_freeze (E : C.Obj) (c : Tip) {m n : d.More} (h : m ≠ n) (θ : A → Θ) :
    d.pair s E c m n θ = ⊤ ⊗ₛ c.pair s E m n d.frozen := by
  rw [pair_put d s E c (Subtype.val_injective.ne h), Tip.pair,
    ← Slot.right_cut, c.cut_put s _ (Tip.slotApart s E _ h)]
  exact c.put_congr s (d.tag_freeze s θ E m) (d.tag_freeze s θ E n)

/-- Pair cylinders remain admissible on a face, including mixed frozen/kept pairs. -/
lemma adm_pair (E : C.Obj) (c : Tip) {i j : I} (h : i ≠ j) :
    s.Adm (d.pair s E c i j) := by
  rcases d.cover i with ⟨a, rfl⟩ | ⟨m, rfl⟩ <;>
    rcases d.cover j with ⟨b, rfl⟩ | ⟨n, rfl⟩
  · have g : a ≠ b := fun e => h (congrArg _ e)
    exact (c.adm_pair s _ g).congr (fun θ => (d.pair_keep s E c g θ).symm)
  · apply (c.adm_left s _ a (s.slot d.frozen E n)).congr
    intro θ
    symm
    rw [pair_put d s E c h]
    exact c.put_congr s (d.tag_keep s θ E a) (d.tag_freeze s θ E n)
  · apply (c.adm_right s _ b (s.slot d.frozen E m)).congr
    intro θ
    symm
    rw [pair_put d s E c h]
    exact c.put_congr s (d.tag_freeze s θ E m) (d.tag_keep s θ E b)
  · have g : m ≠ n := fun e => h (congrArg _ e)
    apply (Sites.Adm.outside (c.pair s E m n d.frozen)).congr
    exact fun θ => (d.pair_freeze s E c g θ).symm

end Face

namespace Face

variable {C : Stage} [C.Tensor]

lemma grow_sq {Y K F E E' : C.Obj} (e : Y ≅ₒ K ⊗ₒ F) (g : E ⟶ₒ E') :
    Sq (grow e E).hom (grow e E').hom (Y.id ⊗ₕ g) (K.id ⊗ₕ F.id ⊗ₕ g) := by
  have tail := assoc_sq K.id F.id g
  rw [id_tens_id] at tail
  exact ((Sq.hid e.hom).tens (.vid g)).vert tail

lemma map_grow {Y K F E : C.Obj} (e : Y ≅ₒ K ⊗ₒ F) (U : E.Cut) :
    (grow e E).hom.map (⊤ ⊗ₛ U) = ⊤ ⊗ₛ ⊤ ⊗ₛ U := by
  rw [grow, Iso.trans_hom, Hom.comp_map]
  change (K.assoc F E).hom.map ((e.hom ⊗ₕ E.id).map _) = _
  rw [Hom.map_tens, Hom.id_map, Hom.map_top, Iso.range_hom, map_assoc_top_tens]

end Face

/-! ## Successful sector -/

variable {C : Stage} [C.Tensor] [C.Full]

lemma iInf_box_top [C.TensorVol] {X Y : C.Obj} {J : Sort*} (U : J → X.Cut) :
    (⨅ j, U j) ⊗ₛ (⊤ : Y.Cut) = ⨅ j, U j ⊗ₛ ⊤ := by
  simpa only [iInf_top] using Cut.tens_iInf_iInf U (fun _ => (⊤ : Y.Cut))

lemma top_box_iInf [C.TensorVol] {X Y : C.Obj} {J : Sort*} (U : J → Y.Cut) :
    (⊤ : X.Cut) ⊗ₛ (⨅ j, U j) = ⨅ j, ⊤ ⊗ₛ U j := by
  simpa only [iInf_top] using Cut.tens_iInf_iInf (fun _ => (⊤ : X.Cut)) U

variable (s : Sites C)
variable {A row : Type} [Finite A]

/-- Top of successful pair atom, intersected over matched positions. -/
def box (σ : Equiv.Perm A) (θ : A × Bool → Θ) : (s.host θ).Cut :=
  ⨅ i, Tip.basePair s (.point true) (i, false) (σ i, true) θ

/-- Bottom of successful pair atom, joined over matched positions.
Intersect with `box` for the actual bottom. -/
def cross (σ : Equiv.Perm A) (θ : A × Bool → Θ) : (s.host θ).Cut :=
  ⨆ i, Tip.basePair s (.point false) (i, false) (σ i, true) θ

variable [Slot.Core C] [C.TensorVol]

lemma box_ext (E : C.Obj) (σ : Equiv.Perm A) (θ : A × Bool → Θ) :
    box s σ θ ⊗ₛ (⊤ : E.Cut) =
      ⨅ i, Tip.pair s (.point true) E (i, false) (σ i, true) θ := by
  rw [box, iInf_box_top]
  exact iInf_congr fun i =>
    (Tip.pair_eq s _ E (show (i, false) ≠ (σ i, true) by simp) θ).symm

lemma cross_ext (E : C.Obj) (σ : Equiv.Perm A) (θ : A × Bool → Θ) :
    cross s σ θ ⊗ₛ (⊤ : E.Cut) =
      ⨆ i, Tip.pair s (.point false) E (i, false) (σ i, true) θ := by
  rw [cross, Cut.iSup_tens]
  exact iSup_congr fun i =>
    (Tip.pair_eq s _ E (show (i, false) ≠ (σ i, true) by simp) θ).symm

variable (L : Letter C A row) (θ : A × Bool → Θ) (r : row)

lemma rowT_eq :
    L.rowT s θ r = box s (L.mate r) θ ⊗ₛ ⊤ :=
  (box_ext s (L.coeff r) (L.mate r) θ).symm

lemma rowK_eq :
    L.rowK s θ r = L.rowT s θ r ⊓ cross s (L.mate r) θ ⊗ₛ ⊤ := by
  rw [cross_ext]
  rfl

end OAI.NumberTheory.BSD.C11.Startup

/-!
# Repacking rows

Read the successful record at packed coordinates.

At each row, suppose we have the following data:

* Span `packed ambient ← A → B`, with B the lane.
* Left leg has image `box ⊗ P` for a fixed external P.
* Right leg is surjective; its kernel is the left-leg preimage of
  `cross ∨ Q` for a fixed external Q.

Take as Letter coefficient the image of P under quotient by Q.

We give lane isos to Letter row objects, and identify the preimage
construction at the Letter with preimage via the sum of the spans.
All changes of packed ambient needed for this are along fixed external
arrows, so preserve admissibility.

No reference to the bank here.
-/


namespace OAI.NumberTheory.BSD.C11.Startup.Repack

open C10 ShaFiniteness Stage Obj Function

variable {C : Stage}

/-! ## Elementary facts -/

section
variable {A B X : C.Obj}

lemma liftSurj (f : A ⟶ₒ X) (i : B ⟶ₒ X) (hi : Injective i)
    (hr : i.range = f.range) :
    ∃ u : A ⟶ₒ B, Surjective u ∧ i ∘ₒ u = f := by
  let e := i.subIso hi hr
  refine ⟨e.symm.hom ∘ₒ f.toRange, e.symm.surjective.comp f.toRange_surjective, ?_⟩
  exact Hom.ext (fun x => congrArg f.range.incl (e.apply_symm_apply (f.toRange x)))

lemma sameKer (f : X ⟶ₒ A) (g : X ⟶ₒ B)
    (hf : Surjective f) (hg : Surjective g) (e : f.ker = g.ker) :
    ∃ i : A ≅ₒ B, i.hom ∘ₒ f = g := by
  let l := f.quotIso hf e
  let r := g.quotIso hg rfl
  refine ⟨l.symm.trans r, Hom.ext fun x => ?_⟩
  have h : l.symm (f x) = g.ker.proj x := l.symm_apply_apply (g.ker.proj x)
  exact congrArg r h

/-- Using a bottom cut with the top already intersected. -/
lemma ker_cls {K T U : X.Cut} (h : K = T ⊓ U) :
    (K.cls T).ker = T.incl.comap U := by
  have e : T.incl.comap T = ⊤ :=
    top_unique (fun x _ => T.incl_mem x)
  rw [Cut.cls_ker_eq, h, Hom.comap_inf, e, top_inf_eq]

variable {X' A' B' D : C.Obj}

/-- Compare spans when we have an iso on the right and surjection on sources;
on the left we have two maps into a common object, one injective. -/
lemma compare {f : A ⟶ₒ X} {g : A ⟶ₒ B} {f' : A' ⟶ₒ X'} {g' : A' ⟶ₒ B'}
    {u : A ⟶ₒ A'} {e : B ≅ₒ B'} {q : X ⟶ₒ D} {i : X' ⟶ₒ D}
    (hu : Surjective u) (hi : Injective i)
    (hl : q ∘ₒ f = i ∘ₒ f' ∘ₒ u) (hr : e.hom ∘ₒ g = g' ∘ₒ u)
    (V : B.Cut) :
    f'.map (g'.comap (e.hom.map V)) = i.comap (q.map (f.map (g.comap V))) := by
  have pre : u.comap (g'.comap (e.hom.map V)) = g.comap V := by
    rw [← Hom.comp_comap, ← hr, Hom.comp_comap, Hom.comap_map_of_injective e.injective]
  rw [← pre, ← Hom.comp_map, hl, Hom.comp_map, Hom.comap_map_of_injective hi,
    Hom.comp_map, Hom.map_comap_of_surjective hu]

end

/-! ## One row -/

variable [C.Tensor]

/-- Data characterizing the desired coefficient E: embedded in a quotient
as the image of P. -/
structure Coefficient {Y E D : C.Obj} (P Q : Y.Cut) (q : Y ⟶ₒ D) (i : E ⟶ₒ D) : Prop where
  ker : q.ker = Q
  inj : Injective i
  range : i.range = q.map P

omit [C.Tensor] in
lemma Coefficient.standard {Y : C.Obj} (P Q : Y.Cut) :
    Coefficient P Q Q.proj (Q.proj.map P).incl :=
  ⟨Q.ker_proj, Cut.incl_injective _, Cut.range_incl _⟩

/-- Presentation of a lane B. -/
structure Presents {X Y A B : C.Obj} (U V : X.Cut) (P Q : Y.Cut)
    (f : A ⟶ₒ X ⊗ₒ Y) (g : A ⟶ₒ B) : Prop where
  range : f.range = U ⊗ₛ P
  ker : g.ker = f.comap (V.cross Q)
  surj : Surjective g

variable [C.TensorFlat]

lemma comap_top {X Y D : C.Obj} (q : Y ⟶ₒ D) (V : X.Cut) :
    (X.id ⊗ₕ q).comap (V ⊗ₛ ⊤) = V.cross q.ker := by
  rw [← Cut.cross_bot, Hom.comap_cross, Hom.id_comap, Hom.comap_bot]

/-- The presented object B is an interval with the desired coefficient.
Also the presentation maps onto the standard presentation of this interval. -/
lemma one {X Y A B E D : C.Obj} {U V : X.Cut} {P Q : Y.Cut}
    {f : A ⟶ₒ X ⊗ₒ Y} {g : A ⟶ₒ B} (h : Presents U V P Q f g)
    {q : Y ⟶ₒ D} {i : E ⟶ₒ D} (c : Coefficient P Q q i)
    {T K : (X ⊗ₒ E).Cut} (hT : T = U ⊗ₛ ⊤) (hK : K = T ⊓ V ⊗ₛ ⊤) :
    ∃ (e : B ≅ₒ K.interval T) (u : A ⟶ₒ T.sub),
      Surjective u ∧
      (X.id ⊗ₕ q) ∘ₒ f = (X.id ⊗ₕ i) ∘ₒ T.incl ∘ₒ u ∧
      e.hom ∘ₒ g = K.cls T ∘ₒ u := by
  obtain ⟨u, hu, w⟩ := liftSurj ((X.id ⊗ₕ q) ∘ₒ f) ((X.id ⊗ₕ i) ∘ₒ T.incl)
    ((Hom.id_tens_injective c.inj X.flat).comp T.incl_injective)
    (by rw [Hom.range_comp, Hom.range_comp, Cut.range_incl, h.range, hT, Hom.map_tens,
        Hom.map_tens, Hom.map_top, c.range])
  have hk : g.ker = (K.cls T ∘ₒ u).ker := by
    rw [h.ker, ← c.ker, ← comap_top, ← Hom.comp_comap, ← w,
      Hom.comp_comap, Hom.comp_comap, comap_top,
      Hom.ker_eq_bot.mpr c.inj, Cut.cross_bot, Hom.ker_comp, ker_cls hK]
  obtain ⟨e, he⟩ := sameKer g (K.cls T ∘ₒ u) h.surj ((K.cls_surjective T).comp hu) hk
  exact ⟨e, u, hu, w.symm, he⟩

/-! ## Summation -/

variable {R : Type} [Finite R]

omit [C.TensorFlat] in
/-- Add the left-leg identities. -/
lemma sum_left [DecidableEq R] {X Z : C.Obj} {Y E D A A' : R → C.Obj}
    {f : ∀ r, A r ⟶ₒ X ⊗ₒ Y r} {f' : ∀ r, A' r ⟶ₒ X ⊗ₒ E r}
    {q : ∀ r, Y r ⟶ₒ D r} {i : ∀ r, E r ⟶ₒ D r}
    {u : ∀ r, A r ⟶ₒ A' r}
    (h : ∀ r, (X.id ⊗ₕ q r) ∘ₒ f r = (X.id ⊗ₕ i r) ∘ₒ f' r ∘ₒ u r)
    {j : ∀ r, Y r ⟶ₒ Z} {p : Z ⟶ₒ C.pi D}
    (hp : ∀ r, p ∘ₒ j r = single D r ∘ₒ q r)
    {F : C.pi A ⟶ₒ X ⊗ₒ Z} {F' : C.pi A' ⟶ₒ X ⊗ₒ C.pi E}
    (hF : ∀ r, F ∘ₒ single A r = (X.id ⊗ₕ j r) ∘ₒ f r)
    (hF' : ∀ r, F' ∘ₒ single A' r = (X.id ⊗ₕ single E r) ∘ₒ f' r) :
    (X.id ⊗ₕ p) ∘ₒ F = (X.id ⊗ₕ Hom.piMap i) ∘ₒ F' ∘ₒ Hom.piMap u := by
  apply Hom.pi_coext
  intro r
  have comp {T P Q D : C.Obj} (b : Q ⟶ₒ D) (a : P ⟶ₒ Q) (g : T ⟶ₒ X ⊗ₒ P) :
      (X.id ⊗ₕ b) ∘ₒ (X.id ⊗ₕ a) ∘ₒ g = (X.id ⊗ₕ (b ∘ₒ a)) ∘ₒ g := by
    rw [Hom.tens_comp_tens_assoc, Hom.id_comp]
  simp only [Hom.assoc, hF, Hom.piMap_single]
  rw [← Hom.assoc F', hF', Hom.assoc, comp, comp, hp, Hom.piMap_single,
    ← comp, h, comp]

omit [C.TensorFlat] [C.Tensor] in
lemma sum_right {A A' B B' : R → C.Obj} {e : ∀ r, B r ≅ₒ B' r}
    {g : ∀ r, A r ⟶ₒ B r} {g' : ∀ r, A' r ⟶ₒ B' r} {u : ∀ r, A r ⟶ₒ A' r}
    (h : ∀ r, (e r).hom ∘ₒ g r = g' r ∘ₒ u r) :
    (Iso.pi e).hom ∘ₒ Hom.piMap g = Hom.piMap g' ∘ₒ Hom.piMap u :=
  congrArg Hom.piMap (funext h)

variable [C.Full] {A : Type} [Finite A] (L : Letter C A R) (s : Sites C)

section

variable (θ : A × Bool → Θ)

abbrev tops (r : R) := (L.rowT s θ r).sub

abbrev classes (r : R) : tops L s θ r ⟶ₒ L.rowObj s θ r :=
  (L.rowK s θ r).cls (L.rowT s θ r)

omit [C.TensorFlat] in
lemma incl_single [inst : DecidableEq R] (r : R) :
    L.incl s θ ∘ₒ single (tops L s θ) r =
      ((s.host θ).id ⊗ₕ single L.coeff r) ∘ₒ (L.rowT s θ r).incl := by
  have e := Subsingleton.elim inst (fun x y => Classical.propDecidable (x = y))
  subst inst
  classical
  rw [Letter.incl, Hom.descPi_comp_single]

variable [Slot.Core C] [C.TensorVol]

omit [Finite R] in
/-- Apply the one-row lemma. This type wraps the interval as a row object. -/
lemma oneLetter (r : R) {Y D W B : C.Obj} {P Q : Y.Cut}
    {f : W ⟶ₒ s.ambient θ Y} {g : W ⟶ₒ B}
    (h : Presents (box s (L.mate r) θ) (cross s (L.mate r) θ) P Q f g)
    {q : Y ⟶ₒ D} {i : L.coeff r ⟶ₒ D} (c : Coefficient P Q q i) :
    ∃ (e : B ≅ₒ L.rowObj s θ r) (u : W ⟶ₒ tops L s θ r),
      Surjective u ∧
      ((s.host θ).id ⊗ₕ q) ∘ₒ f =
        ((s.host θ).id ⊗ₕ i) ∘ₒ (L.rowT s θ r).incl ∘ₒ u ∧
      e.hom ∘ₒ g = classes L s θ r ∘ₒ u :=
  one h c (rowT_eq s L θ r) (rowK_eq s L θ r)

/-- Compare preimage constructions as in `compare`, at the sum of spans.
The external arrow `p` carries out the quotient projections row by row. -/
lemma rows [DecidableEq R]
    {Y D W B : R → C.Obj} {P Q : ∀ r, (Y r).Cut}
    {f : ∀ r, W r ⟶ₒ s.ambient θ (Y r)} {g : ∀ r, W r ⟶ₒ B r}
    (h : ∀ r, Presents (box s (L.mate r) θ) (cross s (L.mate r) θ)
      (P r) (Q r) (f r) (g r))
    {q : ∀ r, Y r ⟶ₒ D r} {i : ∀ r, L.coeff r ⟶ₒ D r}
    (c : ∀ r, Coefficient (P r) (Q r) (q r) (i r))
    {Z : C.Obj} {j : ∀ r, Y r ⟶ₒ Z} {F : C.pi W ⟶ₒ s.ambient θ Z}
    (hF : ∀ r, F ∘ₒ single W r = ((s.host θ).id ⊗ₕ j r) ∘ₒ f r)
    {p : Z ⟶ₒ C.pi D} (hp : ∀ r, p ∘ₒ j r = single D r ∘ₒ q r) :
    ∃ e : ∀ r, B r ≅ₒ L.rowObj s θ r,
      ∀ V, L.pre s θ ((Iso.pi e).hom.map V) =
        ((s.host θ).id ⊗ₕ Hom.piMap i).comap
          (((s.host θ).id ⊗ₕ p).map (F.map ((Hom.piMap g).comap V))) := by
  choose e u hu hl hr using fun r => oneLetter L s θ r (h r) (c r)
  refine ⟨e, ?_⟩
  have hi := Hom.injective_piMap (fun r => (c r).inj)
  exact compare (Hom.surjective_piMap hu) (Hom.id_tens_injective hi (s.host θ).flat)
    (sum_left hl hp hF (incl_single L s θ)) (sum_right hr)

end

variable [Slot.Core C] [C.TensorVol]

/-- Admissibility via presentations. -/
lemma read [DecidableEq R]
    {Y D : R → C.Obj} {P Q : ∀ r, (Y r).Cut}
    {W B : (A × Bool → Θ) → R → C.Obj}
    {f : ∀ θ r, W θ r ⟶ₒ s.ambient θ (Y r)} {g : ∀ θ r, W θ r ⟶ₒ B θ r}
    (h : ∀ θ r, Presents (box s (L.mate r) θ) (cross s (L.mate r) θ)
      (P r) (Q r) (f θ r) (g θ r))
    {q : ∀ r, Y r ⟶ₒ D r} {i : ∀ r, L.coeff r ⟶ₒ D r}
    (c : ∀ r, Coefficient (P r) (Q r) (q r) (i r))
    {Z : C.Obj} {j : ∀ r, Y r ⟶ₒ Z} {F : ∀ θ, C.pi (W θ) ⟶ₒ s.ambient θ Z}
    (hF : ∀ θ r, F θ ∘ₒ single (W θ) r = ((s.host θ).id ⊗ₕ j r) ∘ₒ f θ r)
    (hp : ∃ p : Z ⟶ₒ C.pi D, ∀ r, p ∘ₒ j r = single D r ∘ₒ q r) :
    ∃ e : ∀ θ r, B θ r ≅ₒ L.rowObj s θ r,
      ∀ V : ∀ θ, (C.pi (B θ)).Cut,
        s.Adm (fun θ => (F θ).map ((Hom.piMap (g θ)).comap (V θ))) →
        L.Adm s (fun θ => (Iso.pi (e θ)).hom.map (V θ)) := by
  obtain ⟨p, hp⟩ := hp
  choose e he using fun θ => rows L s θ (h θ) c (hF θ) hp
  refine ⟨e, fun V hV => ?_⟩
  exact ((hV.map p).comap (Hom.piMap i)).congr (fun θ => (he θ (V θ)).symm)

omit [C.TensorFlat] [C.Full] [Slot.Core C] [C.TensorVol] in
/-- External coordinate selector. Restrict to some of the sectors and
apply the specified arrow in each. -/
lemma select [DecidableEq R] {S : Type} [Finite S] [DecidableEq S] (X : S → C.Obj)
    (Y : C.Obj) {ι : R → S} (hι : Injective ι)
    {D : R → C.Obj} (q : ∀ r, Y ⊗ₒ X (ι r) ⟶ₒ D r) :
    ∃ p : Y ⊗ₒ C.pi X ⟶ₒ C.pi D,
      ∀ r, p ∘ₒ (Y.id ⊗ₕ single X (ι r)) = single D r ∘ₒ q r := by
  refine ⟨Hom.pi (fun r => q r ∘ₒ (Y.id ⊗ₕ eval X (ι r))), fun r => ?_⟩
  apply Hom.pi_ext
  intro r'
  rw [← Hom.assoc, Hom.eval_pi, ← Hom.assoc (eval D r'),
    Hom.assoc, Hom.tens_comp_tens]
  by_cases h : r' = r
  · subst r'
    simp
  · simp [eval_single_of_ne D h, eval_single_of_ne X (hι.ne h)]

end OAI.NumberTheory.BSD.C11.Startup.Repack
