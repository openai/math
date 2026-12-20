module

public import OAI.NumberTheory.BSD.C08.Replace.MObj
public import OAI.NumberTheory.BSD.C08.Induce.API
public import OAI.NumberTheory.BSD.C08.Core.API
public import OAI.NumberTheory.BSD.C03.TensPi
public import OAI.NumberTheory.BSD.C08.Pose.Add
import OAI.NumberTheory.BSD.Cat.LinkCut
import OAI.NumberTheory.BSD.C08.Pose.Seg
import OAI.NumberTheory.BSD.C03.Strict
import OAI.NumberTheory.BSD.Cat.Neutral.Semistable
import OAI.NumberTheory.BSD.Cat.IsoCut
import OAI.NumberTheory.BSD.C08.Pose.Price

/-!
# Lifting intervals

For a slot of a restriction family, a code lifts to a cut on
slot ⊗ ambient. Here we pair intervals: if a pose has code endpoints
we can lift both, and we allow an ambient identification in doing so.
We pair cuts on the intervals when the preimages lift. The length and
degree formulas and PP closure carry over.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj

namespace OAI.NumberTheory.ShaFiniteness.Stage.AddFun.Link

variable {C : Stage} [C.Tensor]
variable {S X Y X' Y' : C.Obj}

def tensExtend (l : S.tensLeft.Link X X') (H : C.Obj) :
    S.tensLeft.Link (X ⊗ₒ H) (X' ⊗ₒ H) where
  iso := (S.assoc X H).symm.trans (l.iso.tens (.refl H))

variable {l : S.tensLeft.Link X X'} {m : S.tensLeft.Link Y Y'}

theorem relHom.tensExtend {f : X ⟶ₒ Y} {f' : X' ⟶ₒ Y'} (h : l.relHom m f f')
    {H K : C.Obj} (g : H ⟶ₒ K) :
    (l.tensExtend H).relHom (m.tensExtend K) (f ⊗ₕ g) (f' ⊗ₕ g) := by
  rw [relHom_iff_sq]
  have e := (assoc_sq S.id f g).vinv.vert (h.sq.tens (Sq.vid g))
  exact e

variable (l m)

theorem tensExtend_prodTens (H : C.Obj) :
    ((l.prod m).tensExtend H).relIso ((l.tensExtend H).prod (m.tensExtend H))
      (prodTens X Y H) (prodTens X' Y' H) := by
  apply rel_into_prod
  · rw [fst_prodTens, fst_prodTens]
    exact (l.rel_fst m).tensExtend _
  · rw [snd_prodTens, snd_prodTens]
    exact (l.rel_snd m).tensExtend _

theorem tensExtend_tensProd (H K : C.Obj) :
    (l.tensExtend (H ×ₒ K)).relIso ((l.tensExtend H).prod (l.tensExtend K))
      (tensProd X H K) (tensProd X' H K) := by
  apply rel_into_prod
  · rw [fst_tensProd, fst_tensProd]
    exact l.rel_id.tensExtend _
  · rw [snd_tensProd, snd_tensProd]
    exact l.rel_id.tensExtend _

end OAI.NumberTheory.ShaFiniteness.Stage.AddFun.Link

namespace OAI.NumberTheory.BSD.AC.Bundle.Iso

variable {A : AC} [A.Tensor]
variable {S X X' Y Y' : A.Bundle}
variable (ℓ : S ⊗ᵦ X ≅ᵦ X') (m : S ⊗ᵦ Y ≅ᵦ Y')

def asTensLink : S.fiber.tensLeft.Link X.fiber X'.fiber where
  iso := ℓ.fiber

def tensPair : S ⊗ᵦ (X ×ᵦ Y) ≅ᵦ X' ×ᵦ Y' :=
  (S.tensProd X Y).trans (ℓ.prod m)

def tensExtend (H : A.Bundle) : S ⊗ᵦ X ⊗ᵦ H ≅ᵦ X' ⊗ᵦ H :=
  (S.assoc X H).symm.trans (ℓ.tens (.refl H))

theorem tensPair_asTensLink :
    (ℓ.tensPair m).asTensLink = ℓ.asTensLink.prod m.asTensLink := rfl

theorem tensExtend_asTensLink (H : A.Bundle) :
    (ℓ.tensExtend H).asTensLink = ℓ.asTensLink.tensExtend H.fiber := rfl

end OAI.NumberTheory.BSD.AC.Bundle.Iso

namespace OAI.NumberTheory.BSD.AC.Bundle.Pose

variable {A : AC} [A.Tensor] {S : A.Bundle}
variable {C₁ C₂ C₃ C₄ C₁' C₂' C₃' C₄' X₁ X₂ X₃ X₄ Y₁ Y₂ Y₃ Y₄ : A.Bundle}
variable (ℓ₁ : S ⊗ᵦ C₁ ≅ᵦ C₁') (P₁ : C₁.Pose X₁) (Q₁ : C₁'.Pose Y₁)
variable (ℓ₂ : S ⊗ᵦ C₂ ≅ᵦ C₂') (P₂ : C₂.Pose X₂) (Q₂ : C₂'.Pose Y₂)
variable (ℓ₃ : S ⊗ᵦ C₃ ≅ᵦ C₃') (P₃ : C₃.Pose X₃) (Q₃ : C₃'.Pose Y₃)
variable (ℓ₄ : S ⊗ᵦ C₄ ≅ᵦ C₄') (P₄ : C₄.Pose X₄) (Q₄ : C₄'.Pose Y₄)

/-- Descents from ambient maps related by tensoring on the left.
No hypotheses here on the intervals viewed as objects; this predicate
is used in conjunction with `LiftPos`. -/
def PairDesc (f : X₁ ⟶ᵦ X₂) (g : Y₁ ⟶ᵦ Y₂) : Prop :=
  ∃ (a : C₁ ⟶ᵦ C₂) (b : C₁' ⟶ᵦ C₂'),
    P₁.Desc P₂ a f ∧ Q₁.Desc Q₂ b g ∧
    ℓ₁.asTensLink.relHom ℓ₂.asTensLink a.fiber b.fiber

namespace PairDesc

theorem id : PairDesc ℓ₁ P₁ Q₁ ℓ₁ P₁ Q₁ X₁.id Y₁.id :=
  ⟨_, _, .id _, .id _, ℓ₁.asTensLink.rel_id⟩

theorem zero : PairDesc ℓ₁ P₁ Q₁ ℓ₂ P₂ Q₂ 0 0 :=
  ⟨_, _, .zero .., .zero .., ℓ₁.asTensLink.rel_zero ℓ₂.asTensLink⟩

theorem fst :
    PairDesc (ℓ₁.tensPair ℓ₂) (P₁.prod P₂) (Q₁.prod Q₂) ℓ₁ P₁ Q₁ (X₁.fst X₂) (Y₁.fst Y₂) :=
  ⟨_, _, .fst .., .fst .., ℓ₁.asTensLink.rel_fst ℓ₂.asTensLink⟩

theorem snd :
    PairDesc (ℓ₁.tensPair ℓ₂) (P₁.prod P₂) (Q₁.prod Q₂) ℓ₂ P₂ Q₂ (X₁.snd X₂) (Y₁.snd Y₂) :=
  ⟨_, _, .snd .., .snd .., ℓ₁.asTensLink.rel_snd ℓ₂.asTensLink⟩

variable {ℓ₁ P₁ Q₁ ℓ₂ P₂ Q₂ ℓ₃ P₃ Q₃ ℓ₄ P₄ Q₄}
variable {f : X₁ ⟶ᵦ X₂} {g : Y₁ ⟶ᵦ Y₂}

theorem add {f' g'} (h : PairDesc ℓ₁ P₁ Q₁ ℓ₂ P₂ Q₂ f g)
    (h' : PairDesc ℓ₁ P₁ Q₁ ℓ₂ P₂ Q₂ f' g') :
    PairDesc ℓ₁ P₁ Q₁ ℓ₂ P₂ Q₂ (f + f') (g + g') := by
  obtain ⟨_, _, p, q, t⟩ := h
  obtain ⟨_, _, p', q', t'⟩ := h'
  exact ⟨_, _, p.add p', q.add q', t.add t'⟩

theorem neg (h : PairDesc ℓ₁ P₁ Q₁ ℓ₂ P₂ Q₂ f g) :
    PairDesc ℓ₁ P₁ Q₁ ℓ₂ P₂ Q₂ (-f) (-g) := by
  obtain ⟨_, _, p, q, t⟩ := h
  exact ⟨_, _, p.neg, q.neg, t.neg⟩

theorem comp {f' g'} (h' : PairDesc ℓ₂ P₂ Q₂ ℓ₃ P₃ Q₃ f' g')
    (h : PairDesc ℓ₁ P₁ Q₁ ℓ₂ P₂ Q₂ f g) :
    PairDesc ℓ₁ P₁ Q₁ ℓ₃ P₃ Q₃ (f' ∘ᵦ f) (g' ∘ᵦ g) := by
  obtain ⟨_, _, p, q, t⟩ := h
  obtain ⟨_, _, p', q', t'⟩ := h'
  exact ⟨_, _, p'.comp p, q'.comp q, t'.comp t⟩

theorem prod {f' g'} (h : PairDesc ℓ₁ P₁ Q₁ ℓ₂ P₂ Q₂ f g)
    (h' : PairDesc ℓ₁ P₁ Q₁ ℓ₃ P₃ Q₃ f' g') :
    PairDesc ℓ₁ P₁ Q₁ (ℓ₂.tensPair ℓ₃) (P₂.prod P₃) (Q₂.prod Q₃)
      (f.prod f') (g.prod g') := by
  obtain ⟨_, _, p, q, t⟩ := h
  obtain ⟨_, _, p', q', t'⟩ := h'
  exact ⟨_, _, p.prod p', q.prod q', t.prod t'⟩

theorem prodMap {f' g'} (h : PairDesc ℓ₁ P₁ Q₁ ℓ₂ P₂ Q₂ f g)
    (h' : PairDesc ℓ₃ P₃ Q₃ ℓ₄ P₄ Q₄ f' g') :
    PairDesc (ℓ₁.tensPair ℓ₃) (P₁.prod P₃) (Q₁.prod Q₃)
      (ℓ₂.tensPair ℓ₄) (P₂.prod P₄) (Q₂.prod Q₄)
      (f.prodMap f') (g.prodMap g') :=
  (h.comp (fst ..)).prod (h'.comp (snd ..))

end PairDesc
end OAI.NumberTheory.BSD.AC.Bundle.Pose

/-! ## Lifts -/

open OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD.MObj
open AC Bundle.Pose

variable {A : AC} [A.Tensor] {pr : Set Nat.Primes}
variable {V : PlaceEnv A pr} {G : PhaseGroup} {R : Rot V G}
variable (x : MObj R) (B : Box) (K : SlotKey G) (w : ℝ)
local notation "S" => x.bag B K w
variable {C C' D D' X X' Y Y' : A.Bundle}
variable (ℓ : x.bag B K w ⊗ᵦ C ≅ᵦ C') (P : C.Pose X) (Q : C'.Pose X')

/-- Slot induction on ambient cuts. -/
structure LiftBase (U : C.Cut) (U' : C'.Cut) : Prop where
  bagGood : x.masks.BagGood B K
  code : R.Code C U
  eq : ℓ.fiber.hom.map (x.masks.liftBag R B K w C U) = U'

/-- Lift of poses. -/
structure LiftPos : Prop where
  lo : x.LiftBase B K w ℓ P.lo Q.lo
  hi : x.LiftBase B K w ℓ P.hi Q.hi

/-- Pairing on cuts in posed intervals (reducible alias). -/
abbrev LiftCut (T : X.Cut) (T' : X'.Cut) : Prop :=
  x.LiftBase B K w ℓ (P.pre T) (Q.pre T')

variable {x B K w ℓ P Q}
variable {m : x.bag B K w ⊗ᵦ D ≅ᵦ D'} {P₂ : D.Pose Y} {Q₂ : D'.Pose Y'}
variable {U : C.Cut} {U' : C'.Cut} {T : X.Cut} {T' : X'.Cut}

local notation "LB" => x.LiftBase B K w
local notation "LC" => x.LiftCut B K w
local notation "LP" => x.LiftPos B K w

theorem LiftBase.neutral (h : LB ℓ U U') : C.Neutral := h.code.neutral

theorem LiftBase.good (h : LB ℓ U U') : C.Good U := h.code.good

theorem LiftPos.bagGood (h : LP ℓ P Q) : x.masks.BagGood B K := h.lo.bagGood

theorem LiftPos.neutral (h : LP ℓ P Q) : C.Neutral := h.lo.neutral

theorem LiftPos.bot (h : LP ℓ P Q) : LC ℓ P Q ⊥ ⊥ := h.lo

theorem LiftPos.top (h : LP ℓ P Q) : LC ℓ P Q ⊤ ⊤ := h.hi

theorem LiftBase.congr (h : LB ℓ U U') {V V'} (e : U = V) (e' : U' = V') :
    LB ℓ V V' := e ▸ e' ▸ h

theorem LiftBase.unique (h : LB ℓ U U') {V'} (k : LB ℓ U V') : U' = V' :=
  h.eq.symm.trans k.eq

theorem LiftBase.exists (ℓ : x.bag B K w ⊗ᵦ C ≅ᵦ C')
    (b : x.masks.BagGood B K) (c : R.Code C U) :
    ∃ U', LB ℓ U U' :=
  ⟨_, b, c, rfl⟩

theorem LiftCut.liftBase (h : LC ℓ P Q T T') :
    LB ℓ (P.pre T) (Q.pre T') := h

theorem LiftCut.congr (h : LC ℓ P Q T T') {Z Z'} (e : T = Z) (e' : T' = Z') :
    LC ℓ P Q Z Z' := e ▸ e' ▸ h

theorem LiftCut.unique (h : LC ℓ P Q T T') {Z'} (k : LC ℓ P Q T Z') : T' = Z' :=
  Q.pre_injective (h.liftBase.unique k.liftBase)

theorem LiftCut.good (h : LC ℓ P Q T T') : X.Good T :=
  (P.good_pre T).mp h.liftBase.good

variable [A.Ambient] [R.Rich] [InduceAPI]
local notation "cβ" => x.x.rho * Profile.comass (K.profile B)

theorem LiftBase.law (h : LB ℓ U U') : x.masks.BagLiftLaw R B K :=
  (x.good.induce x.full).bag h.bagGood

theorem LiftBase.good' (h : LB ℓ U U') : C'.Good U' := by
  rw [← h.eq, ℓ.good_map]
  exact h.law.good h.code w

theorem LiftBase.len (h : LB ℓ U U') : len U' = len U * (S).rank := by
  rw [← h.eq, ℓ.fiber.hom_len_map]
  exact h.law.length h.code w |>.trans (mul_comm ..)

theorem LiftBase.price (h : LB ℓ U U') :
    C'.price U' = HeckeWeil.AR.len U * (S).mass + C.price U * cβ := by
  rw [← h.eq, ℓ.price_map]
  exact h.law.price h.code w

theorem LiftCut.good' (h : LC ℓ P Q T T') : X'.Good T' :=
  (Q.good_pre _).mp h.liftBase.good'

theorem LiftCut.len (h : LC ℓ P Q T T') (p : LP ℓ P Q) :
    len T' = len T * (S).rank := by
  have e := h.liftBase.len
  rw [P.len_pre, Q.len_pre, p.lo.len, add_mul] at e
  exact add_right_cancel e

theorem LiftPos.rank (p : LP ℓ P Q) :
    X'.rank = X.rank * (S).rank :=
  p.top.len p

theorem LiftCut.price (h : LC ℓ P Q T T') (p : LP ℓ P Q) :
    X'.price T' = HeckeWeil.AR.len T * (S).mass + X.price T * cβ := by
  have e := h.liftBase.price
  rw [P.price_pre h.good, Q.price_pre h.good', P.len_pre, p.lo.price,
    add_mul, add_mul] at e
  exact add_left_cancel (e.trans (by ac_rfl))

theorem LiftPos.mass (p : LP ℓ P Q) :
    X'.mass = X.rank * (S).mass + X.mass * cβ := by
  have e := p.top.price p
  rw [X.price_top, X'.price_top] at e
  exact e

/-! ## Lattice and maps -/

variable [CoreAPI] {W : C.Cut} {W' : C'.Cut} {Z : X.Cut} {Z' : X'.Cut}

namespace LiftBase

theorem inf (h : LB ℓ U U') (k : LB ℓ W W') : LB ℓ (U ⊓ W) (U' ⊓ W') := by
  refine ⟨h.bagGood, h.code.inf k.code, ?_⟩
  rw [h.law.inf h.code k.code w, ℓ.fiber.hom_map_inf, h.eq, k.eq]

theorem sup (h : LB ℓ U U') (k : LB ℓ W W') : LB ℓ (U ⊔ W) (U' ⊔ W') := by
  refine ⟨h.bagGood, h.code.sup k.code, ?_⟩
  rw [h.law.sup h.code k.code w, Hom.map_sup, h.eq, k.eq]

theorem mono (h : LB ℓ U U') (k : LB ℓ W W') (e : U ≤ W) : U' ≤ W' :=
  inf_eq_left.mp (((h.inf k).congr (inf_eq_left.mpr e) rfl).unique h)

theorem gap (h : LB ℓ U U') (k : LB ℓ W W') :
    gap U' W' = gap U W * (S).rank := by
  rw [gap_eq, gap_eq, h.len, (h.inf k).len, sub_mul]

theorem dist (h : LB ℓ U U') (k : LB ℓ W W') :
    dist U' W' = dist U W * (S).rank := by
  rw [dist_eq_d1, dist_eq_d1, d1_eq, d1_eq, h.gap k, k.gap h, add_mul]

theorem map (h : LB ℓ U U') (n : D.Neutral) (a : C ⟶ᵦ D) (a' : C' ⟶ᵦ D')
    (t : ℓ.asTensLink.relHom m.asTensLink a.fiber a'.fiber) :
    LB m (a.fiber.map U) (a'.fiber.map U') := by
  refine ⟨h.bagGood, h.code.map a n, ?_⟩
  rw [h.law.map h.code a n w, ← h.eq]
  exact t.sq.w_map _

theorem comap (h : LB ℓ U U') (n : D.Neutral) (a : D ⟶ᵦ C) (a' : D' ⟶ᵦ C')
    (t : m.asTensLink.relHom ℓ.asTensLink a.fiber a'.fiber) :
    LB m (a.fiber.comap U) (a'.fiber.comap U') := by
  refine ⟨h.bagGood, h.code.comap a n, ?_⟩
  rw [h.law.comap h.code a n w, ← h.eq]
  exact t.sq.w_map_comap _

theorem prod {V V'} (h : LB ℓ U U') (k : LB m V V') :
    LB (ℓ.tensPair m) (U.prod V) (U'.prod V') := by
  have n := h.neutral.prod k.neutral
  let i := ℓ.tensPair m
  have a := h.comap (m := i) n (C.fst D) (C'.fst D') (ℓ.asTensLink.rel_fst m.asTensLink)
  have b := k.comap (m := i) n (C.snd D) (C'.snd D') (ℓ.asTensLink.rel_snd m.asTensLink)
  exact without_expected_type a.inf b

end LiftBase

namespace LiftCut

theorem inf (h : LC ℓ P Q T T') (k : LC ℓ P Q Z Z') :
    LC ℓ P Q (T ⊓ Z) (T' ⊓ Z') :=
  (h.liftBase.inf k.liftBase).congr (P.pre_inf ..).symm (Q.pre_inf ..).symm

theorem sup (h : LC ℓ P Q T T') (k : LC ℓ P Q Z Z') :
    LC ℓ P Q (T ⊔ Z) (T' ⊔ Z') :=
  (h.liftBase.sup k.liftBase).congr (P.pre_sup ..).symm (Q.pre_sup ..).symm

theorem mono (h : LC ℓ P Q T T') (k : LC ℓ P Q Z Z') (e : T ≤ Z) : T' ≤ Z' :=
  Q.pre_le_pre.mp (h.liftBase.mono k.liftBase (P.pre_mono e))

theorem gap (h : LC ℓ P Q T T') (k : LC ℓ P Q Z Z') :
    gap T' Z' = gap T Z * (S).rank := by
  rw [← Q.gap_pre, ← P.gap_pre]
  exact h.liftBase.gap k.liftBase

theorem dist (h : LC ℓ P Q T T') (k : LC ℓ P Q Z Z') :
    dist T' Z' = dist T Z * (S).rank := by
  rw [← Q.dist_pre, ← P.dist_pre]
  exact h.liftBase.dist k.liftBase

theorem map (h : LC ℓ P Q T T') (k : LP m P₂ Q₂)
    {f g} (d : PairDesc ℓ P Q m P₂ Q₂ f g) :
    LC m P₂ Q₂ (f.fiber.map T) (g.fiber.map T') := by
  obtain ⟨a, b, p, q, r⟩ := d
  exact (k.lo.sup (h.liftBase.map k.neutral a b r)).congr (p.pre_map _).symm (q.pre_map _).symm

theorem comap (h : LC ℓ P Q T T') (k : LP m P₂ Q₂)
    {f g} (d : PairDesc m P₂ Q₂ ℓ P Q f g) :
    LC m P₂ Q₂ (f.fiber.comap T) (g.fiber.comap T') := by
  obtain ⟨a, b, p, q, r⟩ := d
  exact (k.hi.inf (h.liftBase.comap k.neutral a b r)).congr
    (p.pre_comap _).symm (q.pre_comap _).symm

theorem prod {V V'} (h : LC ℓ P Q T T') (k : LC m P₂ Q₂ V V') :
    LC (ℓ.tensPair m) (P.prod P₂) (Q.prod Q₂) (T.prod V) (T'.prod V') :=
  (h.liftBase.prod k.liftBase).congr (P.pre_prod ..).symm (Q.pre_prod ..).symm

end LiftCut

theorem LiftBase.part (h : LB ℓ U U') (p : LP ℓ P Q) :
    LC ℓ P Q (P.part U) (Q.part U') :=
  (p.hi.inf (p.lo.sup h)).congr (P.pre_part ..).symm (Q.pre_part ..).symm

namespace LiftPos

theorem exists_cut (p : LP ℓ P Q) (c : R.Code C (P.pre T)) :
    ∃ T', LC ℓ P Q T T' := by
  obtain ⟨_, h⟩ := LiftBase.exists ℓ p.bagGood c
  exact ⟨_, (h.part p).congr (P.part_pre _) rfl⟩

theorem prod (h : LP ℓ P Q) (k : LP m P₂ Q₂) :
    LP (ℓ.tensPair m) (P.prod P₂) (Q.prod Q₂) where
  lo := (h.lo.prod k.lo).congr (P.prod_lo ..).symm (Q.prod_lo ..).symm
  hi := (h.hi.prod k.hi).congr (P.prod_hi ..).symm (Q.prod_hi ..).symm

variable {f : X ⟶ᵦ Y} {g : X' ⟶ᵦ Y'}

theorem ker (h : LP ℓ P Q) (k : LP m P₂ Q₂)
    (d : PairDesc ℓ P Q m P₂ Q₂ f g) :
    LC ℓ P Q f.fiber.ker g.fiber.ker :=
  k.bot.comap h d

theorem range (h : LP ℓ P Q) (k : LP m P₂ Q₂)
    (d : PairDesc ℓ P Q m P₂ Q₂ f g) :
    LC m P₂ Q₂ f.fiber.range g.fiber.range :=
  h.top.map k d

theorem strict (h : LP ℓ P Q) (k : LP m P₂ Q₂)
    (d : PairDesc ℓ P Q m P₂ Q₂ f g) (s : f.IsStrict) : g.IsStrict := by
  have e : X.rank = len f.fiber.ker + len f.fiber.range := by
    rw [Hom.len_ker_eq_sub]
    exact (sub_add_cancel ..).symm
  rw [g.isStrict_iff, h.mass, (h.ker k d).price h, (h.range k d).price k,
    f.isStrict_iff.mp s, e, add_mul, add_mul]
  ac_rfl

open Function

theorem injective (h : LP ℓ P Q) (k : LP m P₂ Q₂)
    (d : PairDesc ℓ P Q m P₂ Q₂ f g) (i : Injective f.obj) : Injective g.obj := by
  rw [← g.injective_iff, ← Hom.ker_eq_bot]
  exact ((h.ker k d).congr (Hom.ker_eq_bot.mpr (f.injective_iff.mpr i)) rfl).unique h.bot

theorem surjective (h : LP ℓ P Q) (k : LP m P₂ Q₂)
    (d : PairDesc ℓ P Q m P₂ Q₂ f g) (s : Surjective f.obj) : Surjective g.obj := by
  obtain ⟨hs, i⟩ := f.surjective_iff.mp s
  rw [g.surjective_iff, ← Hom.range_eq_top]
  exact ⟨h.strict k d hs, ((h.range k d).congr (Hom.range_eq_top.mpr i) rfl).unique k.top⟩

section
variable {E E' H H' : A.Bundle} {n : x.bag B K w ⊗ᵦ E ≅ᵦ E'}
variable {P₃ : E.Pose H} {Q₃ : E'.Pose H'} {f₂ : Y ⟶ᵦ H} {g₂ : Y' ⟶ᵦ H'}

theorem exact (h : LP ℓ P Q) (k : LP m P₂ Q₂) (j : LP n P₃ Q₃)
    (d : PairDesc ℓ P Q m P₂ Q₂ f g) (d₂ : PairDesc m P₂ Q₂ n P₃ Q₃ f₂ g₂)
    (s : f.obj.Exact f₂.obj) : g.obj.Exact g₂.obj := by
  obtain ⟨hs, e⟩ := (f.exact_iff f₂).mp s
  exact (g.exact_iff g₂).mpr
    ⟨h.strict k d hs, ((h.range k d).congr e rfl).unique (k.ker j d₂)⟩

theorem short (h : LP ℓ P Q) (k : LP m P₂ Q₂) (j : LP n P₃ Q₃)
    (d : PairDesc ℓ P Q m P₂ Q₂ f g) (d₂ : PairDesc m P₂ Q₂ n P₃ Q₃ f₂ g₂)
    (s : f.obj.Short f₂.obj) : g.obj.Short g₂.obj :=
  ⟨h.injective k d s.injective, h.exact k j d d₂ s.exact, k.surjective j d₂ s.surjective⟩

end

theorem adm (h : LP ℓ P Q) (k : LP m P₂ Q₂)
    {a : C ⟶ᵦ D} (u : P.Adm P₂ a) (b : C' ⟶ᵦ D')
    (t : ℓ.asTensLink.relHom m.asTensLink a.fiber b.fiber) : Q.Adm Q₂ b where
  lo := (h.lo.map k.neutral a b t).mono k.lo u.lo
  hi := (h.hi.map k.neutral a b t).mono k.hi u.hi

theorem exists_pair (h : LP ℓ P Q) (k : LP m P₂ Q₂)
    {a : C ⟶ᵦ D} (u : P.Desc P₂ a f) :
    ∃ g, PairDesc ℓ P Q m P₂ Q₂ f g := by
  let b := m.hom ∘ᵦ (S).id.tens a ∘ᵦ ℓ.symm.hom
  have t : ℓ.asTensLink.relHom m.asTensLink a.fiber b.fiber := rfl
  have r := h.adm k u.adm b t
  exact ⟨_, a, b, u, Q.desc_spec Q₂ b r, t⟩

theorem «exists» (ℓ : S ⊗ᵦ C ≅ᵦ C') (P : C.Pose X)
    (b : x.masks.BagGood B K) (cl : R.Code C P.lo) (ch : R.Code C P.hi) :
    ∃ (X' : A.Bundle) (Q : C'.Pose X'), LP ℓ P Q := by
  obtain ⟨_, l⟩ := LiftBase.exists ℓ b cl
  obtain ⟨_, k⟩ := LiftBase.exists ℓ b ch
  exact ⟨_, C'.seg _ _ l.good' k.good' (l.mono k P.le),
    l.congr rfl (C'.seg_lo ..).symm, k.congr rfl (C'.seg_hi ..).symm⟩

end LiftPos
end OAI.NumberTheory.BSD.MObj
