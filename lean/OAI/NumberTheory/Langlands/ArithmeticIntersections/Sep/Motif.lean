module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Assay.PageOps
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Layout
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Tri.Displays

/-!
# Sorting shuffle products into repeated plain tensors
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep


namespace Tri
open scoped Classical

variable {F R T C R' T' C' R'' T'' C'' J : Type} [Field F]

/-- X is a J-fold repetition of motif Y (up to displays with fixed tape reindex). -/
def Fits (J : Type) (X : Tri F R T C) (Y : Tri F R' T' C') (e : T ≃ T') : Prop :=
  ∃ r c, X.Displays (Y.reps J) r e c

namespace Fits

variable {X : Tri F R T C} {Y : Tri F R' T' C'} {Z : Tri F R'' T'' C''} {e : T ≃ T'}

lemma post {r b c} (h : X.Fits J Y e) (k : Y.Displays Z r b c) :
    X.Fits J Z (e.trans b) := by
  have d : (Y.reps J).Displays (Z.reps J)
      (Equiv.prodCongr (.refl _) r) b (Equiv.prodCongr (.refl _) c) := by
    refine ⟨?_,fun _ => k.score _⟩
    simp [reps,copies,k.mat]
  obtain ⟨_,_,h⟩ := h
  exact ⟨_,_,h.trans d⟩

lemma pre {r b c} (h : X.Fits J Y e) (k : Z.Displays X r b c) :
    Z.Fits J Y (b.trans e) := by
  obtain ⟨_,_,h⟩ := h
  exact ⟨_,_,k.trans h⟩

lemma single : X.Fits Unit X (.refl _) :=
  ⟨(Equiv.uniqueProd _ _).symm,(Equiv.uniqueProd _ _).symm,
    fun _ _ _ => by simp [reps,copies], fun _ => rfl⟩

lemma prod {R₁ T₁ C₁ L : Type} {W : Tri F R₁ T₁ C₁} {b}
    (h : X.Fits J Y e) (k : Z.Fits L W b) :
    (X.prod Z).Fits (J × L) (Y.prod W) (e.prodCongr b) := by
  obtain ⟨_,_,h⟩ := h
  obtain ⟨_,_,k⟩ := k
  have d : ((Y.reps J).prod (W.reps L)).Displays ((Y.prod W).reps (J × L))
      (.prodProdProdComm ..) (.refl _) (.prodProdProdComm ..) := by
    refine ⟨?_,fun _ => rfl⟩
    rintro ⟨⟨_,_⟩,_,_⟩ ⟨_,_⟩ ⟨⟨_,_⟩,_,_⟩
    simp [Tri.prod,reps,copies,ite_and]
    split_ifs <;> rfl
  exact ⟨_,_,(h.prod k).trans d⟩

def tags {M : Type} (r : M → R ≃ J × R') : M × R ≃ (M × J) × R' where
  toFun x := ((x.1,(r x.1 x.2).1),(r x.1 x.2).2)
  invFun y := (y.1.1,(r y.1.1).symm (y.1.2,y.2))
  left_inv _ := by simp
  right_inv _ := by simp

lemma copies {M : Type} (v : M → T ≃ T') (h : ∀ m, X.Fits J Y (v m)) :
    (X.copies v).Fits (M × J) Y (.refl _) := by
  choose r c d using h
  refine ⟨tags r,tags c,?_,fun x => (d x.1).score x.2⟩
  rintro ⟨m,i⟩ j ⟨n,k⟩
  obtain ⟨j,rfl⟩ := (v m).surjective j
  by_cases a : m = n
  · subst n
    simpa [tags,reps,Tri.copies] using (d m).mat i j k
  · simp [tags,reps,Tri.copies,a]

lemma val [Fintype J] [Nonempty J] [Fintype R] [Fintype T] [Fintype C]
    [Fintype R'] [Fintype T'] [Fintype C'] {S : Type} {u : RawX F S} {τ} (law : u.Law τ)
    (h : X.Fits J Y e) (hy : Y.Sound) {A : Tensor.Format S T} {D : Tensor.Format S T'}
    (he : FitTape A D e) :
    u.val A X = u.val D Y := by
  obtain ⟨_,_,d⟩ := h
  rw [d.symm.eq,law.reindex _ (hy.reps _) _ _ _ _ he.symm,law.reps _ hy]

end Fits
end Tri

namespace Assay

open scoped Ac Classical

variable {F : Type} [Field F] {B : Type} {s : Assay F B}
  {p : B → ℕ+} {A D E A' D' : Row s.C}

/-- Motif per grade at one scale. Each shuffle product identifies
the joined motif with the plain product of motifs. -/
structure Motif (s : Assay F B) (p : B → ℕ+) where
  R : Rows.Grade s.C → Type
  C : Rows.Grade s.C → Type
  [finR (g) : Fintype (R g)]
  [finC (g) : Fintype (C g)]
  plain (g) : Tri F (R g) (s.Tape p g) (C g)
  join {g h} (m : s.Mix g h) :
    ∃ r c, ((plain g).prod (plain h)).Displays (plain (g*h)) r (s.mulTape p m) c

namespace Motif

attribute [instance] finR finC

/-- A page sorted against the motif. -/
def Sorted (M : Motif s p) (K : ℕ+) (x : s.Page p A) : Prop :=
  (M.plain A.grade).Sound ∧ ∃ J : Type, ∃ (_ : Fintype J) (_ : Nonempty J),
    (x.tri K).Fits J (M.plain A.grade) (.refl _)

variable {M : Motif s p} {K : ℕ+} {x : s.Page p A} {y : s.Page p D}

lemma Sorted.mul (hx : M.Sorted K x) (hy : M.Sorted K y) : M.Sorted K (x.mul y) := by
  constructor
  · obtain ⟨_,_,d⟩ := M.join (Classical.ofNonempty : s.Mix A.grade D.grade)
    rw [Row.grade_mul,d.eq]
    exact (hx.1.prod hy.1).reindex ..
  obtain ⟨_,J,_,_,a⟩ := hx
  obtain ⟨_,L,_,_,b⟩ := hy
  refine ⟨s.Mix A.grade D.grade × J × L,inferInstance,inferInstance,?_⟩
  rw [Page.mul_tri]
  have c (m : s.Mix A.grade D.grade) :
      ((x.tri K).prod (y.tri K)).Fits (J × L) (M.plain (A*D).grade) (s.mulTape p m) := by
    obtain ⟨_,_,d⟩ := M.join m
    exact (a.prod b).post d
  exact (Tri.Fits.copies _ c).pre Tri.Displays.reindex.symm

lemma Sorted.raw {S : Type} {u : RawX F S} {τ} (hx : M.Sorted K x) (law : u.Law τ)
    (d : Tensor.Format S (s.Tape p A.grade)) :
    u.val d (x.tri K) = u.val d (M.plain A.grade) := by
  obtain ⟨s,_,_,_,f⟩ := hx
  exact f.val law s (.refl _)

lemma Sorted.raw_mul {S : Type} {u : RawX F S} {τ} (hx : M.Sorted K x) (hy : M.Sorted K y)
    (law : u.Law τ) (l : Layout S p) :
    u.val (l.fmt s (A*D).grade) ((x.mul y).tri K) =
      u.val (l.fmt s A.grade) (x.tri K) + u.val (l.fmt s D.grade) (y.tri K) := by
  obtain ⟨_,_,d⟩ := M.join (Classical.ofNonempty : s.Mix A.grade D.grade)
  rw [(hx.mul hy).raw law,hx.raw law,hy.raw law,Row.grade_mul,d.eq,
    law.reindex _ (hx.1.prod hy.1) _ _ _ _ (l.mul s _),law.prod _ hx.1 hy.1]

end Motif

/-- The coupon arrays at each bath letter, standardized for tape indices. -/
structure Samples (F : Type) {B : Type} (p : B → ℕ+) where
  R : B → Type
  C : B → Type
  [finR (b) : Fintype (R b)]
  [finC (b) : Fintype (C b)]
  tri (b) : Tri F (R b) (Fin (p b).val) (C b)

namespace Samples

attribute [instance] finR finC

abbrev Slots (s : Assay F B) (R : B → Type) (g : Rows.Grade s.C) :=
  (i : s.Pos g) → R (s.label i)

variable {g h : Rows.Grade s.C}

def castLetter (R : B → Type) {b c} (e : c = b) : R b ≃ R c :=
  .cast (congrArg R e.symm)

def slotsMul (R : B → Type) (m : s.Mix g h) :
    Slots s R g × Slots s R h ≃ Slots s R (g*h) :=
  (Equiv.sumPiEquivProdPi (fun i => R (Sum.elim s.label s.label i))).symm.trans <|
    (s.mulPos m).piCongr (fun i => castLetter R (by
      cases i
      · exact s.labelL m _
      · exact s.labelR m _))

lemma slotsL (R : B → Type) (m : s.Mix g h) (x y i) :
    slotsMul R m (x,y) (s.mulPos m (.inl i)) = castLetter R (s.labelL m i) (x i) := by
  erw [slotsMul,Equiv.trans_apply,Equiv.piCongr_apply_apply]
  rfl

lemma slotsR (R : B → Type) (m : s.Mix g h) (x y i) :
    slotsMul R m (x,y) (s.mulPos m (.inr i)) = castLetter R (s.labelR m i) (y i) := by
  erw [slotsMul,Equiv.trans_apply,Equiv.piCongr_apply_apply]
  rfl

variable (S : Samples F p)

omit [Field F] in
lemma cast_mat {b c} (e : c = b) (i) {x : Fin (p b).val} {y : Fin (p c).val}
    (r : y.val = x.val) (j) :
    (S.tri c).mat (castLetter S.R e i,y) (castLetter S.C e j) = (S.tri b).mat (i,x) j := by
  subst c
  rw [Fin.ext r]
  rfl

omit [Field F] in
lemma cast_score {b c} (e : c = b) (j) :
    (S.tri c).score (castLetter S.C e j) = (S.tri b).score j := by
  subst c; rfl

def plain (g : Rows.Grade s.C) :
    Tri F (Slots s S.R g) (s.Tape p g) (Slots s S.C g) where
  mat := Matrix.of fun r c =>
    ∏ i, (S.tri _).mat (r.1 i,s.readTape p r.2 i) (c i)
  score c := ∑ i, (S.tri _).score (c i)

def motif (s : Assay F B) : Motif s p where
  R := Slots s S.R
  C := Slots s S.C
  plain := S.plain
  join := by
    intro g h m
    refine ⟨slotsMul _ m,slotsMul _ m,?_,?_⟩
    · rintro ⟨_,_⟩ ⟨x,y⟩ ⟨_,_⟩
      simp only [Tri.prod,plain,Matrix.of_apply]
      rw [← (s.mulPos m).prod_comp, Fintype.prod_sum_type]
      simp_rw [slotsL,slotsR,S.cast_mat _ _ (s.readL p m x y _),
        S.cast_mat _ _ (s.readR p m x y _)]
    · rintro ⟨_,_⟩
      simp only [Tri.prod,plain]
      rw [← (s.mulPos m).sum_comp,Fintype.sum_sum_type]
      simp_rw [slotsL,slotsR,S.cast_score]

local instance ub (s : Assay F B) (b : B) : Unique (s.Pos (s.bath b).grade) :=
  s.posBath b

lemma bath (b : B) :
    ∃ r c, (S.tri b).Displays (S.plain (s.bath b).grade) r (s.bathTape p b) c := by
  let π (R : B → Type) := Equiv.piUnique
    (fun i : s.Pos (s.bath b).grade => R (s.label i))
  let pack (R : B → Type) : R b ≃ Slots s R (s.bath b).grade :=
    (castLetter R (s.labelBath b default)).trans (π R).symm
  have e (R : B → Type) (x : R b) : pack R x default = castLetter R (s.labelBath b _) x :=
    (π R).apply_symm_apply _
  refine ⟨pack S.R,pack S.C,?_,?_⟩
  · intro i j k
    rw [plain]
    simp only [Matrix.of_apply,Fintype.prod_unique,e]
    exact S.cast_mat _ _ (s.readBath p b j _) _
  · intro i
    simp [plain,e,S.cast_score]

lemma bath_cast (b : B) (a : g = (s.bath b).grade) :
    ∃ r c, (S.tri b).Displays (S.plain g) r
      ((s.bathTape p b).trans (.cast (congrArg (s.Tape p) a.symm))) c := by
  subst g
  exact S.bath b

lemma sorted_base (K) (bare : s.Bare A.grade) :
    (S.motif s).Sorted K (.base s p A) := by
  let := s.posBare bare
  let := s.uniqueTape p bare
  have mat (i j) : (S.plain A.grade).mat i j = 1 := by simp [plain]
  constructor
  · change (S.plain A.grade).Sound
    refine ⟨inferInstance,fun i => ⟨fun _ _ => 1, fun r => ?_⟩⟩
    simp [mat,Subsingleton.elim r i]
  refine ⟨s.I A.obj K,inferInstance,inferInstance,?_⟩
  rw [Page.base_tri]
  change Tri.Fits _ _ (S.plain A.grade) _
  refine ⟨(Equiv.prodUnique _ _).symm,
    (Equiv.prodUnique _ _).trans (Equiv.prodUnique _ _).symm,?_,?_⟩
  · rintro i j ⟨k,l⟩
    simp [Tri.reps,Tri.copies,mat,Tri.base,Subsingleton.elim j l]
    rfl
  · simp [Tri.reps,Tri.copies,plain,Tri.base]

end Samples

variable {Q : B → Row s.C} (X : ∀ b, s.Page p (Q b)) (h : ∀ b, (Q b).Same (s.bath b))

def pickTape (b : B) :
    Fin (p b).val ≃ s.Tape p (Q b).grade :=
  (s.bathTape p b).trans (tapeCast p (h b).symm)

def sample (K : ℕ+) : Samples F p where
  R b := s.I (Q b).obj K
  C b := (X b).Col K
  tri b := ((X b).tri K).reindex (.refl _) (pickTape h b).symm (.refl _)

lemma sample_sorted (K b) :
    ((sample X h K).motif s).Sorted K (X b) := by
  obtain ⟨r,c,d⟩ := (sample X h K).bath_cast b (h b).grade_eq
  have w : ((X b).tri K).Displays ((sample X h K).plain (Q b).grade)
      r (.refl _) c := by
    rw [← (pickTape h b).symm_trans_self]
    have i : ((X b).tri K).Displays ((sample X h K).tri b)
        (.refl _) (pickTape h b).symm (.refl _) := .reindex
    exact i.trans d
  constructor
  · change ((sample X h K).plain _).Sound
    rw [w.eq]; exact ((X b).sound K).reindex ..
  exact ⟨Unit,inferInstance,inferInstance, Tri.Fits.single.post w⟩

end Assay
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep
