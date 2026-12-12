import OAI.Geometry.Skein.SignedDisk.LeastDegree

/-!
Ordered crossing labels determine permutation signs and comparisons of framed terms.
-/

/-! Labelled Koszul signs. -/

namespace OAI.Geometry.Skein.SignedDisk.ResolutionCube

noncomputable section

open scoped Matrix Classical

open SignedDisk OAI.Algebra.BigradedComplex
open OAI.CategoryTheory.BigradedDG hiding BarData
open OAI.CategoryTheory.TwistedComplex
open OAI.Geometry.Skein.SignedDisk.WebSector hiding interchange tensorMatrix

structure StepLabel where
  name : ℕ
  degree : Degree
  slot : ℕ
  deriving DecidableEq

namespace StepLabel

def weight (L : List StepLabel) : Degree := (L.map degree).sum

@[simp] lemma weight_cons (g L) : weight (g::L) = g.degree + weight L := by simp [weight]

@[simp] lemma weight_append (L R) : weight (L++R) = weight L + weight R := by simp [weight]

def inversion (x y : StepLabel) : ℤ :=
  if y.name < x.name then x.degree.1*y.degree.1 else 0

def crossWeight (L R : List StepLabel) : ℤ :=
  (L.map fun x => (R.map (inversion x)).sum).sum

def inversionWeight : List StepLabel → ℤ
  | [] => 0
  | x::L => crossWeight [x] L + inversionWeight L

/-- Relative Koszul sign. -/
def sign (L R : List StepLabel) : ℂ :=
  Algebra.BigradedComplex.sign ℂ (inversionWeight L - inversionWeight R, 0)

lemma eps_total (i j : ℤ) :
    Algebra.BigradedComplex.sign ℂ (i+j, 0) = Algebra.BigradedComplex.sign ℂ
      (i, 0)*Algebra.BigradedComplex.sign ℂ (j, 0) := by
  rw [← sign_add]; rfl

@[simp] lemma sign_self (L) : StepLabel.sign L L = 1 := by
  simp [StepLabel.sign, Algebra.BigradedComplex.sign]

lemma sign_trans (L M R) : StepLabel.sign L M * StepLabel.sign M R = StepLabel.sign L R := by
  simp [StepLabel.sign, ← eps_total]

lemma crossWeight_perm {L L' R R'} (l : L.Perm L') (r : R.Perm R') :
    crossWeight L R = crossWeight L' R' := by
  unfold crossWeight
  refine (l.map _).sum_eq.trans ?_
  have h (x) := (r.map (inversion x)).sum_eq
  simp_rw [h]

lemma crossWeight_add (L M R) : crossWeight (L++M) R = crossWeight L R + crossWeight M R := by
  simp [crossWeight]

lemma crossWeight_add' (L M R) : crossWeight L (M++R) = crossWeight L M + crossWeight L R := by
  induction L with
  | nil => simp [crossWeight]
  | cons x L ih =>
    rw [← List.singleton_append, crossWeight_add, crossWeight_add, crossWeight_add, ih]
    simp [crossWeight]; abel

lemma inversionWeight_append (L M) :
    inversionWeight (L++M) = inversionWeight L + inversionWeight M + crossWeight L M := by
  induction L with
  | nil => simp [inversionWeight,crossWeight]
  | cons x L ih =>
    rw [List.cons_append, inversionWeight, inversionWeight, crossWeight_add', ih]
    rw [show crossWeight (x::L) M = _ from crossWeight_add [x] L M]
    abel

lemma sign_append {L L' R R'} (l : L.Perm L') (r : R.Perm R') :
    StepLabel.sign (L++R) (L'++R') = StepLabel.sign L L' * StepLabel.sign R R' := by
  unfold StepLabel.sign
  rw [inversionWeight_append, inversionWeight_append, crossWeight_perm l r, ← eps_total]
  congr 2
  abel

lemma crossWeight_both_single (x : StepLabel) (L) (h : x.name ∉ L.map name) :
    crossWeight [x] L + crossWeight L [x] = x.degree.1 * (weight L).1 := by
  induction L with
  | nil => simp [crossWeight, weight]
  | cons y L ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at h
    have a : crossWeight [x] [y] + crossWeight [y] [x] = x.degree.1 * y.degree.1 := by
      rcases lt_or_gt_of_ne h.1 with e | e <;> simp [crossWeight,inversion,e,e.not_gt,_root_.mul_comm]
    rw [weight_cons, Prod.fst_add, mul_add, ← List.singleton_append (x := y), crossWeight_add [y],
        crossWeight_add' _ [y],
      ← a, ← ih h.2]
    abel

lemma crossWeight_both (L R) (h : (L.map name).Disjoint (R.map name)) :
    crossWeight L R + crossWeight R L = (weight L).1 * (weight R).1 := by
  induction L with
  | nil => simp [crossWeight, weight]
  | cons x L ih =>
    rw [List.map_cons, List.disjoint_cons_left] at h
    rw [weight_cons, Prod.fst_add, add_mul, ← List.singleton_append, crossWeight_add,
        crossWeight_add',
      ← crossWeight_both_single _ _ h.1, ← ih h.2]
    abel

lemma sign_swap (L R) (h : (L.map name).Disjoint (R.map name)) :
    StepLabel.sign (L++R) (R++L) = koszulSign (weight L) (weight R) := by
  unfold StepLabel.sign koszulSign
  rw [inversionWeight_append, inversionWeight_append, add_comm (inversionWeight L),
      add_sub_add_left_eq_sub,
    ← crossWeight_both L R h]
  refine Eq.trans ?_ (eps_total _ _).symm
  exact sign_sub (crossWeight L R, 0) (crossWeight R L, 0)

lemma perm_exchange {α : Type*} (A B C D : List α) :
    ((A++B)++(C++D)).Perm ((A++C)++(B++D)) := by
  rw [List.append_assoc, ← List.append_assoc B,
    List.append_assoc A C, ← List.append_assoc C]
  exact (List.Perm.refl A).append (List.perm_append_comm.append (List.Perm.refl D))

lemma sign_exchange (A B C D)
    (h : (((A.map name)++(B.map name))++((C.map name)++(D.map name))).Nodup) :
    StepLabel.sign ((A++B)++(C++D)) ((A++C)++(B++D)) = koszulSign (weight B) (weight C) := by
  have d : (B.map name).Disjoint (C.map name) := by
    intro x xb xc
    exact (List.nodup_append.mp h).2.2 x (by simp only [List.mem_append]; exact .inr xb)
      x (by simp only [List.mem_append]; exact .inl xc) rfl
  rw [List.append_assoc, ← List.append_assoc B, List.append_assoc A C, ← List.append_assoc C,
    sign_append (.refl A) (List.perm_append_comm.append (.refl D)),
    sign_append List.perm_append_comm (.refl D), sign_swap B C d]
  simp

lemma perm_eq {α β : Type*} (f : α → β) {L R : List α} (h : L.Perm R)
    (e : L.map f = R.map f) (d : (L.map f).Nodup) : L = R := by
  induction L generalizing R with
  | nil => exact h.symm.eq_nil.symm
  | cons x L ih =>
    cases R with
    | nil => simp at e
    | cons y R =>
      simp only [List.map_cons, List.cons.injEq] at e
      rw [List.map_cons, List.nodup_cons] at d
      have mem : y ∈ x :: L := h.mem_iff.mpr (by simp)
      rcases List.mem_cons.mp mem with m | m
      · subst y
        rw [ih h.cons_inv e.2 d.2]
      · exact (d.1 (List.mem_map.mpr ⟨y, m, e.1.symm⟩)).elim

end StepLabel

end

end OAI.Geometry.Skein.SignedDisk.ResolutionCube

namespace OAI.Geometry.Skein.SignedDisk.ResolutionCube

noncomputable section

open scoped Matrix Classical

open SignedDisk OAI.Algebra.BigradedComplex
open OAI.CategoryTheory.BigradedDG hiding BarData
open OAI.CategoryTheory.TwistedComplex
open OAI.Geometry.Skein.SignedDisk.WebSector hiding interchange tensorMatrix

variable {a b c d m n : BoundaryDegree} {t : Base}

structure LabeledFrame (u : WebComplexes t a b) extends BasisFrame (webObject t) u where
  names : List ℕ
  stepLabel : Index → List StepLabel
  code : ∀ i, (base i).BinaryColoring → List (ℕ × ℕ)
  order : ∀ i, (stepLabel i).map StepLabel.name = names
  trace : ∀ i s, (code i s).map Prod.fst = names
  weight_eq_shift : ∀ i, StepLabel.weight (stepLabel i) = shift i
  unique : Function.Injective stepLabel
  colors_injective : ∀ i {s s'}, leftBoundary s = leftBoundary s' → code i s = code i s' → s = s'

namespace LabeledFrame
variable {u : WebComplexes t a b} (A : LabeledFrame u)

lemma stepLabel_length (i) : (A.stepLabel i).length = A.names.length := by
  rw [← A.order i, List.length_map]

lemma code_length (i s) : (A.code i s).length = A.names.length := by
  rw [← A.trace i s, List.length_map]

lemma eq_of_perm {i i'} (h : (A.stepLabel i).Perm (A.stepLabel i')) (d : A.names.Nodup) :
    i = i' :=
  A.unique (StepLabel.perm_eq StepLabel.name h (by rw [order, order]) (by rw [order]; exact d))

lemma colors_injective_perm (i) {s s'} (w : leftBoundary s = leftBoundary s')
    (h : (A.code i s).Perm (A.code i s'))
    (d : A.names.Nodup) : s = s' :=
  A.colors_injective i w (StepLabel.perm_eq Prod.fst h (by rw [trace, trace]) (by rw [trace]; exact d))

abbrev through (t : Base) (a : BoundaryDegree) : LabeledFrame (unitComplex t a) where
  Index := Unit
  base _ := WebSector.through a
  shift _ := 0
  decomposition := unitFrame t a
  names := []
  stepLabel _ := []
  code _ _ := []
  order _ := rfl
  trace _ _ := rfl
  weight_eq_shift _ := rfl
  unique _ _ _ := Subsingleton.elim ..
  colors_injective _ _ _ w _ := through_ext w

abbrev stack {v : WebComplexes t b c} (B : LabeledFrame v) :
    LabeledFrame (ResolutionCube.stack u v) where
  Index := A.Index × B.Index
  base p := (A.base p.1).stack (B.base p.2)
  shift p := A.shift p.1 + B.shift p.2
  decomposition := stackFrame A.decomposition B.decomposition
  names := A.names ++ B.names
  stepLabel p := A.stepLabel p.1 ++ B.stepLabel p.2
  code p s := A.code p.1 (leftColors s) ++ B.code p.2 (rightColors s)
  order p := by rw [List.map_append,order,order]
  trace p s := by rw [List.map_append,trace,trace]
  weight_eq_shift p := by rw [StepLabel.weight_append,weight_eq_shift,weight_eq_shift]
  unique := by
    intro p q h
    obtain ⟨l, r⟩ := List.append_inj h (by rw [stepLabel_length, stepLabel_length])
    exact Prod.ext (A.unique l) (B.unique r)
  colors_injective p _ _ w h := by
    obtain ⟨l, r⟩ := List.append_inj h (by rw [code_length, code_length])
    rw [leftBoundary_stack, leftBoundary_stack] at w
    have k := A.colors_injective _ w l
    exact stack_ext k (B.colors_injective _ (by rw [← seam, ← seam, k]) r)

abbrev side {v : WebComplexes t c d} (B : LabeledFrame v) (l : m = a+c) (r : n = b+d) :
    LabeledFrame (juxtapose l r u v) where
  Index := A.Index × B.Index
  base p := (A.base p.1).side (B.base p.2) l r
  shift p := A.shift p.1 + B.shift p.2
  decomposition := sideFrame l r A.decomposition B.decomposition
  names := A.names ++ B.names
  stepLabel p := A.stepLabel p.1 ++ B.stepLabel p.2
  code p s := A.code p.1 (lo s) ++ B.code p.2 (hi s)
  order p := by rw [List.map_append,order,order]
  trace p s := by rw [List.map_append,trace,trace]
  weight_eq_shift p := by rw [StepLabel.weight_append,weight_eq_shift,weight_eq_shift]
  unique := by
    intro p q h
    obtain ⟨l, r⟩ := List.append_inj h (by rw [stepLabel_length, stepLabel_length])
    exact Prod.ext (A.unique l) (B.unique r)
  colors_injective p _ _ w h := by
    obtain ⟨l, r⟩ := List.append_inj h (by rw [code_length, code_length])
    rw [leftBoundary_side, leftBoundary_side] at w
    obtain ⟨f, g⟩ := List.append_inj w (by rw [leftBoundary_length, leftBoundary_length])
    exact side_ext (A.colors_injective _ f l) (B.colors_injective _ g r)

abbrev specialize {u : WebComplexes .formal a b} (A : LabeledFrame u) :
    LabeledFrame (ResolutionCube.reduce u) where
  Index := A.Index
  base := A.base
  shift := A.shift
  decomposition := reduceFrame A.decomposition
  names := A.names
  stepLabel := A.stepLabel
  code := A.code
  order := A.order
  trace := A.trace
  weight_eq_shift := A.weight_eq_shift
  unique := A.unique
  colors_injective := A.colors_injective

def number {α : Type*} [Countable α] : α ↪ ℕ :=
  ⟨(Countable.exists_injective_nat α).choose, (Countable.exists_injective_nat α).choose_spec⟩

lemma stack_names {v : WebComplexes t b c} (B : LabeledFrame v) :
    (A.stack B).names = A.names ++ B.names := rfl

lemma side_names {v : WebComplexes t c d} (B : LabeledFrame v) (l : m = a+c) (r : n = b+d) :
    (A.side B l r).names = A.names ++ B.names := rfl

end LabeledFrame

end

end OAI.Geometry.Skein.SignedDisk.ResolutionCube

namespace OAI.Geometry.Skein.SignedDisk.ResolutionCube

noncomputable section

open scoped Matrix Classical

open SignedDisk OAI.Algebra.BigradedComplex
open OAI.CategoryTheory.BigradedDG hiding BarData
open OAI.CategoryTheory.TwistedComplex
open OAI.Geometry.Skein.SignedDisk.WebSector hiding interchange tensorMatrix

variable {a b : BoundaryDegree} {t : Base} {u v w : WebComplexes t a b}

structure PreservesLabels (A : LabeledFrame u) (B : LabeledFrame v) (i : A.Index) (j : B.Index)
    (p : WebIso (A.base i) (B.base j)) : Prop where
  match_stepLabel : (A.stepLabel i).Perm (B.stepLabel j)
  match_phaseProfile : (A.base i).phaseProfile = (B.base j).phaseProfile
  match_code : ∀ s, (A.code i s).Perm (B.code j (p.colorEquiv s))

def MapsTerm (A : LabeledFrame u) (B : LabeledFrame v) (F : ChainIso (WebComplexes t a b) u v)
    (i : A.Index) (j : B.Index) : Prop :=
  ∃ p, PreservesLabels A B i j p ∧
    F.val ⊚₀ A.decomposition.incl i =
      StepLabel.sign (A.stepLabel i) (B.stepLabel j) • (B.decomposition.incl j ⊚₀ (label t p).val)

structure RespectsFrame (A : LabeledFrame u) (B : LabeledFrame v)
    (F : ChainIso (WebComplexes t a b) u v) :
    Prop where
  names : A.names.Perm B.names
  transport : A.names.Nodup →
    ∃ s : A.Index → B.Index, Function.Surjective s ∧ ∀ i, MapsTerm A B F i (s i)

variable {A : LabeledFrame u} {B : LabeledFrame v} {C : LabeledFrame w}
  {F : ChainIso (WebComplexes t a b) u v} {G : ChainIso (WebComplexes t a b) v w}
  {i : A.Index} {j : B.Index} {k : C.Index}
  {p p' : WebIso (A.base i) (B.base j)} {q : WebIso (B.base j) (C.base k)}

lemma PreservesLabels.refl (A : LabeledFrame u) (i : A.Index) :
    PreservesLabels A A i i (.refl (A.base i)) :=
  ⟨.refl _, rfl, fun _ => (.refl _)⟩

lemma PreservesLabels.trans (h : PreservesLabels A B i j p) (g : PreservesLabels B C j k q) :
    PreservesLabels A C i k (p.trans q) :=
  ⟨h.match_stepLabel.trans g.match_stepLabel, h.match_phaseProfile.trans g.match_phaseProfile,
   fun s => (h.match_code s).trans (g.match_code (p.colorEquiv s))⟩

lemma PreservesLabels.symm (h : PreservesLabels A B i j p) : PreservesLabels B A j i p.symm :=
  ⟨h.match_stepLabel.symm, h.match_phaseProfile.symm, fun s => by
    have t := (h.match_code (p.symm.colorEquiv s)).symm
    rwa [p.colorEquiv_symm_colorEquiv] at t⟩

lemma PreservesLabels.go_unique (h : PreservesLabels A B i j p) (h' : PreservesLabels A B i j p')
    (d : B.names.Nodup) (s : (A.base i).BinaryColoring) : p.colorEquiv s = p'.colorEquiv s :=
  B.colors_injective_perm j ((p.leftBoundary s).trans (p'.leftBoundary s).symm)
    ((h.match_code s).symm.trans (h'.match_code s)) d

lemma PreservesLabels.label_unique (h : PreservesLabels A B i j p) (h' : PreservesLabels A B i j p')
    (d : B.names.Nodup) : (label t p).val = (label t p').val := by
  rw [label_val, label_val]
  exact congrArg inclusionMap (matrixClass_congr _ _ rfl (by
    ext r s
    rw [WebIso.mat_entry, WebIso.mat_entry, h.go_unique h' d s]))

lemma MapsTerm.stepLabel (h : MapsTerm A B F i j) : (A.stepLabel i).Perm (B.stepLabel j) := by
  obtain ⟨_, r, _⟩ := h
  exact r.match_stepLabel

lemma MapsTerm.refl (A : LabeledFrame u) (i : A.Index) :
    MapsTerm A A (.refl _ _) i i := by
  refine ⟨_, .refl A i, ?_⟩
  change unit _ _ ⊚₀ _ = _
  rw [label_refl, left, right, StepLabel.sign_self, one_smul]

lemma MapsTerm.trans (h : MapsTerm A B F i j) (g : MapsTerm B C G j k) :
    MapsTerm A C (F.trans G) i k := by
  obtain ⟨p, p₁, p₂⟩ := h
  obtain ⟨q, q₁, q₂⟩ := g
  refine ⟨_, p₁.trans q₁, ?_⟩
  change (G.val ⊚₀ F.val) ⊚₀ _ = _
  rw [assoc, p₂, map_smul, ← assoc, q₂, smul_mul, smul_smul, StepLabel.sign_trans, assoc,
      label_trans]

lemma MapsTerm.symm (h : MapsTerm A B F i j) : MapsTerm B A F.symm j i := by
  obtain ⟨p, p₁, p₂⟩ := h
  refine ⟨_, p₁.symm, ?_⟩
  change F.inv ⊚₀ _ = _ • (_ ⊚₀ (label t p).inv)
  conv => rhs; rw [← F.inv_val_assoc (A.decomposition.incl _), p₂]
  rw [map_smul, smul_mul, smul_smul, StepLabel.sign_trans, StepLabel.sign_self, one_smul,
    assoc, assoc, ChainIso.val_inv, right]

lemma RespectsFrame.refl (A : LabeledFrame u) : RespectsFrame A A (.refl _ _) :=
  ⟨.refl _, fun _ => ⟨id, Function.surjective_id, MapsTerm.refl A⟩⟩

lemma RespectsFrame.trans (h : RespectsFrame A B F) (g : RespectsFrame B C G) :
    RespectsFrame A C (F.trans G) := by
  refine ⟨h.names.trans g.names, fun d => ?_⟩
  obtain ⟨s, ss, sh⟩ := h.transport d
  obtain ⟨r, rs, rh⟩ := g.transport (h.names.nodup_iff.mp d)
  exact ⟨r ∘ s, rs.comp ss, fun i => (sh i).trans (rh _)⟩

lemma RespectsFrame.terms (h : RespectsFrame A B F) (d : A.names.Nodup) :
    ∃ s : A.Index ≃ B.Index, ∀ i, MapsTerm A B F i (s i) := by
  obtain ⟨s, ss, sh⟩ := h.transport d
  have inj : Function.Injective s := fun i j e =>
    A.eq_of_perm ((sh i).stepLabel.trans (by rw [e]; exact (sh j).stepLabel.symm)) d
  exact ⟨Equiv.ofBijective s ⟨inj, ss⟩, sh⟩

lemma RespectsFrame.symm (h : RespectsFrame A B F) : RespectsFrame B A F.symm := by
  refine ⟨h.names.symm, fun d => ?_⟩
  obtain ⟨s, sh⟩ := h.terms (h.names.nodup_iff.mpr d)
  refine ⟨s.symm, s.symm.surjective, fun j => ?_⟩
  simpa only [Equiv.apply_symm_apply] using (sh (s.symm j)).symm

lemma RespectsFrame.mapsTerm (h : RespectsFrame A B F) (d : A.names.Nodup)
    (g : (A.stepLabel i).Perm (B.stepLabel j)) : MapsTerm A B F i j := by
  obtain ⟨s, _, sh⟩ := h.transport d
  have e : s i = j :=
    B.eq_of_perm ((sh i).stepLabel.symm.trans g) (h.names.nodup_iff.mp d)
  exact e ▸ sh i

lemma RespectsFrame.onSummand (h : RespectsFrame A B F) (d : A.names.Nodup)
    (g : PreservesLabels A B i j p) :
    F.val ⊚₀ A.decomposition.incl i =
      StepLabel.sign (A.stepLabel i) (B.stepLabel j) • (B.decomposition.incl j ⊚₀
          (label t p).val) := by
  obtain ⟨p', g', e⟩ := h.mapsTerm d g.match_stepLabel
  rwa [g.label_unique g' (h.names.nodup_iff.mp d)]

lemma RespectsFrame.unique {G : ChainIso (WebComplexes t a b) u v}
    (h : RespectsFrame A B F) (h' : RespectsFrame A B G) (d : A.names.Nodup) : F = G := by
  obtain ⟨s, _, sh⟩ := h.transport d
  apply ChainIso.ext
  apply A.decomposition.incl_ext
  intro i
  obtain ⟨p, g, e⟩ := sh i
  exact e.trans (h'.onSummand d g).symm

end

end OAI.Geometry.Skein.SignedDisk.ResolutionCube

namespace OAI.Geometry.Skein.SignedDisk.ResolutionCube

noncomputable section

open scoped Matrix Classical

open SignedDisk OAI.Algebra.BigradedComplex
open OAI.CategoryTheory.BigradedDG hiding BarData
open OAI.CategoryTheory.TwistedComplex
open OAI.Geometry.Skein.SignedDisk.WebSector hiding interchange tensorMatrix

section
variable {A B : FullEmbedding} {x x' : A.S} {u u' : A.T}

/-- Leg equation in an envelope. -/
private def ScaledSquare (F : A.T.homComplex u u') (l : A.T.homComplex (A.i.obj x) u)
    (l' : A.T.homComplex (A.i.obj x') u') (e : A.S.homComplex x x') (r : ℂ) :=
  F ⊚₀ l = r • (l' ⊚₀ map A.i e)

private lemma promote (o : ExtensionSquare A B)
    {F : A.T.homComplex u u'} {l : A.T.homComplex (A.i.obj x) u}
    {l' : A.T.homComplex (A.i.obj x') u'} {e : A.S.homComplex x x'} {r : ℂ}
    (h : ScaledSquare F l l' e r) {w}
    (m : map o.sourceFunctor e = w) :
    ScaledSquare (map o.targetFunctor F) (o.compare l) (o.compare l') w r := by
  subst w
  unfold ScaledSquare at *
  rw [ExtensionSquare.compare_eq, ExtensionSquare.compare_eq, ← assoc, ← map_mul, h, map_smul,
      smul_mul,
    map_mul, assoc, assoc, o.natural]

private lemma double {y y' : B.S} {v v' : B.T}
    {F : A.T.homComplex u u'} {l : A.T.homComplex (A.i.obj x) u}
    {l' : A.T.homComplex (A.i.obj x') u'} {e : A.S.homComplex x x'} {r : ℂ}
    {G : B.T.homComplex v v'} {k : B.T.homComplex (B.i.obj y) v}
    {k' : B.T.homComplex (B.i.obj y') v'} {g : B.S.homComplex y y'} {s : ℂ}
    (geh : Homogeneous 0 e) (gG : Homogeneous 0 G)
    (h : ScaledSquare F l l' e r) (i : ScaledSquare G k k' g s) :
    ScaledSquare (A := A.box B) (x := (x, y)) (x' := (x', y')) (F ⊗₀ G) (l ⊗₀ k) (l' ⊗₀ k') (e ⊗₀ g)
      (r*s) := by
  unfold ScaledSquare at *
  rw [zero_tensor_mul gG, h, i, map_smul CategoryTheory.TwistedComplex.tensor, LinearMap.smul_apply,
      map_smul,
    smul_smul, map_tensorMap, mul_tensor_zero (homogeneous_map A.i geh)]

end

variable {a b c d m n : BoundaryDegree} {t : Base}
  {u u' : WebComplexes t a b} {A : LabeledFrame u} {A' : LabeledFrame u'}
  {F : ChainIso (WebComplexes t a b) u u'} {i : A.Index} {i' : A'.Index}
  {p : WebIso (A.base i) (A'.base i')}

private lemma path {r} (h : F.val ⊚₀ A.decomposition.incl i =
      r • (A'.decomposition.incl i' ⊚₀ (label t p).val)) :
    ScaledSquare (A := webWorlds t a b) F.val (A.decomposition.incl i) (A'.decomposition.incl i')
      (matrixClass t p.inDegree) r := h

section
variable {v v' : WebComplexes t b c} {B : LabeledFrame v} {B' : LabeledFrame v'}
  {G : ChainIso (WebComplexes t b c) v v'} {j : B.Index} {j' : B'.Index}
  {q : WebIso (B.base j) (B'.base j')}

abbrev stackMap (F : ChainIso (WebComplexes t a b) u u') (G : ChainIso (WebComplexes t b c) v v') :
    ChainIso (WebComplexes t a c) (ResolutionCube.stack u v) (ResolutionCube.stack u' v') :=
  (F.outer G).map (stackFunctor t)

lemma PreservesLabels.stack (h : PreservesLabels A A' i i' p) (g : PreservesLabels B B' j j' q) :
    PreservesLabels (A.stack B) (A'.stack B') (i, j) (i', j') (p.stack q) where
  match_stepLabel := h.match_stepLabel.append g.match_stepLabel
  match_phaseProfile := by
    rw [phaseProfile_stack, phaseProfile_stack, h.match_phaseProfile, g.match_phaseProfile]
  match_code s := by
    change List.Perm (_ ++ _) (_ ++ _)
    rw [WebIso.leftColors_stack, WebIso.rightColors_stack]
    exact (h.match_code _).append (g.match_code _)

lemma MapsTerm.stack (h : MapsTerm A A' F i i') (g : MapsTerm B B' G j j') :
    MapsTerm (A.stack B) (A'.stack B') (stackMap F G) (i, j) (i', j') := by
  obtain ⟨p, h, hf⟩ := h
  obtain ⟨q, g, gf⟩ := g
  refine ⟨_, h.stack g, ?_⟩
  rw [StepLabel.sign_append h.match_stepLabel g.match_stepLabel]
  exact promote (stackOp t) (double (matrixClass_gr _) G.gr (path hf) (path gf))
    (w := matrixClass t (p.stack q).inDegree) (by
      rw [stackBase_matrixClass]
      exact matrixClass_congr _ _ rfl (p.mat_stack q).symm)

lemma RespectsFrame.stack (h : RespectsFrame A A' F) (g : RespectsFrame B B' G) :
    RespectsFrame (A.stack B) (A'.stack B') (stackMap F G) where
  names := h.names.append g.names
  transport w := by
    obtain ⟨l₁, l₂, _⟩ := List.nodup_append.mp w
    obtain ⟨s, h⟩ := h.terms l₁
    obtain ⟨r', g⟩ := g.terms l₂
    exact ⟨s.prodCongr r', (s.prodCongr r').surjective,
      fun k => (h k.1).stack (g k.2)⟩

end

section
variable (l : m = a+c) (r : n = b+d)
  {v v' : WebComplexes t c d} {B : LabeledFrame v} {B' : LabeledFrame v'}
  {G : ChainIso (WebComplexes t c d) v v'} {j : B.Index} {j' : B'.Index}
  {q : WebIso (B.base j) (B'.base j')}

abbrev sideMap (F : ChainIso (WebComplexes t a b) u u') (G : ChainIso (WebComplexes t c d) v v') :
    ChainIso (WebComplexes t m n) (juxtapose l r u v) (juxtapose l r u' v') :=
  (F.outer G).map (sideFunctor l r t)

lemma PreservesLabels.side (h : PreservesLabels A A' i i' p) (g : PreservesLabels B B' j j' q) :
    PreservesLabels (A.side B l r) (A'.side B' l r) (i, j) (i', j') (p.side q l r) where
  match_stepLabel := h.match_stepLabel.append g.match_stepLabel
  match_phaseProfile := by
    rw [phaseProfile_side, phaseProfile_side, h.match_phaseProfile, g.match_phaseProfile]
  match_code s := by
    change List.Perm (_ ++ _) (_ ++ _)
    rw [WebIso.lo_side, WebIso.hi_side]
    exact (h.match_code _).append (g.match_code _)

lemma MapsTerm.side (h : MapsTerm A A' F i i') (g : MapsTerm B B' G j j') :
    MapsTerm (A.side B l r) (A'.side B' l r) (sideMap l r F G) (i, j) (i', j') := by
  obtain ⟨p, h, hf⟩ := h
  obtain ⟨q, g, gf⟩ := g
  refine ⟨_, h.side l r g, ?_⟩
  rw [StepLabel.sign_append h.match_stepLabel g.match_stepLabel]
  exact promote (sideOp l r t) (double (matrixClass_gr _) G.gr (path hf) (path gf))
    (w := matrixClass t (p.side q l r).inDegree) (by
      rw [sideBase_matrixClass]
      exact matrixClass_congr _ _ rfl (p.mat_side q l r g.match_phaseProfile).symm)

lemma RespectsFrame.side (h : RespectsFrame A A' F) (g : RespectsFrame B B' G) :
    RespectsFrame (A.side B l r) (A'.side B' l r) (sideMap l r F G) where
  names := h.names.append g.names
  transport w := by
    obtain ⟨l₁, l₂, _⟩ := List.nodup_append.mp w
    obtain ⟨s, h⟩ := h.terms l₁
    obtain ⟨r', g⟩ := g.terms l₂
    exact ⟨s.prodCongr r', (s.prodCongr r').surjective,
      fun k => (h k.1).side l r (g k.2)⟩

end

variable {u u' : WebComplexes .formal a b} {A : LabeledFrame u} {A' : LabeledFrame u'}
  {F : ChainIso (WebComplexes .formal a b) u u'} {i : A.Index} {i' : A'.Index}

lemma MapsTerm.specialize (h : MapsTerm A A' F i i') :
    MapsTerm A.specialize A'.specialize (F.map reductionFunctor) i i' := by
  obtain ⟨p, h, hf⟩ := h
  refine ⟨p, ⟨h.match_stepLabel, h.match_phaseProfile, h.match_code⟩, ?_⟩
  exact promote reductionOp (path hf) (reduceBase_matrixClass _)

lemma RespectsFrame.specialize (h : RespectsFrame A A' F) :
    RespectsFrame A.specialize A'.specialize (F.map reductionFunctor) where
  names := h.names
  transport w := by
    obtain ⟨s, h⟩ := h.terms w
    exact ⟨s, s.surjective, fun i => (h i).specialize⟩

end

end OAI.Geometry.Skein.SignedDisk.ResolutionCube
