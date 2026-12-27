module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Dyad.Torsion
public import Mathlib.Algebra.Homology.Homotopy

/-!
# Two-periodic linear algebra for the rectangle theorem

Change terms to make pivots invertible. Compute torsion and produce
the contraction by pivoting and changing back. Also an auxiliary
lemma for reading off a homotopy inverse from a fiber contraction.
-/

@[expose] public section
noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits

namespace BSD.P3.Dyad.Rectangle

open Vol _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Paired

variable {P : Probe.{u}} {𝕜 : Type} [RCLike 𝕜]

section

variable {R : ZMod 2 → Ban 𝕜 P}

def two {α : ZMod 2 → Sort*} (x : α 0) (y : α 1) (i : ZMod 2) : α i :=
  if h : i = 0 then h.symm ▸ x else ((either2 i).resolve_left h).symm ▸ y

@[instance_reducible] def eS (s : Sums R) : BinSum (R 1) (R 0) := s 0
@[instance_reducible] def oS (s : Sums R) : BinSum (R 0) (R 1) := s 1

def d0 (x : Blocks R) (s : Sums R) : (eS s).pt ⟶ (oS s).pt := x.d s 0
def d1 (x : Blocks R) (s : Sums R) : (oS s).pt ⟶ (eS s).pt := x.d s 1

theorem d_zero (x : Blocks R) (s : Sums R) :
    d0 x s = (eS s).mat (oS s) (x.a 1) (x.p 0) (x.b 1) (x.c 0) :=
  x.block'_rfl 1 (eS s) (oS s)

theorem d_one (x : Blocks R) (s : Sums R) :
    d1 x s = (oS s).mat (eS s) (x.a 0) (x.p 1) (x.b 0) (x.c 1) :=
  x.block'_rfl 0 (oS s) (eS s)

private theorem realize (s : Sums R)
    (d : ∀ i, (s i).pt ⟶ (s (i+1)).pt)
    (h : ∀ i, d i ≫ d (i+1) = 0) :
    ∃ x : Blocks R, IsDiff x ∧ x.d s = d := by
  let x : Blocks R := {
    a := two ((oS s).inl ≫ d 1 ≫ (eS s).fst) ((eS s).inl ≫ d 0 ≫ (oS s).fst)
    p := two ((eS s).inr ≫ d 0 ≫ (oS s).fst) ((oS s).inr ≫ d 1 ≫ (eS s).fst)
    b := two ((oS s).inl ≫ d 1 ≫ (eS s).snd) ((eS s).inl ≫ d 0 ≫ (oS s).snd)
    c := two ((eS s).inr ≫ d 0 ≫ (oS s).snd) ((oS s).inr ≫ d 1 ≫ (eS s).snd)
  }
  have e : x.d s = d := by
    funext i
    rcases either2 i with rfl | rfl
    · exact (d_zero x s).trans ((eS s).mat_eta (oS s) (d 0))
    · exact (d_one x s).trans ((oS s).mat_eta (eS s) (d 1))
  exact ⟨x, by rwa [isDiff_iff x s,e], e⟩

end

section

private theorem transfer {A B : Ban 𝕜 P}
    (u : A ⟶ A) (v : B ⟶ B) [IsIso u] [IsIso v]
    {d e : A ⟶ B} {d' e' : B ⟶ A}
    (hu : u ≫ d = e ≫ v) (hv : v ≫ d' = e' ≫ u)
    {a : B ⟶ A} {b : A ⟶ B}
    (h : e ≫ a + b ≫ e' = 𝟙 _) :
    d ≫ inv v ≫ a ≫ u + (inv u ≫ b ≫ v) ≫ d' = 𝟙 _ := by
  rw [← cancel_epi u]
  simpa [Preadditive.comp_add, Preadditive.add_comp, reassoc_of% hu, hv] using (h =≫ u)

private theorem basic_d {A B : Ban 𝕜 P} (s : BinSum A B) (t : BinSum B A) :
    s.mat t 0 (𝟙 _) 0 0 ≫ t.fst ≫ s.inr + (s.fst ≫ t.inr) ≫ t.mat s 0 (𝟙 _) 0 0 = 𝟙 _ := by
  apply s.hom_ext'
  all_goals simp [Preadditive.comp_add]

private theorem transferTrim [P.Saturated] {A B : Ban 𝕜 P}
    (u : A ⟶ A) (v : B ⟶ B) [IsIso u]
    (hu : Trim (u - 𝟙 _)) (hv : Trim (v - 𝟙 _))
    (a : A ⟶ B) : Trim (inv u ≫ a ≫ v - a) := by
  simpa using hu.inv_sub_id.comp ((Trim.refl a).comp hv)

variable [P.Saturated] (X : Pair (Ban 𝕜 P) (ZMod 2)) (s : Sums X.R)

/-- Contraction differing by trim terms from that of the reference. -/
def Contracts : Prop :=
  ∃ h : (oS s).pt ⟶ (eS s).pt, ∃ k : (eS s).pt ⟶ (oS s).pt,
    d0 X.blocks s ≫ h + k ≫ d1 X.blocks s = 𝟙 _ ∧
    d1 X.blocks s ≫ k + h ≫ d0 X.blocks s = 𝟙 _ ∧
    Trim (h - (oS s).fst ≫ (eS s).inr) ∧
    Trim (k - (eS s).fst ≫ (oS s).inr)

private theorem contracts
    (t : ∀ i, (s i).pt ⟶ (s i).pt) [∀ i, IsIso (t i)]
    (ht : ∀ i, Trim (t i - 𝟙 _))
    (e : ∀ i, t i ≫ X.blocks.d s i = (Blocks.basic _).d s i ≫ t (i+1)) :
    Contracts X s := by
  let a := (oS s).fst ≫ (eS s).inr
  let b := (eS s).fst ≫ (oS s).inr
  refine ⟨inv (t 1) ≫ a ≫ t 0, inv (t 0) ≫ b ≫ t 1,
    transfer (t 0) (t 1) (e 0) (e 1) ?_,
    transfer (t 1) (t 0) (e 1) (e 0) ?_, ?_, ?_⟩
  · change d0 (Blocks.basic _) s ≫ a + b ≫ d1 (Blocks.basic _) s = 𝟙 _
    rw [d_zero,d_one]; exact basic_d (eS s) (oS s)
  · change d1 (Blocks.basic _) s ≫ b + a ≫ d0 (Blocks.basic _) s = 𝟙 _
    rw [d_zero,d_one]; exact basic_d (oS s) (eS s)
  · exact transferTrim _ _ (ht 1) (ht 0) a
  · exact transferTrim _ _ (ht 0) (ht 1) b

def GoodPivot {R : Ban 𝕜 P} (p : R ⟶ R) : Prop :=
  Trim (p - 𝟙 _) → IsIso p ∧ L p = 0

/-- Evaluate by changing coordinates. The two final hypotheses
say each pivot after transport will be invertible, log determinant zero. -/
theorem reduce
    (h : TrimPair X)
    (u : ∀ i, (s i).pt ⟶ (s i).pt) [∀ i, IsIso (u i)]
    (hu : ∀ i, Trim (u i - 𝟙 _))
    (h0 : GoodPivot ((eS s).inr ≫ u 0 ≫ d0 X.blocks s ≫ inv (u 1) ≫ (oS s).fst))
    (h1 : GoodPivot ((oS s).inr ≫ u 1 ≫ d1 X.blocks s ≫ inv (u 0) ≫ (eS s).fst)) :
    Acyclic X ∧ τ X = L (u 0) - L (u 1) ∧ Contracts X s := by
  obtain ⟨y, hy, e⟩ := realize s
    (fun i => u i ≫ X.blocks.d s i ≫ inv (u (i+1)))
    (by intro i; simp [X.isDiff.d_sq_assoc])
  have comm (i) : u i ≫ X.blocks.d s i = y.d s i ≫ u (i+1) := by simp [e]
  let Y : Pair (Ban 𝕜 P) (ZMod 2) := ⟨_,y,hy⟩
  have t : TrimPair Y := (trimPair_coord (hx := hy) (hy := X.isDiff) s u hu comm).mpr h
  have g0 : GoodPivot (y.p 0) := by
    have E : d0 y s = u 0 ≫ d0 X.blocks s ≫ inv (u 1) := congrFun e 0
    have P : y.p 0 = (eS s).inr ≫ d0 y s ≫ (oS s).fst := by
      rw [d_zero]; simp
    rw [P,E,Category.assoc,Category.assoc]
    exact h0
  have g1 : GoodPivot (y.p 1) := by
    have E : d1 y s = u 1 ≫ d1 X.blocks s ≫ inv (u 0) := congrFun e 1
    have P : y.p 1 = (oS s).inr ≫ d1 y s ≫ (eS s).fst := by
      rw [d_one]; simp
    rw [P,E,Category.assoc,Category.assoc]
    exact h1
  have vals (i) : IsIso (Y.blocks.p i) ∧ L (Y.blocks.p i) = 0 := by
    rcases either2 i with rfl | rfl
    · exact g0 (t.p 0)
    · exact g1 (t.p 1)
  have iso (i) := (vals i).1
  have a : Acyclic Y := acyclic_pivot iso
  have τY : τ Y = 0 := by rw [τ_pivot_trim Y t iso, (vals 0).2,(vals 1).2,sub_self]
  refine ⟨(acyclic_coord (X := Y) (Y := X) (s := s) (t := s)
    u (fun _ => inferInstance) comm).mp a, ?_, ?_⟩
  · rw [← sub_zero (τ X), ← τY]
    exact τ_change_trim (hx := hy) (hy := X.isDiff) s u (fun _ => inferInstance) hu comm t a
  · apply contracts X s (fun i => Y.pivot s i ≫ u i)
    · exact fun i => (t.pivot s i).comp_sub_id (hu i)
    intro i
    rw [Category.assoc,comm]
    exact Y.pivot_comm_assoc s i _

end

/-! ## Extracting a homotopy inverse -/

section

variable {K L' : CochainComplex (Ban 𝕜 P) (ZMod 2)}

private def homotopy {f g : K ⟶ K}
    (a : K.X 1 ⟶ K.X 0) (b : K.X 0 ⟶ K.X 1)
    (h : f.f 0 - g.f 0 = K.d 0 1 ≫ a + b ≫ K.d 1 0)
    (k : f.f 1 - g.f 1 = K.d 1 0 ≫ b + a ≫ K.d 0 1) :
    Homotopy f g := by
  let s : ∀ j, K.X (j+1) ⟶ K.X j := two a b
  refine Homotopy.equivSubZero.symm ((Homotopy.ofEq ?_).trans
    (Homotopy.nullHomotopy' (fun i j e => eqToHom (congrArg K.X (show j + 1 = i from e).symm) ≫ s j)))
  ext i : 1
  rcases either2 i with rfl | rfl
  · rw [Homotopy.nullHomotopicMap'_f (k₂ := 1) (k₀ := 1) rfl rfl]
    change f.f 0 - g.f 0 = K.d 0 1 ≫ 𝟙 _ ≫ a + (𝟙 _ ≫ b) ≫ K.d 1 0
    simpa
  · rw [Homotopy.nullHomotopicMap'_f (k₂ := 0) (k₀ := 0) rfl rfl]
    change f.f 1 - g.f 1 = K.d 1 0 ≫ 𝟙 _ ≫ b + (𝟙 _ ≫ a) ≫ K.d 0 1
    simpa

private theorem split {X X' Y Y' : Ban 𝕜 P} (s : BinSum X Y') (t : BinSum X' Y)
    {dx : X ⟶ X'} {dx' : X' ⟶ X} {dy : Y ⟶ Y'} {dy' : Y' ⟶ Y}
    {f : X ⟶ Y} {f' : X' ⟶ Y'} {h : t.pt ⟶ s.pt} {k : s.pt ⟶ t.pt}
    (he : s.mat t dx 0 f (-dy') ≫ h + k ≫ t.mat s dx' 0 f' (-dy) = 𝟙 _) :
    let g := t.inr ≫ h ≫ s.fst
    let g' := s.inr ≫ k ≫ t.fst
    let a := t.inl ≫ h ≫ s.fst
    let a' := s.inl ≫ k ≫ t.fst
    let c := s.inr ≫ k ≫ t.snd
    let c' := t.inr ≫ h ≫ s.snd
    g' ≫ dx' = dy' ≫ g ∧
    𝟙 _ - f ≫ g = dx ≫ a + a' ≫ dx' ∧
    g' ≫ f' - 𝟙 _ = dy' ≫ c' + c ≫ dy := by
  rw [← t.mat_eta s h, ← s.mat_eta t k, BinSum.mat_mat, BinSum.mat_mat, ← BinSum.mat_add,
    ← s.mat_id, BinSum.mat_inj] at he
  obtain ⟨hx,hxy,_,hy⟩ := he
  simp only [zero_comp,comp_zero,add_zero,zero_add,
    Preadditive.neg_comp,Preadditive.comp_neg] at *
  refine ⟨?_,?_,?_⟩
  · symm; rwa [neg_add_eq_zero] at hxy
  · rw [← hx]; abel
  · rw [← hy]; abel

/-- Read off a trim inverse and the two homotopies from a contraction. -/
theorem extract [P.Saturated] (φ : K ⟶ L')
    (s : BinSum (K.X 0) (L'.X 1)) (t : BinSum (K.X 1) (L'.X 0))
    (h : t.pt ⟶ s.pt) (k : s.pt ⟶ t.pt)
    (hh : Trim (t.inr ≫ h ≫ s.fst))
    (hk : Trim (s.inr ≫ k ≫ t.fst))
    {d : s.pt ⟶ t.pt} {d' : t.pt ⟶ s.pt}
    (d0 : d = s.mat t (K.d 0 1) 0 (φ.f 0) (-L'.d 1 0))
    (d1 : d' = t.mat s (K.d 1 0) 0 (φ.f 1) (-L'.d 0 1))
    (e : d ≫ h + k ≫ d' = 𝟙 _)
    (e' : d' ≫ k + h ≫ d = 𝟙 _) :
    ∃ z : HomotopyEquiv K L', z.hom = φ ∧ ∀ i, Trim (z.inv.f i) := by
  subst d d'
  obtain ⟨m',x,y'⟩ := split s t e
  obtain ⟨m,x',y⟩ := split t s e'
  let g : L' ⟶ K := CochainComplex.ofHom
    (two (t.inr ≫ h ≫ s.fst) (s.inr ≫ k ≫ t.fst)) (by
      intro i
      rcases either2 i with rfl | rfl
      · exact m
      · exact m')
  refine ⟨⟨φ, g, (homotopy _ _ x x').symm, homotopy _ _ y y'⟩, rfl, ?_⟩
  intro i
  rcases either2 i with rfl | rfl
  · exact hh
  · exact hk

end

theorem acyclic_iff_of_equiv
    {X Y : Pair (Ban 𝕜 P) (ZMod 2)}
    {s : Sums X.R} {t : Sums Y.R}
    (z : HomotopyEquiv (X.complex' s) (Y.complex' t)) :
    Acyclic X ↔ Acyclic Y := by
  rw [acyclic_iff X s,acyclic_iff Y t]
  refine forall_congr' (fun i => ?_)
  rw [HomologicalComplex.exactAt_iff_isZero_homology,
    HomologicalComplex.exactAt_iff_isZero_homology]
  let e := ((Ban.forget 𝕜 P).mapHomotopyEquiv z).toHomologyIso i
  exact ⟨fun h => h.of_iso e.symm, fun h => h.of_iso e⟩

section

variable {A B C D : Ban 𝕜 P}
    (l : BinSum A B) (r : BinSum C D)
    (s : BinSum l.pt r.pt) (t : BinSum r.pt l.pt)
    (x : BinSum A C) (y : BinSum B D)
    (x' : BinSum C A) (y' : BinSum D B)

/-- Paired coordinates to raw fiber: X term and shifted Y term,
with sign change on incoming Y. -/
@[instance_reducible]
def frame : BinSum x.pt y.pt where
  pt := s.pt
  fst := s.map x l.fst r.fst
  snd := s.map y (-l.snd) r.snd
  inl := x.map s l.inl r.inl
  inr := y.map s (-l.inr) r.inr
  inl_fst := by simp [BinSum.map_map]
  inl_snd := by simp [BinSum.map_map]
  inr_fst := by simp [BinSum.map_map]
  inr_snd := by simp [BinSum.map_map]
  total := by simp [BinSum.map_map, ← BinSum.map_add]

private theorem frame_mat
    (ax : A ⟶ C) (px : C ⟶ C) (bx : A ⟶ A) (cx : C ⟶ A)
    (ay : B ⟶ D) (py : D ⟶ D) (by' : B ⟶ B) (cy : D ⟶ B)
    (f : A ⟶ D) (f' : C ⟶ B) (g : A ⟶ B) :
    s.mat t (l.mat r ax 0 (-f) (-ay)) (r.mat r px 0 0 py)
        (l.mat l bx 0 g by') (r.mat l cx 0 f' (-cy)) =
    (frame l r s x y).mat (frame r l t x' y')
      (x.mat x' ax px bx cx) 0 (x.mat y' f 0 g f') (-(y.mat y' ay py by' cy)) := by
  apply (frame l r s x y).hom_ext' <;> apply (frame r l t x' y').hom_ext <;>
    rw [Category.assoc,Category.assoc]
  all_goals simp
  all_goals simp [frame, BinSum.mat_map, BinSum.map_mat, ← BinSum.mat_neg]

private theorem trim_corner [P.Saturated] {h : s.pt ⟶ t.pt}
    (hh : Trim (h - s.fst ≫ t.inr)) :
    Trim ((frame l r s x y).inr ≫ h ≫ (frame r l t x' y').fst) := by
  simpa [frame,Preadditive.comp_sub,Preadditive.sub_comp] using
    ((hh.comp_right (t.map x' r.fst l.fst)).comp_left (y.map s (-l.inr) r.inr))

end

section

variable (X Y : Pair (Ban 𝕜 P) (ZMod 2))
    (x : Sums X.R) (y : Sums Y.R)

structure Arrow where
  φ : X.complex' x ⟶ Y.complex' y
  f : ∀ i, X.R i ⟶ Y.R i
  c0 : X.R 1 ⟶ Y.R 0
  c1 : X.R 0 ⟶ Y.R 1
  even : φ.f 0 = (eS x).mat (eS y) (f 1) 0 c0 (f 0)
  odd : φ.f 1 = (oS x).mat (oS y) (f 0) 0 c1 (f 1)

/-- Lane decomposition of the paired fiber. -/
abbrev Lanes := ∀ i, BinSum (X.R i) (Y.R (i+1))

variable {X Y x y}
    (F : Arrow X Y x y) (w : Lanes X Y)
    (s : Sums (fun i => (w i).pt))

def Arrow.diag (x : Sums X.R) (y : Sums Y.R) (f : X ⟶ Y) : Arrow X Y x y where
  φ := Pair.complexMap' x y f
  f := f.f
  c0 := 0
  c1 := 0
  even := rfl
  odd := rfl

/-- Even lane. -/
@[instance_reducible] def w0 : BinSum (X.R 0) (Y.R 1) := w 0
/-- Odd lane. -/
@[instance_reducible] def w1 : BinSum (X.R 1) (Y.R 0) := w 1

def cross : ∀ i, X.R i ⟶ Y.R (i+1+1) := two (F.f 0) (F.f 1)

def slant : ∀ i, X.R i ⟶ Y.R (i+1+1+1) := two F.c1 F.c0

/-- Mapping fiber differential in paired coordinates. -/
def blocks : Blocks (fun i => (w i).pt) where
  a i := (w i).mat (w _) (X.blocks.a _) 0 (-cross F i) (-Y.blocks.a _)
  p i := (w i).mat (w _) (X.blocks.p _) 0 0 (Y.blocks.p _)
  b i := (w i).mat (w _) (X.blocks.b _) 0 (slant F i) (Y.blocks.b _)
  c i := (w i).mat (w _) (X.blocks.c _) 0 (cross F i) (-Y.blocks.c _)

@[instance_reducible] def frame0 (x : Sums X.R) (y : Sums Y.R) :
    BinSum ((X.complex' x).X 0) ((Y.complex' y).X 1) :=
  frame (w1 w) (w0 w) (eS s) (eS x) (oS y)

@[instance_reducible] def frame1 (x : Sums X.R) (y : Sums Y.R) :
    BinSum ((X.complex' x).X 1) ((Y.complex' y).X 0) :=
  frame (w0 w) (w1 w) (oS s) (oS x) (eS y)

private theorem cd0 (x : Sums X.R) :
    (X.complex' x).d 0 1 = (eS x).mat (oS x)
      (X.blocks.a 1) (X.blocks.p 0) (X.blocks.b 1) (X.blocks.c 0) :=
  (X.complex'_d x 0).trans (d_zero X.blocks x)

private theorem cd1 (x : Sums X.R) :
    (X.complex' x).d 1 0 = (oS x).mat (eS x)
      (X.blocks.a 0) (X.blocks.p 1) (X.blocks.b 0) (X.blocks.c 1) :=
  (X.complex'_d x 1).trans (d_one X.blocks x)

/-- Degree zero, after undoing the sign change on incoming Y. -/
theorem blocks_zero :
    d0 (blocks F w) s =
      (frame0 w s x y).mat (frame1 w s x y)
        ((X.complex' x).d 0 1) 0 (F.φ.f 0) (- (Y.complex' y).d 1 0) := by
  rw [d_zero,cd0,F.even,cd1]
  exact frame_mat (w1 w) (w0 w) (eS s) (oS s) (eS x) (oS y) (oS x) (eS y)
    _ _ _ _ _ _ _ _ (F.f 1) (F.f 0) F.c0

/-- Degree one, after undoing the sign change on incoming Y. -/
theorem blocks_one :
    d1 (blocks F w) s =
      (frame1 w s x y).mat (frame0 w s x y)
        ((X.complex' x).d 1 0) 0 (F.φ.f 1) (- (Y.complex' y).d 0 1) := by
  rw [d_one,cd1,F.odd,cd0]
  exact frame_mat (w0 w) (w1 w) (oS s) (eS s) (oS x) (eS y) (eS x) (oS y)
    _ _ _ _ _ _ _ _ (F.f 0) (F.f 1) F.c1

private theorem sq {K L' : CochainComplex (Ban 𝕜 P) (ZMod 2)}
    (φ : K ⟶ L') {i j : ZMod 2} (s : BinSum (K.X i) (L'.X j))
    (t : BinSum (K.X j) (L'.X i)) {d : s.pt ⟶ t.pt} {e : t.pt ⟶ s.pt}
    (hd : d = s.mat t (K.d i j) 0 (φ.f i) (- L'.d j i))
    (he : e = t.mat s (K.d j i) 0 (φ.f j) (- L'.d i j)) :
    d ≫ e = 0 := by simp [hd,he,BinSum.mat_mat,φ.comm]

theorem blocks_isDiff : IsDiff (blocks F w) := by
  let s := Ban.sums (fun i => (w i).pt)
  rw [isDiff_iff _ s]
  intro i
  rcases either2 i with rfl | rfl
  · exact sq F.φ (frame0 w s x y) (frame1 w s x y) (blocks_zero F w s) (blocks_one F w s)
  · exact sq F.φ (frame1 w s x y) (frame0 w s x y) (blocks_one F w s) (blocks_zero F w s)

/-- Paired mapping fiber. -/
@[instance_reducible]
def fiber : Pair (Ban 𝕜 P) (ZMod 2) := ⟨_, blocks F w, blocks_isDiff F w⟩

theorem fiber_in :
    Paired.Inter Y.flipNeg.blocks (fiber F w).blocks (fun i => (w i).inr) := by
  constructor <;> intro i <;> simp [fiber, blocks]

theorem fiber_out :
    Paired.Inter (fiber F w).blocks X.blocks (fun i => (w i).fst) := by
  constructor <;> intro i <;> simp [fiber, blocks]

variable [P.Saturated]

theorem Arrow.trim_iff :
    (∀ i, Trim (F.φ.f i)) ↔ (∀ i, Trim (F.f i)) ∧ Trim F.c0 ∧ Trim F.c1 := by
  have u : Trim (F.φ.f 0) ↔ Trim (F.f 1) ∧ Trim (0 : X.R 0 ⟶ Y.R 1) ∧ Trim F.c0 ∧ Trim (F.f 0) := by
    rw [F.even]; exact trim_mat_iff (eS x) (eS y)
  have v : Trim (F.φ.f 1) ↔ Trim (F.f 0) ∧ Trim (0 : X.R 1 ⟶ Y.R 0) ∧ Trim F.c1 ∧ Trim (F.f 1) := by
    rw [F.odd]; exact trim_mat_iff (oS x) (oS y)
  constructor
  · intro h
    obtain ⟨b,_,c,a⟩ := u.mp (h 0)
    refine ⟨fun i => ?_, c, (v.mp (h 1)).2.2.1⟩
    rcases either2 i with rfl | rfl <;> assumption
  · rintro ⟨a,b,c⟩ i
    rcases either2 i with rfl | rfl
    · exact u.mpr ⟨a _,Trim.zero,b,a _⟩
    · exact v.mpr ⟨a _,Trim.zero,c,a _⟩

theorem trim_fiber (hx : TrimPair X) (hy : TrimPair Y) (hf : ∀ i, Trim (F.φ.f i)) :
    TrimPair (fiber F w) := by
  obtain ⟨a,b,c⟩ := F.trim_iff.mp hf
  have hc (i) : Trim (cross F i) := by
    rcases either2 i with rfl | rfl <;> exact a _
  have hs (i) : Trim (slant F i) := by
    rcases either2 i with rfl | rfl
    · exact c
    · exact b
  rw [trimPair_iff]
  intro i
  simp [fiber, blocks, trim_mat_iff, trim_mat_sub_id_iff, hx.a, hx.b, hx.c, hx.p,
    hy.a, hy.b, hy.c, hy.p, hc, hs, Trim.zero]

theorem equiv_of_contracts (h : Contracts (fiber F w) s) :
    ∃ z : HomotopyEquiv (X.complex' x) (Y.complex' y),
      z.hom = F.φ ∧ ∀ i, Trim (z.inv.f i) := by
  obtain ⟨h,k,e,e',hh,hk⟩ := h
  refine extract F.φ (frame0 w s x y) (frame1 w s x y) h k ?_ ?_
    (blocks_zero F w s) (blocks_one F w s) e e'
  · exact trim_corner (w0 w) (w1 w) (oS s) (eS s) (oS x) (eS y) (eS x) (oS y) hh
  · exact trim_corner (w1 w) (w0 w) (eS s) (oS s) (eS x) (oS y) (oS x) (eS y) hk

end

end BSD.P3.Dyad.Rectangle

end OAI.NumberTheory.BirchSwinnertonDyer
