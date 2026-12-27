module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.ConeLES
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.DerivedExact
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Localize

/-!
# Cone triangles; exactness preservation
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box

open Plate CategoryTheory CategoryTheory.Limits

variable {X Y : Land} {A B C A' B' C' : Box X} {i j k : ℤ}

/-! ## Cone exactness -/

theorem KExact.exact {f : (A.raw B).H} {g : (B.raw C).H}
    (s : KExact f g) (df : (A.raw B).H.Deg i f) :
    Exact (toD f) (toD g) :=
  .of_pre (deg_toD df) s.pre_toD

variable {u : A.raw B} {v : B.raw C} {w : C.raw A}

theorem RawCone.triangle (r : RawCone u v w) :
    Triangle (dcl u) (dcl v) (dcl w) where
  left := by simpa using r.kleft.exact (r.cw.deg.cl _)
  middle := by simpa using r.kmiddle.exact (r.cu.deg.cl _)
  right := by simpa using r.kright.exact (r.cv.deg.cl _)
  df := r.cu.deg_dcl
  dg := r.cv.deg_dcl
  dh := r.cw.deg_dcl

theorem RawMap.Closed.cone_triangle (cu : u.Closed 0) :
    Triangle (dcl u) (dcl cu.coneIn) (dcl cu.coneFst) :=
  cu.rawCone.triangle

/-! ## Comparison with a standard cone -/

variable {f : A ⟶ B} {g : B ⟶ C} {f' : A' ⟶ B'} {g' : B' ⟶ C'}

/--
Compare an exact pair with a standard cone of an injective-complex map.
Only the first arrow of the pair needs to be homogeneous.
-/
theorem Exact.std (e : Exact f g) (df : Deg i f) :
    ∃ (I J : Box X) (u : I.raw J) (cu : u.Closed 0)
      (a : A ⟶ I) (b : B ⟶ J) (c : C ⟶ cu.cone),
      I.Inj ∧ J.Inj ∧ IsIso a ∧ IsIso b ∧ Deg i a ∧ Deg 0 b ∧
      f ≫ b = a ≫ dcl u ∧ g ≫ c = b ≫ dcl cu.coneIn := by
  obtain ⟨I,J,a,b,u,hI,hJ,ia,ib,da,db,cu,p⟩ := df.std
  obtain ⟨c,hc⟩ := e.desc (b ≫ dcl cu.coneIn)
    (by rw [← Category.assoc, p, Category.assoc, cu.cone_triangle.middle.zero, comp_zero])
  exact ⟨I,J,u,cu,a,b,c,hI,hJ,ia,ib,da,db,p,hc⟩

/-- A comparison in which only the first two verticals are assumed isomorphisms. -/
theorem Exact.compare (e : Exact f' g') (a : A ⟶ A') (b : B ⟶ B') (c : C ⟶ C')
    [IsIso a] [IsIso b]
    (p : f ≫ b = a ≫ f') (q : g ≫ c = b ≫ g') (z : f ≫ g = 0) :
    Exact f g := by
  -- `(f,b ≫ g')` exact, `b ≫ g'` factors through `g`
  have h := (exact_equiv a b (𝟙 C') p (show (g ≫ c) ≫ 𝟙 C' = b ≫ g' by simpa)).mpr e
  refine ⟨post_exact_iff.mpr ⟨z,?_⟩, pre_exact_iff.mpr ⟨z,?_⟩⟩
  · intro T x hx
    exact h.lift x (by rw [← Category.assoc, hx, zero_comp])
  · intro T x hx
    obtain ⟨y,hy⟩ := h.desc x hx
    exact ⟨c ≫ y, by rwa [← Category.assoc]⟩

section

variable {F : Box X → Box Y}
  (map : ∀ {S T : Box X}, (S ⟶ T) →+ (F S ⟶ F T))
  (cone : ∀ {I J : Box X}, I.Inj → J.Inj → ∀ {u : I.raw J} (cu : u.Closed 0),
    Exact (map (dcl u)) (map (dcl cu.coneIn)))
include cone

/--
Exactness on standard cones suffices, even working on a full subcategory
containing termwise injective complexes.
-/
theorem Exact.map_of_cone_on (P : Box X → Prop) (inj : ∀ {S : Box X}, S.Inj → P S)
    (comp : ∀ {S T U}, P S → P T → P U → ∀ (x : S ⟶ T) (y : T ⟶ U),
      map (x ≫ y) = map x ≫ map y)
    (iso : ∀ {S T}, P S → P T → ∀ (x : S ⟶ T) [IsIso x], IsIso (map x))
    (e : Exact f g) (df : Deg i f) (pA : P A) (pB : P B) (pC : P C) :
    Exact (map f) (map g) := by
  obtain ⟨I,J,u,cu,a,b,c,hI,hJ,ia,ib,_,_,p,q⟩ := e.std df
  have pI := inj hI
  have pJ := inj hJ
  have pK := inj (cu.rawCone.inj hI hJ)
  have := iso pA pI a
  have := iso pB pJ b
  refine (cone hI hJ cu).compare (map a) (map b) (map c) ?_ ?_ ?_
  · rw [← comp pA pB pJ, p, comp pA pI pJ]
  · rw [← comp pB pC pK, q, comp pB pJ pK]
  · rw [← comp pA pB pC, e.zero, map_zero]

theorem Exact.map_of_cone
    (id : ∀ S, map (𝟙 S) = 𝟙 _)
    (comp : ∀ {S T U} (x : S ⟶ T) (y : T ⟶ U), map (x ≫ y) = map x ≫ map y)
    (e : Exact f g) (df : Deg i f) :
    Exact (map f) (map g) := by
  refine e.map_of_cone_on map cone (fun _ => True) (by simp)
    (fun _ _ _ => comp) ?_ df trivial trivial trivial
  intro S T _ _ x _
  exact ⟨map (inv x), by rw [← comp]; simp [id], by rw [← comp]; simp [id]⟩

end

/-! ## Exactness of DG functors -/

variable {obj : Box X → Box Y}

theorem RawMap.Closed.map (cu : u.Closed i) (F : RawOp obj) : (F.map u).Closed i :=
  ⟨F.map.deg₀ cu.deg, F.map.cycle cu.cyc⟩

theorem RawCone.map (r : RawCone u v w) (F : RawOp obj) :
    RawCone (F.map u) (F.map v) (F.map w) where
  cu := r.cu.map F
  cv := r.cv.map F
  cw := r.cw.map F
  zero := by rw [← F.map_comp, r.zero, map_zero]
  split := by
    obtain ⟨s,t,ds,dt,sv,wt,h,a,b⟩ := r.split
    refine ⟨F.map s,F.map t,F.map.deg₀ ds,F.map.deg₀ dt,?_,?_,?_,?_,?_⟩
    · rw [← F.map_comp, sv, F.map_rid]
    · rw [← F.map_comp, wt, F.map_rid]
    · rw [← F.map_comp, ← F.map_comp, ← map_add, h, F.map_rid]
    · rw [DG.Hom.d_apply₀, a, map_neg, F.map_comp]
    · rw [DG.Hom.d_apply₀, b, F.map_comp]

theorem Exact.act (e : Exact f g) (df : Deg i f) (F : RawOp obj)
    (pA : F.Clean A) (pB : F.Clean B) (pC : F.Clean C) :
    Exact (F.act f) (F.act g) := by
  refine e.map_of_cone_on F.act ?_ F.Clean F.clean_of_inj
    (fun _ => F.act_comp) F.isIso_act df pA pB pC
  intro I J hI hJ u cu
  rw [F.act_dcl (F.clean_of_inj hJ) cu.cyc,
    F.act_dcl (F.clean_of_inj (cu.rawCone.inj hI hJ)) cu.closed_coneIn.cyc]
  exact (cu.rawCone.map F).triangle.middle

variable {h : C ⟶ A}

theorem LES.act (s : LES f g h) (df : Deg i f) (dg : Deg j g) (dh : Deg k h)
    (F : RawOp obj) (pA : F.Clean A) (pB : F.Clean B) (pC : F.Clean C) :
    LES (F.act f) (F.act g) (F.act h) :=
  ⟨s.left.act dh F pC pA pB, s.middle.act df F pA pB pC, s.right.act dg F pB pC pA⟩

theorem Triangle.act (s : Triangle f g h)
    (F : RawOp obj) (pA : F.Clean A) (pB : F.Clean B) (pC : F.Clean C) :
    Triangle (F.act f) (F.act g) (F.act h) :=
  ⟨s.les.act s.df s.dg s.dh F pA pB pC, F.deg_act s.df, F.deg_act s.dg, F.deg_act s.dh⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box
