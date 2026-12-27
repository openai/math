module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Dyad.Rectangle.Rect
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Dyad.Algebra


noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits

namespace BSD.P3.Dyad.Rectangle

open Vol _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Paired

variable {P : Probe.{u}} {𝕜 : Type} [RCLike 𝕜]

/-! ## The three groups

Write a fiber term as (A+B)+(C+D), incoming and outgoing;
A,C from X and B,D from shifted Y. In the proof we also view the
term as groups 1,2,3 = C,A+D,B. Here we organize the sum to put
group 2 first, and `move` acts by an automorphism within that group.
-/

section

variable {A B C D : Ban 𝕜 P}
    (l : BinSum A B) (r : BinSum C D)
    (s : BinSum l.pt r.pt)
    (m : BinSum A D) (n : BinSum C B)

def midIn : m.pt ⟶ s.pt :=
  m.desc (l.inl ≫ s.inl) (r.inr ≫ s.inr)

def midOut : s.pt ⟶ m.pt :=
  m.lift (s.fst ≫ l.fst) (s.snd ≫ r.snd)

@[instance_reducible] def splitMid : BinSum m.pt n.pt where
  pt := s.pt
  inl := midIn l r s m
  fst := midOut l r s m
  inr := n.desc (r.inl ≫ s.inr) (l.inr ≫ s.inl)
  snd := n.lift (s.snd ≫ r.fst) (s.fst ≫ l.snd)
  inl_fst := by simp [midIn,midOut,BinSum.desc_comp,BinSum.comp_lift]
  inl_snd := by simp [midIn,BinSum.desc_comp,BinSum.comp_lift]
  inr_fst := by simp [midOut,BinSum.desc_comp,BinSum.comp_lift]
  inr_snd := by simp [BinSum.desc_comp,BinSum.comp_lift]
  total := by
    apply s.hom_ext' <;> simp [midIn,midOut]
    · apply l.hom_ext' <;> simp
    · apply r.hom_ext' <;> simp

def move (b : m.pt ⟶ m.pt) : s.pt ⟶ s.pt :=
  (splitMid l r s m n).map (splitMid l r s m n) b (𝟙 _)

variable (b : m.pt ⟶ m.pt)

theorem move_stats [P.Saturated] [IsIso b] (hb : Trim (b - 𝟙 _)) :
    IsIso (move l r s m n b) ∧ Trim (move l r s m n b - 𝟙 _) ∧ L (move l r s m n b) = L b := by
  unfold move
  refine ⟨?_, (trim_mat_sub_id_iff (splitMid l r s m n)).mpr
    ⟨hb,Trim.zero,Trim.zero,Trim.refl _⟩, ?_⟩
  · exact inferInstanceAs (IsIso ((splitMid l r s m n).map (splitMid l r s m n) b (𝟙 _)))
  · exact (L_map_trim (splitMid l r s m n) hb (Trim.refl (𝟙 _))).trans (by simp)

@[reassoc]
theorem middle_in :
    midIn l r s m ≫ move l r s m n b = b ≫ midIn l r s m :=
  (splitMid l r s m n).inl_map (splitMid l r s m n) _ _

@[reassoc]
theorem middle_out :
    move l r s m n b ≫ midOut l r s m = midOut l r s m ≫ b :=
  (splitMid l r s m n).map_fst (splitMid l r s m n) _ _

@[reassoc]
theorem first_in :
    r.inl ≫ s.inr ≫ move l r s m n b = r.inl ≫ s.inr := by
  have h : (splitMid l r s m n).inr ≫ move l r s m n b =
      𝟙 _ ≫ (splitMid l r s m n).inr :=
    (splitMid l r s m n).inr_map (splitMid l r s m n) _ _
  simpa [splitMid] using (n.inl ≫= h)

theorem third_out :
    move l r s m n b ≫ s.fst ≫ l.snd = s.fst ≫ l.snd := by
  have h : move l r s m n b ≫ (splitMid l r s m n).snd =
      (splitMid l r s m n).snd ≫ 𝟙 _ :=
    (splitMid l r s m n).map_snd (splitMid l r s m n) _ _
  simpa [splitMid] using (h =≫ n.snd)

variable [P.Saturated] (t : BinSum r.pt l.pt)

/-- After conjugation, the raising components are standard.
This gives the unitriangular pivot. -/
theorem after (e : s.pt ⟶ t.pt)
    (left : r.inl ≫ s.inr ≫ e ≫ midOut r l t n = n.inl)
    (right : midIn l r s m ≫ e ≫ t.fst ≫ r.snd = m.snd)
    (corner : r.inl ≫ s.inr ≫ e ≫ t.fst ≫ r.snd = 0) :
    GoodPivot (s.inr ≫ e ≫ t.fst) := by
  have a : r.inl ≫ s.inr ≫ e ≫ t.fst = 𝟙 _ ≫ r.inl := by
    apply r.hom_ext
    · simpa [midOut] using left =≫ n.fst
    · simp [corner]
  have c : (s.inr ≫ e ≫ t.fst) ≫ r.snd = r.snd ≫ 𝟙 _ := by
    apply r.hom_ext'
    · simp [corner]
    · simpa [midIn] using m.inr ≫= right
  exact fun h => ⟨r.fixed.isIso_triangular r.fixed (𝟙 _) (𝟙 _) a c,
    (L_triangular_trim r.fixed (𝟙 _) (𝟙 _) h a c).trans (by simp)⟩

variable (b' : n.pt ⟶ n.pt) [IsIso b']

theorem before (d e : s.pt ⟶ t.pt)
    (he : e ≫ move r l t n m b' = move l r s m n b ≫ d)
    (left : r.inl ≫ s.inr ≫ d ≫ midOut r l t n = n.inl ≫ b')
    (right : b ≫ midIn l r s m ≫ d ≫ t.fst ≫ r.snd = m.snd)
    (corner : r.inl ≫ s.inr ≫ d ≫ t.fst ≫ r.snd = 0) :
    GoodPivot (s.inr ≫ e ≫ t.fst) := by
  apply after l r s m n t
  · rw [← cancel_mono b']
    simp [← middle_out r l t n m b', reassoc_of% he,first_in_assoc,left]
  · rw [← third_out r l t n m b', reassoc_of% he,middle_in_assoc,right]
  · rw [← third_out r l t n m b', reassoc_of% he,first_in_assoc,corner]

/-- Local calculation with the matrix of the fiber. The arbitrary
entry v maps incoming to outgoing, so non-increasing;
it can contain the lower-left entry of the cochain map. -/
theorem slot
    [IsIso (move r l t n m b')]
    {ax : A ⟶ C} {px : C ⟶ C} {cx : C ⟶ A}
    {ay : B ⟶ D} {py : D ⟶ D} {cy : D ⟶ B}
    {f : A ⟶ D} {f' : C ⟶ B} {v : l.pt ⟶ l.pt} {d : s.pt ⟶ t.pt}
    (hd : d = s.mat t (l.mat r ax 0 (-f) (-ay)) (r.mat r px 0 0 py)
       v (r.mat l cx 0 f' (-cy)))
    (left : n.inl ≫ b' = n.lift px f')
    (right : b ≫ m.desc (-f) py = m.snd) :
    GoodPivot (s.inr ≫ move l r s m n b ≫ d ≫ inv (move r l t n m b') ≫ t.fst) := by
  rw [← Category.assoc d, ← Category.assoc (move ..)]
  apply before l r s m n b t b' d
  · simp
  · rw [left, hd]
    apply n.hom_ext <;> simp [midOut]
  · simpa [hd,midIn,BinSum.desc_comp]
  · simp [hd]

end

end BSD.P3.Dyad.Rectangle

namespace BSD.P3.Dyad

open Vol _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Paired Rectangle

variable {P : Probe.{u}} [P.Saturated] {𝕜 : Type} [RCLike 𝕜]

public theorem rectangle_trim
    {X Y : Pair (Ban 𝕜 P) (ZMod 2)}
    {x : Sums X.R} {y : Sums Y.R}
    (F : Rectangle.Arrow X Y x y)
    (hx : TrimPair X) (hy : TrimPair Y) (hf : ∀ i, Trim (F.φ.f i))
    (m : ∀ i, BinSum (X.R i) (Y.R i))
    (b : ∀ i, (m i).pt ⟶ (m i).pt)
    (hb : ∀ i, IsIso (b i)) (hb' : ∀ i, Trim (b i - 𝟙 _))
    (left : ∀ i, (m i).inl ≫ b i = (m i).lift (X.blocks.p i) (F.f i))
    (right : ∀ i, b i ≫ (m i).desc (-F.f i) (Y.blocks.p i) = (m i).snd)
    (w : Lanes X Y) :
    TrimPair (fiber F w) ∧ Acyclic (fiber F w) ∧
    τ (fiber F w) = L (b 1) - L (b 0) ∧
    (∃ z : HomotopyEquiv (X.complex' x) (Y.complex' y),
      z.hom = F.φ ∧ ∀ i, Trim (z.inv.f i)) ∧
    (Acyclic X ↔ Acyclic Y) ∧
    (Acyclic Y → τ X - τ Y = L (b 1) - L (b 0)) := by
  let s := Ban.sums (fun i => (w i).pt)
  clear_value s
  have t := trim_fiber F w hx hy hf

  -- change coordinates and pivot
  let u : ∀ i, (s i).pt ⟶ (s i).pt :=
    two (move (w1 w) (w0 w) (eS s) (m 1) (m 0) (b 1))
        (move (w0 w) (w1 w) (oS s) (m 0) (m 1) (b 0))
  have u0 := move_stats (w1 w) (w0 w) (eS s) (m 1) (m 0) (b 1) (hb' 1)
  have u1 := move_stats (w0 w) (w1 w) (oS s) (m 0) (m 1) (b 0) (hb' 0)
  have i0 := u0.1
  have i1 := u1.1
  have ui (i) : IsIso (u i) := by
    rcases either2 i with rfl | rfl
    · exact u0.1
    · exact u1.1
  have ut (i) : Trim (u i - 𝟙 _) := by
    rcases either2 i with rfl | rfl
    · exact u0.2.1
    · exact u1.2.1
  have p0 := slot (w1 w) (w0 w) (eS s) (m 1) (m 0) (b 1) (oS s) (b 0)
    (ax := X.blocks.a 1) (ay := Y.blocks.a 0)
    (cx := X.blocks.c 0) (cy := Y.blocks.c 1)
    (v := (Rectangle.blocks F w).b 1)
    (d_zero (Rectangle.blocks F w) s) (left 0) (right 1)
  have p1 := slot (w0 w) (w1 w) (oS s) (m 0) (m 1) (b 0) (eS s) (b 1)
    (ax := X.blocks.a 0) (ay := Y.blocks.a 1)
    (cx := X.blocks.c 1) (cy := Y.blocks.c 0)
    (v := (Rectangle.blocks F w).b 0)
    (d_one (Rectangle.blocks F w) s) (left 1) (right 0)
  obtain ⟨a, val, c⟩ := reduce (fiber F w) s t u ut p0 p1
  have v : τ (fiber F w) = L (b 1) - L (b 0) :=
    val.trans (congrArg₂ (· - ·) u0.2.2 u1.2.2)

  -- homotopy inverse
  have he := equiv_of_contracts F w s c
  have e : Acyclic X ↔ Acyclic Y := by
    obtain ⟨z,_⟩ := he
    exact acyclic_iff_of_equiv z
  refine ⟨t,a,v,he,e,?_⟩

  -- additivity on the original fiber
  intro ay
  let r : ∀ i, SumFrame (Y.flipNeg.R i) (X.R i) ((fiber F w).R i) :=
    fun i => (w i).fixed.swap
  rw [← v, τ_triangular_trim (X := Y.flipNeg) (Y := fiber F w) (Z := X) r
    (fiber_in F w) (fiber_out F w) t (acyclic_flipNeg_iff.mpr ay) (e.mpr ay), τ_flipNeg]
  rw [add_comm, sub_eq_add_neg]

/-- Specialize to a diagonal map and use the standard binary sums to state the results. -/
public structure FiberStats
    {X Y : Pair (Ban 𝕜 P) (ZMod 2)} (f : X ⟶ Y) (r : ℝ) : Prop where
  fast : ∀ i, Fast (f.f i)
  fiber_stats :
    let F := Rectangle.Arrow.diag (Ban.sums _) (Ban.sums _) f
    let Z := fiber F (fun _ => Ban.bin _ _)
    TrimPair Z ∧ Acyclic Z ∧ τ Z = r
  equiv :
    ∃ z : HomotopyEquiv (X.complex' (Ban.sums _)) (Y.complex' (Ban.sums _)),
      z.hom = Pair.complexMap' (Ban.sums _) (Ban.sums _) f ∧ ∀ i, Trim (z.inv.f i)
  acyclic_iff : Acyclic X ↔ Acyclic Y
  torsion : Acyclic Y → τ X - τ Y = r

/-- Rectangle formula for diagonal maps and the polynomial ideal. -/
public theorem rectangle
    {X Y : Pair (Ban 𝕜 P) (ZMod 2)} (f : X ⟶ Y)
    (hx : FastPair X) (hy : FastPair Y)
    (m : ∀ i, BinSum (X.R i) (Y.R i))
    (b : ∀ i, (m i).pt ⟶ (m i).pt)
    (hb : ∀ i, IsIso (b i)) (hb' : ∀ i, Fast (b i - 𝟙 _))
    (left : ∀ i, (m i).inl ≫ b i = (m i).lift (X.blocks.p i) (f.f i))
    (right : ∀ i, b i ≫ (m i).desc (-f.f i) (Y.blocks.p i) = (m i).snd) :
    FiberStats f (L (b 1) - L (b 0)) := by
  have hf (i) : Fast (f.f i) := by
    simpa [Preadditive.sub_comp, Preadditive.comp_sub, left] using
      ((hb' i).comp_left (m i).inl).comp_right (m i).snd
  let F := Rectangle.Arrow.diag (Ban.sums _) (Ban.sums _) f
  let w : Lanes X Y := fun _ => Ban.bin _ _
  obtain ⟨t,a,r,e,i,v⟩ := rectangle_trim F hx.tame hy.tame
    (F.trim_iff.mpr ⟨fun i => (hf i).tame, Trim.zero, Trim.zero⟩)
    m b hb (fun i => (hb' i).tame) left right w
  exact ⟨hf,⟨t,a,r⟩,e,i,v⟩

end BSD.P3.Dyad

end OAI.NumberTheory.BirchSwinnertonDyer
