module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Series
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Chain

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Bound

universe v u₀

namespace BSD.Depth



open RankCat

variable {C : Type u₀} [Category.{v} C] [Preadditive C] [RankCat C]
    {I : Type}

def MCharge (u : I → ℝ) (l : I → Label) (w : I → ℝ)
    {X Y : I → DSeq C} (F : ∀ i, Mat (X i) (Y i)) : Prop :=
  Charged (Entry.param u) (fun e => w e.i + (l e.i).phi e.dx e.dy)
    (fun e : MEntry X Y => F e.i e.y e.x)

section
variable {u v w : I → ℝ} {l : I → Label} {X Y : I → DSeq C}
  {F : ∀ i, Mat (X i) (Y i)}

theorem mCharge_zero_iff :
    MCharge u l (fun _ => 0) F ↔
    Charged (Entry.param u) (fun e => (l e.i).phi e.dx e.dy)
      (fun e : MEntry X Y => F e.i e.y e.x) := by
  simp only [MCharge, zero_add]

theorem RWt.mcharge {T : TameSys C} {r} (h : RWt T r u l F) :
    MCharge u l (fun _ => 0) F :=
  mCharge_zero_iff.mpr h.charge

namespace MCharge

theorem charge (h : MCharge u l w F) :
    Charged (Entry.param u) (fun e => w e.i + (l e.i).phi e.dx e.dy)
      (fun e : MEntry X Y => F e.i e.y e.x) := h

theorem reindex (h : MCharge u l w F) {J : Type} (e : J → I) :
    MCharge (fun j => u (e j)) (fun j => l (e j)) (fun j => w (e j)) (fun j => F (e j)) :=
  h.charge.reindex (Entry.map e)

theorem mono (h : MCharge u l w F) (hv : Poly v u) : MCharge v l w F :=
  h.charge.mono (Entry.poly_param hv)

theorem weaken (h : MCharge u l w F) {m : I → Label} (e : ∀ i, l i ≤ m i) :
    MCharge u m w F :=
  h.charge.of_le fun z => add_le_add le_rfl (Label.phi_mono (e z.i) ..)

theorem of_le (h : MCharge u l w F) (e : ∀ i, w i ≤ v i) : MCharge u l v F :=
  h.charge.of_le fun z => add_le_add (e z.i) le_rfl

theorem neg (h : MCharge u l w F) : MCharge u l w (fun i => -F i) :=
  h.charge.neg

theorem add (h : MCharge u l w F) {G : ∀ i, Mat (X i) (Y i)} (k : MCharge u l w G) :
    MCharge u l w (fun i => F i + G i) :=
  h.charge.add k.charge

theorem glue (p : I → Prop)
    (hp : MCharge (fun i : {i // p i} => u i) (fun i => l i) (fun i => w i) (fun i => F i))
    (hn : MCharge (fun i : {i // ¬p i} => u i) (fun i => l i) (fun i => w i) (fun i => F i)) :
    MCharge u l w F :=
  Charged.glue (fun e => p e.i)
    (hp.charge.reindex (fun e : {e : MEntry X Y // p e.i} =>
      ⟨⟨_, e.property⟩, e.val.x, e.val.y⟩))
    (hn.charge.reindex (fun e : {e : MEntry X Y // ¬p e.i} =>
      ⟨⟨_, e.property⟩, e.val.x, e.val.y⟩))

end MCharge
end

theorem Charged.transport {A B A' B' : I → C} {f : ∀ i, A i ⟶ B i} {u w}
    (h : Charged u w f)
    (ha : ∀ i, A i = A' i) (hb : ∀ i, B i = B' i) :
    Charged u w (fun i => cast (congrArg₂ Quiver.Hom (ha i) (hb i)) (f i)) := by
  obtain rfl := funext ha
  obtain rfl := funext hb
  exact h

namespace MCharge
variable {u : I → ℝ} {n : I → ℕ}
    {X : ∀ i, Fin (n i+1) → DSeq C}
    {x : ∀ i, (X i fstV).ι} {y : ∀ i, (X i lastV).ι}
    {l : ∀ i, Fin (n i) → Label} {m : I → Label}
    {F : ∀ i k, Mat (X i (src k)) (X i (tgt k))}
    {w : ∀ i, Fin (n i) → ℝ}

lemma path_grade
    (hn : Poly u (fun i => n i))
    (h : MCharge (fun p : Σ i, Fin (n i) => u p.1) (fun p => l p.1 p.2)
      (fun p => w p.1 p.2) (fun p => F p.1 p.2))
    (hl : Regular (fun p : Σ i, Fin (n i) => u p.1) (fun p => l p.1 p.2))
    (hm : Regular u m)
    (hb : ∀ i, Label.ChainBound (l i) (m i))
    (hx : Moderate u (fun i => (X i fstV).d (x i)))
    (hy : Moderate u (fun i => (X i lastV).d (y i))) :
    Charged (MPath.slackParam u l m)
      (fun q : Σ i, MPath (X i) (x i) (y i) => (∑ k, w q.1 k) +
        (m q.1).phi ((X q.1 fstV).d (x q.1)) ((X q.1 lastV).d (y q.1)) -
        2 * q.2.slackGrade (l q.1) (m q.1))
      (fun q => Mat.pathTerm (F q.1) q.2) := by
  let J := Σ i, MPath (X i) (x i) (y i)
  let a : ∀ q : J, Fin (n q.1) → ℝ := fun q k =>
    w q.1 k + (l q.1 k).phi (q.2.depth (src k)) (q.2.depth (tgt k))
  have h0 : Poly (MPath.slackParam u l m) (fun q : J => u q.1) := MPath.slackPoly
  have h1 := MPath.moderate_depth hn hl hm hx hy
  refine Charged.of_le (w := fun q => ∑ k, a q k) ?_ ?_
  · unfold Mat.pathTerm
    refine Charged.transport ?_
      (fun q => congrArg _ q.2.first) (fun q => congrArg _ q.2.last)
    refine Charged.chain
      (X := fun q : J => fun i => (X q.1 i).obj (q.2 i)) ((hn.comp Sigma.fst).mono h0) ?_
    refine (h.charge.reindex (fun z : Σ q : J, Fin (n q.1) =>
      ⟨⟨z.1.1,z.2⟩, z.1.2 (src z.2), z.1.2 (tgt z.2)⟩)).mono ?_
    exact ((h0.abs.comp Sigma.fst).add
      ((h1.comp (fun z : Σ q : J, Fin (n q.1) => ⟨z.1,src z.2⟩)).ell)).add
      ((h1.comp (fun z : Σ q : J, Fin (n q.1) => ⟨z.1,tgt z.2⟩)).ell)
  · intro q
    simp only [a, Finset.sum_add_distrib]
    rw [add_sub_assoc]
    gcongr
    exact q.2.penalties_le_sub (hb _)

lemma subpath_series
    (hn : Poly u (fun i => n i))
    (hX : Format (fun p : Σ i, Fin (n i+1) => u p.1) (fun p => (X p.1 p.2).toShape))
    (h : MCharge (fun p : Σ i, Fin (n i) => u p.1) (fun p => l p.1 p.2)
      (fun p => w p.1 p.2) (fun p => F p.1 p.2))
    (hl : Regular (fun p : Σ i, Fin (n i) => u p.1) (fun p => l p.1 p.2))
    (hm : Regular u m)
    (hb : ∀ i, Label.ChainBound (l i) (m i))
    (hx : Moderate u (fun i => (X i fstV).d (x i)))
    (hy : Moderate u (fun i => (X i lastV).d (y i)))
    (s : ∀ i, Set (MPath (X i) (x i) (y i))) :
    Charged u
        (fun i => (∑ k, w i k) +
          (m i).phi ((X i fstV).d (x i)) ((X i lastV).d (y i)))
        (fun i => ∑' p : s i, Mat.pathTerm (F i) p.val) := by
  let g := (MPath.slackGrading hn hl hm hx hy hX).subtype (fun i p => p ∈ s i)
  refine Charged.series g ?_
  refine ((path_grade (X := X) hn h hl hm hb hx hy).reindex
    (fun q : Σ i, s i => ⟨q.1,q.2.val⟩)).of_le ?_
  intro q
  refine sub_le_sub_left ?_ _
  change (g.deg q.1 q.2 : ℝ) ≤ 2 * g.deg q.1 q.2
  linarith [show (0 : ℝ) ≤ g.deg q.1 q.2 by positivity]

lemma subpaths_bound
    (hn : Poly u (fun i => n i))
    (hX : Format (fun p : Σ i, Fin (n i+1) => u p.1) (fun p => (X p.1 p.2).toShape))
    (h : MCharge (fun p : Σ i, Fin (n i) => u p.1) (fun p => l p.1 p.2)
      (fun p => w p.1 p.2) (fun p => F p.1 p.2))
    (hl : Regular (fun p : Σ i, Fin (n i) => u p.1) (fun p => l p.1 p.2))
    (hm : Regular u m)
    (hb : ∀ i, Label.ChainBound (l i) (m i))
    (s : ∀ i y x, Set (MPath (X i) x y)) :
    MCharge u m (fun i => ∑ k, w i k)
      (fun i => Mat.of fun y x => ∑' p : s i y x, Mat.pathTerm (F i) p.val) := by
  let J := MEntry (fun i => X i fstV) (fun i => X i lastV)
  have hu : Poly (Entry.param u) (fun e : J => u e.i) := Entry.poly u
  exact subpath_series (X := fun e : J => X e.i) (l := fun e => l e.i)
    (w := fun e => w e.i) (F := fun e => F e.i)
    ((hn.comp Entry.i).mono hu)
    ((hX.comp (fun p : Σ e : J, Fin (n e.i+1) => ⟨p.1.i,p.2⟩)).mono (hu.comp Sigma.fst))
    ((h.reindex (fun p : Σ e : J, Fin (n e.i) => ⟨p.1.i,p.2⟩)).mono (hu.comp Sigma.fst))
    ((hl.reindex (fun p : Σ e : J, Fin (n e.i) => ⟨p.1.i,p.2⟩)).mono (hu.comp Sigma.fst))
    ((hm.reindex Entry.i).mono hu) (fun e => hb e.i)
    (x := Entry.x) (y := Entry.y) (Entry.moderate_x u) (Entry.moderate_y u)
    (fun e => s e.i e.y e.x)

theorem congr {u : I → ℝ} {X Y : I → DSeq C} {F G : ∀ i, Mat (X i) (Y i)} {l w}
    (h : MCharge u l w F) (e : ∀ i, F i = G i) : MCharge u l w G :=
  funext e ▸ h

end MCharge

/-! ### Binary products -/

section
variable {K : Type} [Finite K]

private theorem glue_slices (P : ∀ {J : Type}, (J → (Σ _ : I, K)) → Prop)
    (empty : ∀ {J : Type} [IsEmpty J] (r : J → (Σ _ : I, K)), P r)
    (glue : ∀ {J : Type} (r : J → (Σ _ : I, K)) (p : J → Prop),
      P (r ∘ (Subtype.val : {j // p j} → _)) →
      P (r ∘ (Subtype.val : {j // ¬p j} → _)) → P r)
    (slice : ∀ (k : K) {J : Type} (r : J → I), P (fun j => ⟨r j,k⟩)) : P id := by
  classical
  let := Fintype.ofFinite K
  suffices ∀ s : Finset K, ∀ {J : Type} (r : J → (Σ _ : I, K)), (∀ j, (r j).2 ∈ s) → P r from
    this Finset.univ id (fun _ => Finset.mem_univ _)
  intro s
  induction s using Finset.induction with
  | empty =>
    intro J r hr
    have : IsEmpty J := ⟨fun j => Finset.notMem_empty _ (hr j)⟩
    exact empty r
  | insert k s _ ih =>
    intro J r hr
    apply glue r (fun j => (r j).2 = k)
    · have e (j : {j // (r j).2 = k}) :
          (r ∘ Subtype.val) j = ⟨(r j).1,k⟩ := congrArg (Sigma.mk _) j.property
      rw [funext e]
      exact slice k _
    · exact ih _ fun j => (Finset.mem_insert.mp (hr j)).resolve_left j.property

theorem poly_glue_slices {u f : (Σ _ : I, K) → ℝ}
    (h : ∀ k, Poly (fun i => u ⟨i,k⟩) (fun i => f ⟨i,k⟩)) :
    Poly u f :=
  glue_slices (fun r => Poly (u ∘ r) (f ∘ r))
    (fun _ => ⟨0,fun j => isEmptyElim j⟩)
    (fun _ p a b => by apply poly_cases_of p; exact a; exact b)
    (fun k {_} _r => (h k).comp _r)

private theorem format_glue_slices {u : (Σ _ : I, K) → ℝ} {X : (Σ _ : I, K) → Shape}
    (h : ∀ k, Format (fun i => u ⟨i,k⟩) (fun i => X ⟨i,k⟩)) :
    Format u X :=
  glue_slices (fun r => Format (u ∘ r) (X ∘ r))
    (fun _ => ⟨0,fun z => isEmptyElim z.1⟩)
    (fun _ p a b => by apply format_cases_of p; exact a; exact b)
    (fun k {_} r => (h k).comp r)

variable {u w : (Σ _ : I, K) → ℝ} {l : (Σ _ : I, K) → Label} {X Y : (Σ _ : I, K) → DSeq C}
    {F : ∀ i, Mat (X i) (Y i)}

theorem Regular.glue_slices
    (h : ∀ k, Regular (fun i => u ⟨i,k⟩) (fun i => l ⟨i,k⟩)) :
    Regular u l :=
  ⟨poly_glue_slices fun k => (h k).a,
   poly_glue_slices fun k => (h k).b,
   poly_glue_slices fun k => (h k).logK⟩

theorem MCharge.of_slices
    (h : ∀ k, MCharge (fun i => u ⟨i,k⟩) (fun i => l ⟨i,k⟩) (fun i => w ⟨i,k⟩)
      (fun i => F ⟨i,k⟩)) :
    MCharge u l w F :=
  glue_slices (fun r => MCharge (u ∘ r) (l ∘ r) (w ∘ r) (fun i => F (r i)))
    (fun _ => ⟨0,fun e => isEmptyElim e.i⟩)
    (fun _ p a b => by apply MCharge.glue p; exact a; exact b)
    (fun k {_} r => (h k).reindex r)

omit [RankCat C] in
private theorem empty_rtame {T : TameSys C} [T.Law] [IsEmpty I] {u : I → ℝ} {X : I → DSeq C} :
    RTame T u X where
  format := ⟨0,fun p => isEmptyElim p.1⟩
  obj := by
    have : IsEmpty (Σ i, (X i).ι) := ⟨fun p => isEmptyElim p.1⟩
    exact .empty

theorem RWt.of_slices {T : TameSys C} [T.Law] {r}
    (h : ∀ k, RWt T r (fun i => u ⟨i,k⟩) (fun i => l ⟨i,k⟩) (fun i => F ⟨i,k⟩)) :
    RWt T r u l F :=
  glue_slices (fun e => RWt T r (u ∘ e) (l ∘ e) (fun i => F (e i)))
    (fun _ => (RWt.zero empty_rtame empty_rtame).congr (fun i => isEmptyElim i))
    (fun _ p a b => by apply RWt.glue p; exact a; exact b)
    (fun k {_} r => (h k).reindex r)

end

theorem Two.regular {u : I → ℝ} {l m : I → Label}
    (hl : Regular u l) (hm : Regular u m) :
    Regular (fun p : Σ _ : I, Fin 2 => u p.1)
      (fun p => edges (l p.1) (m p.1) p.2) := by
  apply Regular.glue_slices
  intro k
  rcases show k = fstV ∨ k = lastV by simp [fstV, lastV]; omega with rfl|rfl
  · exact hl
  · exact hm

/-- Propagation under composition in rank. Also with an
auxiliary weight, adding without scaling. -/
theorem MCharge.comp
    {X Y Z : I → DSeq C} {F : ∀ i, Mat (X i) (Y i)} {G : ∀ i, Mat (Y i) (Z i)}
    {u w v : I → ℝ} {l m : I → Label}
    (h : MCharge u l w F) (k : MCharge u m v G)
    (hl : Regular u l) (hm : Regular u m)
    (hX : Format u (fun i => (X i).toShape))
    (hY : Format u (fun i => (Y i).toShape))
    (hZ : Format u (fun i => (Z i).toShape)) :
    MCharge u (fun i => l i * m i) (fun i => w i + v i) (fun i => (F i).comp (G i)) := by
  let V i := Two.verts (X i) (Y i) (Z i)
  let L i := Two.edges (l i) (m i)
  let W i := Two.edges (w i) (v i)
  let A i := Two.arrows (F i) (G i)
  have fmt : Format (fun p : Σ _ : I, Fin 3 => u p.1) (fun p => (V p.1 p.2).toShape) := by
    apply format_glue_slices
    intro j
    rcases show j = 0 ∨ j = 1 ∨ j = 2 by omega with rfl|rfl|rfl
    · exact hX
    · exact hY
    · exact hZ
  have hA : MCharge (fun p : Σ _ : I, Fin 2 => u p.1)
      (fun p => L p.1 p.2) (fun p => W p.1 p.2) (fun p => A p.1 p.2) := by
    apply MCharge.of_slices
    intro j
    rcases show j = 0 ∨ j = 1 by omega with rfl|rfl
    · exact h
    · exact k
  have g := MCharge.subpaths_bound (X := V) (l := L) (w := W) (F := A)
    (.const ..) fmt hA (Two.regular hl hm) (hl.mul hm)
    (fun i => Two.chainBound _ _) (fun _ _ _ => Set.univ)
  simp only [W, Two.sum_edges] at g
  refine g.congr fun i => ?_
  ext y x
  refine ((Equiv.Set.univ _).tsum_eq (Mat.pathTerm (A i))).trans ?_
  rw [← (MPath.two (V i) x y).tsum_eq]
  exact tsum_congr (Mat.pathTerm_two (A i) x y)

end BSD.Depth

end OAI.NumberTheory.BirchSwinnertonDyer
