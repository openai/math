module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.ComplexesBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.IsClass
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.TailBasic


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Tail

open _root_.CategoryTheory CategoryTheory Category Limits Preadditive _root_.HomologicalComplex HomologicalComplex

variable {C : Type*} [Category* C] [Abelian C]
  {K L X Y : CochainComplex C ℤ} (T : Tail K)

/-- A pure finite filtration. -/
structure Pure : Prop extends T.Finite where
  vanish (i j : ℤ) (h : j ≠ i) : IsZero ((T.G i).homology j)

abbrev term (i : ℤ) := (T.G i).homology i

/-- The cellular differential. -/
def boundary (i : ℤ) : T.term i ⟶ T.term (i+1) :=
  (T.ses i).δ i ≫ homologyMap (T.proj (i+1)) (i+1)

@[reassoc]
lemma boundary_boundary (i) : T.boundary i ≫ T.boundary (i+1) = 0 := by
  rw [boundary, boundary, assoc, ((T.ses _).exact₃ _).zero_assoc, zero_comp, comp_zero]

def cell := CochainComplex.of T.term T.boundary T.boundary_boundary

variable {T}

lemma Pure.early (h : T.Pure) (i j) (hij : j < i) : IsZero ((T.F i).homology j) := by
  revert hij
  refine h.toFinite.top (fun i => j < i → IsZero ((T.F i).homology j)) ?_ ?_ i
  · exact fun _ z _ => (homologyFunctor C _ j).map_isZero z
  · exact fun n k w =>
      ((T.ses n).exact₂ j).isZero (k (by omega)) (h.vanish _ _ w.ne)

lemma Pure.inject (h : T.Pure) (i) : Mono (homologyMap (T.proj i) i) :=
  ((T.ses i).exact₂ i).mono_iff.mpr ((h.early _ _ (by omega)).eq_of_src _ _)

variable {P Q : C} {i : ℤ}

/-- A closed cochain is a boundary as soon as its graded image is one. -/
lemma Pure.solve (h : T.Pure) {x : P ⟶ (T.F i).X i}
    (hx : x ≫ (T.F i).d i (i+1) = 0) (hz : IsClass (x ≫ (T.proj i).f i) 0)
    [Projective P] (j) (hji : j+1 = i) :
    ∃ y : P ⟶ (T.F i).X j, y ≫ (T.F i).d j i = x := by
  obtain ⟨a, ha⟩ := IsClass.exists_class hx
  have := h.inject i
  have za : a = 0 := by
    rw [← cancel_mono (homologyMap (T.proj i) i), (ha.map _).unique hz, zero_comp]
  subst a
  exact ha.exists_boundary j hji

@[reassoc (attr := simp)]
lemma weak_inc_f (T : Tail K) {i j} (h : i ≤ j) (k) :
    (T.weak h).f k ≫ (T.inc i).f k = (T.inc j).f k := by
  rw [← comp_f, T.weak_inc]

@[reassoc (attr := simp)]
lemma step_proj_f (T : Tail K) (i k) :
    (T.step i).f k ≫ (T.proj i).f k = 0 := ((T.ses i).f k).zero

/-- The assertion that x has symbol a: x is in filtration i and
modulo deeper filtration is a cocycle representing a. -/
def Symbol (T : Tail K) (x : P ⟶ K.X i) (a : P ⟶ T.term i) : Prop :=
  ∃ y, y ≫ (T.inc i).f i = x ∧ IsClass (y ≫ (T.proj i).f i) a

namespace Symbol

variable {x y : P ⟶ K.X i} {a b : P ⟶ T.term i}

lemma zero (P : C) (T : Tail K) (i : ℤ) :
    T.Symbol (0 : P ⟶ K.X i) 0 := ⟨0, by simp, by rw [zero_comp]; apply IsClass.zero⟩

lemma pre (h : T.Symbol x a) (g : Q ⟶ P) :
    T.Symbol (g ≫ x) (g ≫ a) := by
  obtain ⟨w, rfl, hw⟩ := h
  exact ⟨g ≫ w, assoc .., by rw [assoc]; exact hw.pre _⟩

lemma sub (h : T.Symbol x a) (k : T.Symbol y b) :
    T.Symbol (x-y) (a-b) := by
  obtain ⟨w, rfl, hw⟩ := h
  obtain ⟨v, rfl, hv⟩ := k
  exact ⟨w-v, sub_comp .., by rw [sub_comp]; exact hw.sub hv⟩

lemma post (h : T.Symbol x a) {U : Tail L} {g : K ⟶ L} (m : T.Map U g) :
    U.Symbol (x ≫ g.f i) (a ≫ homologyMap (m.gr i) i) := by
  obtain ⟨w, rfl, hw⟩ := h
  exact ⟨w ≫ (m.level i).f i, by
      rw [assoc, assoc, ← comp_f, m.level_inc, comp_f], by
      rw [assoc, ← comp_f, ← m.proj_gr, comp_f, ← assoc]
      exact hw.map _⟩

lemma of_deeper (y : P ⟶ (T.F (i+1)).X i) :
    T.Symbol (y ≫ (T.inc (i+1)).f i) 0 :=
  ⟨y ≫ (T.step i).f i, by simp [step],
    by rw [assoc, step_proj_f, comp_zero]; apply IsClass.zero⟩

lemma isClass (h : T.Symbol x a) (w : P ⟶ (T.F i).X i)
    (hw : w ≫ (T.inc i).f i = x) : IsClass (w ≫ (T.proj i).f i) a := by
  obtain ⟨y, rfl, hy⟩ := h
  rwa [(cancel_mono _).mp hw]

lemma unique (h : T.Symbol x a) (k : T.Symbol x b) : a = b := by
  obtain ⟨_, hw, h'⟩ := h
  exact h'.unique (k.isClass _ hw)

/-- Symbols commute with differentials. -/
lemma d (h : T.Symbol x a) :
    T.Symbol (x ≫ K.d i (i+1)) (a ≫ T.boundary i) := by
  obtain ⟨w, rfl, hw⟩ := h
  obtain ⟨z, hz, wz⟩ := hw.exists_δ (T.ses i) w rfl
  refine ⟨z, ?_, ?_⟩
  · rw [← T.weak_inc_f (show i ≤ i+1 by omega), ← assoc, wz,
      assoc, assoc, Hom.comm]
  · rw [boundary, ← assoc]
    exact hz.map _

lemma exists_symbol [Projective P] (a : P ⟶ T.term i) :
    ∃ x, T.Symbol x a := by
  obtain ⟨y, hy⟩ := IsClass.exists_repr a
  exact ⟨_, Projective.factorThru y ((T.proj i).f i), rfl, by
    rwa [Projective.factorThru_comp]⟩

lemma solve [Projective P] (h : T.Symbol x 0) (t : T.Pure)
    (hx : x ≫ K.d i (i+1) = 0) (j) (hji : j+1 = i) :
    ∃ y : P ⟶ (T.F i).X j, y ≫ (T.inc i).f j ≫ K.d j i = x := by
  obtain ⟨w, rfl, hw⟩ := h
  obtain ⟨y, hy⟩ := t.solve (by
    rw [← cancel_mono ((T.inc i).f (i+1)), assoc, ← Hom.comm, ← assoc, hx, zero_comp]
  ) hw j hji
  exact ⟨y, by rw [Hom.comm, ← assoc, hy]⟩

lemma lift [Projective P] (t : T.Pure) (a : P ⟶ T.term i)
    {y : P ⟶ K.X (i+1)} (hy : T.Symbol y (a ≫ T.boundary i))
    (h : y ≫ K.d (i+1) (i+1+1) = 0) :
    ∃ x, T.Symbol x a ∧ x ≫ K.d i (i+1) = y := by
  obtain ⟨x, hx⟩ := exists_symbol a
  have z := hx.d.sub hy
  rw [sub_self] at z
  obtain ⟨w, hw⟩ := z.solve t (by simp [sub_comp, h]) i rfl
  refine ⟨x - _, ?_, by rw [sub_comp, assoc, hw, sub_sub_cancel]⟩
  simpa only [sub_zero] using hx.sub (of_deeper w)

end Symbol

/-- The assertion that a chain map has prescribed symbol. -/
def HasSymbol (T : Tail K) (f : X ⟶ K) (s : ∀ i, X.X i ⟶ T.term i) : Prop :=
  ∀ i, T.Symbol (f.f i) (s i)

namespace HasSymbol

variable {f : X ⟶ K} {s : ∀ i, X.X i ⟶ T.term i}

lemma pre (h : T.HasSymbol f s) (g : Y ⟶ X) :
    T.HasSymbol (g ≫ f) (fun i => g.f i ≫ s i) :=
  fun i => (h i).pre _

lemma post (h : T.HasSymbol f s) {U : Tail L} {g : K ⟶ L} (m : T.Map U g) :
    U.HasSymbol (f ≫ g) (fun i => s i ≫ homologyMap (m.gr i) i) :=
  fun i => (h i).post m

lemma d (h : T.HasSymbol f s) (i) :
    s i ≫ T.boundary i = X.d i (i+1) ≫ s (i+1) := by
  have k := (h i).d
  rw [f.comm] at k
  exact k.unique ((h _).pre _)

end HasSymbol

section
variable {A : ℤ → Type*}

private def series (n : ℤ) (a : ∀ i, n ≤ i → A i)
    (s : ∀ i, A (i+1) → A i) (i : ℤ) : A i :=
  if h : n ≤ i then a i h else s i (series n a s (i+1))
termination_by (n-i).toNat

/-- A relation can be maintained by descending recursion. -/
lemma descend (R : ∀ i, A i → A (i+1) → Prop) (a : ∀ i, A i)
    (hi : ∃ n, ∀ i ≥ n, R i (a i) (a (i+1)))
    (lo : ∀ i y z, R (i+1) y z → ∃ x, R i x y) :
    ∃ b : ∀ i, A i, ∀ i, R i (b i) (b (i+1)) := by
  obtain ⟨n, hn⟩ := hi
  let S (i : ℤ) := {x : A i // ∃ y, R i x y}
  have aux (i : ℤ) (y : S (i+1)) : ∃ x : S i, R i x.val y.val := by
    obtain ⟨z, hz⟩ := y.prop
    obtain ⟨x, hx⟩ := lo i y.val z hz
    exact ⟨⟨x, _, hx⟩, hx⟩
  choose s hs using aux
  let c := series n (fun i h => ⟨a i, _, hn i h⟩) s
  refine ⟨fun i => (c i).val, fun i => ?_⟩
  dsimp only [c]
  rw [series]
  split
  · rename_i h; rw [series, _root_.dite_eq_left (show n ≤ i+1 by omega)]
    exact hn i h
  · exact hs _ _

end

/-- Lift a cellular chain map from projectives. -/
theorem Pure.lift (t : T.Pure) [∀ i, Projective (X.X i)]
    (s : ∀ i, X.X i ⟶ T.term i)
    (hs : ∀ i, s i ≫ T.boundary i = X.d i (i+1) ≫ s (i+1)) :
    ∃ f : X ⟶ K, T.HasSymbol f s := by
  obtain ⟨u, hu⟩ := descend (A := fun i => X.X i ⟶ K.X i) (fun i x y =>
    T.Symbol x (s i) ∧ x ≫ K.d i (i+1) = X.d i (i+1) ≫ y) (fun _ => 0)
    (by
      obtain ⟨n, hn⟩ := t.high
      refine ⟨n, fun i h => ⟨?_, by simp⟩⟩
      have z : IsZero (T.term i) :=
        (homologyFunctor _ _ i).map_isZero (T.isZero_G i (hn i h))
      rw [z.eq_of_tgt (s i) 0]
      exact Symbol.zero _ _ _)
    (fun i y z k =>
      Symbol.lift t _ (by rw [hs]; exact k.1.pre _)
        (by rw [assoc, k.2]; simp))
  exact ⟨⟨u, by rintro i _ rfl; exact (hu i).2⟩, fun i => (hu i).1⟩

def homotopySucc (f g : X ⟶ K) (u : ∀ i, X.X (i+1) ⟶ K.X i)
    (h : ∀ i, f.f (i+1) - g.f (i+1) =
      X.d (i+1) (i+1+1) ≫ u (i+1) + u i ≫ K.d i (i+1)) :
    Homotopy f g where
  hom i j := if h : j+1 = i then h ▸ u j else 0
  zero i j hij := _root_.dite_eq_right hij
  comm k := by
    obtain ⟨i, rfl⟩ : ∃ i, i+1 = k := ⟨_, sub_add_cancel k 1⟩
    rw [dNext_eq _ rfl, prevD_eq _ (show (ComplexShape.up ℤ).Rel i (i+1) from rfl)]
    rw [_root_.dite_eq_left rfl, _root_.dite_eq_left rfl]
    exact sub_eq_iff_eq_add.mp (h i)

lemma Symbol.eq_zero {x : P ⟶ K.X i} {a : P ⟶ T.term i}
    (h : T.Symbol x a) (hz : IsZero (T.F i)) : x = 0 := by
  obtain ⟨y, rfl, _⟩ := h
  have z : IsZero ((T.F i).X i) := (eval _ _ i).map_isZero hz
  rw [z.eq_of_tgt y 0, zero_comp]

/-- Uniqueness up to homotopy of realizations from projectives. -/
theorem Pure.homotopy (t : T.Pure) [∀ i, Projective (X.X i)]
    {s : ∀ i, X.X i ⟶ T.term i} {f g : X ⟶ K}
    (hf : T.HasSymbol f s) (hg : T.HasSymbol g s) :
    Nonempty (Homotopy f g) := by
  let k := f - g
  have hk (i) : T.Symbol (k.f i) 0 := by
    have w := (hf i).sub (hg i)
    rw [sub_self] at w
    exact w
  obtain ⟨u, hu⟩ := descend (A := fun i => X.X (i+1) ⟶ K.X i) (fun i x y =>
    T.Symbol x 0 ∧ x ≫ K.d i (i+1) = k.f (i+1) - X.d (i+1) (i+1+1) ≫ y) (fun _ => 0)
    (by
      obtain ⟨n, hn⟩ := t.high
      exact ⟨n, fun i hi => ⟨Symbol.zero _ _ _, by
        rw [(hk _).eq_zero (hn (i+1) (by omega))]; simp⟩⟩)
    (by
      rintro i y z ⟨hy, wy⟩
      have h := (hk _).sub (hy.pre (X.d (i+1) (i+1+1)))
      rw [comp_zero, sub_zero] at h
      obtain ⟨x, hx⟩ := h.solve t (by
        rw [sub_comp, k.comm, assoc, wy, comp_sub]; simp) i rfl
      exact ⟨_, Symbol.of_deeper x, by rwa [assoc]⟩)
  exact ⟨homotopySucc f g u (fun i => by
    rw [(hu i).2, add_sub_cancel]; rfl)⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Tail
