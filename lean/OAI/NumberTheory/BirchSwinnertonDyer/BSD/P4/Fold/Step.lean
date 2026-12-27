module
public import Mathlib.Data.ZMod.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Paired.Blocks

/-!
# Folded arrows

The fold of a family of arrows of given degree offset is characterized
by commuting squares with the coordinate projections. We keep both
indices `n : ℤ`, `i : ZMod 2` as explicit throughout; likewise
`Offset` keeps the two translations, so that composing offsets
requires no casts.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.P3.Paired

namespace BSD.P4.Fold

/-- A simultaneous translation on lanes (`l`) and parities (`p`). -/
structure Offset where
  l : ℤ → ℤ
  p : ZMod 2 → ZMod 2
  compat : ∀ n : ℤ, (l n : ZMod 2) = p n
  translation : ∃ z, ∀ n, l n = n + z

abbrev Slice (i : ZMod 2) := {n : ℤ // (n : ZMod 2) = i}

namespace Offset

abbrev id : Offset where
  l n := n
  p i := i
  compat _ := rfl
  translation := ⟨0, by simp⟩

abbrev suc : Offset where
  l n := n+1
  p i := i+1
  compat := by simp
  translation := ⟨1, fun _ => rfl⟩

abbrev pred : Offset where
  l n := n-1
  p i := i-1
  compat := by simp
  translation := ⟨-1, fun _ => sub_eq_add_neg _ _⟩

abbrev trans (k k' : Offset) : Offset where
  l n := k'.l (k.l n)
  p i := k'.p (k.p i)
  compat n := by rw [k'.compat,k.compat]
  translation := by
    obtain ⟨z,h⟩ := k.translation
    obtain ⟨z',h'⟩ := k'.translation
    exact ⟨z + z', by simp [h, h', add_assoc]⟩

variable (k k' : Offset)

theorem follows {n : ℤ} {i : ZMod 2} (h : (n : ZMod 2) = i) :
    (k.l n : ZMod 2) = k.p i := by rw [k.compat, h]

theorem l_eq (n : ℤ) : k.l n = n + k.l 0 := by
  obtain ⟨z,h⟩ := k.translation
  simp [h]

theorem p_eq (i : ZMod 2) : k.p i = i + (k.l 0 : ZMod 2) := by
  obtain ⟨n,rfl⟩ := ZMod.intCast_surjective i
  rw [← k.compat, k.l_eq n, Int.cast_add]

/-- Equivalence on slices of fixed parity. -/
def slice (i : ZMod 2) : Slice i ≃ Slice (k.p i) where
  toFun n := ⟨_, k.follows n.2⟩
  invFun n := ⟨n - k.l 0, by rw [Int.cast_sub,n.2,k.p_eq,add_sub_cancel_right]⟩
  left_inv n := Subtype.ext (by dsimp; rw [k.l_eq n,add_sub_cancel_right])
  right_inv n := Subtype.ext (by dsimp; rw [k.l_eq (n-k.l 0), sub_add_cancel])

@[simp] theorem coe_slice (i : ZMod 2) (n : Slice i) :
    (k.slice i n : ℤ) = k.l n := rfl

variable (n : ℤ) (i : ZMod 2)
@[simp] theorem id_l : id.l n = n := rfl
@[simp] theorem id_p : id.p i = i := rfl
@[simp] theorem suc_l : suc.l n = n + 1 := rfl
@[simp] theorem suc_p : suc.p i = i + 1 := rfl
@[simp] theorem pred_l : pred.l n = n - 1 := rfl
@[simp] theorem pred_p : pred.p i = i - 1 := rfl
@[simp] theorem trans_l : (k.trans k').l n = k'.l (k.l n) := rfl
@[simp] theorem trans_p : (k.trans k').p i = k'.p (k.p i) := rfl

end Offset

variable {C D : Type*} [Category C] [Category D]

/-- The coordinate projections of a fold of `X`. -/
abbrev Shuttle (X : ℤ → C) (X₂ : ZMod 2 → C) :=
  ∀ (n : ℤ) i, (n : ZMod 2) = i → (X₂ i ⟶ X n)

variable {X Y Z : ℤ → C} {X₂ Y₂ Z₂ : ZMod 2 → C}

/-- Joint monicity, per parity. -/
def Joint (π : Shuttle X X₂) : Prop :=
  ∀ (i : ZMod 2) {W : C} {a b : W ⟶ X₂ i},
    (∀ n h, a ≫ π n i h = b ≫ π n i h) → a = b

def Shuttle.map (F : C ⥤ D) (π : Shuttle X X₂) :
    Shuttle (fun n => F.obj (X n)) (fun i => F.obj (X₂ i)) :=
  fun n i h => F.map (π n i h)

def Shuttle.reindex (π : Shuttle X X₂) (k : Offset) :
    Shuttle (fun n => X (k.l n)) (fun i => X₂ (k.p i)) :=
  fun _ _ h => π _ _ (k.follows h)

theorem Joint.reindex {π : Shuttle X X₂} (hπ : Joint π) (k : Offset) :
    Joint (π.reindex k) := by
  intro i W a b h
  refine hπ _ ?_
  suffices ∀ m : Slice (k.p i), a ≫ π m _ m.2 = b ≫ π m _ m.2 from
    fun m hm => this ⟨m,hm⟩
  rintro m
  obtain ⟨n,rfl⟩ := (k.slice i).surjective m
  exact h _ n.2

/-- The folded-arrow relation. -/
structure Step (π : Shuttle X X₂) (ρ : Shuttle Y Y₂) (k : Offset)
    (f : ∀ n, X n ⟶ Y (k.l n)) (g : ∀ i, X₂ i ⟶ Y₂ (k.p i)) : Prop where
  comm : ∀ n i h, g i ≫ ρ (k.l n) (k.p i) (k.follows h) = π n i h ≫ f n

attribute [reassoc] Step.comm

namespace Step

variable {π : Shuttle X X₂} {ρ : Shuttle Y Y₂} {τ : Shuttle Z Z₂}
  {k : Offset} {f f' : ∀ n, X n ⟶ Y (k.l n)} {g g' : ∀ i, X₂ i ⟶ Y₂ (k.p i)}

theorem transfer (h : Step π ρ k f g) (h' : Step π ρ k f' g')
    (hr : Joint ρ) (hf : ∀ n, f n = f' n) (i : ZMod 2) :
    g i = g' i := by
  refine hr.reindex k i (fun n hn => ?_)
  unfold Shuttle.reindex
  rw [h.comm _ _ hn, h'.comm _ _ hn, hf n]

theorem unique (h : Step π ρ k f g) (h' : Step π ρ k f g') (hr : Joint ρ) : g = g' :=
  funext (h.transfer h' hr (fun _ => rfl))

theorem congr (h : Step π ρ k f g) (hf : ∀ n, f n = f' n) (hg : ∀ i, g i = g' i) :
    Step π ρ k f' g' := by rw [← funext hf, ← funext hg]; exact h

theorem id (π : Shuttle X X₂) :
    Step π π .id (fun n => 𝟙 (X n)) (fun i => 𝟙 (X₂ i)) := ⟨by simp⟩

theorem comp (h : Step π ρ k f g) {l : Offset}
    {a : ∀ n, Y n ⟶ Z (l.l n)} {b : ∀ i, Y₂ i ⟶ Z₂ (l.p i)}
    (h' : Step ρ τ l a b) :
    Step π τ (k.trans l) (fun n => f n ≫ a _) (fun i => g i ≫ b _) := by
  constructor
  intro n i e
  rw [Category.assoc, h'.comm _ _ (k.follows e), h.comm_assoc _ _ e]

theorem map (F : C ⥤ D) (h : Step π ρ k f g) :
    Step (π.map F) (ρ.map F) k (fun n => F.map (f n)) (fun i => F.map (g i)) :=
  ⟨fun _ _ e => by simpa [Shuttle.map] using congrArg F.map (h.comm _ _ e)⟩

theorem reindex (h : Step π ρ k f g) (l : Offset) :
    Step (π.reindex l) ρ (l.trans k) (fun n => f (l.l n)) (fun i => g (l.p i)) :=
  ⟨fun _ _ e => h.comm _ _ (l.follows e)⟩

theorem split (l : Offset) {f : ∀ n, X n ⟶ Y ((k.trans l).l n)}
    {g : ∀ i, X₂ i ⟶ Y₂ ((k.trans l).p i)} (h : Step π ρ (k.trans l) f g) :
    Step π (ρ.reindex l) k f g := ⟨h.comm⟩

variable [Preadditive C]

theorem zero (π : Shuttle X X₂) (ρ : Shuttle Y Y₂) (k : Offset) :
    Step π ρ k (fun _ => 0) (fun _ => 0) := ⟨by simp⟩

theorem transfer_zero (h : Step π ρ k f g)
    (hr : Joint ρ) (hf : ∀ n, f n = 0) (i : ZMod 2) :
    g i = 0 := h.transfer (zero ..) hr hf i

theorem add (h : Step π ρ k f g) (h' : Step π ρ k f' g') :
    Step π ρ k (fun n => f n + f' n) (fun i => g i + g' i) :=
  ⟨fun _ _ e => by simp [h.comm _ _ e, h'.comm _ _ e]⟩

theorem neg (h : Step π ρ k f g) :
    Step π ρ k (fun n => -f n) (fun i => -g i) :=
  ⟨fun _ _ e => by simp [h.comm _ _ e]⟩

theorem sub (h : Step π ρ k f g) (h' : Step π ρ k f' g') :
    Step π ρ k (fun n => f n - f' n) (fun i => g i - g' i) :=
  ⟨fun _ _ e => by simp [h.comm _ _ e, h'.comm _ _ e]⟩

theorem smul {R : Type*} [Semiring R] [Linear R C] (a : R) (h : Step π ρ k f g) :
    Step π ρ k (fun n => a • f n) (fun i => a • g i) :=
  ⟨fun _ _ e => by simp [h.comm _ _ e]⟩

end Step

/-- Folded blocks. -/
structure Steps (π : Shuttle X X₂) (x : Blocks X) (y : Blocks X₂) : Prop where
  a : Step π π .suc x.a y.a
  b : Step π π (.trans .suc .suc) x.b y.b
  c : Step π π .suc x.c y.c
  p : Step π π .id x.p y.p

namespace Steps
variable {π : Shuttle X X₂} {x x' : Blocks X} {y y' : Blocks X₂}

theorem unique (h : Steps π x y) (h' : Steps π x y') (hπ : Joint π) : y = y' :=
  Blocks.ext (h.a.unique h'.a hπ) (h.b.unique h'.b hπ)
    (h.c.unique h'.c hπ) (h.p.unique h'.p hπ)

theorem map (F : C ⥤ D) (h : Steps π x y) :
    Steps (π.map F) (x.map F) (y.map F) :=
  ⟨h.a.map F, h.b.map F, h.c.map F, h.p.map F⟩

theorem inter {ρ : Shuttle Y Y₂} {u : Blocks Y} {v : Blocks Y₂}
    {f : ∀ n, X n ⟶ Y n} {g : ∀ i, X₂ i ⟶ Y₂ i}
    (h : Steps π x y) (h' : Steps ρ u v) (hρ : Joint ρ)
    (hfg : Step π ρ .id f g) (hf : Inter x u f) : Inter y v g where
  a := (hfg.comp h'.a).transfer (h.a.comp hfg) hρ hf.a
  b := (hfg.comp h'.b).transfer (h.b.comp hfg) hρ hf.b
  c := (hfg.comp h'.c).transfer (h.c.comp hfg) hρ hf.c
  p := (hfg.comp h'.p).transfer (h.p.comp hfg) hρ hf.p

variable [Preadditive C]

theorem zero (π : Shuttle X X₂) : Steps π 0 0 :=
  ⟨.zero .., .zero .., .zero .., .zero ..⟩

theorem neg (h : Steps π x y) : Steps π (-x) (-y) :=
  ⟨h.a.neg, h.b.neg, h.c.neg, h.p.neg⟩

theorem add (h : Steps π x y) (h' : Steps π x' y') : Steps π (x+x') (y+y') :=
  ⟨h.a.add h'.a, h.b.add h'.b, h.c.add h'.c, h.p.add h'.p⟩

theorem sub (h : Steps π x y) (h' : Steps π x' y') : Steps π (x-x') (y-y') :=
  ⟨h.a.sub h'.a, h.b.sub h'.b, h.c.sub h'.c, h.p.sub h'.p⟩

theorem smul {R : Type*} [Semiring R] [Linear R C] (a : R) (h : Steps π x y) :
    Steps π (a • x) (a • y) :=
  ⟨h.a.smul a, h.b.smul a, h.c.smul a, h.p.smul a⟩

theorem isDiff (h : Steps π x y) (hπ : Joint π) (hx : IsDiff x) : IsDiff y where
  aa := ((h.a.comp h.a).add (h.b.comp h.p)).transfer_zero hπ hx.aa
  ab := ((h.a.comp h.b).add (h.b.comp h.c)).transfer_zero hπ hx.ab
  pa := ((h.p.comp h.a).add (h.c.comp h.p)).transfer_zero hπ hx.pa
  pb := ((h.p.comp h.b).add (h.c.comp h.c)).transfer_zero hπ hx.pb

end Steps

variable [Preadditive C]

section bin
variable {π : Shuttle X X₂} {ρ : Shuttle Y Y₂}
variable (s : ∀ n, BinSum (X n) (Y n)) (t : ∀ i, BinSum (X₂ i) (Y₂ i))

def Shuttle.bin (π : Shuttle X X₂) (ρ : Shuttle Y Y₂)
    (s : ∀ n, BinSum (X n) (Y n)) (t : ∀ i, BinSum (X₂ i) (Y₂ i)) :
    Shuttle (fun n => (s n).pt) (fun i => (t i).pt) :=
  fun n i e => (t i).map (s n) (π n i e) (ρ n i e)


theorem Joint.bin (hπ : Joint π) (hρ : Joint ρ) : Joint (π.bin ρ s t) := by
  intro i W a b h
  apply (t i).hom_ext
  · refine hπ i (fun n e => ?_)
    simpa [Shuttle.bin] using h n e =≫ (s n).fst
  · refine hρ i (fun n e => ?_)
    simpa [Shuttle.bin] using h n e =≫ (s n).snd

variable (π ρ)

theorem Step.fst :
    Step (π.bin ρ s t) π .id (fun n => (s n).fst) (fun i => (t i).fst) :=
  ⟨by simp [Shuttle.bin]⟩

theorem Step.snd :
    Step (π.bin ρ s t) ρ .id (fun n => (s n).snd) (fun i => (t i).snd) :=
  ⟨by simp [Shuttle.bin]⟩

theorem Step.inl :
    Step π (π.bin ρ s t) .id (fun n => (s n).inl) (fun i => (t i).inl) :=
  ⟨by simp [Shuttle.bin]⟩

theorem Step.inr :
    Step ρ (π.bin ρ s t) .id (fun n => (s n).inr) (fun i => (t i).inr) :=
  ⟨by simp [Shuttle.bin]⟩

variable {π ρ} {τ : Shuttle Z Z₂} {k : Offset}

theorem Step.lift {f : ∀ n, Z n ⟶ X (k.l n)} {g : ∀ i, Z₂ i ⟶ X₂ (k.p i)}
    {u : ∀ n, Z n ⟶ Y (k.l n)} {v : ∀ i, Z₂ i ⟶ Y₂ (k.p i)}
    (h : Step τ π k f g) (h' : Step τ ρ k u v) :
    Step τ (π.bin ρ s t) k (fun n => (s _).lift (f n) (u n)) (fun i => (t _).lift (g i) (v i)) :=
  (h.comp (Step.inl _ _ _ _)).add (h'.comp (Step.inr _ _ _ _))

theorem Step.desc {f : ∀ n, X n ⟶ Z (k.l n)} {g : ∀ i, X₂ i ⟶ Z₂ (k.p i)}
    {u : ∀ n, Y n ⟶ Z (k.l n)} {v : ∀ i, Y₂ i ⟶ Z₂ (k.p i)}
    (h : Step π τ k f g) (h' : Step ρ τ k u v) :
    Step (π.bin ρ s t) τ k
      (fun n => (s _).desc (f n) (u n)) (fun i => (t _).desc (g i) (v i)) :=
  ((Step.fst _ _ _ _).comp h).add ((Step.snd _ _ _ _).comp h')

variable {W : ℤ → C} {W₂ : ZMod 2 → C} {σ : Shuttle W W₂}
variable (s' : ∀ n, BinSum (Z n) (W n)) (t' : ∀ i, BinSum (Z₂ i) (W₂ i))

variable {a : ∀ n, X n ⟶ Z (k.l n)} {a' : ∀ i, X₂ i ⟶ Z₂ (k.p i)}
  {b : ∀ n, Y n ⟶ Z (k.l n)} {b' : ∀ i, Y₂ i ⟶ Z₂ (k.p i)}
  {c : ∀ n, X n ⟶ W (k.l n)} {c' : ∀ i, X₂ i ⟶ W₂ (k.p i)}
  {d : ∀ n, Y n ⟶ W (k.l n)} {d' : ∀ i, Y₂ i ⟶ W₂ (k.p i)}

theorem Step.mat (ha : Step π τ k a a') (hb : Step ρ τ k b b')
    (hc : Step π σ k c c') (hd : Step ρ σ k d d') :
    Step (π.bin ρ s t) (τ.bin σ s' t') k
      (fun n => (s n).mat (s' _) (a n) (b n) (c n) (d n))
      (fun i => (t i).mat (t' _) (a' i) (b' i) (c' i) (d' i)) :=
  (ha.desc s t hb).lift s' t' (hc.desc s t hd)

theorem Step.bin (ha : Step π τ k a a') (hd : Step ρ σ k d d') :
    Step (π.bin ρ s t) (τ.bin σ s' t') k
      (fun n => (s n).map (s' _) (a n) (d n))
      (fun i => (t i).map (t' _) (a' i) (d' i)) :=
  ha.mat s t s' t' (.zero ..) (.zero ..) hd

end bin

/-- The projections on paired terms. -/
def Shuttle.terms (π : Shuttle X X₂) (s : Sums X) (t : Sums X₂) :=
  (π.reindex .pred).bin π s t

variable {π : Shuttle X X₂} {x : Blocks X} {y : Blocks X₂}

theorem Joint.terms (hπ : Joint π) (s : Sums X) (t : Sums X₂) :
    Joint (π.terms s t) :=
  (hπ.reindex .pred).bin s t hπ

@[reassoc]
theorem Steps.block (h : Steps π x y) (n : ℤ) (i : ZMod 2) (e : (n : ZMod 2) = i)
    (s : BinSum (X n) (X (n+1))) (s' : BinSum (X (n+1)) (X (n+1+1)))
    (t : BinSum (X₂ i) (X₂ (i+1))) (t' : BinSum (X₂ (i+1)) (X₂ (i+1+1))) :
    y.block i t t' ≫ t'.map s' (π _ _ (Offset.suc.follows e))
      (π _ _ (Offset.suc.follows (Offset.suc.follows e))) =
    t.map s (π _ _ e) (π _ _ (Offset.suc.follows e)) ≫ x.block n s s' := by
  rw [Blocks.block, Blocks.block, BinSum.mat_map, BinSum.map_mat]
  rw [h.a.comm _ _ e, h.b.comm _ _ e, h.c.comm _ _ (Offset.suc.follows e),
    h.p.comm _ _ (Offset.suc.follows e)]

@[reassoc]
theorem Steps.block' (h : Steps π x y)
    {n m m' p : ℤ} (hn : n+1 = m) (hm : m = m') (hp : m+1 = p)
    {i j j' k : ZMod 2} (hi : i+1 = j) (hj : j = j') (hk : j+1 = k)
    (e : (n : ZMod 2) = i) (f : (m : ZMod 2) = j) (f' : (m' : ZMod 2) = j')
    (g : (p : ZMod 2) = k)
    (s : BinSum (X n) (X m)) (s' : BinSum (X m') (X p))
    (t : BinSum (X₂ i) (X₂ j)) (t' : BinSum (X₂ j') (X₂ k)) :
    y.block' hi hj hk t t' ≫ t'.map s' (π _ _ f') (π _ _ g) =
      t.map s (π _ _ e) (π _ _ f) ≫ x.block' hn hm hp s s' := by
  subst m'
  subst p
  subst m
  subst j'
  subst k
  subst j
  rw [Blocks.block'_rfl, Blocks.block'_rfl]
  exact h.block _ _ e ..

theorem Steps.d (h : Steps π x y) (s : Sums X) (t : Sums X₂) :
    Step (π.terms s t) (π.terms s t) .suc (x.d s) (y.d t) :=
  ⟨fun _ _ e => h.block' _ _ _ _ _ _
    (Offset.pred.follows e) e
    (Offset.pred.follows (Offset.suc.follows e)) (Offset.suc.follows e) _ _ _ _⟩

end BSD.P4.Fold

end OAI.NumberTheory.BirchSwinnertonDyer
