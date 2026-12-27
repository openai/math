module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.DepthBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Impl.Product

/-!
# The category of propagators

`DWt.comp` composes two propagation estimates. This, together with
threefold-product summability, suffices to make `DCat S` a category.
We then deduce the API for delayed morphisms.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Depth

universe w v u₀

variable {C : Type u₀} [Category.{v} C] {R : Type} [AddCommMonoid R] [SemilatticeSup R]
    [Preadditive C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]

variable [IsTopCat C] {S : WSys.{w} C R} [S.Law] in
/-- Composition of propagators (families). -/
lemma DWt.comp {I : Type w} {X Y Z : I → DSeq C}
    {F : ∀ i, Mat (X i) (Y i)} {G : ∀ i, Mat (Y i) (Z i)}
    {u l m r r' w w'}
    (h : DWt S u l r w F) (k : DWt S u m r' w' G) :
    DWt S u (fun i => l i * m i) (fun i => r i + r' i) (fun i => w i + w' i)
      (fun i => (F i).comp (G i)) := by
  exact Impl.comp h k

-- In `pair` and `triple`, keep `[IsTopCat C]` for a context uniform
-- with `comp` and to avoid downstream API changes.
lemma DBound.pair [IsTopCat C] {S : WSys.{w} C R} [S.Law]
    {X Y Z : DSeq C} {F : Mat X Y} {G : Mat Y Z} {l m : Label} {r s : R}
    (h : DBound S l r F) (k : DBound S m s G) :
    F.Pair G := by
  exact Impl.pair h k

lemma DBound.triple [IsTopCat C] {S : WSys.{w} C R} [S.Law]
    {X Y Z W : DSeq C} {F : Mat X Y} {G : Mat Y Z} {H : Mat Z W}
    {l m n : Label} {r s t : R}
    (h : DBound S l r F) (k : DBound S m s G) (j : DBound S n t H) :
    F.Triple G H := by
  exact Impl.triple h k j

variable [IsTopCat C] {S : WSys.{w} C R} [S.Law]

namespace DBound

variable {X Y Z : DSeq C} {F : Mat X Y} {G : Mat Y Z}
    {l m : Label} {r s : R}

lemma comp (h : DBound S l r F) (k : DBound S m s G) :
    DBound S (l * m) (r + s) (F.comp G) :=
  (DWt.comp h k).of_le (fun _ => (zero_add _).le)

end DBound

instance : S.dmat.Law where
  isTop := ‹_›
  id _ := ⟨_, _, DBound.id⟩
  zero _ _ := ⟨.basic, 0, DBound.zero⟩
  add := by
    rintro _ _ _ _ ⟨_,_,h⟩ ⟨_,_,k⟩
    exact ⟨_, _, h.add_sup k⟩
  neg := by
    rintro _ _ _ ⟨_,_,h⟩
    exact ⟨_, _, h.neg⟩
  comp := by
    rintro _ _ _ _ _ ⟨_,_,h⟩ ⟨_,_,k⟩
    exact ⟨_, _, h.comp k⟩
  pair := by
    rintro _ _ _ _ _ ⟨_,_,h⟩ ⟨_,_,k⟩
    exact h.pair k
  triple := by
    rintro _ _ _ _ _ _ _ ⟨_,_,h⟩ ⟨_,_,k⟩ ⟨_,_,j⟩
    exact h.triple k j

instance (priority := 900) {𝕜 : Type*} [NormedField 𝕜] [Linear 𝕜 C]
    [WSys.LawLinear 𝕜 S] : S.dmat.LawLinear 𝕜 where
  smul := by
    rintro a _ _ _ ⟨_,_,h⟩
    exact ⟨_, _, h.smul a⟩

namespace Delayed

variable {X Y Z : DCat S} {a b : ℝ} {f f' : X ⟶ Y} {g : Y ⟶ Z}

omit [AddCommMonoid R] [SemilatticeSup R] [IsTopCat C] [S.Law] in
lemma mono (h : Delayed a f) (hb : b ≤ a) : Delayed b f := by
  obtain ⟨l,r,ha,h⟩ := h
  exact ⟨l,r,hb.trans ha,h⟩

lemma zero : Delayed a (0 : X ⟶ Y) :=
  ⟨.single a 1 one_pos, 0, le_rfl, DBound.zero⟩

lemma id : Delayed 0 (𝟙 X) :=
  ⟨.basic, 0, le_rfl, DBound.id⟩

lemma eqToHom (e : X = Y) : Delayed 0 (eqToHom e) := by
  subst e
  exact id

lemma add (h : Delayed a f) (k : Delayed a f') : Delayed a (f + f') := by
  obtain ⟨l,r,ha,h⟩ := h
  obtain ⟨m,s,ha',k⟩ := k
  exact ⟨l ⊔ m, _, le_min ha ha', h.add_sup k⟩

lemma neg (h : Delayed a f) : Delayed a (-f) := by
  obtain ⟨l,r,ha,h⟩ := h
  exact ⟨l, r, ha, h.neg⟩

lemma sub (h : Delayed a f) (k : Delayed a f') : Delayed a (f - f') := by
  rw [sub_eq_add_neg]; exact h.add k.neg

lemma smul {𝕜 : Type*} [NormedField 𝕜] [Linear 𝕜 C] [WSys.LawLinear 𝕜 S]
    (h : Delayed a f) (c : 𝕜) : Delayed a (c • f) := by
  obtain ⟨l,r,ha,h⟩ := h
  exact ⟨l, r, ha, h.smul c⟩

lemma sum {I : Type*} {s : Finset I} {f : I → (X ⟶ Y)}
    (h : ∀ i ∈ s, Delayed a (f i)) : Delayed a (∑ i ∈ s, f i) :=
  Finset.sum_induction _ (Delayed a) (fun _ _ => add) zero h

lemma comp (h : Delayed a f) (k : Delayed b g) : Delayed (a+b) (f ≫ g) := by
  obtain ⟨l,r,ha,h⟩ := h
  obtain ⟨m,s,hb,k⟩ := k
  exact ⟨l * m, _, add_le_add ha hb, h.comp k⟩

lemma comp_left (h : Delayed a f) (k : Delayed 0 g) : Delayed a (f ≫ g) :=
  (h.comp k).mono (add_zero _).symm.le

lemma comp_right (h : Delayed 0 f) (k : Delayed b g) : Delayed b (f ≫ g) :=
  (h.comp k).mono (zero_add _).symm.le

lemma chain {n : ℕ} {V : Fin (n+1) → DCat S} {a : Fin n → ℝ}
    {f : ∀ i, V (src i) ⟶ V (tgt i)} (h : ∀ i, Delayed (a i) (f i)) :
    Delayed (∑ i, a i) (BSD.chain f) := by
  induction n with
  | zero => rw [chain_nil, Fin.sum_univ_zero]; exact id
  | succ n ih =>
    rw [chain_cons, sum_tgt]
    exact (h _).comp (ih (fun i => h (tgt i)))

lemma pow {f : End X} (h : Delayed a (f : X ⟶ X)) (n : ℕ) :
    Delayed (n * a) ((f ^ n : End X) : X ⟶ X) := by
  simpa [chain_pow] using chain (n := n) (V := fun _ => X) (fun _ => h)

omit [IsTopCat C] in
lemma single (h : Delayed a f) (hy : Y.toShape.Nonneg) :
    ∃ (K : ℝ) (hn : 0 < K) (r : R), DBound S (.single a K hn) r f.mat := by
  obtain ⟨l,r,ha,h⟩ := h
  exact ⟨l.K, l.pos, r, h.weaken_nonneg (fun _ => hy) (.const ..) (fun _ => ha) (fun _ => le_rfl)⟩

end Delayed

end BSD.Depth

end OAI.NumberTheory.BirchSwinnertonDyer
