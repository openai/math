module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Global.Rational
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Global.Matrix
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Global.Mass


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits

namespace BSD.P3.Global

open SharedCat Filter
attribute [local instance] Abelian.hasFiniteBiproducts
open scoped ENNReal

variable {I : Type} {R : Type*} [Ring R] {σ : Supports I R}
variable {C : Type*} [Category* C] [Abelian C]
variable {X Y Z : C}
variable {A : Act σ X} {B : Act σ Y} {D : Act σ Z}

namespace RTests

variable (T : RTests σ)

/-- Pullback of the tail filter to test labels. -/
def labels := comap T.b (fresh I)

instance : CountableInterFilter T.labels := by unfold labels; infer_instance

instance : T.labels.NeBot := by
  rw [labels, comap_neBot_iff]
  intro u hu
  obtain ⟨c,hc,h⟩ := fresh_iff (P := (· ∈ u)) |>.mp hu
  have : Countable c := hc
  have small : (⋃ x : c, {l | x.val ∈ (T.b l).s}).Countable :=
    Set.countable_iUnion (fun _ => Set.Subsingleton.countable
      (fun _ hx _ hy => by_contradiction fun e =>
        Set.disjoint_left.mp (T.disjoint e) hx hy))
  by_contra! hh
  refine Set.not_countable_univ (small.mono (fun l _ => ?_))
  by_contra hl
  exact hh l (h _ (Set.disjoint_left.mpr (fun x hx he =>
    hl (Set.mem_iUnion.mpr ⟨⟨x,hx⟩,he⟩))))

lemma tendsto : Tendsto T.b T.labels (fresh I) := tendsto_comap

lemma avoid (l : T.L) : ∀ᶠ k in T.labels, l ≠ k := by
  obtain ⟨x,hx⟩ := (T.b l).infinite.nonempty
  filter_upwards [T.tendsto.eventually (fresh_avoid (T.b l).countable)] with k hk
  rintro rfl
  exact Set.disjoint_left.mp hk hx hx

abbrev out (l : T.L) := (T.t l).out

abbrev tgt (l : T.L) (q : RCell T.d) := (T.t l).tgt q

/-- Unnormalised mean of the probe. -/
def rate (l : T.L) (q : RCell T.d) := q.vol * T.β l

def image (l : T.L) (q : RCell T.d) (A : Act σ X) : Subobject (arr X (T.out l)) :=
  imageSubobject (A.eval ((T.t l).j q))

def proj (l : T.L) (q : RCell T.d) (A : Act σ X) :=
  A.eval ((T.t l).p q)

def band (l : T.L) (q : RCell T.d) (A : Act σ X) : Subobject (arr X (T.tgt l q)) :=
  imageSubobject (T.proj l q A)

lemma image_full (W : RObj R C) l q :
    T.image l q (Act.full σ W) = T.J W l q := rfl

lemma proj_full (W : RObj R C) l q :
    T.proj l q (Act.full σ W) = W.eval.map (T.p l q) := rfl

variable {T} {l : T.L} {f : X ⟶ Y}

lemma proj_idem (hx : A.Valid (T.b l).s) (q) :
    T.proj l q A ≫ T.proj l q A = T.proj l q A := by
  rw [proj, ← hx.eval_comp, RTest.idem]

lemma image_inv (hx : A.Valid (T.b l).s) (q) :
    (A.pow _).Inv ∅ (T.image l q A) :=
  (hx.eval_empty (T.b l).countable _).image

lemma image_push (h : A.Eqv B (T.b l).s f) [Epi f] (q) :
    (T.image l q A).push (amap _ f) = T.image l q B :=
  h.push_image_of_epi _

lemma band_push (h : A.Eqv B (T.b l).s f) [Epi f] (q) :
    (T.band l q A).push (amap _ f) = T.band l q B :=
  h.push_image_of_epi _

lemma proj_natural (h : A.Eqv B (T.b l).s f) (q) :
    T.proj l q A ≫ amap _ f = amap _ f ≫ T.proj l q B :=
  h.natural _

variable (T)

lemma image_array (l q) (A : Act σ X) (a : Tray C) :
    T.image l q (A.array a) = ((a.rows X).cols _).cut (T.image l q A) :=
  ((A.align_array ..).eval _).image

lemma band_array (l q) (A : Act σ X) (a : Tray C) :
    T.band l q (A.array a) = ((a.rows X).cols _).cut (T.band l q A) :=
  ((A.align_array ..).eval _).image

end RTests

variable {ι : Type} [Fintype ι]

lemma Rows.cut_cols (r : Rows ι X Y) (κ : Type) [Fintype κ] (U : Subobject Y) :
    (std X κ).cut (r.cut U) = (r.cols κ).cut ((std Y κ).cut U) := by
  have h : (r.cols κ).Refines ((std X κ).prod r) (std Y κ) :=
    ⟨Equiv.prodComm .., fun i j => (matches_amap κ (r.π i)).π j⟩
  rw [← h.cut, ((std X κ).refines_prod r).cut]

variable (T : RTests σ) (m : Mass C)

/-- Image mass is determined by the coordinate matrix. -/
lemma Mass.by_entry (r : Rows ι X Z) (u : Rows ι Y Z) (f : X ⟶ X) (g : Y ⟶ Y)
    (h : ∀ i j, r.ι' j ≫ f ≫ r.π i = u.ι' j ≫ g ≫ u.π i) :
    m.size (imageSubobject f) = m.size (imageSubobject g) := by
  have e : f ≫ (r.iso u).hom = (r.iso u).hom ≫ g := by
    apply u.hom_ext; intro i
    apply r.hom_ext'; intro j
    simp [h, (r.matches_iso u).ι'_assoc]
  rw [← m.size_push_mono (r.iso u).hom, ← Subobject.image_comp, e, Subobject.image_comp,
    Subobject.image_eq_top_iff.mpr (by infer_instance), Subobject.push_top]

@[reassoc]
lemma entry (W : RObj R C) {M N : Mat R} (f : M ⟶ N) (i j) :
    (std W.X M).ι' j ≫ W.eval.map f ≫ (std W.X N).π i = W.act (f.mat i j) :=
  W.eval_entry f i j

lemma kron_image (W : RObj R C) {M N : Mat R} (f : M ⟶ M) (g : N ⟶ N) :
    let V := (RObj.map (Tray.of N).toFunctor).obj W
    m.size (((std V.X M).cut (imageSubobject (W.eval.map g))).push (V.eval.map f)) =
      m.size (imageSubobject (W.eval.map (Mat.kron f g))) := by
  intro V
  erw [← (matches_amap M (W.eval.map g)).image, ← Subobject.image_comp]
  apply m.by_entry ((std V.X M).prod (std W.X N)) (std W.X (M.prod N))
  intro i j
  have a (x) : V.act x ≫ (std W.X N).π i.2 = (std W.X N).π i.2 ≫ W.act x :=
    (matches_amap N (W.act x)).π _
  simp only [Rows.prod_ι, Rows.prod_π, Category.assoc]
  erw [(matches_amap M (W.eval.map g)).ι'_assoc,
    entry_assoc V, a, entry_assoc W, entry W (Mat.kron f g), Mat.kron_mat_apply, W.act_mul]

namespace RTests

/-- Restriction mass of an idempotent. -/
def read (l : T.L) (q : RCell T.d) (A : Act σ X) (U : Subobject X) :=
  m.size (((std X _).cut U).push (T.proj l q A))

lemma read_copy {r : Rows ι X Y} (l : T.L) (q : RCell T.d)
    (h : r.Aligns A B (T.b l).s) (U : Subobject Y) :
    T.read m l q A (r.cut U) = Fintype.card ι * T.read m l q B U := by
  rw [read, Rows.cut_cols, proj, (h.eval _).push, m.size_cut]
  rfl

abbrev width (l : T.L) (q : RCell T.d) := Fintype.card (T.tgt l q)

variable {m} {T}

/-- Pairwise-independent band ranks at a cell. -/
structure PairLaw (T : RTests σ) (m : Mass C) (q : RCell T.d) (A : Act σ X) : Prop where
  fin : m.Finite X
  valid (s) : A.Valid s
  nonneg (l) : 0 ≤ T.rate l q
  bound (l) : T.rate l q ≤ T.width l q
  mean (l) : m.size (T.band l q A) = m X * T.rate l q
  pair {l k} (e : l ≠ k) :
    T.read m k q (A.pow _) (T.band l q A) = m X * T.rate l q * T.rate k q

lemma PairLaw.array {q} (h : T.PairLaw m q A) (a : Tray C) :
    T.PairLaw m q (A.array a) where
  fin := h.fin.tray a
  valid l := (h.valid l).array a
  nonneg := h.nonneg
  bound := h.bound
  mean l := by
    rw [band_array, m.size_cut, h.mean, m.tray, mul_assoc]
  pair {l k} e := by
    rw [band_array, read_copy _ _ _ _ ((A.align_array a (T.b k).s).cols _),
      h.pair e, m.tray, ← mul_assoc, ← mul_assoc]

variable {S : Series σ} {W : RObj R C} {r : Len C ℝ} {e : Len C ℝ≥0∞}
  {d : RecoverySlot W.X} {j : ℤ}

lemma Good.band (g : T.Good S W r e d j) (l q) :
    (Mass.total r).size (T.band l q (Act.full σ W)) = T.rate l q :=
  g.rank _ _

lemma Good.law (g : T.Good S W r e d j) (one : (Mass.total r) W.X = 1) (q) :
    T.PairLaw (Mass.total r) q (Act.full σ W) where
  fin := Mass.total_finite _ _
  valid _ := Act.valid_full ..
  nonneg l := (g.band l q) ▸ (Mass.total r).size_nonneg _
  bound l := by
    rw [← g.band]
    refine ((Mass.total_finite r _).size_le _).trans_eq ?_
    rw [(Mass.total r).rows (std ..), one, mul_one]
  mean l := by rw [one, one_mul, g.band]
  pair {l k} e := by
    rw [one, one_mul, mul_comm]
    refine (kron_image (Mass.total r) W (T.p k q) (T.p l q)).trans ((g.pair k l e.symm q).trans ?_)
    rw [g.rank, g.rank]
    rfl

end RTests

end BSD.P3.Global

end OAI.NumberTheory.BirchSwinnertonDyer
