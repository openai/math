module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Station
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LenRank


/-!
## Extracting matrix tests
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public section

open _root_.CategoryTheory CategoryTheory Limits
open BSD.SharedCat BSD.P3.Global
open scoped ENNReal

attribute [local instance] Abelian.hasFiniteBiproducts

namespace BSD.P4.Motion

noncomputable section

open Entries

variable {C : Type*} [Category* C] [Abelian C] {R : Type*} [Ring R]
  {W : RObj R C} {M : Masks W.X} {r : Len C ℝ}
  {d : Type} [Fintype d] {s : Station W M r d} {k : PrintKit s}

/-- Data retained from the packet graph. -/
structure Tape (k : PrintKit s) where
  N : Mat R
  G : s.Mobile
  row : N → (G ⟶ k.w)
  pay : Ground R d
  color : span k.palette pay

namespace Tape

variable (t : Tape k) (U : RObj R C) (q : Cell d)

abbrev strand (i : t.N) : t.G ⟶ s.anchor := t.row i ≫ k.read

def line (i : t.N) : U.evalP.obj (t.G.obj q) ⟶ U.X :=
  U.evalP.map ((t.strand i).1 q) ≫ U.evalPUnit.hom

def scan : U.evalP.obj (t.G.obj q) ⟶ arr U.X t.N := biproduct.lift (t.line U q)

lemma scan_π (i : t.N) :
    t.scan U q ≫ biproduct.π _ i = t.line U q i := biproduct.lift_π ..

def Computes (H : RObj R C → C) : Prop :=
  ∀ (U : RObj R C) (q : Cell d),
    ∃ X, Ratio q X (H U) ∧
      ∀ {g : Type} [AddCommMonoid g] [PartialOrder g] (L : Len C g),
        L.rk (t.scan U q) + L X = L (U.evalP.obj (t.pay q))

private lemma lift_rank {g : Type*} [AddCommMonoid g] [PartialOrder g] (L : Len C g)
    {A : Type*} [Category* A] [Preadditive A] [HasFiniteBiproducts A]
    (F : A ⥤ C) [F.Additive] {X Y : A} {Z : C} (u : F.obj Y ⟶ Z) [Mono u]
    {I : Type} [Fintype I] (j : X ⟶ ⨁ fun _ : I => Y)
    (sc : F.obj X ⟶ ⨁ fun _ : I => Z)
    (h : ∀ i, sc ≫ biproduct.π _ i = F.map (j ≫ biproduct.π _ i) ≫ u) :
    L.rk sc = L.rk (F.map j) := by
  let e : F.obj (⨁ fun _ : I => Y) ⟶ ⨁ fun _ : I => Z :=
    biproduct.lift fun i => F.map (biproduct.π _ i) ≫ u
  have : Mono e := by
    constructor
    intro _ f g q
    apply (cancel_mono (F.mapBiproduct (fun _ : I => Y)).hom).mp
    apply biproduct.hom_ext
    intro i
    erw [F.mapBiproduct_hom, Category.assoc, Category.assoc, biproduct.lift_π]
    change f ≫ F.map (biproduct.π (fun _ => Y) i) = g ≫ F.map (biproduct.π _ i)
    apply (cancel_mono u).mp
    simpa only [e, Category.assoc, biproduct.lift_π] using q =≫ biproduct.π _ i
  have hs : sc = F.map j ≫ e := by
    apply biproduct.hom_ext
    intro i
    rw [h, F.map_comp, Category.assoc, Category.assoc]
    simp only [e, biproduct.lift_π]
  rw [hs, Measure.post]

lemma scan_rank {g : Type*} [AddCommMonoid g] [PartialOrder g] (L : Len C g)
    (j : t.G ⟶ ⨁ fun _ : t.N => k.w)
    (hj : ∀ i, t.row i = j ≫ biproduct.π _ i) :
    L.rk (t.scan U q) = L.rk ((s.eval U q).map j) := by
  let F := s.eval U q
  let u : F.obj k.w ⟶ U.X := F.map k.read ≫ U.evalPUnit.hom
  have : Mono (F.map k.read) := by
    have : IsSplitMono (s.T.forget.map k.read) := k.split
    exact inferInstanceAs (Mono ((groundAt U q).map (s.T.forget.map k.read)))
  have : Mono u := by dsimp only [u]; infer_instance
  refine lift_rank L F u j (t.scan U q) fun i => (scan_π _ _ _ i).trans ?_
  let v : F.obj s.anchor ⟶ U.X := U.evalPUnit.hom
  change F.map (t.row i ≫ k.read) ≫ v = _
  rw [hj, F.map_comp, Category.assoc]

theorem exists_computes {H : RObj R C → C} (h : k.Measures H) :
    ∃ t : Tape k, t.Computes H := by
  classical
  obtain ⟨S, h₂, h₃, hs⟩ := h
  obtain ⟨c⟩ := code_exists h₂ h₃
  let t : Tape k :=
    { N := Mat.of c.I
      G := c.G
      row i := c.j ≫ biproduct.π _ i
      pay := c.P.obj
      color := c.color }
  refine ⟨t, fun U q => ⟨_, hs U q, ?_⟩⟩
  intro _ _ _ L
  rw [t.scan_rank U q L c.j (fun _ => rfl)]
  exact c.rank L (groundAt U q)

end Tape

omit [Fintype d] in
lemma MasksApart.family {X : Ground R d} {a : X ⟶ groundUnit R d} (h : MasksApart a)
    {ι : Type*} [Fintype ι] (q : ι → Cell d)
    (hd : Pairwise (fun i j => (q i).Apart (q j))) (i) :
    ∃ e : MatP.unit R ⟶ MatP.unit R,
      a (q i) ≫ e = a (q i) ∧ ∀ j ≠ i, a (q j) ≫ e = 0 := by
  classical
  suffices ∀ t : Finset ι, i ∉ t → ∃ e : MatP.unit R ⟶ MatP.unit R,
      a (q i) ≫ e = a (q i) ∧ ∀ j ∈ t, a (q j) ≫ e = 0 by
    simpa using this (Finset.univ.erase i) (by simp)
  intro t
  induction t using Finset.induction_on with
  | empty => exact fun _ => ⟨𝟙 _, Category.comp_id _, by simp⟩
  | @insert j t _ ih =>
    simp only [Finset.mem_insert, not_or]
    rintro ⟨hne, hi⟩
    obtain ⟨e, he, hk⟩ := ih hi
    obtain ⟨f, hf, hj, hg⟩ := h (hd hne)
    refine ⟨f ≫ e, ?_, ?_⟩
    · erw [← Category.assoc, hf, he]
    · rintro k (rfl | hs)
      · erw [← Category.assoc, hj, zero_comp]
      · obtain ⟨g, hh⟩ := hg (q k)
        erw [← Category.assoc, hh, Category.assoc, hk _ hs, comp_zero]

namespace row

variable {X N : Mat R}

/-- Assemble rows. -/
def write (f : N → (X ⟶ Mat.unit R)) : X ⟶ N :=
  ∑ i, f i ≫ Mat.vec i

lemma write_coord (f : N → (X ⟶ Mat.unit R)) (i) :
    write f ≫ Mat.coord i = f i := by
  rw [write, Preadditive.sum_comp, Finset.sum_eq_single i]
  · simp only [Category.assoc, Mat.vec_coord, _root_.ite_eq_left, Category.comp_id]
  · intro j _ h
    simp only [Category.assoc, Mat.vec_coord, _root_.ite_eq_right h, comp_zero]
  · simp

lemma by_coord {f g : X ⟶ N} (h : ∀ i : N, f ≫ Mat.coord i = g ≫ Mat.coord i) : f = g := by
  rw [← Category.comp_id f, ← Category.comp_id g, ← Mat.sum_coord_vec]
  simp only [Preadditive.comp_sum, ← Category.assoc, h]

lemma proj_read (U : RObj R C) {X : MatP R} (f : X ⟶ MatP.unit R) :
    U.proj X ≫ U.evalP.map f ≫ U.evalPUnit.hom = U.eval.map f.f ≫ U.evalUnit.hom := by
  let e := U.freeEval.app (Mat.unit R)
  erw [U.proj_evalP_assoc]
  exact congrArg (U.eval.map f.f ≫ ·) (e.inv_hom_id_assoc _)

end row

namespace Tape

open row

variable (t : Tape k) (U : RObj R C) (q : Cell d)

abbrev cellRow (i : t.N) : t.G.obj q ⟶ MatP.unit R :=
  (t.strand i).1 q

def matrix : (t.G.obj q).X ⟶ t.N :=
  write fun i => (t.cellRow q i).f

lemma eval_matrix :
    U.eval.map (t.matrix q) = U.proj (t.G.obj q) ≫ t.scan U q := by
  apply U.π_hom_ext
  intro i
  calc
    _ = U.eval.map (t.cellRow q i).f ≫ U.evalUnit.hom := by
      erw [← U.eval_coord, ← Category.assoc, ← U.eval.map_comp, matrix, write_coord]
    _ = U.proj (t.G.obj q) ≫ t.line U q i := (proj_read _ (t.cellRow q i)).symm
    _ = _ := by erw [← scan_π, ← Category.assoc]; rfl

lemma separate {ι : Type} [Fintype ι] (q : ι → Cell d)
    (hd : Pairwise (fun i j => (q i).Apart (q j))) (i) :
    ∃ f : t.N ⟶ t.N, t.matrix (q i) ≫ f = t.matrix (q i) ∧
      ∀ j ≠ i, t.matrix (q j) ≫ f = 0 := by
  obtain ⟨e, he, hj⟩ := MasksApart.family k.sep q hd i
  let f : t.N ⟶ t.N := write fun i => Mat.coord i ≫ e.f
  have h (x) (l) :
      (t.matrix (q x) ≫ f) ≫ Mat.coord l =
        ((t.row l).1 (q x) ≫ k.read.1 (q x) ≫ e).f := by
    dsimp only [f, matrix]
    erw [Category.assoc, write_coord, ← Category.assoc, write_coord,
      ← Category.assoc ((t.row l).1 (q x))]
    rfl
  refine ⟨f, by_coord fun l => ?_, fun j hji => by_coord fun l => ?_⟩
  · erw [h, he, matrix, write_coord]
    rfl
  · erw [h, hj j hji, comp_zero, zero_comp]
    rfl

def test : Test R d where
  out := t.N
  src q := (t.G.obj q).X
  tgt q := (t.pay q).X
  j := t.matrix
  p q := (t.pay q).p
  idem q := (t.pay q).idem
  separates := t.separate

lemma cut :
    t.test.J q U = imageSubobject (t.scan U q) := by
  change imageSubobject (U.eval.map (t.matrix q)) = _
  erw [t.eval_matrix]
  apply (imageSubobject_comp_le ..).antisymm
  have h := imageSubobject_comp_le (U.incl _) (U.proj _ ≫ t.scan U q)
  erw [U.incl_proj_assoc] at h
  exact h

end Tape

end
end BSD.P4.Motion

end

/-!
## Transporting tape cuts by moves
-/

@[expose] public section

open _root_.CategoryTheory CategoryTheory Limits
open BSD.SharedCat BSD.P3.Global
open scoped ENNReal

attribute [local instance] Abelian.hasFiniteBiproducts

namespace BSD.P4.Motion

noncomputable section

open Entries

namespace Germ

variable {C D : Type*} [Category* C] [Abelian C] [Category* D] [Preadditive D]
  {S : ObjectProperty C} [S.IsSerreClass] {H : C ⥤ D}
  {X : C} {Y Z : D} {ι : Type*}

/-- Witness finitely many equations on one patch. -/
lemma common {x : Germ S H X Y} (g : ι → (Y ⟶ Z)) (f : ι → (H.obj X ⟶ Z))
    (h : ∀ i, post (g i) x = total S H (f i)) (l : Finset ι) :
    ∃ (a : Patch S X) (u : H.obj a.obj ⟶ Y), pre a.i x = total S H u ∧
      ∀ i ∈ l, u ≫ g i = H.map a.i ≫ f i := by
  classical
  induction l using Finset.induction_on with
  | empty =>
    obtain ⟨a, u, hu⟩ := local_total x
    exact ⟨a, u, hu, by simp⟩
  | @insert i _ _ ih =>
    obtain ⟨a, u, hu, he⟩ := ih
    have e := congrArg (pre a.i) (h i)
    rw [pre_post, hu, post_total, pre_total] at e
    obtain ⟨b, hb⟩ := total_eq e
    let c : Patch S X := {
      obj := b.obj
      i := b.i ≫ a.i
      dense := S.epiModSerre.comp_mem _ _ b.dense a.dense }

    refine ⟨c, H.map b.i ≫ u, ?_, ?_⟩
    · change pre (b.i ≫ a.i) _ = _
      rw [pre_comp, hu, pre_total]
    · intro k hk
      change (H.map b.i ≫ u) ≫ g k = H.map (b.i ≫ a.i) ≫ f k
      rw [H.map_comp, Category.assoc, Category.assoc]
      rcases Finset.mem_insert.mp hk with rfl | hk
      · exact hb
      · rw [he k hk]

end Germ

variable {C : Type*} [Category* C] [Abelian C] {R : Type*} [Ring R]
  {W : RObj R C} {M : Masks W.X} {r : Len C ℝ}
  {d : Type} [Fintype d] {s : Station W M r d} {k : PrintKit s}

namespace diagonal

variable {W : C} (a : Action W) {I : Type} [Fintype I]

lemma proj (i : I) :
    a.diag I ≫ a.F.map (biproduct.π _ i) = a.F.map (biproduct.π _ i) ≫ a.f := by
  classical
  rw [Action.diag, Preadditive.sum_comp, Finset.sum_eq_single i]
  · simp only [Category.assoc, ← a.F.map_comp, biproduct.ι_π_self,
      a.F.map_id, Category.comp_id]
  · intro j _ h
    simp only [Category.assoc, ← a.F.map_comp, biproduct.ι_π_ne _ h,
      a.F.map_zero, comp_zero]
  · simp

lemma square {X Y : C} (f : X ⟶ arr W I) (g : Y ⟶ arr W I)
    (h : a.F.obj X ⟶ a.F.obj Y)
    (e : ∀ i, h ≫ a.F.map (g ≫ biproduct.π _ i) = a.F.map (f ≫ biproduct.π _ i) ≫ a.f) :
    a.F.map f ≫ a.diag I = h ≫ a.F.map g := by
  apply (cancel_mono (a.F.mapBiproduct _).hom).mp
  apply biproduct.hom_ext
  intro i
  erw [a.F.mapBiproduct_hom, Category.assoc, Category.assoc _ (biproduct.lift _),
    biproduct.lift_π, Category.assoc, Category.assoc, proj, ← a.F.map_comp, e i,
    a.F.map_comp, Category.assoc]


lemma sends {X Y : C} (f : X ⟶ arr W I) (g : Y ⟶ arr W I)
    (h : a.F.obj X ⟶ a.F.obj Y)
    (e : ∀ i, h ≫ a.F.map (g ≫ biproduct.π _ i) = a.F.map (f ≫ biproduct.π _ i) ≫ a.f) :
    a.SendsArray (imageSubobject f) (imageSubobject g) := by
  have z : g ≫ cokernel.π (imageSubobject g).arrow = 0 := by
    rw [← imageSubobject_arrow_comp_assoc, cokernel.condition, comp_zero]
  unfold Action.SendsArray
  rw [← cancel_epi (a.F.map (factorThruImageSubobject f)), comp_zero,
    ← Category.assoc, ← a.F.map_comp, imageSubobject_arrow_comp,
    ← Category.assoc, square a f g h e, Category.assoc, ← a.F.map_comp,
    z, a.F.map_zero, comp_zero]

end diagonal

namespace Tape

open Germ

variable (t : Tape k)

lemma patch :
    ∃ a : Patch (reqScale r d).tiny (s.L.obj t.G.obj),
      ∀ j : s.Move,
        j.a.SendsArray (imageSubobject (a.i j.src ≫ t.scan W j.src.q)) (t.test.J j.tgt W) := by
  let x : Germ (reqScale r d).tiny s.H (s.L.obj t.G.obj) (s.R'.obj t.G.obj) := t.G.act
  let f i := s.H.map (s.L.map (t.strand i).1) ≫ s.anchorMap
  let g i := s.R'.map (t.strand i).1
  have h (i) : post (g i) x = total _ _ (f i) :=
    (t.strand i).2.trans (pre_total _ _)
  obtain ⟨a, u, _, he⟩ := common g f h Finset.univ
  refine ⟨a, fun j => ?_⟩
  rw [t.cut]
  apply diagonal.sends _ _ _ (u j)
  intro i
  let A := j.a
  let F := A.F
  let c (q) := W.evalP.map (t.cellRow q i)
  let v : F.obj (a.obj j.src) ⟶ F.obj (W.evalP.obj (t.G.obj j.tgt)) := u j
  let b : a.obj j.src ⟶ W.evalP.obj (t.G.obj j.src.q) := a.i j.src
  have eq : v ≫ F.map (c j.tgt) =
      F.map b ≫ F.map (c j.src.q) ≫ F.map W.evalPUnit.hom ≫ A.f ≫ F.map W.evalPUnit.inv :=
    congr_fun (he i (Finset.mem_univ _)) j
  erw [Category.assoc, scan_π, scan_π]
  change v ≫ F.map (c j.tgt ≫ W.evalPUnit.hom) =
    F.map (b ≫ c j.src.q ≫ W.evalPUnit.hom) ≫ A.f
  rw [F.map_comp, ← Category.assoc, eq]
  simp only [F.map_comp, Category.assoc]
  rw [← F.map_comp W.evalPUnit.inv, Iso.inv_hom_id, F.map_id, Category.comp_id]

structure Trim (ε : ℝ) where
  δ : ℝ
  pos : 0 < δ
  cut (q : Cell d) : Subobject (arr W.X t.N)
  le (q) : cut q ≤ t.test.J q W
  loss (q) : r.size (t.test.J q W) ≤ r.size (cut q) + q.vol * ε
  sends (m : M.Test) (hm : ∀ i, M.active m (s.axis i)) (q q' : Cell d)
      (h : Near s.axis (M.band m) ⟨q, δ⟩ q') :
    (M.a m).SendsArray (cut q) (t.test.J q' W)

open Filter Topology

lemma trim {ε : ℝ} (hε : 0 < ε) : Nonempty (t.Trim ε) := by
  obtain ⟨a, ha⟩ := t.patch
  have h : ∀ᶠ i in Request.fine,
      r (cokernel (a.i i)) ≤ i.q.vol * ε := (Scale.dense_iff _ _).mp a.dense ε hε
  have hpos : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ, hδ, hb⟩ := (hpos.and (eventually_comap.mp h)).exists
  let i (q) : Request d := ⟨q, δ⟩
  let b (q) : a.obj (i q) ⟶ W.evalP.obj (t.G.obj q) := a.i (i q)
  refine ⟨⟨δ, hδ, fun q => imageSubobject (b q ≫ t.scan W q), ?_, ?_, ?_⟩⟩
  · intro q
    rw [t.cut]
    exact imageSubobject_comp_le ..
  · intro q
    rw [t.cut]
    exact (r.rk_le_rk_comp_add_len_cokernel (b q) _).trans
      (add_le_add le_rfl (hb (i q) rfl))
  · intro m hm q q' hn
    exact ha ⟨m, i q, q', hm, hn⟩

end Tape

def offset (axis : d → ℝ) (b : P3.Mask.Band) : d → ℝ :=
  fun i => (1 - b.slope.lo) * (b.center (axis i)).l

omit [Fintype d] in
lemma offset_range (axis : d → ℝ) (b : P3.Mask.Band) (i) :
    0 ≤ offset axis b i ∧ b.slope.lo + offset axis b i ≤ 1 := by
  have h := sub_nonneg.mpr b.lo_le
  exact ⟨mul_nonneg h (b.center _).nonneg,
    (add_le_add le_rfl (mul_le_of_le_one_right h (b.center _).l_le_one)).trans_eq
      (add_sub_cancel ..)⟩

omit [Fintype d] in
lemma near_of_close {axis : d → ℝ} {b : P3.Mask.Band} {δ : ℝ} (hδ : 0 < δ)
    {q q' : Cell d} {z : ℝ} (hz : z ≤ b.slope.lo)
    (thin : b.Thin (δ * q.side * z / 4))
    (close : q.Close q' (δ * q.side / 2) b.slope.lo (offset axis b)) :
    Near axis b ⟨q, δ⟩ q' where
  endpoints {θ} hθ i {c} l r := by
    have bound : δ * q.side / 2 * b.slope.lo + 2 * (δ * q.side * z / 4) ≤
        δ * θ * q.side := by
      have h := mul_pos hδ q.side_pos
      linarith only [mul_le_mul_of_nonneg_left hz h.le, mul_le_mul_of_nonneg_left hθ.1 h.le]
    constructor
    · exact (abs_sub_le _ (b.contract (axis i) (q.lo i)) _).trans
        ((add_le_add (close i).1 (thin.contract_error hθ l r (q.lo_nonneg i)
          ((q.lo_lt i).le.trans (q.hi_le i)))).trans bound)
    · exact (abs_sub_le _ (b.contract (axis i) (q.hi i)) _).trans
        ((add_le_add (close i).2 (thin.contract_error hθ l r
          ((q.lo_nonneg i).trans (q.lo_lt i).le) (q.hi_le i))).trans bound)

namespace Tape.Trim

variable {t : Tape k} {ε : ℝ} (u : t.Trim ε)

lemma maps {w z : ℝ} {m : M.Test} (hm : ∀ i, M.active m (s.axis i))
    (hz : z ≤ (M.band m).slope.lo) (thin : (M.band m).Thin (u.δ * w * z / 4)) :
    let p := offset s.axis (M.band m)
    (∀ i, 0 ≤ p i ∧ (M.a m).slope + p i ≤ 1) ∧
      ∀ q q' : Cell d, q.side = w → q.Close q' (u.δ * w / 2) (M.a m).slope p →
        (M.a m).SendsArray (u.cut q) (t.test.J q' W) := by
  rw [M.slope]
  refine ⟨offset_range _ _, fun q q' h hc => u.sends m hm q q' ?_⟩
  subst w
  exact near_of_close u.pos hz thin hc

end Tape.Trim

end
end BSD.P4.Motion

end

/-!
## Rank and transport assembly
-/

@[expose] public section

open _root_.CategoryTheory CategoryTheory Limits
open BSD.SharedCat BSD.P3.Global
open scoped ENNReal

attribute [local instance] Abelian.hasFiniteBiproducts

namespace BSD.P4.Motion

noncomputable section

open Entries

def full (d : Type) : Cell d where
  lo _ := 0
  side := 1
  lo_nonneg _ := le_rfl
  end_le _ := (zero_add _).le
  side_pos := zero_lt_one
  side_le := le_rfl
  rat := ⟨1, 1, Nat.one_pos, Nat.one_pos, by simp⟩

universe u v
variable {C : Type*} [Category* C] [Abelian C] {R : Type*} [Ring R]
  {W : RObj R C} {M : Masks.{u, v} W.X} {r : Len C ℝ}
  {d : Type} [Fintype d] {s : Station W M r d} {k : PrintKit s}

lemma vol_full : (full d).vol = 1 := one_pow _

def value (r : Len C ℝ) (W : RObj R C) (q : Cell d) (X : Ground R d) :=
  r (W.evalP.obj (X q))

omit [Fintype d] in
private lemma value_additive (r : Len C ℝ) (W : RObj R C) (q : Cell d) :
    span.Additive (value r W q) := span.additive_len r (groundAt W q)

lemma PrintKit.value_scale (k : PrintKit s) (q : Cell d) {X : Ground R d} (hx : span k.palette X) :
    value r W q X = q.vol * value r W (full d) X := by
  apply span.extend (value_additive ..) ((value_additive ..).mul _) _ hx
  rintro Y hy
  obtain ⟨_, h⟩ := k.scale Y hy
  rw [value, value, h, h, vol_full, one_mul]

variable {g : Type*} [AddCommMonoid g] [PartialOrder g]

lemma proj_len (L : Len C g) (U : RObj R C) (X : MatP R) :
    L.rk (U.eval.map X.p) = L (U.evalP.obj X) :=
  Measure.epi_mono L _ _ (U.proj_incl X)

namespace Tape

variable (t : Tape k) (q : Cell d)

lemma test_rk (L : Len C g) (U : RObj R C) :
    L.rk (t.test.P q U) = L (U.evalP.obj (t.pay q)) := proj_len _ _ _

lemma test_finite (e : Len C ℝ≥0∞) (U : RObj R C) (hu : e U.X ≠ ⊤) :
    e.rk (t.test.P q U) ≠ ⊤ := by
  have h : e (arr U.X (t.test.tgt q)) ≠ ⊤ := by
    rw [arr, e.copies, nsmul_eq_mul]
    exact ENNReal.mul_ne_top (by simp) hu
  exact ((e.rk_le_len_target _).trans_lt (lt_top_iff_ne_top.mpr h)).ne

end Tape

variable {I : Type} {σ : Supports I R} {S : System σ} {j : ℤ}

lemma Tape.Computes.test {B : Block I} {s : Station (σ.on B.s W) M r d} {k : PrintKit s}
    {t : Tape k} (h : t.Computes (S.H B j).obj)
    {e : Len C ℝ≥0∞} (fin : ∀ X, r X = 0 → e X ≠ ⊤) :
    Tests.Computes S j r e B t.test where
  rank q U := by
    obtain ⟨X, hx, p⟩ := h U q
    rw [t.cut, ← hx.len, t.test_rk]
    exact p r
  entropy q U hu := by
    obtain ⟨X, hx, p⟩ := h U q
    have eq : e.size (t.test.J q U) + e X = e.rk (t.test.P q U) := by
      rw [t.cut, t.test_rk]
      exact p e
    obtain ⟨a, b⟩ := ENNReal.add_ne_top.mp (eq.trans_ne (t.test_finite q e U (fin _ hu)))
    rw [← hx.enn, ← ENNReal.toReal_add a b, eq]

abbrev tensor (σ : Supports I R) {a b : Set I} (h : Disjoint a b) :
    MatP (σ.R a) ⥤ MatP (σ.R b) ⥤ MatP R :=
  MatP.tensor (σ.R a).subtype (σ.R b).subtype (fun x y => σ.commute h x.2 y.2)

namespace Plan

variable (p : Plan W M r S j)

lemma pair (A B : Block I) (h : Disjoint A.s B.s) (q : Cell p.d)
    {X Y} (hx : span (p.printKit A).palette X) (hy : span (p.printKit B).palette Y) :
    r (W.evalP.obj (Motion.external σ h (X q) (Y q))) =
      value r (σ.on A.s W) q X * value r (σ.on B.s W) q Y :=
  span.extend₂
    (r := fun X Y => r (W.evalP.obj (Motion.external σ h (X q) (Y q))))
    (t := fun X Y => value r (σ.on A.s W) q X * value r (σ.on B.s W) q Y)
    (fun Y => span.additive_len r
      (Pi.eval (fun _ => MatP (σ.R A.s)) q ⋙ (tensor σ h).flip.obj (Y q) ⋙ W.evalP))
    (fun X => span.additive_len r
      (Pi.eval (fun _ => MatP (σ.R B.s)) q ⋙ (tensor σ h).obj (X q) ⋙ W.evalP))
    (fun Y => (value_additive ..).mul' (value r _ q Y))
    (fun X => (value_additive ..).mul (value r _ q X))
    (p.external A B h q) hx hy

def tape (A : Block I) : Tape (p.printKit A) :=
  (Tape.exists_computes (p.measures A)).choose

lemma computes (A : Block I) : (p.tape A).Computes (S.H A j).obj :=
  (Tape.exists_computes (p.measures A)).choose_spec

variable [Uncountable I]

def pick (i : I) : Block I := Block.exists_pairwiseDisjoint.choose i

def tests : Tests σ where
  d := p.d
  L := I
  b := pick
  disjoint := Block.exists_pairwiseDisjoint.choose_spec
  t i := (p.tape (pick i)).test
  β i := value r (σ.on (pick i).s W) (full _) (p.tape (pick i)).pay

lemma val (i : I) (q : Cell p.d) :
    r.rk (W.eval.map (p.tests.p i q)) =
      value r (σ.on (pick i).s W) q (p.tape (pick i)).pay :=
  (p.tape _).test_rk q r (σ.on _ W)

variable {w ε : ℝ}
  (u : ∀ i : I, (p.tape (pick i)).Trim ε)

def source (hw : 0 < w) : p.tests.Source W r w ε where
  δ i := (u i).δ * w / 2
  pos i := half_pos (mul_pos (u i).pos hw)
  minus i := (u i).cut
  le i q _ := (u i).le q
  bound i q _ := (u i).loss q

abbrev axis (i : I) : p.d → ℝ := (p.site (pick i)).axis

lemma moves (hw : 0 < w) (l : Finset I) (hl : l.Nonempty) {z : ℝ} (hz : 0 < z) :
    ∃ (A : Finset ℝ) (δ : ℝ), 0 < δ ∧
      ∀ m, (∀ x ∈ A, M.active m x) → (M.band m).Thin δ → z ≤ (M.band m).slope.lo →
        (p.source u hw).Moves l (M.a m) (fun i => offset (p.axis i) (M.band m)) := by
  classical
  let A := l.biUnion (fun i => Finset.univ.image (p.axis i))
  let D := fun i => (u i).δ * w * z / 4
  refine ⟨A, l.inf' hl D, ?_, ?_⟩
  · exact (Finset.lt_inf'_iff ..).mpr fun i _ =>
      div_pos (mul_pos (mul_pos (u i).pos hw) hz) (by norm_num)
  · intro m hm thin h i hi
    have ha x : M.active m (p.axis i x) :=
      hm _ (Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩⟩)
    exact (u i).maps ha h (thin.mono (Finset.inf'_le D hi))

theorem good {e : Len C ℝ≥0∞} (fin : ∀ X, r X = 0 → e X ≠ ⊤)
    {bin : Binary W.X} (h : M.Recovers bin) :
    Tests.Good.{u, v} p.tests S W r e bin j where
  computes i := (p.computes (pick i)).test fin
  rank i q := (p.val i q).trans
    ((p.printKit (pick i)).value_scale q (p.tape (pick i)).color)
  pair i l hne q := by
    have d : Disjoint (pick i).s (pick l).s := p.tests.disjoint hne
    rw [p.val, p.val]
    exact (proj_len r W (Motion.external σ d
      ((p.tape (pick i)).pay q) ((p.tape (pick l)).pay q))).trans
      (p.pair _ _ d q (p.tape _).color (p.tape _).color)
  recovery w hw _ ε hε := by
    let u (i : I) := ((p.tape (pick i)).trim hε).some
    refine ⟨p.source u hw, ?_⟩
    intro l hl B hB X Y test
    obtain ⟨A, δ, hδ, moves⟩ := p.moves u hw l hl (pow_pos (show 0 < (1 / 2 : ℝ) by norm_num) B)
    exact h A δ hδ B hB X Y fun m hm thin hz =>
      test (M.a m) ((M.slope m).symm ▸ hz) _ (moves m hm thin hz)

end Plan

/-- The packing criterion in every nonnegative degree follows by supplying
a packet plan for each degree. -/
theorem packing [Uncountable I] {e : Len C ℝ≥0∞} (fin : ∀ X, r X = 0 → e X ≠ ⊤)
    {bin : Binary W.X} (h : M.Recovers bin)
    (hp : ∀ j, 0 ≤ j → Nonempty (Plan W M r S j)) :
    System.Packing.{u, v} S W r e bin :=
  fun j hj => ⟨_, (hp j hj).some.good fin h⟩

end
end BSD.P4.Motion

end
end OAI.NumberTheory.BirchSwinnertonDyer
