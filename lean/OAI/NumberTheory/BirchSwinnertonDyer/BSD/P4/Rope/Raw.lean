module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope.Sound
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope.Sys.Base
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WideBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Paired.Homotopy

/-!
# Raw recurrence

The raw lanes use whole-star objects as coordinates, before compression
to smaller endpoint objects. The only choice involved is of finite
biproducts. `Script.Raw` allows flexibility on this (e.g. in mapping
through an additive functor). `Script.Raw.arrow` gives functoriality
and preserves split exactness, objectwise on systems to lanewise on
paired complexes.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Rope
noncomputable section

open CategoryTheory Limits P3.Paired

variable {P : Config} {C D : Type*} [Category* C] [Category* D]
    [Preadditive C] [Preadditive D]
    {X Y Z : Sys P C} {R S T : ℤ → C}

namespace Lines

/-- Whole-star lanes. -/
structure Whole (L : Lines X R) : Prop where
  self (n i) : L.give n i ≫ L.take n i = 𝟙 _
  off {n i j} (hne : i ≠ j) : L.give n i ≫ L.take n j = 0
  total (n) : ∑ i, L.take n i ≫ L.give n i = 𝟙 _

attribute [reassoc] Whole.self Whole.off

namespace Whole

lemma whole [HasFiniteBiproducts C] (X : Sys P C) : (Lines.whole X).Whole where
  self _ _ := biproduct.ι_π_self ..
  off h := biproduct.ι_π_ne _ h
  total _ := biproduct.total

variable {L : Lines X R} (hL : L.Whole) {n : ℤ} {A : C}
include hL

lemma fits : L.Fits where
  diag _ _ := by rw [hL.self_assoc]
  off h := by rw [hL.off_assoc h, zero_comp]

lemma ext {f g : R n ⟶ A} (h : ∀ i, L.give n i ≫ f = L.give n i ≫ g) : f = g := by
  rw [← Category.id_comp f, ← Category.id_comp g, ← hL.total]
  simp only [Preadditive.sum_comp, Category.assoc, h]

lemma map (F : C ⥤ D) [F.Additive] : (L.map F).Whole where
  self n i := by simpa [Lines.map] using! congrArg F.map (hL.self n i)
  off hn := by simpa [Lines.map] using! congrArg F.map (hL.off hn)
  total n := by simpa [Lines.map,F.map_sum] using! congrArg F.map (hL.total n)

end Whole

/-- Sum of center-coordinate arrows. -/
def applyBlock (L : Lines X R) (M : Lines Y S) {n : ℤ}
    (f : ∀ i, X.cell 0 n i ⟶ Y.cell 0 n i) : R n ⟶ S n :=
  ∑ i, L.take n i ≫ f i ≫ M.give n i

namespace Whole

variable {L : Lines X R} {M : Lines Y S} {N : Lines Z T} {n : ℤ}

@[reassoc] lemma give_apply (hL : L.Whole) (M : Lines Y S)
    (f : ∀ i, X.cell 0 n i ⟶ Y.cell 0 n i) (i) :
    L.give n i ≫ L.applyBlock M f = f i ≫ M.give n i := by
  rw [applyBlock, Preadditive.comp_sum, Finset.sum_eq_single_of_mem i (Finset.mem_univ i),
    hL.self_assoc]
  intro j _ h
  rw [hL.off_assoc (Ne.symm h), zero_comp]

@[reassoc] lemma apply_take (hM : M.Whole) (L : Lines X R)
    (f : ∀ i, X.cell 0 n i ⟶ Y.cell 0 n i) (i) :
    L.applyBlock M f ≫ M.take n i = L.take n i ≫ f i := by
  rw [applyBlock, Preadditive.sum_comp, Finset.sum_eq_single_of_mem i (Finset.mem_univ i),
    Category.assoc, Category.assoc, hM.self, Category.comp_id]
  intro j _ h
  rw [Category.assoc,Category.assoc,hM.off h,comp_zero,comp_zero]

lemma inter (hL : L.Whole) (hM : M.Whole) (f : X ⟶ Y) :
    L.Inter M f (fun _ => L.applyBlock M (fun _ => f.app _)) where
  give _ _ := hL.give_apply ..
  take _ _ := by rw [hM.apply_take]

lemma splits (hL : L.Whole) (hM : M.Whole) (hN : N.Whole)
    {f : ∀ i, X.cell 0 n i ⟶ Y.cell 0 n i}
    {g : ∀ i, Y.cell 0 n i ⟶ Z.cell 0 n i}
    (h : ∀ i, Wide.Splits (f i) (g i)) :
    Wide.Splits (L.applyBlock M f) (M.applyBlock N g) := by
  let s i := (h i).some
  exact ⟨{
    r := M.applyBlock L (fun i => (s i).r)
    s := N.applyBlock M (fun i => (s i).s)
    zero := hL.ext fun i => by
      rw [hL.give_apply_assoc,hM.give_apply,(s i).zero_assoc,zero_comp,comp_zero]
    i_r := hL.ext fun i => by
      rw [hL.give_apply_assoc,hM.give_apply,(s i).i_r_assoc,Category.comp_id]
    s_p := hN.ext fun i => by
      rw [hN.give_apply_assoc,hM.give_apply,(s i).s_p_assoc,Category.comp_id]
    total := hM.ext fun i => by
      rw [Preadditive.comp_add,hM.give_apply_assoc,hL.give_apply,hM.give_apply_assoc,
        hN.give_apply, ← Category.assoc, ← Category.assoc (g i), ← Preadditive.add_comp,
        (s i).total,Category.id_comp,Category.comp_id] }⟩

end Whole
end Lines

namespace Script

/-- A raw recurrence, i.e. realization with whole-star lines. -/
structure Raw (s : Script P) (X : Sys P C) where
  pair : Pair C ℤ
  lines : Lines X pair.R
  whole : lines.Whole
  realizes : s.Realizes pair lines

variable {s : Script P}

@[instance_reducible]
def Sound.rawOn (h : s.Sound X) {L : Lines X R} (hL : L.Whole) : s.Raw X where
  pair := h.pair hL.fits
  lines := L
  whole := hL
  realizes := h.realizes hL.fits

@[instance_reducible]
def Sound.raw [HasFiniteBiproducts C] (h : s.Sound X) : s.Raw X :=
  h.rawOn (.whole _)

namespace Raw

variable (x : s.Raw X) (y : s.Raw Y) (z : s.Raw Z)

/-- The raw recurrence map induced by a system morphism. -/
def arrow (f : X ⟶ Y) : x.pair ⟶ y.pair :=
  x.realizes.hom y.realizes (x.whole.inter y.whole f)

lemma arrow_f (f : X ⟶ Y) (n) :
    (x.arrow y f).f n = x.lines.applyBlock y.lines (fun _ => f.app _) := rfl

lemma inter (f : X ⟶ Y) :
    x.lines.Inter y.lines f (x.arrow y f).f :=
  x.whole.inter y.whole f

lemma arrow_ext {f g : x.pair ⟶ y.pair}
    (h : ∀ n i, x.lines.give n i ≫ f.f n = x.lines.give n i ≫ g.f n) : f = g := by
  ext n
  exact x.whole.ext (h n)

@[simp] lemma arrow_id : x.arrow x (𝟙 X) = 𝟙 x.pair := by
  apply x.arrow_ext
  intro n i
  rw [(x.inter ..).give]
  simp

@[reassoc] lemma arrow_arrow (f : X ⟶ Y) (g : Y ⟶ Z) :
    x.arrow y f ≫ y.arrow z g = x.arrow z (f ≫ g) := by
  apply x.arrow_ext
  intro n i
  rw [Pair.comp_f,(x.inter ..).give_assoc,(y.inter ..).give,(x.inter ..).give,
    Sys.comp_app,Category.assoc]

lemma splits {f : X ⟶ Y} {g : Y ⟶ Z}
    (h : ∀ a, Wide.Splits (f.app a) (g.app a)) (n) :
    Wide.Splits ((x.arrow y f).f n) ((y.arrow z g).f n) :=
  x.whole.splits (n := n) y.whole z.whole (fun _ => h _)

lemma w {f : X ⟶ Y} {g : Y ⟶ Z} (h : ∀ a, f.app a ≫ g.app a = 0) :
    x.arrow y f ≫ y.arrow z g = 0 := by
  apply x.arrow_ext
  intro n i
  rw [arrow_arrow, (x.inter ..).give, Sys.comp_app, h]
  simp

variable (F : C ⥤ D) [F.Additive]

/-- Raw recurrence after additive realization. -/
@[instance_reducible] def map : s.Raw (X.map F) where
  pair := x.pair.map F
  lines := x.lines.map F
  whole := x.whole.map F
  realizes := x.realizes.map F

lemma map_arrow (f : X ⟶ Y) :
    Pair.mapHom F (x.arrow y f) = (x.map F).arrow (y.map F) (f.map F) := by
  refine (x.map F).arrow_ext (y.map F) ?_
  intro n i
  rw [((x.map F).inter ..).give]
  simpa only [F.map_comp] using! congrArg F.map ((x.inter y f).give n i)

lemma compare {F G : C ⥤ D} [F.Additive] [G.Additive] (η : F ⟶ G) :
    (Pair.mapNatTrans ℤ η).app x.pair =
      (x.map F).arrow (x.map G) (Sys.compare F X G η) := by
  refine (x.map F).arrow_ext (x.map G) ?_
  intro n i
  rw [((x.map F).inter ..).give]
  exact η.naturality (x.lines.give n i)

end Raw
end Script

end
end BSD.P4.Rope

/-!
# Independence of the size of the lanes

Given two realizations of the same recurrence script, we compare their
lanes. The perturbation is supported on active stars; changes invisible
there do not affect the homotopy type. The comparison from a raw to a
compressed pair can be chosen simply as the endpoint projection.
-/

namespace BSD.P4.Rope
noncomputable section
open CategoryTheory Limits P3.Paired

variable {P : Config} {C D : Type*} [Category* C] [Category* D]
    [Preadditive C] [Preadditive D]
    {X : Sys P C} {R S T : ℤ → C}

namespace Lines

/-- A lane map identifying data supported on active stars. -/
structure Matches (L : Lines X R) (M : Lines X S) (f : ∀ n, R n ⟶ S n) : Prop where
  give {n i A} (u : A ⟶ X.cell 0 n i) (h : u ≫ X.active 0 n i = u) :
    u ≫ L.give n i ≫ f n = u ≫ M.give n i
  take {n i A} (u : X.cell 0 n i ⟶ A) (h : X.active 0 n i ≫ u = u) :
    f n ≫ M.take n i ≫ u = L.take n i ≫ u

attribute [reassoc] Matches.give Matches.take

/-- Compare arbitrary lanes via the active stars. -/
def bridge (L : Lines X R) (M : Lines X S) (n) : R n ⟶ S n :=
  L.applyBlock M (X.active 0 n)

/-- From whole-star lanes to arbitrary lanes via `give`. -/
def radial (L : Lines X R) (M : Lines X S) (n) : R n ⟶ S n :=
  L.applyBlock M (fun _ => 𝟙 _)

variable {L : Lines X R} {M : Lines X S} {n : ℤ}

@[reassoc] lemma radial_give (hL : L.Whole) (M : Lines X S) (i : Center n) :
    L.give n i ≫ L.radial M n = M.give n i := by
  rw [radial,hL.give_apply,Category.id_comp]

@[reassoc] lemma bridge_give (hL : L.Fits) (M : Lines X S) (i : Center n) :
    L.give n i ≫ L.bridge M n = X.active 0 n i ≫ M.give n i := by
  rw [bridge,applyBlock,Preadditive.comp_sum,
    Finset.sum_eq_single_of_mem i (Finset.mem_univ i), hL.diag_assoc]
  intro j _ h
  rw [hL.off_assoc (Ne.symm h), zero_comp]

@[reassoc] lemma apply_take_active (hM : M.Fits) (L : Lines X R)
    (f : ∀ i, X.cell 0 n i ⟶ X.cell 0 n i) (i : Center n) :
    L.applyBlock M f ≫ M.take n i ≫ X.active 0 n i =
      L.take n i ≫ f i ≫ X.active 0 n i := by
  rw [applyBlock,Preadditive.sum_comp,
    Finset.sum_eq_single_of_mem i (Finset.mem_univ i),
    Category.assoc,Category.assoc,hM.diag]
  intro j _ h
  rw [Category.assoc,Category.assoc,hM.off h,comp_zero,comp_zero]

namespace Matches

lemma radial (hL : L.Whole) (hM : M.Fits) : L.Matches M (L.radial M) where
  give u _ := by rw [radial_give hL]
  take u h := by rw [← h,Lines.radial,apply_take_active_assoc hM,Category.id_comp]

lemma bridge (hL : L.Fits) (hM : M.Fits) : L.Matches M (L.bridge M) where
  give u h := by rw [bridge_give hL, ← Category.assoc,h]
  take u h := by rw [← h,Lines.bridge,apply_take_active_assoc hM,h,h]

lemma id (L : Lines X R) : L.Matches L (fun _ => 𝟙 _) where
  give _ _ := by rw [Category.comp_id]
  take _ _ := by rw [Category.id_comp]

lemma comp {N : Lines X T} {f : ∀ n, R n ⟶ S n} {g : ∀ n, S n ⟶ T n}
    (hf : L.Matches M f) (hg : M.Matches N g) :
    L.Matches N (fun n => f n ≫ g n) where
  give u h := by rw [hf.give_assoc u h,hg.give u h]
  take u h := by rw [Category.assoc,hg.take u h,hf.take u h]

variable {f : ∀ n, R n ⟶ S n} {s : Script P}

lemma perturb_inter (hf : L.Matches M f) (hs : s.Supports X) :
    P3.Paired.Inter (s.perturbation L) (s.perturbation M) f := by
  refine P3.Paired.Inter.of_get fun t n => ?_
  simp only [Script.perturbation_get, Preadditive.sum_comp, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Category.assoc, Category.assoc, hf.give _ (hs.delta_post ..),
      hf.take_assoc _ (hs.pre_delta ..)]

lemma blocks (hf : L.Matches M f) (hs : s.Supports X) :
    P3.Paired.Inter (s.blocks L) (s.blocks M) f :=
  (Blocks.basic_inter _).add_blocks (hf.perturb_inter hs)

lemma pivot {g : ∀ n, R n ⟶ R n} (hg : L.Matches L g) (hs : s.Supports X) (n) :
    (𝟙 _ - g n) ≫ (s.blocks L).p n = 𝟙 _ - g n := by
  have e : g n ≫ (s.perturbation L).get .p n = (s.perturbation L).get .p n := by
    simp only [Script.perturbation_get,Preadditive.comp_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      hg.take_assoc _ (hs.pre_delta ..) _
  change g n ≫ (s.perturbation L).p n = (s.perturbation L).p n at e
  change _ ≫ (𝟙 _ + (s.perturbation L).p n) = _
  rw [Preadditive.comp_add, Category.comp_id, Preadditive.sub_comp,Category.id_comp,e,
      sub_self, add_zero]

end Matches
end Lines

namespace Script
namespace Realizes

variable {s : Script P} {V W : Pair C ℤ} {L : Lines X V.R} {M : Lines X W.R}

def homOfMatches (hV : s.Realizes V L) (hW : s.Realizes W M) (hs : s.Supports X)
    {f : ∀ n, V.R n ⟶ W.R n} (hf : L.Matches M f) : V ⟶ W where
  f := f
  comm := by rw [hV.blocks,hW.blocks]; exact hf.blocks hs

def bridge (hV : s.Realizes V L) (hW : s.Realizes W M) (hs : s.Supports X) : V ⟶ W :=
  hV.homOfMatches hW hs (.bridge hV.fits hW.fits)

/-- An endomorphism matching on supported data is homotopic to identity. -/
def homotopy (hV : s.Realizes V L) (hs : s.Supports X) (u : Sums V.R)
    {f : V ⟶ V} (hf : L.Matches L f.f) :
    Homotopy (Pair.complexMap' u u f) (𝟙 _) := by
  apply Homotopy.symm
  refine Homotopy.equivSubZero.symm ?_
  let g : V ⟶ V := 𝟙 _ - f
  have hp (n) : g.f n ≫ V.blocks.p n = g.f n := by
    rw [hV.blocks]
    exact hf.pivot hs n
  refine (Homotopy.ofEq ?_).trans (V.nullHomotopy V u u g.f)
  rw [Pair.boundary_eq u g hp]
  ext
  simp [g,BinSum.map_sub]

/-- Matching maps are homotopy equivalences. -/
@[simps hom inv]
def matchesEquiv (hV : s.Realizes V L) (hW : s.Realizes W M) (hs : s.Supports X)
    (u : Sums V.R) (v : Sums W.R)
    {f : V ⟶ W} (hf : L.Matches M f.f) :
    HomotopyEquiv (V.complex' u) (W.complex' v) where
  hom := Pair.complexMap' u v f
  inv := Pair.complexMap' v u (hW.bridge hV hs)
  homotopyHomInvId := by
    rw [Pair.complexMap'_comp]
    exact hV.homotopy hs u (hf.comp (.bridge hW.fits hV.fits))
  homotopyInvHomId := by
    rw [Pair.complexMap'_comp]
    exact hW.homotopy hs v ((Lines.Matches.bridge hW.fits hV.fits).comp hf)

end Realizes

namespace Raw

variable {s : Script P} (x : s.Raw X) {V : Pair C ℤ} {L : Lines X V.R}

/-- Projection from a raw recurrence to any lane choice. -/
def squeeze (h : s.Realizes V L) (hs : s.Supports X) : x.pair ⟶ V :=
  x.realizes.homOfMatches h hs (.radial x.whole h.fits)

lemma squeeze_f (h : s.Realizes V L) (hs : s.Supports X) (n) :
    (x.squeeze h hs).f n = x.lines.radial L n := rfl

@[reassoc] lemma give_squeeze (h : s.Realizes V L) (hs : s.Supports X) (n i) :
    x.lines.give n i ≫ (x.squeeze h hs).f n = L.give n i :=
  Lines.radial_give x.whole L i

@[reassoc] lemma squeeze_naturality {Y : Sys P C} (y : s.Raw Y) {W : Pair C ℤ}
    {M : Lines Y W.R} (hV : s.Realizes V L) (hW : s.Realizes W M)
    (hX : s.Supports X) (hY : s.Supports Y)
    (f : X ⟶ Y) (g : V ⟶ W)
    (hg : ∀ n i, L.give n i ≫ g.f n = f.app _ ≫ M.give n i) :
    x.arrow y f ≫ y.squeeze hW hY = x.squeeze hV hX ≫ g := by
  ext n
  apply x.whole.ext
  intro i
  rw [Pair.comp_f,Pair.comp_f,(x.inter ..).give_assoc,give_squeeze,give_squeeze_assoc,hg]

lemma map_squeeze (h : s.Realizes V L) (hs : s.Supports X)
    (F : C ⥤ D) [F.Additive] (hs' : s.Supports (X.map F)) :
    Pair.mapHom F (x.squeeze h hs) = (x.map F).squeeze (h.map F) hs' := by
  ext n
  apply (x.map F).whole.ext
  intro i
  rw [give_squeeze]
  simpa only [F.map_comp] using! congrArg F.map (x.give_squeeze h hs n i)

def squeezeEquiv (h : s.Realizes V L) (hs : s.Supports X)
    (u : Sums x.pair.R) (v : Sums V.R) :
    HomotopyEquiv (x.pair.complex' u) (V.complex' v) :=
  x.realizes.matchesEquiv h hs u v (f := x.squeeze h hs) (.radial x.whole h.fits)

lemma squeezeEquiv_hom (h : s.Realizes V L) (hs : s.Supports X)
    (u : Sums x.pair.R) (v : Sums V.R) :
    (x.squeezeEquiv h hs u v).hom = Pair.complexMap' u v (x.squeeze h hs) := rfl

end Raw
end Script
end
end BSD.P4.Rope

end OAI.NumberTheory.BirchSwinnertonDyer
