module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Canvas.Door
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Canvas.Paint.Raise
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sharp.Omission
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.StdD.Push

/-!
# Arithmetic completion through the all-block comparison
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Category _root_.HomologicalComplex HomologicalComplex

namespace BSD.P4.Wake


section

open Canvas SharedCat StdD Sharp


section

variable {C D : Type*} [Category* C] [Abelian C] [Category* D] [Abelian D]
variable {X Y Z : CochainComplex C ℤ}

/-- Sharp range. -/
structure Range (d : ℤ) (f : locD.obj X ⟶ locD.obj Y) : Prop where
  low (i : ℤ) : i < d → IsIso (coh f i)
  high : Mono (coh f d)

namespace Range

variable {d : ℤ} {f : locD.obj Y ⟶ locD.obj Z}
variable (h : Range d f)
include h

lemma isoCut {n : ℤ} (l : n < d) : IsIso (cut n f) :=
  (isIso_cut_iff ..).mpr fun _ a => h.low _ (lt_of_le_of_lt a l)

lemma monoCut {n : ℤ} (l : d ≤ n) : Mono (coh (cut n f) d) :=
  have := h.high
  cut_coh_mono f l

lemma pre (g : locD.obj X ⟶ locD.obj Y) [IsIso g] :
    Range d (g ≫ f) where
  low i l := by
    have := h.low i l
    rw [coh_comp]
    infer_instance
  high := by
    have := h.high
    rw [coh_comp]
    infer_instance

lemma exactPush (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F] :
    Range d (push F f) where
  low i l := by
    have := h.low i l
    rw [← isIso_comp_left_iff (Y.mapHomologyIso F i).inv, ← push_coh]
    infer_instance
  high := by
    have := h.high
    rw [← Iso.hom_inv_id_assoc (Y.mapHomologyIso F d) (coh (push F f) d), ← push_coh]
    infer_instance

end Range
end

universe v
variable {C D : Type*} [Category.{v} C] [Abelian C] [Category.{v} D] [Abelian D]
variable {p : Rect.Cfg} {M : Type} [Finite M] {s t u : Set ℝ} (fl : Rect.Flooring p)

structure Sample (X : Paint p M s C) (K : CochainComplex C ℤ) where
  /-- cochain comparison with constant output -/
  take : X.sketch.chain s ⟶ Fixed K
  qi : QuasiIso take
  posts : Cofaces X.V s
  inf : s.Infinite
  ge : K.IsGE 0

namespace Sample
variable {fl}
variable {X : Paint p M s C} {K : CochainComplex C ℤ} (a : Sample fl X K)

attribute [instance] qi

/-- All block → finite blocks. -/
def bloom (l : u ⊆ s) : locD.obj (Fixed K) ⟶ locD.obj (X.sketch.chain u) :=
  inv (locD.map a.take) ≫ locD.map (X.sketch.shrink l)

@[reassoc]
lemma take_bloom (l : u ⊆ s) :
    locD.map a.take ≫ a.bloom l = locD.map (X.sketch.shrink l) :=
  IsIso.hom_inv_id_assoc _ _

lemma bloom_shrink (l : t ⊆ s) (k : u ⊆ t) :
    a.bloom l ≫ locD.map (X.sketch.shrink k) = a.bloom (k.trans l) := by
  rw [bloom, assoc, ← locD.map_comp, X.sketch.shrink_comp]
  rfl

variable {J : Finset ℝ}

lemma tall_range (posts : Cofaces X.V s) (inf : s.Infinite) (l : ↑J ⊆ s) :
    Range J.card (locD.map (X.sketch.shrink l)) where
  low i h := by
    have := (posts.tall X.sketch inf l i h.le).2 h
    rw [coh_map]
    infer_instance
  high := by
    rw [coh_map]
    exact (posts.tall X.sketch inf l _ le_rfl).1

theorem span (l : ↑J ⊆ s) : Range J.card (a.bloom l) :=
  (tall_range a.posts a.inf l).pre _

include a in
lemma exactAt (h : K.Acyclic) (l : ↑J ⊆ s) (i : ℤ) (hi : i < J.card) :
    (X.sketch.chain J).ExactAt i := by
  have := (a.span l).low i hi
  rw [exactAt_iff_isZero_homology]
  exact (sent_exact PIP.const i (h i)).isZero_homology.of_iso
    (asIso (coh (a.bloom l) i)).symm

variable {Y : Paint p M t D} {L : CochainComplex D ℤ} (b : Sample fl Y L)

lemma changeBase (F : PIP C ⥤ PIP D)
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (f : X.sketch.Over Y.sketch F)
    (g : (send F).obj (Fixed K) ⟶ Fixed L)
    (l : t ⊆ s) (k : u ⊆ t)
    (sq : f.chain l ≫ b.take = (send F).map a.take ≫ g) :
    push F (a.bloom (k.trans l)) ≫ locD.map (f.chain (Set.Subset.refl u)) =
      locD.map g ≫ b.bloom k := by
  rw [← cancel_epi (push F (locD.map a.take)), ← assoc, ← push_comp,
    take_bloom, push_map, push_map, ← assoc, ← locD.map_comp, ← locD.map_comp,
    X.sketch.shrink_chain, ← sq, locD.map_comp (f.chain l), assoc,
    take_bloom, ← locD.map_comp, X.sketch.chain_shrink]

section

variable {Y : Paint p M t C} (b : Sample fl Y K)
variable (f : X.ink ⟶ Y.ink) (hf : Clear t f) (l : t ⊆ s) (hp : Cofaces X.V s)

variable (fl)
def rect : X.sketch.chain s ⟶ Y.sketch.chain t := X.map Y f l

variable {fl}

def larger (hf : Clear t f) : Sample fl X K where
  take := rect fl f l ≫ b.take
  qi := by
    have : QuasiIso (rect fl f l) := ⟨fun _ => X.quasi_map Y f hf l _ (large_all b.inf _)⟩
    infer_instance
  posts := hp
  inf := b.inf.mono l
  ge := b.ge

variable (fl)
def clip (k : u ⊆ t) : X.sketch.chain u ⟶ Y.sketch.chain u :=
  (X.restrict (k.trans l)).map (Y.restrict k) f (Set.Subset.refl u)

variable {fl}

include hf in
lemma iso_clip (k : u ⊆ t) : IsIso (clip fl f l k) :=
  (X.restrict (k.trans l)).iso_map _ _ fun _ h => hf _ (h.trans k)

lemma larger_clip (k : u ⊆ t) :
    (b.larger f l hp hf).bloom (k.trans l) ≫ locD.map (clip fl f l k) = b.bloom k := by
  rw [← cancel_epi (locD.map (b.larger f l hp hf).take), take_bloom_assoc, ← locD.map_comp]
  have w : X.sketch.shrink (k.trans l) ≫ clip fl f l k =
      rect fl f l ≫ Y.sketch.shrink k :=
    (X.sketch.shrink_chain (X.traceOver Y (Tunnel.id C) f) _ _).trans
      (X.sketch.chain_shrink _ _ _).symm
  dsimp only [larger]
  rw [w, locD.map_comp, locD.map_comp _ b.take, assoc, take_bloom]

end
end Sample

end


section

open Canvas SharedCat Env StdD Sharp
open scoped Rect.BottomWeight

universe r
variable {R : Type r} [Ring R] {C : Type*} [Category.{max 1 r} C] [Abelian C]
variable {p : Rect.Cfg} {M : Type} [Finite M] {s u : Set ℝ}

attribute [local instance] Abelian.hasFiniteBiproducts

variable {X : Door p M s R}
variable (a : X.Key) (N : RObj R C)

local notation "natK" => MatP.free R ⋙ free _

abbrev book := ((natK).mapHomologicalComplex _).obj a.K

abbrev page := (N.eval.mapHomologicalComplex _).obj a.K

lemma term_bound (F : Mat R ⥤ C) [F.Additive] :
    CochainComplex.IsGE ((F.mapHomologicalComplex _).obj a.K : CochainComplex C ℤ) 0 := by
  have : CochainComplex.IsStrictlyGE ((F.mapHomologicalComplex _).obj a.K : CochainComplex C ℤ) 0 :=
    (CochainComplex.isStrictlyGE_iff ..).mpr fun _ h => F.map_isZero (a.below _ h)
  infer_instance

variable (x : Cofaces X.panel.native.V s) (y : Cofaces (X.enter N).V s)

def native : Sample p.bottomWeight X.panel.native (book a) where
  take := a.sigla.sign
  qi := a.sigla.quasi
  posts := x
  inf := X.infinite
  ge := term_bound a natK

def enter : Sample p.bottomWeight (X.enter N) (page a N) where
  take := a.unlock N
  qi := inferInstanceAs (QuasiIso (a.unlock N))
  posts := y
  inf := X.infinite
  ge := term_bound a N.eval

local notation "w" => Wash.free N.evalP

/-- The identification on the matrix side is on evaluation at
the matrix complex. -/
def refill : (send (w).tunnel.pip).obj (Fixed (book a)) ≅ Fixed (page a N) :=
  let e := asIso ((w).tunnel.putChain ((w).unitK (((MatP.free R).mapHomologicalComplex _).obj a.K)))
  e ≪≫ fixer.mapIso ((Door.freeK N).app a.K)

theorem enter_square (l : u ⊆ s) :
    push (w).tunnel.pip ((native a x).bloom l) ≫
        locD.map ((X.panel.restrict l).leave (w)) =
      locD.map (refill a N).hom ≫ (enter a N y).bloom l := by
  refine (native a x).changeBase (enter a N y) (w).tunnel.pip
    (X.panel.native.traceOver (X.enter N) (w).tunnel (X.panel.ink.whisker (w).unit))
    _ (Set.Subset.refl s) l ?_
  exact a.sigla.leave_dispatch_assoc (w) _

end


section

open Canvas SharedCat StdD

universe v
variable {C D : Type*} [Category.{v} C] [Abelian C] [Category.{v} D] [Abelian D]
variable (F : Tunnel C D)
variable {p : Rect.Cfg} {M : Type} [Finite M] {s t u : Set ℝ} (fl : Rect.Flooring p)

attribute [local instance] comp_preservesFiniteLimits comp_preservesFiniteColimits

abbrev flue : C ⥤ PIP D := F.base ⋙ PIP.const

structure Arch (K : CochainComplex C ℤ) (X : Paint p M s C) where
  all :
    locD.obj ((send (flue F)).obj K) ≅ locD.obj ((send F.pip).obj (X.sketch.chain s))
  ge : K.IsGE 0

namespace Arch
variable {fl}

variable {F} {K L : CochainComplex C ℤ} {X : Paint p M s C}
variable (r : Arch F fl K X)

/-- Untruncated map to the arithmetic block. -/
def block (l : t ⊆ s) :=
  r.all.hom ≫ push F.pip (locD.map (X.sketch.shrink l))

lemma block_shrink (l : t ⊆ s) (k : u ⊆ t) :
    r.block l ≫ push F.pip (locD.map (X.sketch.shrink k)) = r.block (k.trans l) := by
  rw [block, assoc, ← push_comp, ← locD.map_comp, X.sketch.shrink_comp]
  rfl

variable (a : Sample fl X L)

lemma range (posts : Sharp.Cofaces X.V s) (inf : s.Infinite) {J : Finset ℝ}
    (l : ↑J ⊆ s) : Range J.card (r.block l) :=
  ((Sample.tall_range posts inf l).exactPush F.pip).pre _

def set (F : Tunnel C D) (L : CochainComplex C ℤ) :
    locD.obj ((send F.pip).obj (Fixed L)) ≅ locD.obj ((send (flue F)).obj L) :=
  let e := asIso (F.putChain (K := L) (𝟙 _))
  locD.mapIso e

def total :
    locD.obj ((send (flue F)).obj K) ≅ locD.obj ((send (flue F)).obj L) :=
  r.all ≪≫ asIso (push F.pip (locD.map a.take)) ≪≫ set F L

/-- Map from the matrix complex to blocks. -/
def towards (F : Tunnel C D) (l : t ⊆ s) :=
  (set F L).inv ≫ push F.pip (a.bloom l)

lemma factor (l : t ⊆ s) :
    (r.total a).hom ≫ towards a F l = r.block l := by
  rw [total, towards, Iso.trans_hom, Iso.trans_hom, assoc, assoc,
    Iso.hom_inv_id_assoc, asIso_hom, ← push_comp, a.take_bloom]
  rfl

variable (ff : BddFF (flue F))

/-- The comparison to the matrix complex, in the derived category on C. -/
def recover (n : ℤ) :
    locD.obj (K.truncLE n) ≅ locD.obj (L.truncLE n) :=
  have := r.ge
  have := a.ge
  asIso (ff.recover 0 (r.total a).hom n)

theorem recover_slope {m n : ℤ} (h : m ≤ n) :
    (r.recover a ff m).hom ≫ slope L h = slope K h ≫ (r.recover a ff n).hom :=
  have := r.ge
  have := a.ge
  ff.recover_slope 0 _ h

@[reassoc]
lemma push_recover (n : ℤ) :
    push (flue F) (r.recover a ff n).hom ≫ (cutPush (flue F) n L).hom =
    (cutPush (flue F) n K).hom ≫ cut n (r.total a).hom := by
  have := r.ge
  have := a.ge
  rw [recover, asIso_hom, BddFF.push_recover, shipped, assoc, assoc, Iso.inv_hom_id,
    comp_id]

lemma recover_towards (n : ℤ) (l : t ⊆ s) :
    push (flue F) (r.recover a ff n).hom ≫
        (cutPush (flue F) n L).hom ≫ cut n (towards a F l) =
      (cutPush (flue F) n K).hom ≫ cut n (r.block l) := by
  rw [r.push_recover_assoc, ← cut_comp, r.factor]

/-!
### Entry on an infinite set
-/

section
variable (l : t ⊆ s) (inf : t.Infinite)
variable (e : locD.obj ((send (flue F)).obj K) ≅ locD.obj ((send F.pip).obj (X.sketch.chain t)))
variable (ge : K.IsGE 0)

include inf in
lemma shrink_iso (X : Paint p M s C) :
    IsIso (locD.map (X.sketch.shrink l)) := by
  have : QuasiIso (X.sketch.shrink l) :=
    ⟨fun n => X.sketch.shrink_quasi _ n (X.res_quasi l _ (large_all inf _))⟩
  infer_instance

def enlarge : Arch F fl K X where
  all :=
    have := shrink_iso (fl := fl) l inf X
    e ≪≫ (asIso (push F.pip (locD.map (X.sketch.shrink l)))).symm
  ge := ge

lemma enlarge_block : (enlarge l inf e ge).block l = e.hom := by
  have := shrink_iso (fl := fl) l inf X
  exact (assoc ..).trans (((e.hom ≫= IsIso.inv_hom_id _)).trans (comp_id _))

end

/-!
### Floor descent
-/

variable {g : Rect.Flooring p} (h : g ≤ fl)

/-- Change of floor (upwards) on a block. -/
def up (F : Tunnel C D) (X : Paint p M s C) (h : g ≤ fl) (t : Set ℝ) :=
  push F.pip (locD.map (X.raiseAt h t))

lemma up_iso (inf : s.Infinite) : IsIso (up F X h s) :=
  have : QuasiIso (X.raiseAt h s) :=
    ⟨fun n => X.raiseAt_quasi h (Set.Subset.refl _) n (large_all inf _)⟩
  inferInstanceAs (IsIso (push _ (locD.map (X.raiseAt h s))))

lemma up_finite {n : ℤ} {J : Finset ℝ}
    (l : ↑J ⊆ s) (big : max 1 n + 3 ≤ J.card) :
    IsIso (cut n (up F X h J)) := by
  refine isIso_cut_push _ _ _ ((isIso_cut_iff ..).mpr fun i hi => ?_)
  rw [coh_map]
  have := X.raiseAt_quasi h l i (large_finset _ (by omega))
  infer_instance

def descend (inf : s.Infinite) : Arch F g K X where
  all :=
    have := up_iso (F := F) (X := X) h inf
    r.all ≪≫ (asIso (up F X h s)).symm
  ge := r.ge

lemma descend_block (inf : s.Infinite) (l : t ⊆ s) :
    (r.descend h inf).block l ≫ up F X h t = r.block l := by
  have := up_iso (F := F) (X := X) h inf
  have w : (X.sketch (fl := g)).shrink l ≫ X.raiseAt h t =
      X.raiseAt h s ≫ (X.sketch (fl := fl)).shrink l :=
    ((X.sketch (fl := g)).shrink_chain (X.raise h) l _).trans
      ((X.sketch (fl := g)).chain_shrink (X.raise h) _ l).symm
  rw [block, up, assoc, ← push_comp, ← locD.map_comp, w, locD.map_comp, push_comp,
    descend, Iso.trans_hom, Iso.symm_hom, assoc]
  erw [Iso.inv_hom_id_assoc]
  rfl

/-!
### Finite computation of recovered comparison

In particular we can work on a prefix. See `compute` and `coherent`.
-/

variable (a' : Sample g X L)
variable {n : ℤ} {J : Finset ℝ}
variable (z : Sharp.Cofaces (X.V (fl := fl)) s) (l : ↑J ⊆ s) (big : max 1 n + 3 ≤ J.card)

def fromArch :=
  (cutPush (flue F) n K).hom ≫ cut n (r.block l)

def fromSample :=
  ((cutPush (flue F) n L).hom ≫ cut n (towards a' F l)) ≫
    cut n (up F X h J)

include big in
lemma right_iso : IsIso (fromSample (F := F) (n := n) h a' l) := by
  have := (a'.span l).isoCut (n := n) (by omega)
  have := isIso_cut_push F.pip n (a'.bloom l) this
  have := up_finite (F := F) (X := X) h l big
  unfold fromSample towards
  rw [cut_comp]
  infer_instance

lemma desc_block :
    push (flue F) ((r.descend h a'.inf).recover a' ff n).hom ≫
      fromSample h a' l = r.fromArch l := by
  rw [fromSample, fromArch, ← assoc, recover_towards,
    assoc, ← cut_comp, descend_block]

def compute :
    {i : locD.obj (K.truncLE n) ≅ locD.obj (L.truncLE n) //
      push (flue F) i.hom ≫ fromSample h a' l = r.fromArch l} := by
  have := (r.range z a'.inf l).isoCut (n := n) (by omega)
  have : IsIso (r.fromArch (n := n) l) := by unfold fromArch; infer_instance
  have := right_iso (F := F) h a' l big
  have := r.ge
  have := a'.ge
  have := keptGE K 0 n
  have := keptGE L 0 n
  let w := (ff 0 n _ _).surjective
    (r.fromArch (n := n) l ≫ inv (fromSample h a' l))
  have : IsIso w.choose := by
    apply ff.reflect 0 n
    rw [w.choose_spec]
    infer_instance
  exact ⟨asIso w.choose, by rw [asIso_hom, w.choose_spec, assoc, IsIso.inv_hom_id, comp_id]⟩

/-- Agreement with recovered comparison. Thus also independence and compatibility. -/
theorem coherent :
    (r.compute ff h a' z l big).1 = (r.descend h a'.inf).recover a' ff n := by
  have := r.ge
  have := a'.ge
  have := keptGE K 0 n
  have := keptGE L 0 n
  have := right_iso (F := F) h a' l big
  apply Iso.ext
  apply (ff 0 n _ _).injective
  rw [← cancel_mono (fromSample (F := F) (n := n) h a' l), (r.compute ff h a' z l big).2, desc_block]

/-- Comparison via a large enough finite block. -/
def compare : K.homology n ≅ L.homology n :=
  have := coh_lower (X := K) n n le_rfl
  have := coh_lower (X := L) n n le_rfl
  (asIso (coh (lower n K) n)).symm ≪≫
    asIso (coh (r.compute ff h a' z l big).1.hom n) ≪≫
    asIso (coh (lower n L) n)

/-!
### Marks
-/

end Arch

structure Point (X : Paint p M s C) (U : PIP D) where
  x (t : Set ℝ) : U ⟶ ((send F.pip).obj (X.sketch.chain t)).homology 1
  shrink {t u : Set ℝ} (l : u ⊆ t) :
    x t ≫ homologyMap ((send F.pip).map (X.sketch.shrink l)) 1 = x u

namespace Point
variable {fl}

variable {F} {X : Paint p M s C} {U : PIP D}
variable {K : CochainComplex C ℤ} (y : U ⟶ ((send (flue F)).obj K).homology 1)
variable {r : Arch F fl K X}

def arrives (q : Point F fl X U) (r : Arch F fl K X)
    (y : U ⟶ ((send (flue F)).obj K).homology 1) :=
  ∀ (t : Set ℝ) (l : t ⊆ s), y ≫ coh (r.block l) 1 = q.x t

lemma at_all (q : Point F fl X U) (h : y ≫ coh r.all.hom 1 = q.x s) : q.arrives r y := by
  intro t l
  rw [Arch.block, coh_comp, ← assoc, h, push_map, coh_map, q.shrink]

lemma spread (q : Point F fl X U) (l : t ⊆ s) (inf : t.Infinite)
    (h : y ≫ coh (r.block l) 1 = q.x t) :
    q.arrives r y := by
  apply at_all
  have := Arch.shrink_iso (fl := fl) l inf X
  rw [← cancel_mono (coh (push F.pip (locD.map (X.sketch.shrink l))) 1),
    assoc, ← coh_comp, ← Arch.block, h, push_map, coh_map, q.shrink]

lemma lower {g : Rect.Flooring p} (b : g ≤ fl) (q : Point F fl X U)
    (q' : Point F g X U) (h : q.arrives r y) (inf : s.Infinite)
    (w : q'.x s ≫ homologyMap ((send F.pip).map (X.raiseAt b s)) 1 = q.x s) :
    q'.arrives (r.descend b inf) y := by
  refine spread y q' (Set.Subset.refl s) inf ?_
  have := Arch.up_iso (F := F) (X := X) b inf
  rw [← cancel_mono (coh (Arch.up F X b s) 1), assoc, ← coh_comp, r.descend_block,
    h s, Arch.up, push_map, coh_map, w]

end Point

end

end BSD.P4.Wake

end OAI.NumberTheory.BirchSwinnertonDyer
