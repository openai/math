import OAI.Geometry.ExoticSphere.Holonomy.JoiningConfigurations
import OAI.Geometry.ExoticSphere.Holonomy.TransportedStrands

/-!
The disk comparison induces a holonomy reader with the prescribed matrices on word configurations.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

namespace Holonomy.PlacementComparison

open OAI.CategoryTheory.DG _root_.CategoryTheory Category
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open Skein.EnhancedSewing AnnularWords
open Function Set

attribute [local instance] DGCat.relativeDK
attribute [local irreducible] tensor Cochain.coh

open OAI.CategoryTheory.GroupoidCoefficients
  OAI.CategoryTheory.GroupoidCoefficients.MatrixEvaluation
variable {h : PhaseMode} {A : Atlas} {R : PhasedCategories} {b : CylinderOps} {F G : ProductChart}
  {D : AnnularModelAt R b models h}

open MarkedDiagram

variable {c : StandardLabels h} {M : Marked h} {l : WireTransport R h}
  (m : MarkedComparison c.band M) (d : SurfaceRealization M D l)

variable (r : DiskModelReader l D)

section
variable (g : PlacedDisks h F) (x : Configuration D F) (e : g.nodes = x.nodes)

def pts : Fin x.word.n → F.surface.X :=
  (fold g x e).fill fun i j => (g.directEmbedding i).base (r.points (g.words.w i) j)

lemma pts_pin (i j) :
    pts r g x e ((fold g x e).index i j) =
      (g.directEmbedding i).base (r.points (g.words.w i) j) :=
  (fold g x e).fill_pin (fun i j => (g.directEmbedding i).base (r.points (g.words.w i) j)) i j

lemma feat : RealizesWord F x.word (pts r g x e) x.boundaryLabel := by
  have w := realizes_configuration e
  refine RealizesWord.placeFamily (fun i => r.realizesWord (g.words.w i))
    (fun i => (g.directEmbedding i).toFiberEmbedding)
    (fun _ _ h => g.disjointImages h) ⟨(fun i => (w.restrictsTo i).w), ?_⟩ (fold g x e).index
    (fold g x e).covers (pts_pin r g x e) ?_
  · intro z hz
    by_contra k
    obtain ⟨i, h⟩ := w.covered _ (.inl k)
    exact hz (mem_iUnion.mpr ⟨i, h⟩)
  · intro i j
    rw [(g.directEmbedding i).direct]
    exact (fold g x e).signs i j

end

def DiskFormula : Prop :=
  ∀ (g t : PlacedDisks h disk) (x y : Configuration D disk)
    (a : g.nodes = x.nodes) (b : t.nodes = y.nodes) (v u),
    DiskAgreement m d g t x y v u →
    r.toStrandRepresentation.matrix (feat r g x a) (feat r t y b) u =
      evalClass h (Holonomy.null _) v

abbrev centers (x : Configuration D F) := pts r (placedDisks x) x (placedDisks_nodes x)

lemma markedFramePaths (x : Configuration D F) :
    RealizesWord F x.word (centers r x) x.boundaryLabel := feat ..

lemma centers_eq (g : PlacedDisks h F) (x : Configuration D F) (e : g.nodes = x.nodes) :
    centers r x = pts r g x e := by
  cases (placedDisks_eq e).symm
  rfl

lemma centers_seed (w : Word h) :
    centers r (.ofWord D w) = r.points w := by
  by_cases h : w.n = 0
  · exact funext (fun i => Fin.elim0 (Fin.cast h i))
  let g := PlacedDisks.ofWord ⟨w, h⟩
  have e : g.nodes = (Configuration.ofWord D w).nodes := by rw [Configuration.nodes_seed,ite_eq_right h]; rfl
  rw [centers_eq r g _ e]
  funext j
  have k := pts_pin r g _ e (0 : Fin 1) j
  rw [Subsingleton.elim (fold g _ e).toOrderedBlocks (WordPattern.ofWord D
        ⟨w, h⟩).toOrderedBlocks] at k
  exact k

lemma same_zoom {w z : Word h} {x y} {p p' q q'}
    {a : RealizesWord disk w p x} {a' : RealizesWord disk w p' x}
    {b : RealizesWord disk z q y} {b' : RealizesWord disk z q' y}
    (e : p = p') (f : q = q') (u) :
    r.toStrandRepresentation.matrix a b u = r.toStrandRepresentation.matrix a' b' u := by
  subst p' q'
  rfl

variable {m d r}

theorem DiskFormula.wordFormula (B : DiskFormula m d r) : WordFormula m d := by
  intro w z g t a b v u h
  rw [← B g t _ _ a b v u h, ← r.seed_zoom w z]
  exact same_zoom r ((centers_seed r _).symm.trans (centers_eq r _ _ a))
    ((centers_seed r _).symm.trans (centers_eq r _ _ b)) _

end Holonomy.PlacementComparison

end

end OAI.Geometry.ExoticSphere

/-! ## `HolonomyReader` on disks from `DiskFormula` -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

namespace Holonomy.PlacementComparison

open OAI.CategoryTheory.DG _root_.CategoryTheory Category
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open Skein.EnhancedSewing AnnularWords
open Function Set

attribute [local instance] DGCat.relativeDK
attribute [local irreducible] tensor Cochain.coh

open OAI.CategoryTheory.GroupoidCoefficients
  OAI.CategoryTheory.GroupoidCoefficients.MatrixEvaluation
variable {h : PhaseMode} {A : Atlas} {R : PhasedCategories} {b : CylinderOps} {F G : ProductChart}
  {D : AnnularModelAt R b models h}

open MarkedDiagram

variable {c : StandardLabels h} {M : Marked h} {l : WireTransport R h}
  (m : MarkedComparison c.band M) (d : SurfaceRealization M D l)

variable {J : ProductChart} (r : DiskModelReader l D)

private lemma pts_word {s t : DiskWords h} (p : DiskWords.Subsequence s t) (i j) :
    r.points (s.w (p.index i)) (p.slotEquiv i j) = r.points (t.w i) j := by
  unfold DiskWords.Subsequence.slotEquiv
  suffices ∀ (x y : Word h) (e : x = y) j,
    r.points x (Fin.cast (congrArg (fun w : Word h => w.n) e.symm) j) = r.points y j
    from this _ _ (p.word i) _
  rintro _ _ rfl; exact fun _ => rfl

lemma centers_join (p : SplitDirectEmbedding F G J) (x : Configuration D F)
    (y : Configuration D G) :
    centers r (x.join p y) = Fin.append (p.l.base ∘ centers r x) (p.r.base ∘ centers r y) := by
  let g := placedDisks x
  let t := placedDisks y
  let a := (fold g x (placedDisks_nodes x)).toOrderedBlocks
  let b := (fold t y (placedDisks_nodes y)).toOrderedBlocks
  have e : (g.join p t).nodes = (x.join p y).nodes :=
    (placedDisks_join x y p) ▸ placedDisks_nodes _
  let c := (fold (g.join p t) _ e).toOrderedBlocks
  rw [centers_eq r _ _ e]
  funext k
  change Fin (x.word.n+y.word.n) at k
  cases k using Fin.addCases
  · rename_i k
    obtain ⟨i, j, rfl⟩ := a.covers k
    have z :
        (g.join p t).directEmbedding ((g.words.inclLeft t.words).index i) =
          (g.pushforward p.l).directEmbedding i :=
      Fin.append_left _ _ _
    erw [Fin.append_left, Function.comp_apply, ← DiskWords.pin_l a b c, pts_pin, z,
      pts_word r (g.words.inclLeft t.words)]
    exact congrArg p.l.base (pts_pin r _ _ (placedDisks_nodes x) i j).symm
  · rename_i k
    obtain ⟨i, j, rfl⟩ := b.covers k
    have z :
        (g.join p t).directEmbedding ((g.words.inclRight t.words).index i) =
          (t.pushforward p.r).directEmbedding i :=
      Fin.append_right _ _ _
    erw [Fin.append_right, Function.comp_apply, ← DiskWords.pin_r a b c, pts_pin, z,
      pts_word r (g.words.inclRight t.words)]
    exact congrArg p.r.base (pts_pin r _ _ (placedDisks_nodes y) i j).symm

lemma centers_atWire (x : Configuration D F) {w} (e : x.boundaryLabel = w) :
    centers r (x.atWire e) = centers r x := by
  cases e
  rfl

lemma centers_stack (u v : Word h) :
    centers r ((Configuration.ofWord D u).stackD (.ofWord D v)) =
      Fin.append (below ∘ r.points u) (above ∘ r.points v) := by
  unfold Configuration.stackD
  rw [centers_atWire, centers_join, centers_seed, centers_seed]
  rfl

variable {m d r}

theorem DiskFormula.zoom (B : DiskFormula m d r) {L : HolonomyReader D} (H : ReadsComparison m d L)
    (x y : Configuration D disk) (u : x.span y) :
    L.read (trivialLocalSystem _) x y u = r.toStrandRepresentation.matrix (markedFramePaths r x)
      (markedFramePaths r y) u := by
  induction u using ((R.emptyBoundaryCategory h _).homComplex x.boundaryLabel y.boundaryLabel).coh.cx.induction
  case A => simp only [map_add, *]
  rename_i i u g
  by_cases n : i = 0
  · subst i
    obtain ⟨v, p⟩ := evaluatesClass_onto m d disk_decomposable x y u g
    have w :=
      (evaluatesClass_diskAgreement m d (placedDisks_nodes x) (placedDisks_nodes y) v u).mp p
    exact (H.disk _ _ _ _ _ (placedDisks_nodes x) (placedDisks_nodes y) v u w).trans
      (B _ _ _ _ (placedDisks_nodes x) (placedDisks_nodes y) v u w).symm
  exact (L.graded disk_decomposable _ _ _ u n g).trans
    (r.map_eq_zero_of_degree_ne (i := (markedFramePaths r x).framedWord) (j := (markedFramePaths r y).framedWord) u n g).symm

theorem DiskFormula.matched (B : DiskFormula m d r) (e : WordFormula m d) :
    (reader m d e).Matched := by
  intro u v
  rw [B.zoom (reader_readsComparison ..)]
  exact Eq.trans (same_zoom r (centers_stack r u v) (centers_seed r (u.append v)) _) (r.fuse u v)

/-! ## Permutations -/

section sweep

private lemma comm {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
    (e : J ≃ I) (P : Matrix J I ℂ) (A : Matrix I I ℂ) (B : Matrix J J ℂ)
    (per : ∀ i j, P i j = if j = e i then 1 else 0)
    (compat : ∀ i j, B i j = A (e i) (e j)) :
    P * A = B * P := by
  ext i j
  obtain ⟨j, rfl⟩ := e.surjective j
  classical
  simp [Matrix.mul_apply, per, compat, e.injective.eq_iff]

open OAI.RepresentationTheory.Algebraic

private lemma exchange (x y : LabelledWord h disk.Paths)
    (e : Fin x.w.n ≃ Fin y.w.n)
    (bits : y.w.sign ∘ e = x.w.sign) (loc : y.label ∘ e = x.label)
    (P : RepHom x.w y.w) (per : ∀ i j, P i j = if j = i ∘ e then 1 else 0)
    (g : disk.Paths → GL2.G) :
    P * x.gaugeMatrix g = y.gaugeMatrix g * P := by
  apply comm (Equiv.arrowCongr e.symm (.refl BasisIndex)) _ _ _ per
  intro i j
  rw [LabelledWord.gaugeMatrix_apply, LabelledWord.gaugeMatrix_apply, ← Equiv.prod_comp e, ← bits,
      ← loc]
  rfl

lemma disk_gauge (l : CategoryTheory.GroupoidCoefficients.Holonomy disk.Paths) :
    ∃ g : disk.Paths → GL2.G, (Holonomy.null disk.Paths).gauge g = l := by

  let := simplyConnected_disk
  let z : disk.Paths := ⟨(0, 0)⟩
  let r : (x : disk.Paths) → (z ⟶ x) := fun x =>
    (⟦PathConnectedSpace.somePath (X := Disk.X) z.1 x.1⟧ : Path.Homotopic.Quotient _ _)
  refine ⟨fun x => l.transport (r x), Holonomy.ext _ _ fun {x y} f => ?_⟩
  have all : Subsingleton (z ⟶ y) :=
    inferInstanceAs (Subsingleton (Path.Homotopic.Quotient (X := Disk.X) z.1 y.1))
  change l.transport (r y) * 1 * _ = _
  rw [all.elim (r y) (r x ≫ f), l.comp, mul_one, mul_inv_cancel_right]

private lemma fixed (x y : LabelledWord h disk.Paths)
    (e : Fin x.w.n ≃ Fin y.w.n)
    (bits : y.w.sign ∘ e = x.w.sign) (loc : y.label ∘ e = x.label)
    (f : CategoryTheory.GroupoidCoefficients.Holonomy disk.Paths → RepHom x.w y.w)
      (h : Holonomy.RegularEquivariant x y f)
    (per : ∀ i j, f (.null _) i j = if j = i ∘ e then 1 else 0)
    (l) :
    f l = f (.null _) := by
  obtain ⟨g, rfl⟩ := disk_gauge l
  have k := (h.natural (.null _) g).trans (exchange x y e bits loc _ per g).symm
  replace k := congrArg (fun A : RepHom x.w y.w => A * x.gaugeMatrix (g⁻¹)) k
  simpa only [Matrix.mul_assoc, ← LabelledWord.gaugeMatrix_mul, mul_inv_cancel,
      LabelledWord.gaugeMatrix_one, Matrix.mul_one]
    using k

end sweep

private lemma identity_reindex {u v : Word h} {x y p q}
    (r : DiskModelReader l D)
    (X : RealizesWord disk u p x) (Y : RealizesWord disk v q y)
    (w : x = y) (e : Fin u.n ≃ Fin v.n) (peq : q ∘ e = p) (i j) :
    r.toStrandRepresentation.matrix X Y (w ▸ (R.emptyBoundaryCategory h _).one x) i j =
      if j = i ∘ e then 1 else 0 := by
  subst y
  exact r.permutation X Y e peq i j

lemma DiskFormula.permute (B : DiskFormula m d r) {L : HolonomyReader D} (H : ReadsComparison m d L)
    (x y : Configuration D disk) (w : x.boundaryLabel = y.boundaryLabel)
      (e : Fin x.word.n ≃ Fin y.word.n)
    (bits : y.word.sign ∘ e = x.word.sign) (loc : y.centers ∘ e = x.centers)
    (peq : centers r y ∘ e = centers r x) (ρ : LocalSystem disk.surface.X) (i j) :
    L.read ρ x y (x.cross y w) i j = if j = i ∘ e then 1 else 0 := by
  have p (i j) : L.read (trivialLocalSystem _) x y (x.cross y w) i j =
      if j = i ∘ e then 1 else 0 := by
    rw [B.zoom H]
    exact identity_reindex r _ _ w e peq i j
  have c : L.read ρ x y (x.cross y w) = L.read (trivialLocalSystem _) x y (x.cross y w) :=
    fixed (strandLabel x) (strandLabel y) e bits
      (funext fun k => congrArg (fun t => (⟨t⟩ : disk.Paths)) (congrFun loc k)) _
      (admissible_to_strandLabel (L.admissible disk_decomposable _ _ (x.cross y w))) p (representation ρ)
  rw [c, p]

private lemma flip_append {V : Type} {m n : ℕ} (a : Fin m → V) (b : Fin n → V) :
    Fin.append b a ∘ finAddFlip = Fin.append a b := by
  funext i
  cases i using Fin.addCases <;> simp

private lemma append_iff {V : Type} {m n : ℕ}
    (a a' : Fin m → V) (b b' : Fin n → V) :
    Fin.append a b = Fin.append a' b' ↔ a = a' ∧ b = b' := by
  constructor
  · intro h
    exact ⟨funext fun i => by simpa using congrFun h (Fin.castAdd n i),
      funext fun j => by simpa using congrFun h (Fin.natAdd m j)⟩
  · rintro ⟨rfl, rfl⟩; rfl

theorem DiskFormula.swap (B : DiskFormula m d r) (e : WordFormula m d) :
    SymmetricOnDisks (reader m d e) := by
  intro p ρ x y w i j k n
  let z := @finAddFlip x.word.n y.word.n
  have peq : centers r (y.join p.switch x) ∘ z = centers r (x.join p y) := by
    rw [centers_join, centers_join]
    exact flip_append ..
  rw [B.permute (reader_readsComparison ..) _ _ w z (flip_append ..) (flip_append ..) peq]
  change (if Fin.append i j = Fin.append k n ∘ finAddFlip then (1 : ℂ) else 0) = _
  rw [flip_append]
  simp only [append_iff]

end Holonomy.PlacementComparison

end

end OAI.Geometry.ExoticSphere
