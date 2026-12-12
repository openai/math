import OAI.CategoryTheory.DG.SegalKernel.Coefficients

/-!
Coends at each string give composition of kernel families. The pairings induce associators and
unitors.
-/

/-! Pair pairwise kernels. -/

namespace OAI.CategoryTheory.DG.SegalKernel

noncomputable section

set_option backward.isDefEq.respectTransparency false

open VertexString KernelPairings
open _root_.CategoryTheory hiding Arrow
open Category MonoidalCategory

variable {V W : Type} {loose : Bool} {j : V → W}
  {A : AlgebraDiagram V DG.DGCat} {B : AlgebraDiagram W DG.DGCat}
  {X Y Z : ModuleDiagram A loose} {X' Y' Z' : ModuleDiagram B loose}

namespace Composition

section

variable {S : AlgebraDiagram V TotalRep} {T : AlgebraDiagram W TotalRep}
  {s : EndPairingFamily S} {t : EndPairingFamily T}
  {P Q : ModuleDiagram S loose}

def RespectsPairings (s : EndPairingFamily S) (P Q : ModuleDiagram S loose)
    (R : VertexString V → TotalRep)
    (map : ∀ {x y}, VertexString.ActiveMap loose x y → (R x ⟶ R y))
    (peel : ∀ {x l r}, CutAt x l r → (R x ⟶ S.obj l ⊗ R r))
    (d : ∀ x, PairingFamily (P.obj x) (Q.obj x) (R x)) : Prop :=
  (∀ {x y} (f : VertexString.ActiveMap loose x y),
    (d x).Intertwines (d y) (P.map f) (Q.map f) (map f)) ∧
  (∀ {x l r} (p : CutAt x l r),
    (d x).Intertwines ((s l).box (d r)) (P.split p) (Q.split p) (peel p))

lemma RespectsPairings.law
    {R : VertexString V → TotalRep}
    {map : ∀ {x y}, VertexString.ActiveMap loose x y → (R x ⟶ R y)}
    {peel : ∀ {x l r}, CutAt x l r → (R x ⟶ S.obj l ⊗ R r)}
    {d : ∀ x, PairingFamily (P.obj x) (Q.obj x) (R x)}
    (m : RespectsPairings s P Q R map peel d) (gen : ∀ x, (d x).Presents)
    (fits : CompatibleDiagram S s)
    (b : ModuleDiagram.Law S.base (fun x => (R x).base) (fun f => (map f).base)
        (fun p => (peel p).base)) :
    ModuleDiagram.Law S R map peel where
  map_id x :=
    (m.1 (.id x)).eq (PairingFamily.intertwines_id _) (gen x)
      (P.law.map_id x) (Q.law.map_id x) (b.map_id x)
  map_comp f g :=
    (m.1 (f.comp g)).eq ((m.1 f).comp (m.1 g)) (gen _)
      (P.law.map_comp f g) (Q.law.map_comp f g) (b.map_comp f g)
  nat {_ _ _ _ _ _ p q f g h} e :=
    ((m.1 f).comp (m.2 q)).eq ((m.2 p).comp ((fits.1 g).box (m.1 h))) (gen _)
      (P.law.nat e) (Q.law.nat e) (b.nat e)
  coassoc p q r t :=
    ((m.2 p).comp (((fits.2.1 q).right _).comp (PairingFamily.intertwines_assoc _ _ _))).eq
      ((m.2 r).comp ((m.2 t).left _)) (gen _)
      (P.law.coassoc p q r t) (Q.law.coassoc p q r t) (b.coassoc p q r t)

  start x :=
    ((m.2 (.start x)).comp ((fits.2.2 _).right _)).eq (PairingFamily.intertwines_insert _) (gen x)
      (P.law.start x) (Q.law.start x) (b.start x)

abbrev RespectsTotalPairings (s : EndPairingFamily S) (P Q R : ModuleDiagram S loose) :=
  RespectsPairings s P Q R.obj R.map R.split

lemma RespectsPairings.form {R : VertexString V → TotalRep}
    {map : ∀ {x y}, VertexString.ActiveMap loose x y → (R x ⟶ R y)}
    {peel : ∀ {x l r}, CutAt x l r → (R x ⟶ S.obj l ⊗ R r)}
    {d : ∀ x, PairingFamily (P.obj x) (Q.obj x) (R x)}
    (m : RespectsPairings s P Q R map peel d) (b : ModuleDiagram.Law S R map peel) :
    RespectsTotalPairings s P Q ⟨R, map, peel, b⟩ d := m

lemma maps_aux
    {R : ModuleDiagram S loose} {P' Q' R' : ModuleDiagram T loose} {a : AlgebraDiagram.Map j S T}
    {d : ∀ x, PairingFamily (P.obj x) (Q.obj x) (R.obj x)}
    {d' : ∀ x, PairingFamily (P'.obj x) (Q'.obj x) (R'.obj x)}
    (m : RespectsTotalPairings s P Q R d) (m' : RespectsTotalPairings t P' Q' R' d')
    (gen : ∀ x, (d x).Presents) (c : PreservesPairings a s t)
    (u : ModuleDiagram.Map a P P') (v : ModuleDiagram.Map a Q Q')
    {w : ∀ x, R.obj x ⟶ R'.obj (x.relabel j)}
    (fit : ∀ x, (d x).Intertwines (d' (x.relabel j)) (u.app x) (v.app x) (w x))
    (bn : ∀ {x y} (f : VertexString.ActiveMap loose x y),
      (R.map f).base ≫ (w y).base = (w x).base ≫ (R'.map (f.relabel j)).base)
    (bp : ∀ {x l r} (p : CutAt x l r),
      (w x).base ≫ (R'.split (p.relabel j)).base =
        (R.split p).base ≫ ((a.app l).base ⊗ₘ (w r).base)) :
    ModuleDiagram.Maps a R R' w where
  nat f :=
    ((m.1 f).comp (fit _)).eq ((fit _).comp (m'.1 (f.relabel j))) (gen _)
      (u.maps.nat f) (v.maps.nat f) (bn f)
  split p :=
    ((fit _).comp (m'.2 (p.relabel j))).eq ((m.2 p).comp ((c _).box (fit _))) (gen _)
      (u.maps.split p) (v.maps.split p) (bp p)

end

open KernelPairings.BalancedPairing

variable {K : AlgebraRep (EnvelopingDiagram A)} {L : AlgebraRep (EnvelopingDiagram B)}

def totalFamily (P : KernelFamily K X Y) : ModuleDiagram K.total loose where
  obj x := total (kernelAt P x)
  map f := totalOver ((familyData P).mapOverHom f)
  split p := totalSplit ((familyData P).split p)
  law := law P

variable {h : AlgebraDiagram.Map j (EnvelopingDiagram A) (EnvelopingDiagram B)}

section
variable {P : KernelFamily K X Y} {P' : KernelFamily L X' Y'}
  {c : AlgebraRep.Map h K L} {u : ModuleDiagram.Map h (ProductDiagram X Y) (ProductDiagram X' Y')}

abbrev ComponentsOver (u : ModuleDiagram.Map h (ProductDiagram X Y) (ProductDiagram X' Y'))
    (P : KernelFamily K X Y) (P' : KernelFamily L X' Y') :=
  ∀ x, P.obj x ⟶ DGModule.restrict (u.app x) (P'.obj (x.relabel j))

def totalComponent (φ : ComponentsOver u P P') (x : VertexString V) :
    (totalFamily P).obj x ⟶ (totalFamily P').obj (x.relabel j) :=
  ⟨u.app x, φ x⟩

def totalMap (w : ModuleRep.Map c u P P') :
    ModuleDiagram.Map c.total (totalFamily P) (totalFamily P') where
  app := totalComponent w.app
  maps := w.maps

def ofTotalMap (φ : ComponentsOver u P P') (m : ModuleDiagram.Maps c.total (totalFamily P)
      (totalFamily P') (totalComponent φ)) :
    ModuleRep.Map c u P P' where
  app := φ
  maps := m

end

/-! ## Pairings on kernels -/

abbrev Kernels (X Y : ModuleDiagram A loose) :=
  ∀ x, Kernel (X.obj x) (Y.obj x)

abbrev Pairings (P : KernelFamily K X Y) (Q : KernelFamily K Y Z) (R : Kernels X Z) :=
  ∀ x, BalancedPairing (kernelAt P x) (kernelAt Q x) (R x)

variable {C : KernelMonad A} {D : KernelMonad B}

def CompatiblePairing (C : KernelMonad A) (P : KernelFamily C.coeffDiagram X Y)
    (Q : KernelFamily C.coeffDiagram Y Z)
    {R : Kernels X Z} (d : FamilyData C.coeffDiagram X Z R) (s : Pairings P Q R) : Prop :=
  (∀ {x y} (f : VertexString.ActiveMap loose x y),
    (s x).Intertwines (s y) (mapOverHom P f) (mapOverHom Q f) (d.mapOverHom f)) ∧
  (∀ {x l r} (p : CutAt x l r),
    (s x).SplitCompatible (C.multiplication l) (s r) (split P p) (split Q p) (d.split p))

section

variable {P : KernelFamily C.coeffDiagram X Y} {Q : KernelFamily C.coeffDiagram Y Z}
  {R : Kernels X Z} {d : FamilyData C.coeffDiagram X Z R} {s : Pairings P Q R}

lemma CompatiblePairing.total_respectsPairings (pc : CompatiblePairing C P Q d s) :
    RespectsPairings (mulPairings C.multiplication) (totalFamily P) (totalFamily Q)
      (fun x => total (R x)) (fun f => totalOver (d.mapOverHom f))
      (fun p => totalSplit (d.split p)) (fun x => (s x).pairingFamily) :=
  ⟨fun f => (pc.1 f).over, fun p => (pc.2 p).total_commutes⟩

lemma CompatiblePairing.law (pc : CompatiblePairing C P Q d s) (gen : ∀ x, (s x).JointlyEpic) :
    d.Law :=
  pc.total_respectsPairings.law (fun x => (gen x).pairingFamily) C.fits (ProductDiagram X Z).law

end

abbrev Pairing (C : KernelMonad A) (P : KernelFamily C.coeffDiagram X Y)
    (Q : KernelFamily C.coeffDiagram Y Z)
    (R : KernelFamily C.coeffDiagram X Z) (s : Pairings P Q (kernelAt R)) :=
  CompatiblePairing C P Q (familyData R) s

section

variable {P : KernelFamily C.coeffDiagram X Y} {Q : KernelFamily C.coeffDiagram Y Z}
  {R : KernelFamily C.coeffDiagram X Z}
  {P' : KernelFamily D.coeffDiagram X' Y'} {Q' : KernelFamily D.coeffDiagram Y' Z'}
    {R' : KernelFamily D.coeffDiagram X' Z'}
  {s : Pairings P Q (kernelAt R)} {t : Pairings P' Q' (kernelAt R')}

lemma Pairing.total_respectsPairings (pc : Pairing C P Q R s) :
    RespectsTotalPairings (mulPairings C.multiplication) (totalFamily P) (totalFamily Q)
      (totalFamily R) (fun x => (s x).pairingFamily) :=
  (CompatiblePairing.total_respectsPairings pc).form (law R)

variable {c : AlgebraRep.Map h C.coeffDiagram D.coeffDiagram}
  {u : ModuleDiagram.Map h (ProductDiagram X Y) (ProductDiagram X' Y')}
  {v : ModuleDiagram.Map h (ProductDiagram Y Z) (ProductDiagram Y' Z')}

/-- Recognize a map across. -/
def ofComponents
    (pc : Pairing C P Q R s) (gen : ∀ x, (s x).JointlyEpic)
    (pc' : Pairing D P' Q' R' t)
    (g : PreservesMultiplication C D c)
    (φ : ModuleRep.Map c u P P') (ψ : ModuleRep.Map c v Q Q')
    (w : ModuleDiagram.Map h (ProductDiagram X Z) (ProductDiagram X' Z'))
    (θ : ComponentsOver w R R')
    (fits : ∀ x, (s x).pairingFamily.Intertwines (t (x.relabel j)).pairingFamily
      ((totalMap φ).app x) ((totalMap ψ).app x) (totalComponent θ x)) :
    ModuleRep.Map c w R R' :=
  ofTotalMap θ (maps_aux pc.total_respectsPairings pc'.total_respectsPairings
      (fun x => (gen x).pairingFamily)
    g (totalMap φ) (totalMap ψ) fits w.maps.nat w.maps.split)

end

lemma CompatiblePairing.produces
    {P : KernelFamily C.coeffDiagram X Y} {Q : KernelFamily C.coeffDiagram Y Z}
    {R : Kernels X Z} {d : FamilyData C.coeffDiagram X Z R} {s : Pairings P Q R}
    (pc : CompatiblePairing C P Q d s) (valid : d.Law) :
    Pairing C P Q (d.toFamily valid) s :=
  pc

/-! ## Horizontal composition -/

def compositeFamily (P : KernelFamily K X Y) (Q : KernelFamily K Y Z) : Kernels X Z :=
  fun x => Kernel.compose (kernelAt P x) (kernelAt Q x)

def canonicalPairings (P : KernelFamily K X Y) (Q : KernelFamily K Y Z) :
    Pairings P Q (compositeFamily P Q) :=
  fun x => universal (kernelAt P x) (kernelAt Q x)

lemma present (P : KernelFamily K X Y) (Q : KernelFamily K Y Z) (x) :
    (canonicalPairings P Q x).JointlyEpic :=
  BalancedPairing.jointlyEpic (kernelAt P x) (kernelAt Q x)

variable (C)
variable (P : KernelFamily C.coeffDiagram X Y) (Q : KernelFamily C.coeffDiagram Y Z)

def compositionData : FamilyData C.coeffDiagram X Z (compositeFamily P Q) :=
  ⟨fun f => KernelMapOver.compose (G := Y.map f) (mapOverHom P f) (mapOverHom Q f),
   fun {_ l r} p => combineSplit (C.multiplication l) (canonicalPairings P Q r) (split P p) (split Q p)⟩

lemma compatiblePairing : CompatiblePairing C P Q (compositionData C P Q) (canonicalPairings P Q) :=
  ⟨fun f => intertwines_compose (mapOverHom P f) (mapOverHom Q f),
   fun {_ l r} p => intertwines_combineSplit (C.multiplication l) (canonicalPairings P Q r) (split P p) (split Q p)⟩

lemma lawCompositionData : (compositionData C P Q).Law :=
  (compatiblePairing C P Q).law (present P Q)

def compose : KernelFamily C.coeffDiagram X Z :=
  (compositionData C P Q).toFamily (lawCompositionData C P Q)

lemma pairing : Pairing C P Q (compose C P Q) (canonicalPairings P Q) :=
  (compatiblePairing C P Q).produces (lawCompositionData C P Q)

end Composition

end

end OAI.CategoryTheory.DG.SegalKernel

namespace OAI.CategoryTheory.DG.SegalKernel

noncomputable section

set_option backward.isDefEq.respectTransparency false

open VertexString KernelPairings
open _root_.CategoryTheory hiding Arrow
open Category MonoidalCategory

variable {V W : Type} {loose : Bool} {j : V → W}
  {A : AlgebraDiagram V DG.DGCat} {B : AlgebraDiagram W DG.DGCat}
  {X Y Z : ModuleDiagram A loose} {X' Y' Z' : ModuleDiagram B loose}

namespace Composition

open KernelPairings.BalancedPairing

variable {C D : KernelMonad A} {K L : AlgebraRep (EnvelopingDiagram A)}

abbrev FiberMaps (P : KernelFamily K X Y) (P' : KernelFamily L X Y) :=
  ∀ x, kernelAt P x ⟶ kernelAt P' x

abbrev Along (c : K ⟶ L) (P : KernelFamily K X Y) (P' : KernelFamily L X Y) :=
  ModuleRep.Map c (ProductDiagram X Y).refl P P'

abbrev fiberMaps {P : KernelFamily K X Y} {P' : KernelFamily L X Y} {c : K ⟶ L}
    (φ : Along c P P') : FiberMaps P P' :=
  φ.app

section

variable {P : KernelFamily C.coeffDiagram X Y} {Q : KernelFamily C.coeffDiagram Y Z}
  {P' : KernelFamily D.coeffDiagram X Y} {Q' : KernelFamily D.coeffDiagram Y Z}
    {R' : KernelFamily D.coeffDiagram X Z}
  {t : Pairings P' Q' (kernelAt R')} {c : C.coeffDiagram ⟶ D.coeffDiagram}

def along
    (pc' : Pairing D P' Q' R' t)
    (g : PreservesMultiplication C D c)
    (φ : Along c P P') (ψ : Along c Q Q')
    (θ : FiberMaps (compose C P Q) R')
    (fits : ∀ x, (canonicalPairings P Q x).pairingFamily.Intertwines (t x).pairingFamily
      (fiberMap (fiberMaps φ x)) (fiberMap (fiberMaps ψ x)) (fiberMap (θ x))) :
    Along c (compose C P Q) R' :=
  ofComponents (pairing C P Q) (present P Q) pc' g φ ψ _ θ fits

end

/-! ## Horizontal mapping -/

lemma fits_map {A B C : DG.DGCat} {P P' : Kernel A B} {Q Q' : Kernel B C}
    (u : P ⟶ P') (v : Q ⟶ Q') :
    (universal P Q).pairingFamily.Intertwines (universal P' Q').pairingFamily
      (fiberMap u) (fiberMap v) (fiberMap (Kernel.map u v)) :=
  BalancedPairing.intertwines_map fun a b c => Kernel.send_map u v a b c

def mapAlong {P : KernelFamily C.coeffDiagram X Y} {Q : KernelFamily C.coeffDiagram Y Z}
    {P' : KernelFamily D.coeffDiagram X Y} {Q' : KernelFamily D.coeffDiagram Y Z}
      {c : C.coeffDiagram ⟶ D.coeffDiagram}
    (g : PreservesMultiplication C D c) (φ : Along c P P') (ψ : Along c Q Q') :
    Along c (compose C P Q) (compose D P' Q') :=
  along (pairing D P' Q') g φ ψ
    (fun x => Kernel.map (fiberMaps φ x) (fiberMaps ψ x))
    (fun x => fits_map (fiberMaps φ x) (fiberMaps ψ x))

def map (C : KernelMonad A) {P P' : KernelFamily C.coeffDiagram X Y}
    {Q Q' : KernelFamily C.coeffDiagram Y Z}
    (φ : P ⟶ P') (ψ : Q ⟶ Q') :
    compose C P Q ⟶ compose C P' Q' :=
  mapAlong (preservesMultiplication_refl C) φ ψ

/-! ## Unitors -/

section

open DGModule.compose (leftUnitor rightUnitor)

variable (C) (P : KernelFamily C.coeffDiagram X Y)

def pairingsL : Pairings (C.unit X) P (kernelAt P) :=
  fun x => unitL (kernelAt P x)

def pairingsR : Pairings P (C.unit Y) (kernelAt P) :=
  fun x => unitR (kernelAt P x)

lemma pairingL : Composition.Pairing C (C.unit X) P P (pairingsL C P) :=
  ⟨fun f => ((C.unitKernel X).mapOverHom f).left (mapOverHom P f),
   fun p => (C.unital _).splitCompatible_left ((C.unitKernel X).splitCompatible p) (split P p)⟩

lemma pairingR : Composition.Pairing C P (C.unit Y) P (pairingsR C P) :=
  ⟨fun f => ((C.unitKernel Y).mapOverHom f).right (mapOverHom P f),
   fun p => (C.unital _).splitCompatible_right ((C.unitKernel Y).splitCompatible p) (split P p)⟩

def left : compose C (C.unit X) P ⟶ P :=
  along (pairingL C P) (preservesMultiplication_refl C) (C.unit X).refl P.refl
    (fun x => (leftUnitor (kernelAt P x)).hom)
    (fun x => intertwines_unitL (kernelAt P x))

def right : compose C P (C.unit Y) ⟶ P :=
  along (pairingR C P) (preservesMultiplication_refl C) P.refl (C.unit Y).refl
    (fun x => (rightUnitor (kernelAt P x)).hom)
    (fun x => intertwines_unitR (kernelAt P x))

instance : IsIso (Composition.left C P) :=
  (ModuleRep.isIso_iff _).mpr fun x => (leftUnitor (kernelAt P x)).isIso_hom

instance : IsIso (Composition.right C P) :=
  (ModuleRep.isIso_iff _).mpr fun x => (rightUnitor (kernelAt P x)).isIso_hom

end

/-! ## Associativity -/

lemma ofComponentSquares {S : AlgebraDiagram V TotalRep} {P Q : ModuleDiagram S loose}
    (a : ∀ x, P.obj x ⟶ Q.obj x)
    (m : ∀ {x y} (f : VertexString.ActiveMap loose x y), P.map f ≫ a y = a x ≫ Q.map f)
    (e : ∀ {x l r} (p : CutAt x l r), a x ≫ Q.split p = P.split p ≫ (𝟙 _ ⊗ₘ a r)) :
    ModuleDiagram.Maps S.refl P Q a :=
  ⟨m, e⟩

def bySquare {P Q : KernelFamily K X Y} (α : FiberMaps P Q)
    (a : ∀ {x y} (f : VertexString.ActiveMap loose x y),
      Commutes (mapOverHom P f) (mapOverHom Q f) (α x) (α y))
    (b : ∀ {x l r} (p : CutAt x l r),
      SplitSquare ((familyData P).split p) ((familyData Q).split p) (α x) (α r)) :
    P ⟶ Q :=
  ofTotalMap α (ofComponentSquares (P := totalFamily P) (Q := totalFamily Q)
      (fun x => fiberMap (α x))
    (fun f => (a f).total_commutes) (fun p => (b p).total_commutes))

variable {T : ModuleDiagram A loose}

def ofAssoc
    {P : KernelFamily C.coeffDiagram X Y} {Q : KernelFamily C.coeffDiagram Y Z}
      {R : KernelFamily C.coeffDiagram Z T}
    {L : KernelFamily C.coeffDiagram X Z} {M : KernelFamily C.coeffDiagram Y T}
    {U V' : KernelFamily C.coeffDiagram X T}
    {d : Pairings P Q (kernelAt L)} {e : Pairings L R (kernelAt U)}
    {i : Pairings Q R (kernelAt M)} {k : Pairings P M (kernelAt V')}
    (s : Pairing C P Q L d) (t : Pairing C L R U e)
    (u : Pairing C Q R M i) (v : Pairing C P M V' k)
    (α : FiberMaps U V')
    (turn : ∀ x, AssocOver (d x) (e x) (i x) (k x) (α x))
    (ps : ∀ x, (d x).JointlyEpic)
    (pt : ∀ x, (e x).JointlyEpic) :
    U ⟶ V' :=
  bySquare α
    (fun f => (turn _).assoc_total (turn _) (ps _) (pt _) (s.1 f) (t.1 f) (u.1 f) (v.1 f))
    (fun p => (turn _).splitCompatible (turn _) (assocOver_unital (C.unital _)) (ps _) (pt _)
      (s.2 p) (t.2 p) (u.2 p) (v.2 p))

open DGModule.compose (associator)

variable (C) (P : KernelFamily C.coeffDiagram X Y) (Q : KernelFamily C.coeffDiagram Y Z)
  (R : KernelFamily C.coeffDiagram Z T)

def assoc : compose C (compose C P Q) R ⟶ compose C P (compose C Q R) :=
  ofAssoc (pairing C P Q) (pairing C _ R) (pairing C Q R) (pairing C P _)
    (fun x => (associator (kernelAt P x) (kernelAt Q x) (kernelAt R x)).hom)
    (fun x => assocOver (kernelAt P x) (kernelAt Q x) (kernelAt R x))
    (present _ _) (present _ _)

instance : IsIso (assoc C P Q R) :=
  (ModuleRep.isIso_iff _).mpr fun x =>
    (associator (kernelAt P x) (kernelAt Q x) (kernelAt R x)).isIso_hom

end Composition

variable {K : AlgebraRep (EnvelopingDiagram A)}

abbrev component {P Q : KernelFamily K X Y} (f : P ⟶ Q) (x : VertexString V) :
    kernelAt P x ⟶ kernelAt Q x := f.component x

lemma extComponent {P Q : KernelFamily K X Y} {f g : P ⟶ Q}
    (e : ∀ x, SegalKernel.component f x = SegalKernel.component g x) :
    f = g :=
  ModuleRep.Map.ext (funext e)

namespace KernelMonad

open BicategoryData
open _root_.OAI.CategoryTheory.DG.SegalKernel.Composition

variable (C : KernelMonad A)

private lemma componentPentagon {P₁ P₂ P₃ P₄ P₅ : KernelFamily K X Y}
    (f : P₁ ⟶ P₂) (g : P₂ ⟶ P₃) (h : P₃ ⟶ P₅) (i : P₁ ⟶ P₄) (j : P₄ ⟶ P₅)
    (e : ∀ x, SegalKernel.component f x ≫ SegalKernel.component g x ≫ SegalKernel.component h x =
        SegalKernel.component i x ≫ SegalKernel.component j x) :
    f ≫ g ≫ h = i ≫ j :=
  extComponent e

private lemma underivedPentagon {T U : ModuleDiagram A loose} (P : KernelFamily C.coeffDiagram X Y)
    (Q : KernelFamily C.coeffDiagram Y Z) (R : KernelFamily C.coeffDiagram Z T)
      (S : KernelFamily C.coeffDiagram T U) :
    Composition.map C (Composition.assoc C P Q R) (𝟙 S) ≫
      Composition.assoc C P (compose C Q R) S ≫ Composition.map C (𝟙 P)
        (Composition.assoc C Q R S) =
      Composition.assoc C (compose C P Q) R S ≫ Composition.assoc C P Q (compose C R S) := by
  refine componentPentagon _ _ _ _ _ fun x => ?_
  exact Kernel.bicategory.pentagon (kernelAt P x) (kernelAt Q x) (kernelAt R x) (kernelAt S x)

abbrev underived (loose : Bool := true) : BicategoryData (ModuleDiagram A loose) where
  hom := KernelFamily C.coeffDiagram
  unit := C.unit
  compose := compose C
  map := map C
  map_id P Q :=
    extComponent fun x => Kernel.bicategory.map_id (kernelAt P x) (kernelAt Q x)
  map_comp a a' b b' :=
    extComponent fun x => Kernel.bicategory.map_comp (SegalKernel.component a x) (SegalKernel.component a' x) (SegalKernel.component b x) (SegalKernel.component b' x)
  assoc P Q R := asIso (Composition.assoc C P Q R)
  left P := asIso (Composition.left C P)
  right P := asIso (Composition.right C P)
  assoc_naturality a b c :=
    extComponent fun x => Kernel.bicategory.assoc_naturality (SegalKernel.component a x) (SegalKernel.component b x) (SegalKernel.component c x)
  left_naturality a := extComponent fun x => Kernel.bicategory.left_naturality (SegalKernel.component a x)
  right_naturality a := extComponent fun x => Kernel.bicategory.right_naturality (SegalKernel.component a x)
  pentagon := underivedPentagon C
  triangle P Q := extComponent fun x => Kernel.bicategory.triangle (kernelAt P x) (kernelAt Q x)

end KernelMonad

end

end OAI.CategoryTheory.DG.SegalKernel
