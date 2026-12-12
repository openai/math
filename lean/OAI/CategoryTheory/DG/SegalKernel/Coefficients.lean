import OAI.CategoryTheory.DG.CartesianDerivedMaps
import OAI.CategoryTheory.DG.KernelPairings.Balanced

/-!
A kernel monad supplies coefficients for the splitting maps. Pulling back diagonal kernels changes
the coefficient diagram.
-/

/-! `KernelFamily` kernels on `ModuleDiagram` pairs. -/

namespace OAI.CategoryTheory.DG.SegalKernel

noncomputable section

set_option backward.isDefEq.respectTransparency false

open VertexString KernelPairings
open _root_.CategoryTheory hiding Arrow
open Category MonoidalCategory

variable {V W : Type} {loose : Bool} {j : V → W}
  {A : AlgebraDiagram V DG.DGCat} {B : AlgebraDiagram W DG.DGCat}
  {X Y Z : ModuleDiagram A loose} {X' Y' Z' : ModuleDiagram B loose}

abbrev EnvelopingDiagram (A : AlgebraDiagram V DG.DGCat) := A.tensor A.op

abbrev ProductDiagram (X Y : ModuleDiagram A loose) := X.tensor Y.op

abbrev KernelFamily (K : AlgebraRep (EnvelopingDiagram A)) (X Y : ModuleDiagram A loose) :=
  ModuleRep K (ProductDiagram X Y)

variable {K : AlgebraRep (EnvelopingDiagram A)} {L : AlgebraRep (EnvelopingDiagram B)}
  {x y l r : VertexString V}

abbrev coeffKernel (K : AlgebraRep (EnvelopingDiagram A)) (x : VertexString V) :
    Kernel (A.obj x) (A.obj x) :=
  K.obj x

abbrev kernelAt (P : KernelFamily K X Y) (x : VertexString V) : Kernel (X.obj x) (Y.obj x) :=
  P.obj x

def mapOverHom (P : KernelFamily K X Y) (f : VertexString.ActiveMap loose x y) :
    Over (X.map f) (Y.map f) (kernelAt P x) (kernelAt P y) :=
  ⟨P.map f⟩

def split (P : KernelFamily K X Y) (p : CutAt x l r) :
    Split (X.split p) (Y.split p) (kernelAt P x) (coeffKernel K l) (kernelAt P r) :=
  P.split p

def coeffDiagramSplit (K : AlgebraRep (EnvelopingDiagram A)) (p : CutAt x l r) :
    Split (A.split p) (A.split p) (coeffKernel K x) (coeffKernel K l) (coeffKernel K r) :=
  K.split p

open KernelPairings.BalancedPairing

/-- Operations on a family of kernels. -/
def FamilyData (K : AlgebraRep (EnvelopingDiagram A)) (X Y : ModuleDiagram A loose)
    (P : ∀ x : VertexString V, Kernel (X.obj x) (Y.obj x)) :=
  (∀ {x y} (f : VertexString.ActiveMap loose x y), Over (X.map f) (Y.map f) (P x) (P y)) ×
  (∀ {x l r} (p : CutAt x l r), Split (X.split p) (Y.split p) (P x) (coeffKernel K l) (P r))

def familyData (P : KernelFamily K X Y) : FamilyData K X Y (kernelAt P) :=
  ⟨mapOverHom P, split P⟩

section
variable {P : ∀ x : VertexString V, Kernel (X.obj x) (Y.obj x)} (D : FamilyData K X Y P)

def FamilyData.mapOverHom (f : VertexString.ActiveMap loose x y) :
    Over (X.map f) (Y.map f) (P x) (P y) := D.1 f

def FamilyData.split (p : CutAt x l r) :
    Split (X.split p) (Y.split p) (P x) (coeffKernel K l) (P r) := D.2 p

def FamilyData.Law : Prop :=
  ModuleDiagram.Law K.total (fun x => total (P x))
    (fun f => totalOver (D.mapOverHom f))
    (fun p => totalSplit (D.split p))

def FamilyData.toFamily (h : D.Law) : KernelFamily K X Y where
  obj := P
  map f := (D.mapOverHom f).hom
  split := D.split
  law := h

end

lemma law (P : KernelFamily K X Y) : (familyData P).Law := P.law

abbrev diagonalFamily (X : ModuleDiagram A loose) (x : VertexString V) := Kernel.diagonal (X.obj x)

def FamilyData.Marked {X : ModuleDiagram A loose} (D : FamilyData K X X (diagonalFamily X))
    (h : D.Law)
    (η : A.diagonal ⟶ K) : Prop :=
  ModuleDiagram.Maps η.total X.diagonal.total (D.toFamily h).total (fun _ => 𝟙 _)

def UnitKernel (η : A.diagonal ⟶ K) (X : ModuleDiagram A loose) :=
  { d : { D : FamilyData K X X (diagonalFamily X) // D.Law } // d.1.Marked d.2 η }

def diagUnitKernel (X : ModuleDiagram A loose) : UnitKernel (𝟙 _) X :=
  ⟨⟨familyData X.diagonal, law X.diagonal⟩, X.diagonal.refl.maps⟩

def changeCoeffUnitKernel (η : A.diagonal ⟶ K) (X : ModuleDiagram A loose) : UnitKernel η X :=
  ⟨⟨familyData (X.diagonal.changeCoeff η), law (X.diagonal.changeCoeff η)⟩,
      (X.diagonal.changeCoeffMap η).maps⟩

section

variable {η : A.diagonal ⟶ K} (t : UnitKernel η X)

def UnitKernel.kernel : KernelFamily K X X :=
  t.1.1.toFamily t.1.2

lemma UnitKernel.mark :
    ModuleDiagram.Maps η.total X.diagonal.total t.kernel.total (fun _ => 𝟙 _) := t.2

def UnitKernel.arrow : ModuleRep.Map η (ProductDiagram X X).refl X.diagonal t.kernel :=
  ⟨fun _ => 𝟙 _, t.mark⟩

open RepLift

lemma UnitKernel.opFib : t.arrow.Cocartesian :=
  fun _ => Cocartesian.ofIso (𝟙 _)

lemma UnitKernel.mapOverHom (f : VertexString.ActiveMap loose x y) :
    OnHom (mapOverHom t.kernel f) := by
  have e : X.diagonal.total.map f = totalOver (SegalKernel.mapOverHom t.kernel f) :=
    (comp_id _).symm.trans ((t.mark.nat f).trans (id_comp _))
  have hg {P Q : TotalRep} {u v : P ⟶ Q} (h : u = v) (i) : HEq (fiber u i) (fiber v i) := by
    cases h; rfl
  intro a b
  exact eq_of_heq (hg e.symm (a, b))

private lemma splitCompatible_aux {A B C : DG.DGCat} {M : Kernel B B} {F : A ⟶ B ⊗ C}
    {η : Kernel.diagonal B ⟶ M}
    (v : Split F F (Kernel.diagonal A) M (Kernel.diagonal C))
    (e : totalSplit v = totalSplit (F := F) (G := F) (P₁ := Kernel.diagonal B)
      (P₂ := Kernel.diagonal C) (TotalKernel.diagSplitHom F) ≫ (fiberMap η ⊗ₘ 𝟙 _)) :
    IsUnitSplit η v := by
  intro a b
  have hg {P Q : TotalRep} {u v : P ⟶ Q} (h : u = v) (i) : HEq (fiber u i) (fiber v i) := by
    cases h; rfl
  exact eq_of_heq (hg e (a, b))

lemma UnitKernel.split_total (p : CutAt x l r) :
    t.kernel.total.split p =
      X.diagonal.total.split p ≫ (η.total.app l ⊗ₘ 𝟙 _) :=
  (id_comp (t.kernel.total.split p)).symm.trans (t.mark.split p)

lemma UnitKernel.splitCompatible (p : CutAt x l r) :
    IsUnitSplit (η.component l) (split t.kernel p) :=
  splitCompatible_aux (split t.kernel p) (t.split_total p)

end

/-! ## Caps -/

def CompatibleDiagram (S : AlgebraDiagram V TotalRep) (s : ∀ x, PairingFamily (S.obj x) (S.obj x)
      (S.obj x)) :
    Prop :=
  (∀ {x y} (f : VertexString.ActiveMap false x y),
    (s x).Intertwines (s y) (S.map f) (S.map f) (S.map f)) ∧
  (∀ {x l r} (p : CutAt x l r),
    (s x).Intertwines ((s l).box (s r)) (S.split p) (S.split p) (S.split p)) ∧
  (∀ v, (s (one v)).Intertwines PairingFamily.trivial (S.unit v) (S.unit v) (S.unit v))

def Multiplication (K : AlgebraRep (EnvelopingDiagram A)) :=
  ∀ x : VertexString V, BalancedPairing (coeffKernel K x) (coeffKernel K x) (coeffKernel K x)

def CompatibleMul (s : Multiplication K) : Prop :=
  CompatibleDiagram K.total (fun x => (s x).pairingFamily)

def CompatibleMultiplication (η : A.diagonal ⟶ K) :=
  { s : Multiplication K // (∀ x, Unital (s x) (η.component x)) ∧ CompatibleMul s }

def UnitFamily (η : A.diagonal ⟶ K) := ∀ {d : Bool} (R : ModuleDiagram A d), UnitKernel η R

def KernelMonad (A : AlgebraDiagram V DG.DGCat) :=
  Σ K : AlgebraRep (EnvelopingDiagram A), Σ η : A.diagonal ⟶ K, CompatibleMultiplication η ×
    UnitFamily η

namespace KernelMonad
variable (c : KernelMonad A)

def coeffDiagram : AlgebraRep (EnvelopingDiagram A) := c.1

def η : A.diagonal ⟶ c.coeffDiagram := c.2.1

def multiplication : Multiplication c.coeffDiagram := c.2.2.1.1

lemma unital (x : VertexString V) : Unital (c.multiplication x) (c.η.component x) := c.2.2.1.2.1 x

lemma fits : CompatibleMul c.multiplication := c.2.2.1.2.2

def unitKernel : UnitFamily c.η := c.2.2.2

end KernelMonad

/-! ## Diagonal cap -/

section

variable {A B C : DG.DGCat}

private lemma diagonal_mapOverHom (F : A ⟶ B) :
    (BalancedPairing.diagonal A).pairingFamily.Intertwines
      (BalancedPairing.diagonal B).pairingFamily
      (TotalRep.diagonal.map F) (TotalRep.diagonal.map F) (TotalRep.diagonal.map F) :=
  BalancedPairing.intertwines fun a b c =>
    ⟨_, (BalancedPairing.diagonal B).entry (F.obj a) (F.obj b) (F.obj c), intertwines_mul F a b c⟩

private lemma diagonal_split (F : A ⟶ B ⊗ C) :
    let f := TotalRep.diagFormula.splitMap F
    (BalancedPairing.diagonal A).pairingFamily.Intertwines
      ((BalancedPairing.diagonal B).pairingFamily.box (BalancedPairing.diagonal C).pairingFamily) f
      f f := by
  refine BalancedPairing.intertwines fun a b c => ⟨mul (B ⊗ C) (F.obj a) (F.obj b) (F.obj c), ?_,
    intertwines_mul F a b c⟩
  exact ⟨_, _, (BalancedPairing.diagonal B).entry (F.obj a).1 (F.obj b).1 (F.obj c).1,
    (BalancedPairing.diagonal C).entry (F.obj a).2 (F.obj b).2 (F.obj c).2, mul_tensor ..⟩

private lemma diagonal_unit (F : A ⟶ 𝟙_ DG.DGCat) :
    let f := TotalRep.diagFormula.unitMap F
    (BalancedPairing.diagonal A).pairingFamily.Intertwines PairingFamily.trivial f f f :=
  BalancedPairing.intertwines fun a b c =>
    ⟨mul (𝟙_ DG.DGCat) () () (), mul_scalar, intertwines_mul F a b c⟩

end

def standardMulFamily (A : AlgebraDiagram V DG.DGCat) : Multiplication A.diagonal :=
  fun x => BalancedPairing.diagonal (A.obj x)

lemma fitsStandard (A : AlgebraDiagram V DG.DGCat) : CompatibleMul (standardMulFamily A) :=
  ⟨fun f => diagonal_mapOverHom (A.map f), fun p => diagonal_split (A.split p),
    fun v => diagonal_unit (A.unit v)⟩

/-- Diagonal cap. -/
def diagonalMonad (A : AlgebraDiagram V DG.DGCat) : KernelMonad A :=
  ⟨A.diagonal, 𝟙 _, ⟨standardMulFamily A, fun _ => unital_diag _, fitsStandard A⟩, diagUnitKernel⟩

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

abbrev EndPairings (S : TotalRep) := PairingFamily S S S

abbrev EndPairingFamily (S : AlgebraDiagram V TotalRep) := ∀ x, EndPairings (S.obj x)

def mulPairings {K : AlgebraRep (EnvelopingDiagram A)} (s : Multiplication K) :
    EndPairingFamily K.total :=
  fun x => (s x).pairingFamily

def PreservesPairings {A : AlgebraDiagram V TotalRep} {B : AlgebraDiagram W TotalRep}
    (a : AlgebraDiagram.Map j A B) (s : EndPairingFamily A) (t : EndPairingFamily B) : Prop :=
  ∀ x, (s x).Intertwines (t (x.relabel j)) (a.app x) (a.app x) (a.app x)

def PreservesMultiplication (C : KernelMonad A) (D : KernelMonad B)
    {h : AlgebraDiagram.Map j (EnvelopingDiagram A) (EnvelopingDiagram B)}
    (c : AlgebraRep.Map h C.coeffDiagram D.coeffDiagram) : Prop :=
  PreservesPairings c.total (mulPairings C.multiplication) (mulPairings D.multiplication)

lemma preservesMultiplication_refl (C : KernelMonad A) :
    PreservesMultiplication C C C.coeffDiagram.refl :=
  fun _ => PairingFamily.intertwines_id _

namespace PullbackMonad

/-! ## Reflection of compatibility -/

section

variable {S T U : TotalRep}

def TransportsPairings (s : EndPairings S) (t : EndPairings T) (f : S ⟶ T) : Prop :=
  ∀ x y z a, s.holds x y z a → ∃ b, t.holds (mapObj f x) (mapObj f y) (mapObj f z) b

def FiberwiseIso (f : S ⟶ T) : Prop :=
  ∀ x, IsIso (fiber f x)

lemma FiberwiseIso.box {X : TotalRep} {f : S ⟶ T} {g : U ⟶ X}
    (h : FiberwiseIso f) (k : FiberwiseIso g) : FiberwiseIso (f ⊗ₘ g) := by
  rintro ⟨x, y⟩
  have := h x
  have := k y
  exact inferInstanceAs (IsIso (fiber f x ⊗ₘ fiber g y))

lemma TransportsPairings.cancel {s : EndPairings S} {t : EndPairings T} {u : EndPairings U}
    {f : S ⟶ T}
    (r : TransportsPairings s t f) {g : T ⟶ U}
    (q : t.Intertwines u g g g) (k : FiberwiseIso g)
    (p : s.Intertwines u (f ≫ g) (f ≫ g) (f ≫ g)) :
    s.Intertwines t f f f := by
  intro x y z a ha
  obtain ⟨b, hb⟩ := r x y z a ha
  exact ⟨b, hb, q.cancel p ha hb (k _)⟩

end

section

variable {S : AlgebraDiagram V TotalRep} {T : AlgebraDiagram W TotalRep}

def CompatiblePairings (s : EndPairingFamily S) : Prop :=
  (∀ {x y} (f : VertexString.ActiveMap false x y),
    TransportsPairings (s x) (s y) (S.map f)) ∧
  (∀ {x l r} (p : CutAt x l r),
    TransportsPairings (s x) ((s l).box (s r)) (S.split p))

lemma reflect {s : EndPairingFamily S} {t : EndPairingFamily T} {a : AlgebraDiagram.Map j S T}
    (r : CompatiblePairings s) (fits : CompatibleDiagram T t) (c : PreservesPairings a s t)
    (k : ∀ x, FiberwiseIso (a.app x)) :
    CompatibleDiagram S s := by
  refine ⟨fun {x y} f => (r.1 f).cancel (c y) (k y) ?_,
    fun {x l d} p => (r.2 p).cancel ((c l).box (c d)) ((k l).box (k d)) ?_,
    fun v => ?_⟩
  · rw [a.maps.nat]
    exact (c x).comp (fits.1 _)
  · rw [← a.maps.split]
    exact (c x).comp (fits.2.1 _)
  · rw [← a.maps.unit]
    exact (c _).comp (fits.2.2 (j v))

end

lemma compatiblePairings {K : AlgebraRep (EnvelopingDiagram A)} (s : Multiplication K) :
    CompatiblePairings (mulPairings s) := by
  constructor
  · rintro u v f i j k g ⟨a, b, c⟩
    exact ⟨_, (s v).entry ((A.map f).obj a) ((A.map f).obj b) ((A.map f).obj c)⟩
  · rintro x l r p i j k g ⟨a, b, c⟩
    exact ⟨_, BalancedPairing.entry_along (coeffDiagramSplit K p) (coeffDiagramSplit K p)
        (coeffDiagramSplit K p)
      (s l) (s r) a b c⟩

/-! ## Compressed diagonal -/

variable (a : AlgebraDiagram.Map j A B)

abbrev enveloping := a.tensor a.op

abbrev restrictedDiagram : AlgebraRep (EnvelopingDiagram A) :=
  B.diagonal.res (enveloping a)

def mulFamily : Multiplication (restrictedDiagram a) :=
  fun x => monadPairing (a.app x)

abbrev inc := B.diagonal.resMap (enveloping a)

lemma fiberwiseIso_inc (x : VertexString V) : FiberwiseIso ((inc a).total.app x) :=
  fun _ => show IsIso (𝟙 _) by infer_instance

section

variable {A B : DG.DGCat} (F : A ⟶ B)

private lemma pullback_compatible :
    let f := BalancedPairing.totalOver (KernelPairings.resMap F F (Kernel.diagonal B))
    (monadPairing F).pairingFamily.Intertwines (BalancedPairing.diagonal B).pairingFamily f f f :=
  BalancedPairing.intertwines fun a b c =>
    ⟨_, (BalancedPairing.diagonal B).entry (F.obj a) (F.obj b) (F.obj c),
      FiberPairing.intertwines_id _⟩

private lemma etaFits :
    let f := BalancedPairing.fiberMap (P₂ := KernelPairings.restrict F F (Kernel.diagonal B))
      (TotalKernel.diagHom F)
    (BalancedPairing.diagonal A).pairingFamily.Intertwines (monadPairing F).pairingFamily f f f :=
  BalancedPairing.intertwines fun a b c =>
    ⟨_, (monadPairing F).entry a b c, intertwines_mul F a b c⟩

end

lemma preservesPairings_inc :
    PreservesPairings (inc a).total (mulPairings (mulFamily a))
      (mulPairings (standardMulFamily B)) :=
  fun x => pullback_compatible (a.app x)

lemma fits : CompatibleMul (mulFamily a) :=
  reflect (compatiblePairings (mulFamily a)) (fitsStandard B) (preservesPairings_inc a)
    (fiberwiseIso_inc a)

abbrev diagUnit : A.diagonal ⟶ restrictedDiagram a := a.diagonal.verticalMap

lemma preservesPairings_diagUnit :
    PreservesPairings (diagUnit a).total (mulPairings (standardMulFamily A))
      (mulPairings (mulFamily a)) :=
  fun x => etaFits (a.app x)

lemma unital (x : VertexString V) : Unital (mulFamily a x) ((diagUnit a).component x) :=
  unital_monadPairing (a.app x) (TotalKernel.diagHom (a.app x)) (fun _ _ => rfl)

end PullbackMonad

variable (a : AlgebraDiagram.Map j A B)

open PullbackMonad

def inducedMonad : KernelMonad A :=
  ⟨restrictedDiagram a, diagUnit a, ⟨PullbackMonad.mulFamily a, unital a, fits a⟩,
      changeCoeffUnitKernel (diagUnit a)⟩

lemma preservesMultiplication_inc :
    PreservesMultiplication (inducedMonad a) (diagonalMonad B) (inc a) :=
  preservesPairings_inc a

lemma preservesMultiplication_short :
    PreservesMultiplication (diagonalMonad A) (inducedMonad a) (diagUnit a) :=
  preservesPairings_diagUnit a

variable {a}

abbrev KernelMonad.unit (C : KernelMonad A) (X : ModuleDiagram A loose) :
    KernelFamily C.coeffDiagram X X :=
  (C.unitKernel X).kernel

def MonadMap (C : KernelMonad A) (D : KernelMonad B) (a : AlgebraDiagram.Map j A B)
    {h : AlgebraDiagram.Map j (EnvelopingDiagram A) (EnvelopingDiagram B)}
    (c : AlgebraRep.Map h C.coeffDiagram D.coeffDiagram) : Prop :=
  c.Cartesian ∧
  PreservesMultiplication C D c ∧
  (∀ x, (enveloping a).app x = h.app x) ∧
  (∀ x, C.η.total.app x ≫ c.total.app x = (a.diagonal.comp D.η).total.app x)

lemma monadMapInc (a : AlgebraDiagram.Map j A B) :
    MonadMap (inducedMonad a) (diagonalMonad B) a (inc a) :=
  ⟨B.diagonal.resCartesian _, preservesMultiplication_inc a, fun _ => rfl, fun _ => rfl⟩

lemma monadMapId (C : KernelMonad A) : MonadMap C C A.refl C.coeffDiagram.refl := by
  refine ⟨C.coeffDiagram.cartesian_refl, preservesMultiplication_refl C,
      fun _ => id_tensorHom_id _ _, fun x => ?_⟩
  change C.η.total.app x ≫ 𝟙 _ = A.refl.diagonal.total.app x ≫ C.η.total.app x
  rw [A.diagonal_refl x]
  exact (comp_id _).trans (id_comp _).symm

namespace MonadMap

variable {C : KernelMonad A} {D : KernelMonad B}
  {h : AlgebraDiagram.Map j (EnvelopingDiagram A) (EnvelopingDiagram B)}
  {c : AlgebraRep.Map h C.coeffDiagram D.coeffDiagram}

variable (g : MonadMap C D a c)

def productMap (u : ModuleDiagram.Map a X X') (v : ModuleDiagram.Map a Y Y') :
    ModuleDiagram.Map h (ProductDiagram X Y) (ProductDiagram X' Y') :=
  (u.tensor v.op).adapt g.2.2.1

include g
lemma fib : c.Cartesian := g.1

lemma preservesMultiplication : PreservesMultiplication C D c := g.2.1

def unitMapOver (u : ModuleDiagram.Map a X X') :
    ModuleRep.Map c (g.productMap u u) (C.unit X) (D.unit X') :=
  (C.unitKernel X).opFib.test c (g.productMap u u)
    (u.diagonal.comp (D.unitKernel X').arrow) g.2.2.2
    (fun x => TotalKernel.diagHom (u.app x))
    (fun _ => rfl)

end MonadMap

end

end OAI.CategoryTheory.DG.SegalKernel
