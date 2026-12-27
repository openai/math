module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CoreSent
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ScalarProduct

/-!
# Changing coefficients in the scalar product laws
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory
namespace BSD
open Log

variable {A R R' R'' : Type*} [Ring R] [Ring R'] [Ring R'']
variable {φ : R →+* R'} {ψ : R' →+* R''}

namespace Log.RawOver.Sent

variable {S T U V W Z : Subring R} {S' T' U' V' W' Z' : Subring R'}
variable {X : RawOver S} {Y : RawOver T}
variable {X' : RawOver S'} {Y' : RawOver T'}

variable (K : Kronecker (ctrl S) (ctrl T) (ctrl U))
variable (K' : Kronecker (ctrl S') (ctrl T') (ctrl U'))

theorem braid (L : Kronecker (ctrl T) (ctrl S) (ctrl U))
    (L' : Kronecker (ctrl T') (ctrl S') (ctrl U'))
    (hx : Sent φ (𝟙 X) (𝟙 X')) (hy : Sent φ (𝟙 Y) (𝟙 Y')) :
    Sent φ (K.braid L X Y).hom (K'.braid L' X' Y').hom := by
  have e {a b a' b' : Shape} (i : a = a') (j : b = b') :
      Equiv.prodComm a b ≍ Equiv.prodComm a' b' := by cases i; cases j; rfl
  exact relabel (kron_obj K K' hx hy) (kron_obj L L' hy hx) _ _
    (e hx.raw.matrix.row hy.raw.matrix.row)


theorem assoc {D : RawOver V} {D' : RawOver V'}
    (L : Kronecker (ctrl U) (ctrl V) (ctrl Z))
    (L' : Kronecker (ctrl U') (ctrl V') (ctrl Z'))
    (M : Kronecker (ctrl T) (ctrl V) (ctrl W))
    (M' : Kronecker (ctrl T') (ctrl V') (ctrl W'))
    (N : Kronecker (ctrl S) (ctrl W) (ctrl Z))
    (N' : Kronecker (ctrl S') (ctrl W') (ctrl Z'))
    (hx : Sent φ (𝟙 X) (𝟙 X')) (hy : Sent φ (𝟙 Y) (𝟙 Y'))
    (hd : Sent φ (𝟙 D) (𝟙 D')) :
    Sent φ (K.assoc L M N X Y D).hom (K'.assoc L' M' N' X' Y' D').hom := by
  have e {a b c a' b' c' : Shape} (i : a = a') (j : b = b') (k : c = c') :
      Equiv.prodAssoc a b c ≍ Equiv.prodAssoc a' b' c' := by cases i; cases j; cases k; rfl
  exact relabel (kron_obj L L' (kron_obj K K' hx hy) hd) (kron_obj N N' hx (kron_obj M M' hy hd))
    _ _ (e hx.raw.matrix.row hy.raw.matrix.row hd.raw.matrix.row)

theorem reindex_obj (r : Reindex (ctrl S) (fun i => i) (ctrl U))
    (r' : Reindex (ctrl S') (fun i => i) (ctrl U'))
    (hx : Sent φ (𝟙 X) (𝟙 X')) :
    Sent φ (𝟙 (r.functor.obj X)) (𝟙 (r'.functor.obj X')) := hx

theorem runit (r : Reindex (ctrl S) (fun i => i) (ctrl U))
    (r' : Reindex (ctrl S') (fun i => i) (ctrl U'))
    (hx : Sent φ (𝟙 X) (𝟙 X')) :
    Sent φ (K.runit r X).hom (K'.runit r' X').hom := by
  have e {a a' : Shape} (i : a = a') :
      Equiv.prodPUnit.{0,0} a ≍ Equiv.prodPUnit.{0,0} a' := by cases i; rfl
  exact relabel (kron_obj K K' hx (one ..)) (reindex_obj r r' hx) _ _ (e hx.raw.matrix.row)

theorem lunit (r : Reindex (ctrl T) (fun i => i) (ctrl U))
    (r' : Reindex (ctrl T') (fun i => i) (ctrl U'))
    (hy : Sent φ (𝟙 Y) (𝟙 Y')) :
    Sent φ (K.lunit r Y).hom (K'.lunit r' Y').hom := by
  have e {a a' : Shape} (i : a = a') :
      Equiv.punitProd.{0,0} a ≍ Equiv.punitProd.{0,0} a' := by cases i; rfl
  exact relabel (kron_obj K K' (one ..) hy) (reindex_obj r r' hy) _ _ (e hy.raw.matrix.row)

end Log.RawOver.Sent

namespace P2
variable {L : Plot R} {L' : Plot R'} {L'' : Plot R''}
variable {M : Support A R} {M' : Support A R'} {M'' : Support A R''}
variable {P S : Type*} [AddCommGroup P] [PartialOrder P]
variable [AddCommGroup S] [PartialOrder S] [SeamFlip S] {r : P}
variable {G G' : Layout A P S r}
variable {D E F : Twist A P S} {s t z : Set A}

namespace ScalarCore.Sent
variable {W : ScalarCore G L M} {W' : ScalarCore G L' M'} (p : Sent φ W W')
include p

theorem here (d : G.On s D) :
    RawOver.Sent φ (𝟙 (W.here d)) (𝟙 (W'.here d)) :=
  p.obj d.good

theorem hereMap (d : G.On s D) (e : G.On s E) (h : D ≤ E) :
    RawOver.Sent φ (W.hereMap d e h) (W'.hereMap d e h) :=
  p.map d.good e.good h

theorem source (d : G.Good D) (e : G.Good E) (hd : Disjoint (D.live r) (E.live r)) :
    Raw.Sent φ (𝟙 (W.source d e hd)) (𝟙 (W'.source d e hd)) :=
  (RawOver.Sent.kron_obj (M.kron (.union hd)) (M'.kron (.union hd))
    (p.here (G.on_self d)) (p.here (G.on_self e))).raw

end ScalarCore.Sent

theorem sent_standard (φ : R →+* R') (m : Shape) :
    Raw.Sent φ (𝟙 (standard R m)) (𝟙 (standard R' m)) :=
  Entrywise.one ..

namespace ScalarOps

/-- Strict change of coefficients on all operations. -/
structure Sent (φ : R →+* R') (W : ScalarOps G L M) (W' : ScalarOps G L' M') : Prop
    extends ScalarCore.Sent φ W.toScalarCore W'.toScalarCore where
  mul : ∀ {D E F} (d : G.Good D) (e : G.Good E) hd (f : G.Good F) h,
    Raw.Sent φ (W.rawMul d e hd f h) (W'.rawMul d e hd f h)
  unit : ∀ {D} (d : G.Good D) h, Raw.Sent φ (W.rawUnit d h) (W'.rawUnit d h)

namespace Sent

variable {W : ScalarOps G L M} {W' : ScalarOps G L' M'} {W'' : ScalarOps G L'' M''}

theorem refl (W : ScalarOps G L M) : Sent (RingHom.id R) W W :=
  ⟨.refl _, fun _ _ _ _ _ => Raw.Sent.refl _, fun _ _ => Raw.Sent.refl _⟩

variable (p : Sent φ W W')
include p

theorem hereMul (x : Forked s t z) (d : G.On s D) (e : G.On t E) (f : G.On z F) (h) :
    RawOver.Sent φ (W.hereMul x d e f h) (W'.hereMul x d e f h) :=
  p.mul d.good e.good (d.disjoint e x) f.good h

theorem hereUnit (d : G.On s D) (h) :
    RawOver.Sent φ (W.hereUnit d h) (W'.hereUnit d h) :=
  p.unit d.good h

theorem restrict (g : G' ≤ G) : Sent φ (W.restrict g) (W'.restrict g) :=
  ⟨p.toSent.restrict g, fun _ _ _ _ _ => p.mul .., fun _ _ => p.unit ..⟩

theorem trans_iff : Sent ψ W' W'' ↔ Sent (ψ.comp φ) W W'' :=
  ⟨fun q => ⟨p.toSent.trans q.toSent,
     fun d e hd f h => (p.mul d e hd f h).trans (q.mul ..),
     fun d h => (p.unit d h).trans (q.unit ..)⟩,
   fun q => ⟨p.toSent.trans_iff.mpr q.toSent,
     fun d e hd f h => (p.mul d e hd f h).trans_iff.mpr (q.mul ..),
     fun d h => (p.unit d h).trans_iff.mpr (q.unit ..)⟩⟩

theorem trans (q : Sent ψ W' W'') : Sent (ψ.comp φ) W W'' := p.trans_iff.mp q


open RawOver.Sent

theorem laws (w : W.Laws) : W'.Laws where
  mul_nat x _ _ _ _ _ _ d e f d' e' f' h k i j l :=
    ((kron (M.kron x) (M'.kron x) (p.hereMap d d' i) (p.hereMap e e' j)).comp
      (p.hereMul x d' e' f' k)).unique
      ((p.hereMul x d e f h).comp (p.hereMap f f' l)) (w.mul_nat ..)
  unit_nat d d' h i :=
    ((p.hereUnit d h).comp (p.hereMap d d' i)).unique (p.hereUnit d' _) (w.unit_nat ..)
  comm x _ _ _ d e f h k :=
    ((braid (M.kron x) (M'.kron x) (M.kron x.symm) (M'.kron x.symm)
      (p.here d) (p.here e)).comp (p.hereMul x.symm e d f k)).unique
      (p.hereMul x d e f h) (w.comm ..)
  left x _ _ _ d e f h i j :=
    ((kron (M.kron x) (M'.kron x) (p.hereUnit d i) (p.here e)).comp (p.hereMul x d e f h)).unique
      ((lunit (M.kron x) (M'.kron x) (M.enlarge x.right) (M'.enlarge x.right) (p.here e)).comp
        (p.hereMap (e.enlarge x.right) f j))
      (w.left ..)
  right x _ _ _ d e f h i j :=
    ((kron (M.kron x) (M'.kron x) (p.here d) (p.hereUnit e i)).comp (p.hereMul x d e f h)).unique
      ((runit (M.kron x) (M'.kron x) (M.enlarge x.left) (M'.enlarge x.left) (p.here d)).comp
        (p.hereMap (d.enlarge x.left) f j))
      (w.right ..)
  assoc x y x' y' _ _ _ _ _ _ d e f b c g h k h' k' :=
    ((kron (M.kron y) (M'.kron y) (p.hereMul x d e b h) (p.here f)).comp
      (p.hereMul y b f g k)).unique
      ((assoc (M.kron x) (M'.kron x) (M.kron y) (M'.kron y)
         (M.kron x') (M'.kron x') (M.kron y') (M'.kron y')
         (p.here d) (p.here e) (p.here f)).comp
       ((kron (M.kron y') (M'.kron y') (p.here d) (p.hereMul x' e f c h')).comp
         (p.hereMul y' d c g k')))
      (w.assoc ..)

end Sent

variable (W : ScalarOps G L M) (H : PlotHom L L') (p : H.Supported M M')

/-- Change of coefficients on a scalar system with operations. -/
@[instance_reducible]
def baseChange : ScalarOps G L' M' where
  toScalarCore := W.toScalarCore.baseChange H p
  rawMul d e hd _ f h :=
    let q := ScalarCore.Sent.graph H p W.toScalarCore
    (q.source d e hd).castMap (q.obj f) (W.rawMul d e hd f h)
  rawUnit d h :=
    (sent_standard H.f 1).castMap ((ScalarCore.Sent.graph H p W.toScalarCore).obj d) (W.rawUnit d h)
  rawMul_over x _ _ _ d e f h :=
    (Raw.Sent.ofCastMap ..).over (p _) (W.rawMul_over x d e f h)
  rawUnit_over d h :=
    (Raw.Sent.ofCastMap ..).over (p _) (W.rawUnit_over d h)

theorem baseChange_core :
    (W.baseChange H p).toScalarCore = W.toScalarCore.baseChange H p := rfl

theorem baseChange_id : W.baseChange _ (PlotHom.supported_id _ _) = W := rfl

theorem baseChange_trans (J : PlotHom L' L'') (q : J.Supported M' M'') :
    (W.baseChange H p).baseChange J q = W.baseChange (H.trans J) (p.trans q) := rfl

theorem baseChange_restrict (g : G' ≤ G) :
    (W.restrict g).baseChange H p = (W.baseChange H p).restrict g := rfl

theorem Sent.graph (W : ScalarOps G L M) : Sent H.f W (W.baseChange H p) :=
  ⟨.graph .., fun d e hd f h => Entrywise.graph _ (W.rawMul d e hd f h).matrix,
   fun d h => Entrywise.graph _ (W.rawUnit d h).matrix⟩

theorem Laws.baseChange {W : ScalarOps G L M} (l : W.Laws) :
    (W.baseChange H p).Laws := (Sent.graph H p W).laws l

end ScalarOps
end P2
end BSD

end OAI.NumberTheory.BirchSwinnertonDyer
