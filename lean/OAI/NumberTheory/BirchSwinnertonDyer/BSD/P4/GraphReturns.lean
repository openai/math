module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Compare.Package
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fold.Winding
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fold.Endpoint
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Dyad.Fiber
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Complex
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.FoldReturns
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Coeff

/-!
# Changing scalars on coherent returns

We will use the analytic comparison package over the reals and pass to
complex scalars after applying the coherification lemma. Here we show the
returns package crosses with estimates intact. (We glue this to the
shear comparison at the time we do the full archimedean comparison.)
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory BSD.P3.Paired

namespace BSD.P4.Compare
open Depth P3.Vol

variable {C D : Type*} [Category C] [Preadditive C] [Category D] [Preadditive D]

lemma turn_map (F : C ⥤ D) [F.Additive] (x : Pair C ℤ) (i : ℤ) :
    turn (x.map F) i = F.map (turn x i) := by
  change 𝟙 (F.obj (x.R i)) - F.map _ = F.map (𝟙 _ - _)
  rw [Functor.map_sub, F.map_id]

omit [Preadditive C] [Preadditive D] in
private lemma mag (F : C ⥤ D) {A : C} (a : End A) (n : ℕ) :
    F.map (a^n).asHom = ((show End _ from F.map a)^n).asHom :=
  map_pow (F.mapEnd _) a n

variable [CostCat C] [CostCat D] {F : C ⥤ D} [F.Additive]
  (hc : (weightSys.{0} C).Preserves (weightSys D) F id)

namespace Returns

variable {s t : Speed}

lemma Quick.map {I : Type} {X Y : I → PropCat C} {u w : I → ℝ} {f : ∀ i, X i ⟶ Y i}
    (h : Quick X Y s t u w f) :
    Quick (fun i => hc.lift.obj (X i)) (fun i => hc.lift.obj (Y i))
      s t u w (fun i => hc.lift.map (f i)) :=
  let ⟨c, hp, h⟩ := h; ⟨c, hp, h.map hc⟩


variable {X Y : ℤ → PropCat C} {f : ∀ n, X n ⟶ Y n}
  {S : ∀ n, End (X n)} {T : ∀ n, End (Y n)} {L : ∀ n, ℕ → (Y n ⟶ X n)}

lemma Package.map (h : Package X Y s t S T f L) :
    Package (fun i => hc.lift.obj (X i)) (fun i => hc.lift.obj (Y i)) s t
      (fun i => hc.lift.map (S i)) (fun i => hc.lift.map (T i))
      (fun i => hc.lift.map (f i)) (fun i k => hc.lift.map (L i k)) where
  move i := by rw [← Functor.map_comp, ← Functor.map_comp, h.move]
  swiftS := h.swiftS.map hc
  swiftT := h.swiftT.map hc
  swiftf := h.swiftf.map hc
  swiftL k := (h.swiftL k).map hc
  pre := (h.pre.map hc).congr (fun _ => by rw [Functor.map_sub, Functor.map_comp, mag])
  post := (h.post.map hc).congr (fun _ => by rw [Functor.map_sub, Functor.map_comp, mag])
  nextPre := (h.nextPre.map hc).congr (fun _ => by rw [Functor.map_sub, Functor.map_comp])
  nextPost := (h.nextPost.map hc).congr (fun _ => by rw [Functor.map_sub, Functor.map_comp])

end Returns
end BSD.P4.Compare

namespace BSD.P4
open Depth P3.Vol P3.Dyad Fold

variable {P : Probe} [P.Saturated] {𝕜 : Type} [RCLike 𝕜]

namespace Compare.Returns

private lemma finish {x y : Pair (PropCat (Ban ℂ P)) ℤ} {s t : Speed}
    (f : x ⟶ y) (h : ∃ L, Package x.R y.R s t (turn x) (turn y) f.f L)
    (a : Winding x s) (b : Winding y t) :
    ∃ g : a.pair ⟶ b.pair, Folds x.R y.R s t .id f.f g.f ∧ FiberStats g 0 := by
  obtain ⟨_,h⟩ := h
  have hf := h.swiftf.foldable b.sparse
  let g : a.pair ⟶ b.pair := ⟨_, a.wraps.inter b.wraps hf f.comm⟩
  exact ⟨g, hf, h.rect a.sparse b.sparse a.fastPair b.fastPair g hf
    ((Folds.id _ _).sub (a.wraps .p)) ((Folds.id _ _).sub (b.wraps .p))⟩

local notation "ι" => PropCat.complexify P

/-- At strictly separated speeds, the comparison map in the package
folds to a homotopy equivalence of zero fiber torsion. -/
theorem Ticket.comparison
    {x y : Pair (PropCat (Ban ℝ P)) ℤ} {s t : Speed}
    (f : x ⟶ y) (h : Ticket x.R y.R (turn x) (turn y) f.f) (hst : s < t)
    (a : Winding (x.map ι) s) (b : Winding (y.map ι) t) :
    ∃ g : a.pair ⟶ b.pair, Folds _ _ s t .id (Pair.mapHom ι f).f g.f ∧ FiberStats g 0 := by
  obtain ⟨L, e⟩ := h.package hst
  refine finish _ ⟨fun i k => (ι).map (L i k),?_⟩ a b
  rw [funext (turn_map _ _), funext (turn_map _ _)]
  exact e.map (PropCat.complexify_preserves P)

end Compare.Returns

def Fold.Winding.of_fastPair {x : Pair (PropCat (Ban 𝕜 P)) ℤ} {s : Speed}
    (a : Blocks (stacked x.R)) (d : IsDiff a)
    (hx : Sparse x.R) (hw : Wraps s x.blocks a)
    (h : FastPair (.mk _ a d)) :
    Winding x s := ⟨a, hx, hw, h⟩

/-- Winding of the recurrence at zero. -/
def Fold.Swift.winding {Q : Pair (EntCat (Ban 𝕜 P)) ℤ} (h : Swift Ban.rank Q)
    (s : Speed) : Winding (Q.map (EntCat.head _)) s :=
  .of_fastPair (terminal Q s 0).blocks (terminal Q s 0).isDiff h.thin (fun t =>
    (h.folds_head s t).congr (fun _ => (Blocks.map_get ..).symm) (fun _ => rfl))
    (h.fastPair s 0)

lemma Fold.Swift.winding_pair {Q : Pair (EntCat (Ban 𝕜 P)) ℤ} (h : Swift Ban.rank Q)
    {x : Pair (PropCat (Ban 𝕜 P)) ℤ} (hx : Q.map (EntCat.head _) = x)
    (s : Speed) :
    ∃ a : Winding x s, a.pair = terminal Q s 0 := by
  subst x
  exact ⟨h.winding s,rfl⟩

end BSD.P4

end OAI.NumberTheory.BirchSwinnertonDyer
