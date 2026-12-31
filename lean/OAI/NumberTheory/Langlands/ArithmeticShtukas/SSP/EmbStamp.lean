module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP.Printer

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP

/-!
## Graph stamps and color action
-/

open scoped Ac

section
variable {A : Ac.{0}} [Tensor A] {S T : Store.{0}}
    (W : Stock A S) {V : Stock A T} {X Y : A}

def stamp (f : W.arr X Y) : W.sys.pred (bip X Y) := W.F.graphSb f

abbrev shift (n : S.Move) (p : W.sys.pred X) := (W.ctrl.storage X).move n p

theorem stamp_inj : Function.Injective (stamp W (X := X) (Y := Y)) :=
  fun _ _ h => W.F.graphSb_le_graphSb.mp (le_of_eq h)

theorem stamp_shift (n : S.Move) (f : W.arr X Y) :
    shift W n (stamp W f) = stamp W (W.stored.move n f) :=
  W.ctrl.move_graph n f

theorem stamp_supports (r : S.Region) (f : W.arr X Y) :
    W.ctrl.Supports r (stamp W f) ↔ W.stored.Supports r f :=
  W.ctrl.supports_graph_iff r f

variable {W}

theorem stamp_emb (e : W.port.Emb V.port) (f : W.arr X Y) :
    e (stamp W f) = stamp V ((Stock.Fuse.ofEmb e).map f) :=
  Porthole.Emb.graph e f

theorem move_emb (e : W.port.Emb V.port) (m n)
    (h : ∀ {X} (k : W.sys.pred X), shift V n (e k) = e (shift W m k))
    (f : W.arr X Y) :
    V.stored.move n ((Stock.Fuse.ofEmb e).map f) =
      (Stock.Fuse.ofEmb e).map (W.stored.move m f) := by
  apply stamp_inj
  rw [← stamp_shift,← stamp_emb,h,stamp_shift,stamp_emb]

end

namespace Paint
open WireSys LatticeModifications.Pins Probability.Langlands.Amal
open scoped Ac
variable {A B : Ac.{0}} [Tensor A] [Abel A] [Measured A] [TensorMeasured A]
    [Tensor B] [Abel B] [Measured B] [TensorMeasured B]
    {S : Store.{0}} {W : Stock A S} {C : ChartBook S} {K : PackOn C A}
    {G : (ofCategory A).Amplifier K W.sys}
    {Λ : Type} {x : Tuple Λ B}
    {j : TFun A B} (b : Banner j x G)
    {X Y : A}

abbrev add := Stock.Fuse.ofEmb b.emb

abbrev perm (σ) := Stock.Fuse.ofEmb (b.perm σ)

theorem add_move (n m) (f : W.arr X Y) :
    b.Z.stored.move (n,m) ((add b).map f) = (add b).map (W.stored.move m f) :=
  move_emb b.emb _ _ (fun _ => b.emb_move _ _ _) f

theorem perm_fix (σ) (f : W.arr X Y) :
    (perm b σ).map ((add b).map f) = (add b).map f := by
  apply stamp_inj
  unfold perm add
  rw [←stamp_emb,←stamp_emb,b.fix]

theorem perm_one (f : b.Z.arr X Y) : (perm b 1).map f = f := by
  apply stamp_inj; unfold perm; rw [← stamp_emb,b.perm_one]

theorem perm_mul (σ τ) (f : b.Z.arr X Y) :
    (perm b (σ * τ)).map f = (perm b σ).map ((perm b τ).map f) := by
  apply stamp_inj; unfold perm; rw [←stamp_emb,←stamp_emb,←stamp_emb,b.perm_mul]

theorem perm_move (σ r m) (f : b.Z.arr X Y) :
    b.Z.stored.move (.serial r,m) ((perm b σ).map f) =
      (perm b σ).map (b.Z.stored.move (.serial r,m) f) :=
  move_emb _ _ _ (fun _ => (b.perm_move σ r m _).symm) f

theorem fixed (σ m) (l : Λ) :
    b.Z.stored.move (1,m) ((perm b σ).map (b.z l)) = (perm b σ).map (b.z l) := by
  obtain ⟨a,h⟩ := b.slot σ
  refine (h l).fix (Store.tandem_agree.mpr ⟨.refl,fun t ht => ?_⟩)
  have ht' : t = ⊥ := le_bot_iff.mp ht
  rw [ht',Store.act_bot,Store.act_bot]

theorem commute (σ l) (f : W.arr X Y) :
    b.Z.A.Commute ((perm b σ).map (b.z l)) ((add b).map f) := by
  obtain ⟨a,h⟩ := b.slot σ
  have k : b.Z.stored.Supports (⊥,⊤) ((add b).map f) := by
    rintro ⟨n,m⟩ ⟨r,s⟩ h
    rw [add_move,add_move]
    exact congrArg _ (W.stored.supports_top f (Store.tandem_agree.mp h).2)
  exact (h l).commute k (Store.td_disjoint.mpr ⟨disjoint_bot_right,disjoint_bot_left⟩)

end Paint
end OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP
