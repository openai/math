module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.BaseCore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Entrywise

/-!
# Strict coefficient comparisons for scalar diagrams

Relations on arrow matrices only. Handy for expressing level compatibility
of an equivalence in a tower: when levels are strictly related by base
change, `ScalarCore.Eqv.Sent` means precisely heterogeneous equality with
the base-changed equivalence, but needs no cast.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory
namespace BSD
open Log

variable {A R R' R'' : Type*} [Ring R] [Ring R'] [Ring R'']
variable {φ : R →+* R'} {ψ : R' →+* R''}

namespace Log

namespace Entrywise
variable {m n m' n' m'' n'' : Shape}
variable {a : Matrix m n R} {a' : Matrix m' n' R'} {a'' : Matrix m'' n'' R''}

theorem refl (a : Matrix m n R) : Entrywise (RingHom.id R) a a := graph ..

theorem trans_iff (h : Entrywise φ a a') :
    Entrywise ψ a' a'' ↔ Entrywise (ψ.comp φ) a a'' := by
  cases h.row; cases h.col; rw [← h.eq]
  constructor
  · exact fun k => ⟨k.row,k.col,k.heq⟩
  · exact fun k => ⟨k.row,k.col,k.heq⟩

theorem trans (h : Entrywise φ a a') (k : Entrywise ψ a' a'') :
    Entrywise (ψ.comp φ) a a'' :=
  h.trans_iff.mp k

end Entrywise


namespace Raw.Sent
variable {X Y : Raw R} {X' Y' : Raw R'} {X'' Y'' : Raw R''}
variable {f : X ⟶ Y} {f' : X' ⟶ Y'} {f'' : X'' ⟶ Y''}

theorem refl (f : X ⟶ Y) : Sent (RingHom.id R) f f := Entrywise.refl _

theorem trans_iff (h : Sent φ f f') :
    Sent ψ f' f'' ↔ Sent (ψ.comp φ) f f'' :=
  h.matrix.trans_iff

theorem trans (h : Sent φ f f') (k : Sent ψ f' f'') :
    Sent (ψ.comp φ) f f'' :=
  h.trans_iff.mp k

end Raw.Sent
end Log


namespace P2.ScalarCore

variable {L : Plot R} {L' : Plot R'} {L'' : Plot R''}
variable {M : Support A R} {M' : Support A R'} {M'' : Support A R''}
variable {P S : Type*} [AddCommGroup P] [PartialOrder P]
variable [AddCommGroup S] [PartialOrder S] [SeamFlip S] {r : P}
variable {G G' : Layout A P S r}
variable {W V : ScalarCore G L M} {W' V' : ScalarCore G L' M'}
variable {W'' V'' : ScalarCore G L'' M''}
variable (F : PlotHom L L') (s : F.Supported M M')

structure Sent (φ : R →+* R') (W : ScalarCore G L M) (W' : ScalarCore G L' M') :
    Prop where
  map : ∀ {D E} (d : G.Good D) (e : G.Good E) (h : D ≤ E),
    Raw.Sent φ (W.rawMap d e h) (W'.rawMap d e h)

namespace Sent

theorem refl (W : ScalarCore G L M) : Sent (RingHom.id R) W W :=
  ⟨fun _ _ _ => Raw.Sent.refl _⟩

theorem graph (W : ScalarCore G L M) : Sent F.f W (W.baseChange F s) :=
  ⟨fun _ _ _ => Raw.Sent.graph ..⟩

theorem obj (h : Sent φ W W') {D} (d : G.Good D) :
    Raw.Sent φ (𝟙 (W.raw d)) (𝟙 (W'.raw d)) := by
  rw [← W.rawMap_id, ← W'.rawMap_id]
  exact h.map ..

theorem restrict (h : Sent φ W W') (g : G' ≤ G) :
    Sent φ (W.restrict g) (W'.restrict g) :=
  ⟨fun d e => h.map (g.good d) (g.good e)⟩

theorem trans_iff (h : Sent φ W W') :
    Sent ψ W' W'' ↔ Sent (ψ.comp φ) W W'' :=
  ⟨fun k => ⟨fun d e p => (h.map d e p).trans (k.map ..)⟩,
   fun k => ⟨fun d e p => (h.map d e p).trans_iff.mpr (k.map ..)⟩⟩

theorem trans (h : Sent φ W W') (k : Sent ψ W' W'') :
    Sent (ψ.comp φ) W W'' := h.trans_iff.mp k

end Sent

namespace Eqv

/-- Level compatibility of two equivalences: their raw components are
compatible as coefficient matrices. Source/target compatibility can be
assumed independently. -/
structure Sent (φ : R →+* R') (e : Eqv W V) (e' : Eqv W' V') : Prop where
  app : ∀ {D} (d : G.Good D), Raw.Sent φ (e.rawApp d) (e'.rawApp d)

namespace Sent
variable {e : Eqv W V} {e' : Eqv W' V'} {e'' : Eqv W'' V''}

theorem refl (e : Eqv W V) : Sent (RingHom.id R) e e :=
  ⟨fun _ => Raw.Sent.refl _⟩

theorem graph (e : Eqv W V) : Sent F.f e (e.baseChange F s) :=
  ⟨fun _ => Raw.Sent.graph ..⟩

theorem restrict (h : Sent φ e e') (g : G' ≤ G) :
    Sent φ (e.restrict g) (e'.restrict g) :=
  ⟨fun d => h.app (g.good d)⟩

theorem trans_iff (h : Sent φ e e') :
    Sent ψ e' e'' ↔ Sent (ψ.comp φ) e e'' :=
  ⟨fun k => ⟨fun d => (h.app d).trans (k.app d)⟩,
   fun k => ⟨fun d => (h.app d).trans_iff.mpr (k.app d)⟩⟩

theorem trans (h : Sent φ e e') (k : Sent ψ e' e'') :
    Sent (ψ.comp φ) e e'' := h.trans_iff.mp k

theorem id (h : ScalarCore.Sent φ W W') :
    Sent φ (Eqv.refl W) (Eqv.refl W') :=
  ⟨fun d => h.obj d⟩

theorem comp {U : ScalarCore G L M} {U' : ScalarCore G L' M'}
    {f : Eqv V U} {f' : Eqv V' U'}
    (h : Sent φ e e') (k : Sent φ f f') :
    Sent φ (e.trans f) (e'.trans f') :=
  ⟨fun d => (h.app d).comp (k.app d)⟩

theorem symm (h : Sent φ e e') (w : ScalarCore.Sent φ W W') (v : ScalarCore.Sent φ V V') :
    Sent φ e.symm e'.symm :=
  ⟨fun d => Raw.Sent.inv_sent (w.obj d) (v.obj d) (h.app d)⟩

theorem unique {f' : Eqv W' V'} (h : Sent φ e e') (k : Sent φ e f') : e' = f' :=
  Eqv.ext (fun _ d => (h.app d).unique (k.app d) rfl)

theorem iff_heq (w : W.baseChange F s = W') (v : V.baseChange F s = V') :
    Sent F.f e e' ↔ e.baseChange F s ≍ e' := by
  cases w; cases v
  constructor
  · exact fun h => heq_of_eq ((graph F s e).unique h)
  · rintro h; cases h; exact graph ..

end Sent
end Eqv

end P2.ScalarCore
end BSD

end OAI.NumberTheory.BirchSwinnertonDyer
