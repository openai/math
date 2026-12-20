module

public import OAI.NumberTheory.BSD.C07.Local.Assembly.Socket
public import OAI.NumberTheory.BSD.C07.Pair.Plus.Act

/-!
# Showing the sides via Coupled
-/

-- Local workaround to avoid costly instance searches over Kalg.
attribute [-instance] IntermediateField.instModuleSubtypeMem
  IntermediateField.instSMulSubtypeMem Subsemiring.instModuleSubtypeMem

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C07.Local

open RankCircuits.EC (Geo)

open ShaFiniteness Stage Obj Sheet OrderDual
open RankCircuits EC
open scoped Quaternion

variable {S : ArithSys} {E : Geo} {p : goodPrimes E}
variable {ω : ((S.goodEnv E).place p).Eval}
variable [RFClosed] {κ : Type} [Finite κ]

namespace Veil

variable (v : Veil κ) (D : Kit S E ⊤ κ) (m : Axis)

abbrev pair := (v.studio m).pair D
abbrev wt (q w : ℚ) := (v.pair D m).wt (v.fill q) (singleW w)
abbrev track (f : Addr → ℚ) (a : Addr) := v.wt D m (a ay) (f a)

theorem fit {q w : ℚ} (hp : 0 < q ∧ 0 < w) :
    (v.pair D m).Fit (v.fill q) (singleW w) :=
  ⟨v.valid_view.fit_fill (fun _ => hp.1), fun _ => hp.2⟩

theorem wt_eq (q w : ℚ) :
    v.wt D m q w = ay.w q + m.w w := by
  rw [wt, Coupled.wt, diagW_singleton]
  change (View.one ..).wt (v.fill q) + m.w w = _
  rw [View.wt_one, fill_i]

theorem zaxis : (v.pair D m).zaxis () = m := by
  exact Finset.mem_singleton.mp ((v.pair D m).z ()).2

theorem valid {K} (h : D.Valid K) (hm : Port m) :
    (v.pair D m).Valid := (v.valid_studio hm).pair h

theorem window {g : Grid E} {f} (h : Deck g m f) :
    Window g {ay,m} (v.track D m f) := by
  rw [show v.track D m f = fun a => ay.w (a ay) + m.w (f a) from funext fun _ => v.wt_eq ..]
  exact pair_window h.port.ne h.scope h.diff

end Veil

namespace Beacon

abbrev y0 : ({ay} : Scope) := ⟨ay,by simp⟩

variable (b : Beacon S E p ω)
variable {D : Kit S E ⊤ κ} {v : Veil κ} {m : Axis}

variable [AmbientAPI] [LexRedAPI]

abbrev reduced (b : Beacon S E p ω) (D : Kit S E ⊤ κ) (v : Veil κ) (m : Axis) :=
  (v.pair D m).F.red b.pt

variable (ok : (v.pair D m).Valid)

def tune (ok : (v.pair D m).Valid) {q w} (hp : 0 < q ∧ 0 < w) :
    (b.reduced D v m).eval (v.wt D m q w) ≅ₒ b.pit D v q w :=
  (ok.splitAt b.pt (v.fit D m hp)).trans (b.socket D v q w)

variable [CoupledActAPI]

theorem tune_y {q w q' w'} (hp : 0 < q ∧ 0 < w) (hp' : 0 < q' ∧ 0 < w')
    (e : w = w') {s} (hs : s ∈ marks E (ay.w (q'-q))) :
    Sq (b.tune ok hp).hom (b.tune ok hp').hom
      ((b.reduced D v m).act _ _ s)
      ((v.pole b D).op q q' s ⊗ₕ slide b.horiz w w') := by
  subst w'
  rw [slide_refl]
  have hm : s ∈ marks E (ay.w (v.fill q' v.i - v.fill q v.i)) := by simpa using hs
  have hy := ok.splitAt_y b.pt (v.fit D m hp) (v.fit D m hp') (y := y0)
    (v.axis_step q q') hm
  have h := (Sq.mk hy).vert
    (dockY b.pt (b.jack w) ((v.arrow D q q' s).slot v.B v.w))
  exact h

theorem tune_h {q w q' w'} (hp : 0 < q ∧ 0 < w) (hp' : 0 < q' ∧ 0 < w')
    (e : q = q') {s} (hs : s ∈ marks E (m.w (w'-w))) :
    Sq (b.tune ok hp).hom (b.tune ok hp').hom
      ((b.reduced D v m).act _ _ s)
      (slide (v.pole b D).obj q q' ⊗ₕ b.march m w w' s) := by
  subst q'
  rw [slide_refl, show b.march m w w' s = b.march ((v.pair D m).zaxis ()) w w' s by rw [v.zaxis]]
  have hk : AxisStep () (singleW w) (singleW w') :=
    fun _ h => False.elim (h (Subsingleton.elim ..))
  have hs' : s ∈ marks E (((v.pair D m).zaxis ()).w (w'-w)) := by rwa [v.zaxis]
  have hz := ok.splitAt_z b.pt (v.fit D m hp) (v.fit D m hp') hk hs'
  have h := (Sq.mk hz).vert
    (dockH b.pt _ _ (v.bundle D q) (b.jack_op ((v.pair D m).zaxis ()) w w' s))
  exact h

def tuned {g : Grid E} {f}
    (ok : (v.pair D m).Valid) (deck : Deck g m f)
    (pos : ∀ {a}, g.Live a → 0 < a ay ∧ 0 < f a) :
    IsoOn g (Sheet.eval (b.reduced D v m) (v.track D m f)) (b.side D v m f) where
  iso ha := b.tune ok (pos ha)
  sq {i a c s} k := by
    have hi : i = ay ∨ i = m := by simpa [deck.scope] using k.mem
    rw [hall_op]
    rcases hi with e | e
    · subst i
      rw [tall_y, beam_y]
      exact b.tune_y ok (pos k.src) (pos k.tgt) (deck.off k.toStep) k.mark
    · subst i
      rw [tall_off _ _ deck.port.ne.symm, beam_h _ deck.port]
      exact b.tune_h ok (pos k.src) (pos k.tgt) (k.axis _ deck.port.ne)
        (by rw [deck.delta k.tgt k.src]; exact k.mark)

end Beacon
end OAI.NumberTheory.BSD.C07.Local
