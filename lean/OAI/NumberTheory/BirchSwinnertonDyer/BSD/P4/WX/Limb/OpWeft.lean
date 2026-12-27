module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Limb.Weft
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Station
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coherence
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Station.Works
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Stack.StackRel
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Limb.WeftPure
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SquarePt
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PtPMat

/-!
# Coherence of slot operations with wefts

`w.Matches w' ps rs f g` compares an op on the left input of a Weft
with one on its output. This is a zone condition, automatic at a single
gate and its inflation if the output matrix is the input matrix tensored
with identity (after reindexing axes and applying coordinate pairings).

For QWefts use the condition on underlying Wefts. See
`QWeft.pt_le` (or `.pt_eq`), `QWeft.rel`.
For ambient words see `Matches.ptX_eq`, `.relX`.

One can use swap for ops on the right input.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Limb
open _root_.CategoryTheory CategoryTheory P2 SharedCat
open scoped Kronecker

variable {C : Context} {W : WX C} {L M : W.Limb}
variable {x x' : W.α → Wrd L.I} {z z' : W.α → Wrd W.I}
variable {f : ∀ i, WOp (x i) (x' i)} {g : ∀ i, WOp (z i) (z' i)}
variable {d : L.wx.T} {e : W.T}
variable {ps : List (Cut L.wx.T)} {rs : List (Cut W.T)}

namespace Weft
variable {y : W.α → Wrd M.I} (w : Weft L M x y z) (w' : Weft L M x' y z')

structure Matches (ps : List (Cut L.wx.T)) (rs : List (Cut W.T))
    (f : ∀ i, WOp (x i) (x' i)) (g : ∀ i, WOp (z i) (z' i)) : Prop where
  zones (t : W.Probe) : ∃ r,
    (L.probe t).Zoned L.wx.dial ps f r ∧ t.Zoned W.dial rs g (r.reaxis L.e) ∧
    ∀ ℓ, (r.reaxis L.e).Labels ℓ →
      ((g t.i).mat t.p ℓ).submatrix (w'.pair t.i) (w.pair t.i) =
        (f t.i).mat t.p (ℓ ∘ L.e) ⊗ₖ 1

namespace Matches
variable {k : Gate W.b L.I} {j : Gate W.b W.I}

lemma of_gate (hk : k.WF) (hj : j.WF)
    (hf : ∀ i, (f i).Single (k.key i)) (hg : ∀ i, (g i).Single (j.key i))
    (hz : ∀ i, (k.key i).zone.reaxis L.e = (j.key i).zone)
    (h : ∀ i p ℓ, (j.key i).Labels ℓ →
      ((g i).mat p ℓ).submatrix (w'.pair i) (w.pair i) =
        (f i).mat p (ℓ ∘ L.e) ⊗ₖ 1) :
    w.Matches w' (k.cuts L.wx.dial) (j.cuts W.dial) f g where
  zones t := by
    refine ⟨(k.key t.i).zone, (L.probe t).zoned_gate _ hk (hf _),?_⟩
    rw [hz]
    exact ⟨t.zoned_gate _ hj (hg _), fun ℓ a => h _ _ _ ((WKey.labels_zone ..).mp a)⟩

lemma of_glob (hf : ∀ i, (f i).Single .glob) (hg : ∀ i, (g i).Single .glob)
    (h : ∀ i p ℓ,
      ((g i).mat p ℓ).submatrix (w'.pair i) (w.pair i) =
        (f i).mat p (ℓ ∘ L.e) ⊗ₖ 1) :
    w.Matches w' [] [] f g :=
  of_gate w w' Gate.wf_glob Gate.wf_glob hf hg (fun _ => rfl) (fun _ _ _ _ => h ..)

lemma of_works (hf : L.wx.station.Works k d f) (hg : W.station.Works j e g)
    (hz : ∀ i, (k.key i).reaxis L.e = j.key i)
    (h : ∀ i p ℓ, (j.key i).Labels ℓ →
      ((g i).mat p ℓ).submatrix (w'.pair i) (w.pair i) =
        (f i).mat p (ℓ ∘ L.e) ⊗ₖ 1) :
    w.Matches w' (k.cuts L.wx.dial) (j.cuts W.dial) f g :=
  of_gate w w' hf.wf hg.wf hf.single hg.single (by intro; simp [hz]) h

private lemma core_zones (h : w.Matches w' ps rs f g)
    (t : W.Probe) :
    ∃ r, (L.probe t).Zoned L.wx.dial ps f r ∧
    t.Zoned W.dial rs (fun i => (g i).viaWeave (w.w i) (w'.w i)) (r.reaxis L.e) ∧
    ∀ ℓ, (r.reaxis L.e).Labels ℓ →
      ((g t.i).viaWeave (w.w t.i) (w'.w t.i)).testMat t.p t.n ℓ =
      (f t.i).testMat t.p t.n (ℓ ∘ L.e) ⊗ₖ 1 := by
  obtain ⟨r,hr,hr',e⟩ := h.zones t
  refine ⟨r,hr,hr'.viaWeave w.w w'.w, fun ℓ a => ?_⟩
  rw [WOp.testMat,WOp.mat_viaWeave]
  erw [e ℓ a]
  ext i j
  by_cases he : i.2 = j.2 <;>
    simp [Matrix.kroneckerMap_apply, WOp.testMat, Matrix.one_apply, he]

end Matches
end Weft

namespace QWeft
variable {y : M.wx.Tray}
variable (w : QWeft L M (.clear _) ⟨x,ps⟩ y ⟨z,rs⟩)
variable (w' : QWeft L M (.clear _) ⟨x',ps⟩ y ⟨z',rs⟩)
variable (h : w.toWeft.Matches w'.toWeft ps rs f g)

section
variable (hf : L.wx.station.Has ps d f) (hg : W.station.Has rs e g)
variable (hy : y.Solid)
include h hf hg hy

lemma pt_le (le : (L.joinMap M).lin₁ d ≤ e)
    (v : Pt (L.wx.station.slot x ps)) (u : Pt y.slot) :
    w'.stack.pt ((L.wx.station.eval ps d f).pt v) u ≤
      (W.station.eval rs e g).pt (w.stack.pt v u) := by
  have a := hg.viaWeave w.core.final w'.core.final w.w w'.w
  have b := hf.pt_stack_left_le hy a
    (w.stacks_core hf.src hy a.src) (w'.stacks_core hf.tgt hy a.tgt)
    (h.core_zones _ _) le v u
  rw [w'.pt_core, w.pt_core]
  exact le_trans (Pt.ap_mono _ b)
    (le_of_eq (hg.pt_viaWeave w.core.final w'.core.final w.w w'.w _))

lemma pt_eq (eq : (L.joinMap M).lin₁ d = e)
    (v : Pt (L.wx.station.slot x ps)) (u : Pt y.slot) :
    w'.stack.pt ((L.wx.station.eval ps d f).pt v) u =
      (W.station.eval rs e g).pt (w.stack.pt v u) :=
  Pt.eq_of_le (w.pt_le w' h hf hg hy eq.le v u)
    (((L.joinMap M).add₁ v.deg d u.deg).trans (by rw [eq]; rfl))

lemma rel (le : e ≤ (L.joinMap M).lin₁ d) :
    w.stack.Rel w'.stack (L.wx.station.eval ps d f)
      (Sat.id _) (W.station.eval rs e g) := by
  refine Stack.rel_pt (L.raysLeft M) (L.raysRight M) w'.final_blank.pm.toIsWeak
    w.left_blank.pm.spannedHigh w.right_blank.pm.spannedHigh
    w'.left_blank.pm.spannedHigh w'.right_blank.pm.spannedHigh
    (fun v u => ?_)
  rw [Sat.pt_id]
  refine le_trans (Sat.pt_relax _ le _) (le_of_eq ?_)
  erw [← hg.eval_relax le]
  exact (w.pt_eq w' h hf (hg.relax le) hy rfl v u).symm

end

include h
lemma natRel (hf : L.wx.station.Has ps 0 f) (hg : W.station.Has rs 0 g) (hy : y.Solid) :
    w.stack.NatRel w'.stack (L.wx.station.eval0 ps f)
      (𝟙 _) (W.station.eval0 rs g) := by
  have h' := (w.rel w' h hf hg hy (by simp)).nat
  rw [← Sat.ofNat_id, Sat.nat_ofNat] at h'
  exact h'

end QWeft

namespace Weft.Matches
variable {y : W.α → Wrd M.I} {w : Weft L M x y z} {w' : Weft L M x' y z'}
variable (h : w.Matches w' [] [] f g)
include h

section
variable (hf : L.wx.station.Has [] d f) (hg : W.station.Has [] e g)
include hf hg

lemma ptX_le (le : (L.joinMap M).lin₁ d ≤ e)
    (v : Pt (L.wx.XG (.clear _) x)) (u : Pt (M.wx.XG (.clear _) y)) :
    (w'.stack (.clear _)).pt ((L.wx.station.evalX d f).pt v) u ≤
      (W.station.evalX e g).pt ((w.stack (.clear _)).pt v u) := by
  rw [← w.nil_stack, ← w'.nil_stack]
  exact QWeft.pt_le (w.nil _) (w'.nil _) h hf hg (M.wx.station.slotNil w.right) le v u

lemma ptX_eq (eq : (L.joinMap M).lin₁ d = e)
    (v : Pt (L.wx.XG (.clear _) x)) (u : Pt (M.wx.XG (.clear _) y)) :
    (w'.stack (.clear _)).pt ((L.wx.station.evalX d f).pt v) u =
      (W.station.evalX e g).pt ((w.stack (.clear _)).pt v u) :=
  Pt.eq_of_le (h.ptX_le hf hg eq.le v u)
    (((L.joinMap M).add₁ v.deg d u.deg).trans (by rw [eq]; rfl))

lemma relX (le : e ≤ (L.joinMap M).lin₁ d) :
    (w.stack (.clear _)).Rel (w'.stack (.clear _)) (L.wx.station.evalX d f)
      (Sat.id _) (W.station.evalX e g) := by
  rw [← w.nil_stack, ← w'.nil_stack]
  exact QWeft.rel (w.nil _) (w'.nil _) h hf hg (M.wx.station.slotNil w.right) le
end

lemma natRelX (hf : L.wx.station.Has [] 0 f) (hg : W.station.Has [] 0 g) :
    (w.stack (.clear _)).NatRel (w'.stack (.clear _)) (L.wx.station.evalX0 f)
      (𝟙 _) (W.station.evalX0 g) := by
  rw [← w.nil_stack, ← w'.nil_stack]
  exact QWeft.natRel (w.nil _) (w'.nil _) h hf hg (M.wx.station.slotNil w.right)

end Weft.Matches
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Limb
