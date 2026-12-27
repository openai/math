module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pigment
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Msg.Plaque
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Listen
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Columns

/-!
# Developing the hue

Its local specification is independent of layout and denominator;
use the minimal supporting window to compare any two recipes.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Msg
open P2 SharedCat _root_.CategoryTheory CategoryTheory

attribute [local irreducible] Γ Γmap
attribute [local instance_reducible] QSlot Matrix.map Matrix.of Equiv.refl

variable {C : Context} {W V : WX C} {r : W.Pose} {r' : V.Pose} {X : Ribbon}
variable {m : Msg} {c k l : ℝ} {d d' : ℕ}

variable [Subsingleton W.α] [Subsingleton V.α]
variable (a : W.Step V)
variable (x : r.Lays (fun _ => X.tag 1)) (y : r.Lays (fun _ => X.prim m.A c))
    (x' : r'.Lays (fun _ => X.tag 1)) (y' : r'.Lays (fun _ => X.prim m.A c))
    (D : m.Drop W r.root k l c d) (D' : m.Drop V r'.root k l c d')

open WX

/- Wrapper to reduce definitional-equality cost in passing from photo
through shutter to the Step API. -/
private def sorted {g : Glass C.R} {u v : W.Box} {U V₁ : Dress C} {i : W.α}
    (x₁ : u.SeesG g i U) (y₁ : v.SeesG g i V₁) (f : Sat (u.slotG g) (v.slotG g) 0) (h) :=
  x₁.send y₁ (f.Γ.app _ _ h)

omit [Subsingleton W.α] in
private lemma shutter_eq {X Y : W.α → Ribbon}
    (u : r.Lays X) (v : r.Lays Y) (p : W.Plc) (k l : W.Depth) (i : W.α)
    (f : Sat (u.sysR p (l-k)) (v.sysR p (l-k)) 0)
    (h : u.top (p.single (-k)) + 0 ≤ v.top (p.single (-k))) :
    u.shutter v p k l k l i (f.Γ.app _ _ h) =
      sorted (u.peek p k l i) (v.peek p k l i) f h := by
  unfold Pose.Lays.shutter sorted
  refine congrArg _ ?_
  rfl

private abbrev monoShutter (n : ℕ) (i : W.α) :=
  x.shutter y (W.snow m.p) (W.layer k) (W.layer l) (W.layer k) (W.layer l) i
    ((n • D.slot x y).Γ.app _ _ (x.same_top y _))

private lemma monoDab (n : ℕ) (i : W.α) :
    n • D.dab x y i = C.Q.map (monoShutter x y D n i) := by
  unfold Drop.dab monoShutter
  refine (x.photo_nsmul ..).symm.trans ?_
  rw [Sat.Γ_nsmul,Sat.nsmul_app]
  exact x.photo_single ..

omit [Subsingleton W.α] [Subsingleton V.α] in
private lemma send_rel {g : Glass C.R} {u v : W.Box} {u' v' : V.Box}
    {U V₁ : Dress C} {j : V.α}
    (x₁ : u.SeesG g (a.r j) U) (y₁ : v.SeesG g (a.r j) V₁)
    (x₂ : u'.SeesG g j U) (y₂ : v'.SeesG g j V₁)
    (p : a.MatchBox u u') (q : a.MatchBox v v')
    {f : Sat (u.slotG g) (v.slotG g) 0} {f' : Sat (u'.slotG g) (v'.slotG g) 0}
    (h : (a.slotTxnG x₁.blank x₂.blank p.toMatchTray).Rel
      (a.slotTxnG y₁.blank y₂.blank q.toMatchTray) f f') (m₁ m₂) :
    sorted x₁ y₁ f m₁ = sorted x₂ y₂ f' m₂ :=
  Box.SeesG.send_step a x₁ y₁ x₂ y₂ p q (h.comm_skip p.d q.d m₁ m₂)

attribute [local irreducible] Box.SeesG.send sorted

include a in
private lemma compare (i : W.α) (j : V.α) :
    d' • D.dab x y i = d • D'.dab x' y' j := by
  rw [monoDab, monoDab, Subsingleton.elim i (a.r j)]
  have : Nonempty V.α := ⟨j⟩
  have e : a.e r.root = r'.root := (x.step a).root_unique x'.toFits
  have u := x.peek (W.snow m.p) (W.layer k) (W.layer l) (a.r j)
  have u' := x'.peek (V.snow m.p) (V.layer k) (V.layer l) j
  have v := y.peek (W.snow m.p) (W.layer k) (W.layer l) (a.r j)
  have v' := y'.peek (V.snow m.p) (V.layer k) (V.layer l) j
  have hu := a.matchBox_of_addr j inferInstance (u.addr.trans u'.addr.symm)
  have hv := a.matchBox_of_addr j inferInstance (v.addr.trans v'.addr.symm)
  have h := (D.plaque x y).cross a hu.toMatchTray hv.toMatchTray e (D'.plaque x' y')
  let f := d' • D.slot x y
  let g := d • D'.slot x' y'
  have z := send_rel a u v u' v' hu hv (f := f) (f' := g) h
    (x.same_top y ((W.snow m.p).single (-W.layer k)))
    (x'.same_top y' ((V.snow m.p).single (-V.layer k)))
  unfold monoShutter
  have h₁ := shutter_eq x y (W.snow m.p) (W.layer k) (W.layer l) (a.r j) f (x.same_top y _)
  have h₂ := shutter_eq x' y' (V.snow m.p) (V.layer k) (V.layer l) j g (x'.same_top y' _)
  exact congrArg C.Q.map (h₁.trans (z.trans h₂.symm))

public theorem hue_spec (m : Msg) (C : Context) (X : Ribbon) (c k l : ℝ) :
    m.Hue C X c k l (m.hue C X c k l) := by
  apply Classical.epsilon_spec
  by_cases hx : (X.tag 1).Valid C
  swap
  · exact ⟨0, fun a _ _ _ i => False.elim (hx (a.valid i))⟩
  let W := basis hx.block
  have : Subsingleton W.α := (covers_basis hx.block).one
  have : Nonempty W.α := ⟨()⟩
  obtain ⟨p,x⟩ := (covers_basis hx.block).lays hx
  have y : p.Lays (fun _ => X.prim m.A c) :=
    x.prim W.b.light_finite m.A (.const _ c)
  obtain ⟨d, hd, ⟨D⟩⟩ := clears_pos (m.drops W p.root k l c)
  refine ⟨(d : ℚ)⁻¹ • D.dab x y (), ?_⟩
  intro V _ p' x' y' d' D' j
  have h : V.Covers ((X.tag 1).axes C) j := ⟨inferInstance, x'.axes j⟩
  rw [smul_comm, compare h.basis.step x y x' y' D D' () j,
    ← Nat.cast_smul_eq_nsmul ℚ, inv_smul_smul₀ (by positivity : (d : ℚ) ≠ 0)]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Msg
