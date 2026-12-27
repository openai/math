module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Digits.Well
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Digits.Snapshot
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Viewport.Chart
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Transport.Rep.Biproduct
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Digits.Bridge
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Digits.TrackAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Viewport.Test

/-!
# Looking at snapshots

`Viewer.word` is viewport evaluation of a word, `Viewer.showOp` an
operator from finite levels and `Viewer.see` the limiting relation.
The main identity `Viewer.see_snap`: snapshots give exactly the graph.
Consequently, preservation and uniqueness arguments on any sequence
of moduli via passage to length ultralimits.
-/

noncomputable section
@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Digits

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open BSD P3 Probe Probe.RAb Vol Support SharedCat
open _root_.CategoryTheory CategoryTheory Limits Filter Topology
open scoped ENNReal ERankMetric RankMetric

attribute [-simp] End.one_def End.mul_def
attribute [local instance] Abelian.hasFiniteBiproducts

variable {R : Realization}

namespace Viewer

variable (z : Viewport) (R : Realization)

/-- The reference object in the length ultralimit. -/
abbrev V := (z.eval _).obj R.W

variable {R}

/-- An action by viewport evaluation. -/
def word : Word R →+* End (V z R) := (z.eval _).mapEndRingHom R.W

theorem word_injective : Function.Injective (word z (R := R)) :=
  fun _ _ h => (z.eval _).map_injective h

variable (R)

def window : (z.U _).Rep (fun i => R.Wmod (z.m i)) (V z R) :=
  (z.rep R.W).along (fun i => (mode R (z.m i)).symm)

def panes (A : Type) [Finite A] :
    (z.U _).Rep (fun i => Power (R.Wmod (z.m i)) A) (Power (V z R) A) :=
  Transport.Rep.biproduct (fun _ => window z R)

variable {R} {A B : Type} [Finite A] [Finite B]

/-- Operator presented by operators at finite levels. -/
def showOp (x : ∀ i, At R (z.m i)) : End (V z R) :=
  End.of ((window z R).map (window z R) (fun i => (x i).asHom))

lemma showOp_rep (x : ∀ i, At R (z.m i)) :
    (window z R).Hom (window z R) (fun i => (x i).asHom) (showOp z x).asHom :=
  (window z R).hom_map _ _

lemma showOp_comm (x y : ∀ i, At R (z.m i)) (h : ∀ i, Commute (x i) (y i)) :
    Commute (showOp z x) (showOp z y) :=
  ((showOp_rep z y).comp (showOp_rep z x)).eq_of
    ((showOp_rep z x).comp (showOp_rep z y)) (fun i => h i)

/-- The limiting relation. -/
def see := (panes z R A).cut

abbrev Frames (z : Viewport) (R : Realization) (A : Type) [Finite A] :=
  ∀ i, Subobject (Power (R.Wmod (z.m i)) A)

lemma see_rep (s : Frames z R A) : (panes z R A).Sub s (see z s) :=
  (panes z R A).sub_cut s

lemma see_top : see z (⊤ : Frames z R A) = ⊤ :=
  (see_rep z _).unique (panes z R A).top

lemma see_bot : see z (⊥ : Frames z R A) = ⊥ :=
  (see_rep z _).unique (panes z R A).bot

lemma see_sup (s t : Frames z R A) : see z (s ⊔ t) = see z s ⊔ see z t :=
  (see_rep z _).unique ((see_rep z s).sup (see_rep z t))

lemma see_inf (s t : Frames z R A) : see z (s ⊓ t) = see z s ⊓ see z t :=
  (see_rep z _).unique ((see_rep z s).inf (see_rep z t))

lemma wire_rep (w : Wiring A B) :
    (panes z R A).Hom (panes z R B) (fun _ => w.run _) (w.run _) := by
  refine Transport.Rep.of_π (fun b => ?_)
  simp only [Wiring.run_π]
  match w b with
  | none => exact (panes z R A).zero _
  | some (false, a) => exact Transport.Rep.π (fun _ => window z R) a
  | some (true, a) => exact (Transport.Rep.π (fun _ => window z R) a).neg

lemma see_wire (w : Wiring A B) (s : Frames z R A) :
    see z (fun i => (s i).push (w.run _)) = (see z s).push (w.run _) :=
  (see_rep z _).unique ((see_rep z s).push (wire_rep z w))

lemma see_picture (x : ∀ i, At R (z.m i)) :
    see z (fun i => picture (x i)) = graphRel (showOp z x).asHom := by
  have h : (window z R).Hom (panes z R Bool)
      (fun i => graphMap (x i).asHom) (graphMap (showOp z x).asHom) := by
    refine Transport.Rep.of_π (fun b => ?_)
    simp only [graphMap_π]
    cases b
    · exact (window z R).id
    · exact showOp_rep z x
  exact (see_rep z _).unique h.image

lemma preserves_see (x : ∀ i, At R (z.m i)) (s : Frames z R A)
    (h : ∀ i, Preserves (x i).asHom (s i)) :
    Preserves (showOp z x).asHom (see z s) := by
  have hx : (panes z R A).Hom (panes z R A)
      (fun i => powerMap _ (x i).asHom) (powerMap _ (showOp z x).asHom) :=
    Transport.Rep.biproduct_map (fun _ => showOp_rep z x)
  exact ((see_rep z s).push hx).le (see_rep z s) h

lemma tendsto_loss (s t : Frames z R Bool) :
    Tendsto (fun i => loss (s i) (t i)) z.φ (𝓝 (edist (see z s) (see z t))) :=
  z.tendsto_gap (see_rep z s) (see_rep z t)

lemma edist_move (γ : R.Γ) (s t : Frames z R Bool) :
    edist (see z (fun i => moveSub γ (s i))) (see z (fun i => moveSub γ (t i))) =
      edist (see z s) (see z t) :=
  tendsto_nhds_unique (tendsto_loss z _ _) (by
    simpa only [loss, edist_moveSub] using tendsto_loss z s t)

/-! ## Viewing snapshots -/

lemma see_snap (f : Word R) :
    see z (fun i => snap (z.m i) f) = graphRel (word z f).asHom := by
  have m : (z.rep R.W).Hom (window z R) (fun i => (mode R (z.m i)).hom) (𝟙 _) :=
    Transport.Rep.Hom.iso_inv (a := Iso.refl _) ((z.rep R.W).hom_along (fun _ => (mode _ _).symm))
  have h : (Transport.Rep.biproduct (fun _ => z.rep R.W)).Hom (panes z R Bool)
      (fun i => powerMap Bool (mode R (z.m i)).hom) (powerMap Bool (𝟙 _)) :=
    Transport.Rep.biproduct_map (fun _ => m)
  have g := (z.rep_redGraph (fun _ => R.W) f.asHom).push h
  rw [powerMap_id, Subobject.push_id, Track.photo_eq_graphRel] at g
  exact (see_rep z _).eq_of g (fun _ => snap_eq _ _)

lemma word_ink (f : Word R) (hf : Integral f) :
    word z f = showOp z (fun i => ink (z.m i) hf) := by
  apply graphRel_injective
  rw [← see_snap, ← see_picture]
  simp only [fun m => snap_ink m hf]

/-! ## Uniqueness over any sequence -/

@[instance_reducible]
def reel {m : ℕ → ℕ} (h : Tendsto m atTop atTop) : Viewport :=
  ⟨ℕ, Ultrafilter.of atTop, m, h.mono_left (Ultrafilter.of_le _)⟩

variable {m : ℕ → ℕ} {f g : Word R}

lemma reel_see (h : Tendsto m atTop atTop) (a : ∀ i, Bin R (m i))
    (hf : CloseTo m (fun _ => snap _ f) a) :
    graphRel (word (reel h) f).asHom = see (reel h) a := by
  rw [← see_snap, ← edist_eq_zero]
  exact tendsto_nhds_unique (tendsto_loss _ _ _) (hf.mono_left (Ultrafilter.of_le (atTop : Filter ℕ)))

theorem unique (h : Tendsto m atTop atTop) (a : ∀ i, Bin R (m i))
    (hf : CloseTo m (fun _ => snap _ f) a) (hg : CloseTo m (fun _ => snap _ g) a) :
    f = g :=
  word_injective (reel h) (graphRel_injective
    ((reel_see h a hf).trans (reel_see h a hg).symm))

end Viewer
open Viewer

variable {f g : Word R}

/-- Fixation from approximation by fixed relations. -/
theorem Shadows.fixed (γ : R.Γ) (h : Shadows (fun _ _ A => moveSub γ A = A) f) :
    moveWord γ f = f := by
  obtain ⟨_, _, a, fixed, high, close⟩ := h
  exact Viewer.unique high a (by simpa only [move_snap, fixed] using close.move γ) close

/-- Commutation with an integral opponent from approximation by preserved relations. -/
theorem Shadows.comm (hg : Integral g)
    (h : Shadows (fun _ _ A => Preserves (ink _ hg).asHom A) f) :
    Commute f g := by
  obtain ⟨_, _, a, ha, high, close⟩ := h
  apply word_injective (reel high)
  rw [map_mul, map_mul, word_ink _ g hg]
  apply (preserves_graphRel ..).mp
  rw [reel_see high a close]
  exact preserves_see _ _ _ ha

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Digits
