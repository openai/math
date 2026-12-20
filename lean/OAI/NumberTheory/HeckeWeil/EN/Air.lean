module
public import OAI.NumberTheory.HeckeWeil.EN.LandSys

/-!
# Anchors of a hosted system and canonical inclusion into the upgrade

A hosting induces anchors. All images fit, so decode into the landing system.
We get an isometric morphism on generic states, preserving also solar-image
distances; height may drop.
-/

@[expose] public section
set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Ent

open AR G

variable {s : Scale} {P : Type} {ν : P → ℝ} {T : Stage ν} {U : Upgrade T}
variable {A : Reg s}

namespace Site
variable {F : Frame} {W : Web F} {r : Recode (frame s) F}
variable {G H : Geo s} (i : Site G W r)

lemma size_apply (x : G A) : size (i x) = size x := by rw [size, ← i.zero, i.dist]; rfl

lemma pair_apply (x y : G A) : pair (i x) (i y) = pair x y := by simp [pair, size_apply]

lemma center (x : G A) : Center (i x) := by
  rw [Center, ← W.size_act (r.zip A A) (_ ⊗ᵍ _), ← i.tensor, size_apply, size_apply, size_sq_tensor]
  ring

/-- Anchors induced by the site embedding. -/
def anchors : Anchors W r 1 where
  line _ t := i (anchor t)
  zero _ := by simp
  center _ _ := i.center _
  speed A _ _ := by rw [i.dist, dist_anchor, G.rate_eq, one_mul, mul_comm]
  act _ _ := by rw [← i.act, Gate.act_anchor]
  ten _ _ _ := by rw [← i.tensor, tensor_anchor]
  control f _ _ h := by rw [← i.tensor, ← i.act]; exact congrArg _ (G.control f h)

lemma fits (x : G A) : i.anchors.Fits (i x) :=
  ⟨i.center x, fun t => by simp [anchors, pair_apply]⟩

variable (d : Decode i.anchors H)

lemma dist_read (x y : G A) :
    Dist.dist (d.get (i x)) (d.get (i y)) = Dist.dist x y := by
  rw [d.dist (i.fits x) (i.fits y), inv_one, one_mul, i.dist]

/-- Embed then decode all states. -/
def read : Mor G H where
  apply x := d.get (i x)
  dist_le _ _ _ := (i.dist_read d ..).le
  size _ _ := by rw [d.size (i.fits _), inv_one, one_mul, size_apply]
  shift _ := Extract.respects_shift (fun _ => d.anchor ..) (fun _ _ => (i.dist_read d ..).le)
  act _ _ _ _ := by rw [i.act, d.act _ (i.fits _)]
  tensor _ _ _ _ := by rw [i.tensor, d.ten (i.fits _) (i.fits _)]

/-- Continue embedding via a centered embedding. -/
abbrev through [CompleteCat W] {J : Frame} {V : Web J} {k : Recode F J}
    (e : CEmb W V k) : Site G V (r.trans k) where
  apply x := e.pt (i x)
  zero := (congrArg _ i.zero).trans (e.zero _)
  dist x y := (e.dist (i.center x) (i.center y)).trans (i.dist x y)
  act _ _ := (congrArg _ (i.act ..)).trans (e.act _ (i.center _))
  tensor _ _ := (congrArg _ (i.tensor ..)).trans (Extract.pushTen _ _ (i.center _) (i.center _))

end Site

namespace Hosting

open Extract
variable {S : Sys s ν} (h : Hosting S T)

/-- The stage upgrade rehosts everything the stage hosted. -/
abbrev through {T' : Stage ν} (e : Step T T') : Hosting S T' where
  r := h.r.trans e.r
  gen := h.gen.through e.gen
  loc v := (h.loc v).through (e.loc v)
  solar v x := (congrArg _ (h.solar v x)).trans (e.solar v (h.gen.center x))
  height x := (e.height (h.gen.center x)).trans (h.height x)

variable (U)

/-- A hosting gives input to the landing construction. -/
abbrev landing : Landing s U where
  r := h.r
  gen := h.gen.anchors
  loc v := (h.loc v).anchors
  agree v A t := (h.solar v (anchor t : S.G A)).symm.trans
    (congrArg _ ((S.solar v).anchor t))
  free A t := le_antisymm
    ((h.height (anchor t : S.G A)).trans ((S.good A).anchor t).le) (T.arith.nonneg _)

/-- Hosted generic states inside landing system. -/
def rise : Mor S.G (h.landing U).X := h.gen.read (h.landing U).decodeX

lemma dist_rise (x y : S.G A) : dist (h.rise U x) (h.rise U y) = dist x y :=
  h.gen.dist_read (h.landing U).decodeX x y

lemma h_rise (x : S.G A) : (h.landing U).h (h.rise U x) ≤ S.h x :=
  ((h.landing U).decode_height (h.gen.fits x)).trans (h.height x)

lemma solar_rise (v) (x y : S.G A) :
    dist ((h.landing U).R v (h.rise U x)) ((h.landing U).R v (h.rise U y)) =
      dist (S.R v x) (S.R v y) := by
  have e (x : S.G A) : ((h.landing U).decodeY v).get ((h.loc v) (S.R v x)) =
      (h.landing U).R v (h.rise U x) := by
    rw [h.solar]
    exact (h.landing U).decode_solar v (h.gen.fits x)
  rw [← e, ← e]
  exact (h.loc v).dist_read _ _ _

end Hosting

end OAI.NumberTheory.HeckeWeil.Ent
