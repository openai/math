module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Meridian.Long.CatAlgebra
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Prices
import OAI.Analysis.AsymptoticField.Proper
import OAI.Analysis.VectorCalculus.RayIntegrals

/-!
# Families of planar maps

Calculus used for the folding geometry of Paper II.
`Program` for regular families; `Train` for priced families of diffeomorphisms.
Prices (`NavierStokes.HarmonicTransfer.Prices`): `Paid` through composition of families;
sewing local density corrections (`Thread`).
Also calculus in cat coordinates and special families of triangular maps.
-/

open OAI.Analysis.AsymptoticField.SmoothRepresentative
open OAI.Analysis.AsymptoticField.StandardScale OAI.Analysis.NormEstimates
open OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.FoldingLayer.Geo

open Analysis.AsymptoticField Meridian Pricing Long Set
open scoped FastNormed FastCol FastAv Topology

variable [Scale]

/-!
## Families with a regular parameter in the folding geometry

We construct the schedule, the maps and the placements over slightly thickened
discrete intervals. This streamlines the verification of joint near-internality.
The parameter range will always be open-representable.
-/

class Band (s : Set 𝓡) : Prop where
  good : OpenRep s

section

variable {X Y Z : Type} {X₀ Y₀ Z₀ : ℕ → Type} [Model X X₀] [Model Y Y₀] [Model Z Z₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
  [NormedAddCommGroup Z] [NormedSpace 𝓡 Z]

abbrev Tempo (s : Set 𝓡) (f : 𝓡 → X) := RegularOn f s

/-- Joint regularity; no bound on derivatives in the band parameter. -/
abbrev Program (s : Set 𝓡) (f : 𝓡 → X → Y) :=
  RegularOn (fun p => f p.1 p.2) (s ×ˢ univ)

variable {s : Set 𝓡}

lemma Tempo.lift {f : 𝓡 → Y} (hf : Tempo s f) : Program s (fun t (_ : X) => f t) :=
  hf.comp RegularOn.id.fst (fun _ h => h.1)

lemma Program.chain {f : 𝓡 → Y → Z} {g : 𝓡 → X → Y}
    (hf : Program s f) (hg : Program s g) : Program s (fun t x => f t (g t x)) :=
  hf.comp (RegularOn.id.fst.prod hg) (fun _ h => ⟨h.1, trivial⟩)

lemma Program.regSlice {f : 𝓡 → X → Y} (hf : Program s f)
    {t} (h : t ∈ s) : Regular (f t) :=
  hf.comp (f := fun x => (t, x)) (by fun_prop) (fun _ _ => ⟨h, trivial⟩)

end

/-!
## Families of plane diffeomorphisms
-/

section

def undo (f : Plane → Plane) : Plane → Plane := Function.invFun f

lemma jac_add_left (z x : Plane) : jac (fun y => z + y) x = 1 := by
  rw [jac, fderiv_const_add (f := fun y => y)]
  exact jac_id x

/-- Coordinates relative to a center and its image. -/
def recenter (f : Plane → Plane) (p x : Plane) := f (p + x) - f p

lemma jac_recenter {f : Plane → Plane} (p x) :
    jac (recenter f p) x = jac f (p + x) := by
  unfold recenter jac
  rw [fderiv_sub_const, fderiv_comp_add_left]

end

/-! ## Prices -/

section

variable {C : 𝓡} {f : Plane → Plane}

lemma _root_.OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Meridian.Pricing.Fare.translate
    (z x : Plane) :
    Fare 1 (fun y => z + y) x where
  high := by ctrop
  toll := (.add (.const _) (.id (coin_le (by ctrop))))
  pos := by rw [jac_add_left]; norm_num
  fat := by rw [jac_add_left]; ctrop

lemma _root_.OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Meridian.Pricing.Fare.identity
    (x : Plane) : Fare 1 (fun y => y) x := by
  simpa using Fare.translate 0 x

lemma _root_.OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Meridian.Pricing.Fare.shift
    (p x) (h : Fare C f (p + x)) :
    Fare C (recenter f p) x := by
  unfold recenter
  simpa [sub_eq_neg_add] using
    (Fare.translate (-f p) _).comp (h.comp (Fare.translate p x))

lemma _root_.OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Meridian.Pricing.Fare.scale {a : 𝓡}
    (ha : 1 ≼ₐ a) (hb : a ≼ₐ 1) (x : Plane) :
    Fare 1 (fun y => a • y) x where
  high := by ctrop
  toll := ((VJetOffset.id (coin_le (show 1⁻¹ ≼ₐ 1 by ctrop))).const_smul a).mono (by ctrop [hb])
  pos := by rw [jac_smul]; ctrop [ha]
  fat := by rw [jac_smul]; ctrop [ha]

end

section

/-- Unit of cost to a power. -/
abbrev tab (n : ℕ) : 𝓡 := clogN ^ n

variable {C D : 𝓡} {s : Set 𝓡} {t : 𝓡} {f g : 𝓡 → Plane → Plane}

/-- A family of plane diffeomorphisms with specified spatial fare everywhere. -/
structure Train (c : 𝓡 → 𝓡) (s : Set 𝓡) (f : 𝓡 → Plane → Plane) : Prop where
  joint : Program s f
  fare {t : 𝓡} : t ∈ s → ∀ x, Fare (c t) (f t) x

/-- Shorthand for a constant price. -/
abbrev Paid (C : 𝓡) := Train (fun _ => C)

namespace Train

variable {c d : 𝓡 → 𝓡}

lemma reg (hf : Train c s f) (h : t ∈ s) : Regular (f t) := hf.joint.regSlice h

lemma diff (hf : Train c s f) (h : t ∈ s) (x) : DifferentiableAt 𝓡 (f t) x :=
  (hf.reg h).atPoint.diff

lemma program_jac (hf : Train c s f) : Program s (fun t => jac (f t)) := by
  have hb := hf.joint.sliceCds_right_prod isOpen_univ
  simp only [Program, jac, ← dirDerivWithin_univ]
  exact Asymptotic.RegOn.wedge (hb [(1, 0)]) (hb [(0, 1)])

lemma bij (h : Train c s f) (ht : t ∈ s) : Function.Bijective (f t) := by
  refine ((h.reg ht).hadamard (norm_nonneg (c t ^ 2)) ?_).1
  intro x d
  simpa only [norm_cmag, norm_mul] using Arch.norm_le ((h.fare ht x).lower d)

lemma undo_apply (hf : Train c s f) (h : t ∈ s) (x) : undo (f t) (f t x) = x :=
  Function.leftInverse_invFun (hf.bij h).1 _

lemma apply_undo (hf : Train c s f) (h : t ∈ s) (x) : f t (undo (f t) x) = x :=
  Function.rightInverse_invFun (hf.bij h).2 _

section

variable [Band s]

lemma program_inv (hf : Train c s f) : Program s (fun t => undo (f t)) :=
  hf.joint.invFun_fiber (p := f) Band.good (fun _ => hf.bij)
    (fun _ ht _ => bijective_of_jac (hf.fare ht _).pos.ne')

lemma jac_inv (hf : Train c s f) (h : t ∈ s) (x) :
    jac (undo (f t)) x = (jac (f t) (undo (f t) x))⁻¹ := by
  have e := jac_comp (hf.diff h _) (((hf.program_inv.regSlice h).atPoint (x := x)).diff)
  rw [funext (hf.apply_undo h), jac_id] at e
  exact eq_inv_of_mul_eq_one_left (by rw [mul_comm, ← e])

lemma inv (h : Train c s f) : Train (fun t => c t ^ 6) s (fun t => undo (f t)) :=
  ⟨h.program_inv, fun ht _ => (h.fare ht _).inverse (h.program_inv.regSlice ht).atPoint
    (Filter.Eventually.of_forall (h.apply_undo ht))⟩

end

lemma chain (k : Train d s g) (h : Train c s f) :
    Train (fun t => c t * d t) s (fun t x => g t (f t x)) :=
  ⟨k.joint.chain h.joint, fun ht x => (k.fare ht _).comp (h.fare ht x)⟩

lemma change (h : Train c s f) (hb : ∀ t ∈ s, c t ≼ₐ d t) : Train d s f :=
  ⟨h.joint, fun ht x => (h.fare ht x).mono (hb _ ht)⟩

lemma raise (h : Paid C s f) (hb : C ≼ₐ D) : Paid D s f :=
  h.change (fun _ _ => hb)

lemma recenter (h : Paid C s f) {p : 𝓡 → Plane} (hp : RegularOn p s) :
    Paid C s (fun t => Geo.recenter (f t) (p t)) where
  joint := by
    have he : RegularOn (fun t => f t (p t)) s :=
      h.joint.comp (RegularOn.id.prod hp) (fun _ ht => ⟨ht, trivial⟩)
    have hw : Program s (fun t x => p t + x) := (Tempo.lift hp).add RegularOn.id.snd
    exact (h.joint.chain hw).sub (Tempo.lift he)
  fare ht _ := Fare.shift _ _ (h.fare ht _)

lemma lip (h : Train c s f) (ht : t ∈ s) (x y) :
    cmag (f t x - f t y) ≼ₐ c t * cmag (x - y) := by
  obtain ⟨u, -, e⟩ := exists_cmag_line (x := y) (y := x) (h.reg ht).ni
    (fun _ _ => h.diff ht _) (fun _ _ => trivial)
  ptrop [e, (h.fare ht (y + u • (x - y))).linear (x - y)]

lemma reindex (h : Train c s f) {s'} {a : 𝓡 → 𝓡} (ha : RegularOn a s') (hm : MapsTo a s' s) :
    Train (fun t => c (a t)) s' (fun t => f (a t)) where
  joint := h.joint.comp (S := s' ×ˢ (univ : Set Plane)) (f := fun p => (a p.1, p.2))
    ((Tempo.lift ha).prod RegularOn.id.snd) (fun _ ht => ⟨hm ht.1, trivial⟩)
  fare ht := h.fare (hm ht)

lemma sub (h : Train c s f) {s'} (hs : s' ⊆ s) : Train c s' f :=
  h.reindex RegularOn.id hs

end Train

lemma Paid.scale {a : 𝓡 → 𝓡} (ha : RegularOn a s)
    (hf : ∀ t ∈ s, 1 ≼ₐ a t ∧ a t ≼ₐ 1) :
    Paid 1 s (fun t x => a t • x) where
  joint := (Tempo.lift ha).smul RegularOn.id.snd
  fare ht := Fare.scale (hf _ ht).1 (hf _ ht).2

end

section

/-! ## Density families -/

/-- Density family, combining joint regularity with explicit price on each slice. -/
structure Dye (C : 𝓡) (s : Set 𝓡) (F : 𝓡 → Plane → 𝓡) : Prop where
  joint : Program s F
  ink {t} : t ∈ s → Ink C (F t)

variable {s : Set 𝓡} {C D : 𝓡} {F : 𝓡 → Plane → 𝓡}

lemma Dye.factor {u : 𝓡 → 𝓡} (h : Dye C s F) (hu : RegularOn u s)
    (hp : ∀ t ∈ s, 0 < u t) (hb : ∀ t ∈ s, u t ≼ₐ 1)
    (hf : ∀ t ∈ s, 1 ≼ₐ u t) :
    Dye C s (fun t x => u t * F t x) where
  joint := (hu.comp RegularOn.id.fst (fun _ h => h.1)).mul h.joint
  ink ht := {
    reg := RegularOn.mul (by fun_prop) (h.ink ht).reg
    pos := fun _ => mul_pos (hp _ ht) ((h.ink ht).pos _)
    high := (h.ink ht).high
    lower := fun x => by ctrop [hf _ ht, (h.ink ht).lower x]
    bill := fun x => ((VJet.const (A := 1) (by ptrop [hb _ ht])).mul
      ((h.ink ht).bill x)).mono (by ctrop)
  }

lemma Train.dye {G : 𝓡 → Plane → Plane} (h : Paid C s G) :
    Dye (C ^ 2) s (fun t => jac (G t)) where
  joint := h.program_jac
  ink ht := {
    reg := h.program_jac.regSlice ht
    pos := fun x => (h.fare ht x).pos
    high := by ctrop [(h.fare ht 0).high]
    lower := fun x => by ctrop [(h.fare ht x).high, (h.fare ht x).fat]
    bill := fun {x} _ => (h.fare ht x).jac_jet.mono_set (coin_le (by ctrop [(h.fare ht x).high]))
  }

namespace Dye

variable (h : Dye C s F) [Band s]
include h

lemma program_map : Program s (fun t => Density.map (F t)) :=
  Density.map_joint Band.good.isOpen h.joint (fun _ ht => (h.ink ht).toPositive)

lemma program_unmap : Program s (fun t => undo (Density.map (F t))) :=
  h.program_map.invFun_fiber (p := fun t => Density.map (F t)) Band.good
    (fun _ ht => (h.ink ht).bij) (fun _ ht => (h.ink ht).nonsingular)

end Dye

/-! ## Sewing local corrections -/

/-- Transport between densities via the flattening maps. -/
def matchDisk (f g : Plane → 𝓡) (x) :=
  undo (Density.map g) (Density.map f x)

/-- This correction, cut off at radius b (used if trivial around that radius). -/
def sew (b : 𝓡) (f g : Plane → 𝓡) (x) :=
  if rad x ≤ b then matchDisk f g x else x

/-- Two dyes whose flattening maps agree on the collar around b;
this defines the sewing map with controlled costs (`Thread.paid`). -/
structure Thread (C : 𝓡) (s : Set 𝓡) (b : 𝓡) (F G : 𝓡 → Plane → 𝓡) : Prop where
  left : Dye C s F
  right : Dye C s G
  pos : 0 < b
  limited : b ≼ₐ 1
  annulus {t} : t ∈ s → ∀ x, rad x ∈ Icc (b / 2) (2 * b) →
    Density.map (F t) x = Density.map (G t) x

namespace Thread

variable {G : 𝓡 → Plane → 𝓡} {b : 𝓡} (h : Thread C s b F G) {t : 𝓡}
variable {x : Plane}
include h

lemma apply (ht : t ∈ s) (x) :
    Density.map (G t) (matchDisk (F t) (G t) x) = Density.map (F t) x :=
  Function.rightInverse_invFun (h.right.ink ht).bij.2 _

lemma collar (ht : t ∈ s) (hx : rad x ∈ Icc (b / 2) (2 * b)) :
    matchDisk (F t) (G t) x = x :=
  (h.right.ink ht).bij.1 ((h.apply ht x).trans (h.annulus ht x hx))

lemma dbl : b < 2 * b := by linear_combination h.pos

lemma disk (ht : t ∈ s) (x) :
    rad (matchDisk (F t) (G t) x) ≤ b ↔ rad x ≤ b := by
  let p := Density.Positive.axis b
  have hp : rsq p = b ^ 2 := Density.Positive.rsq_axis b
  have hr : rad p = b :=
    (sq_eq_sq₀ (rad_nonneg _) h.pos.le).mp ((sq_rad p).trans hp)
  have ha : rad p ∈ Icc (b / 2) (2 * b) := by rw [hr]; exact ⟨(half_lt_self h.pos).le, h.dbl.le⟩
  have mem (y) : rad y ≤ b ↔ rsq y ≤ rsq p := by
    rw [hp, ← sq_rad, sq_le_sq₀ (rad_nonneg _) h.pos.le]
  rw [mem, mem, ← (h.right.ink ht).radial_le, h.apply ht, ← h.annulus ht p ha,
    (h.left.ink ht).radial_le]

lemma inner (ht : t ∈ s) (hx : rad x ≤ 2 * b) :
    sew b (F t) (G t) x = matchDisk (F t) (G t) x := by
  by_cases hb : rad x ≤ b
  · exact ite_eq_left hb
  · exact (ite_eq_right hb).trans
      (h.collar ht ⟨(half_le_self h.pos.le).trans (lt_of_not_ge hb).le, hx⟩).symm

lemma outer (ht : t ∈ s) (hx : b / 2 ≤ rad x) : sew b (F t) (G t) x = x := by
  by_cases hb : rad x ≤ b
  · exact (ite_eq_left hb).trans (h.collar ht ⟨hx, hb.trans h.dbl.le⟩)
  · exact ite_eq_right hb

lemma inside (ht : t ∈ s) (hx : rad x ≤ b) :
    sew b (F t) (G t) =ᶠ[𝓝 x] matchDisk (F t) (G t) := by
  have hb := hx.trans_lt h.dbl
  filter_upwards [continuous_rad.continuousAt.eventually (gt_mem_nhds hb)] with _ hy
  exact h.inner ht hy.le

lemma odd (ht : t ∈ s) (hf : ∀ x, F t (-x) = F t x) (hg : ∀ x, G t (-x) = G t x) :
    Function.Odd (sew b (F t) (G t)) := by
  intro x
  rw [sew, sew, rad_neg]
  split
  · exact (h.right.ink ht).bij.1 (by
      rw [Density.map_neg _ hg, h.apply ht, h.apply ht, Density.map_neg _ hf])
  · rfl

variable [Band s]

lemma both : Program s (fun t => matchDisk (F t) (G t)) :=
  h.right.program_unmap.chain h.left.program_map

lemma jacobian (ht : t ∈ s) (hx : rad x ≤ b) :
    G t (sew b (F t) (G t) x) * jac (sew b (F t) (G t)) x = F t x := by
  have e := h.inside ht hx
  rw [jac_congr e, e.eq_of_nhds, ← (h.right.ink ht).jac_eq,
    ← jac_comp (h.right.program_map.regSlice ht).atPoint.diff
      (h.both.regSlice ht).atPoint.diff, funext (h.apply ht),
    (h.left.ink ht).jac_eq]

lemma program : Program s (fun t => sew b (F t) (G t)) := by
  have ho := Band.good (s := s)
  let A := rad ⁻¹' Iio (2 * b)
  let B := rad ⁻¹' Ioi (b / 2)
  have ha : OpenRep (s ×ˢ A) := ho.prod ((OpenRep.Iio _).preimage ni_rad)
  have hb : OpenRep (s ×ˢ B) := ho.prod ((OpenRep.Ioi _).preimage ni_rad)
  refine (RegularOn.union ?_ ?_ ha hb).mono ?_
  · exact (h.both.mono (prod_mono (Subset.refl _) (subset_univ _))).congr
      (fun _ hp => h.inner hp.1 (le_of_lt hp.2))
  · exact RegularOn.id.snd.congr (fun _ hp => h.outer hp.1 (le_of_lt hp.2))
  · rintro ⟨t, x⟩ hp
    rcases lt_or_ge (rad x) (2 * b) with hx | hx
    · exact .inl ⟨hp.1, hx⟩
    · exact .inr ⟨hp.1, ((half_lt_self h.pos).trans h.dbl).trans_le hx⟩

lemma paid : Paid (C ^ 42) s (fun t => sew b (F t) (G t)) := by
  refine ⟨h.program, fun {t} ht x => ?_⟩
  have high := (h.left.ink ht).high
  by_cases hx : rad x ≤ b
  · have hu : Limited x := by ptrop [hx, h.limited]
    have hv : Limited (matchDisk (F t) (G t) x) := by ptrop [(h.disk ht x).mpr hx, h.limited]
    have hf := (h.left.ink ht).map_fare hu
    have k := h.right.ink ht
    have hg := (k.map_fare hv).inverse (g := undo (Density.map (G t))) k.inv_regular.atPoint
      (Filter.Eventually.of_forall (Function.rightInverse_invFun k.bij.2))
    exact ((hg.comp hf).mono (by ctrop)).congr (h.inside ht hx)
  · refine ((Fare.identity x).mono (by ctrop [high])).congr ?_
    filter_upwards [continuous_rad.continuousAt.eventually
      (lt_mem_nhds (lt_of_not_ge hx))] with _ hy
    exact ite_eq_right hy.not_ge

end Thread

end

/-!
## Calculus in the eigenframe

Coordinates `u`, `v` as in A3; here primarily for differential
and quantitative estimates.
-/

section

def point (a b : 𝓡) := a • eu + b • ev

@[simp] lemma u_point (a b) : u (point a b) = a := by simp [point]

@[simp] lemma v_point (a b) : v (point a b) = b := by simp [point]

@[simp] lemma point_uv (x) : point (u x) (v x) = x := uv_split x

lemma point_neg (a b) : point (-a) (-b) = -point a b := by apply uv_ext <;> simp

lemma rad_uv (x) : rad x ≤ |u x| + |v x| := by
  simpa [uv_split] using rad_add_le (u x • eu) (v x • ev)

lemma u_perp (x) : u (perp x) = -v x := by rw [u_eq_dot, dot_perp, v_eq_wedge]

lemma v_perp (x) : v (perp x) = u x := by rw [v_eq_wedge, wedge_perp, u_eq_dot]

lemma eu_small : Limited eu := by ptrop [rad_eu]

lemma ev_small : Limited ev := by ptrop [rad_ev]

variable {g : Plane → 𝓡}

def du (g : Plane → 𝓡) := dirDerivWithin univ eu g

def dv (g : Plane → 𝓡) := dirDerivWithin univ ev g

lemma segment_mvt (hg : Regular g) (x y : Plane) :
    ∃ r ∈ Ioo (0 : 𝓡) 1, g y - g x = dirDerivWithin univ (y - x) g (x + r • (y - x)) := by
  let l (r : 𝓡) := x + r • (y - x)
  simpa [l] using NearlyInternalOn.mvt_Ioo (hg.ni.after (by unfold l; fun_prop)) zero_lt_one
    (f' := fun r => dirDerivWithin univ (y - x) g (l r)) (f := fun r => g (l r))
    (fun _ _ => hasDerivAt_dirDerivWithin_comp hg.atPoint.diff (hasDerivAt_add_smul ..))

private lemma mvt_direction (hg : Regular g) {x y d : Plane} {a : 𝓡} (e : y - x = a • d) :
    ∃ z, g y - g x = a * dirDerivWithin univ d g z := by
  obtain ⟨_, _, h⟩ := segment_mvt hg x y
  rw [e, dirDerivWithin_univ, map_smul, smul_eq_mul, ← dirDerivWithin_univ] at h
  exact ⟨_, h⟩

lemma mvt_u (hg : Regular g) (b a a' : 𝓡) :
    ∃ z, g (point a' b) - g (point a b) = (a' - a) * du g z :=
  mvt_direction hg (by apply uv_ext <;> simp)

lemma mvt_v (hg : Regular g) (a b b' : 𝓡) :
    ∃ z, g (point a b') - g (point a b) = (b' - b) * dv g z :=
  mvt_direction hg (by apply uv_ext <;> simp)

lemma dirDerivWithin_post_u {f : Plane → Plane} (hf : Regular f) (x d) :
    dirDerivWithin univ d (fun y => u (f y)) x = u (dirDerivWithin univ d f x) :=
  ((hf.atPoint.cdat d).clm u).eqn

lemma dirDerivWithin_post_v {f : Plane → Plane} (hf : Regular f) (x d) :
    dirDerivWithin univ d (fun y => v (f y)) x = v (dirDerivWithin univ d f x) :=
  ((hf.atPoint.cdat d).clm v).eqn

end

/-!
## Triangular plane mappings

The vertical derivative and the horizontal expansion may have polylog costs.
-/

/-- Triangular with horizontal stretch factor β. -/
def Tri (β : 𝓡) (f : Plane → Plane) := ∀ x, u (f x) = β * u x

namespace Tri

variable {β : 𝓡} {f : Plane → Plane}

lemma dirDerivWithin_proj (h : Tri β f) (hf : Regular f) (x d) :
    u (dirDerivWithin univ d f x) = β * u d := by
  have e := ((HasRegularDerivAlongAt.const β).mul
    ((HasRegularDerivAlongAt.id (x := x) (v := d)).clm u)).eqn
  rw [← dirDerivWithin_post_u hf, funext h, e, zero_mul, zero_add]

lemma jac_formula (h : Tri β f) (hf : Regular f) (x) :
    jac f x = β * dv (fun y => v (f y)) x := by
  have e := wedge_fderiv f x eu ev
  rw [wedge_eu_ev, mul_one, wedge_uv, ← dirDerivWithin_univ, ← dirDerivWithin_univ,
    h.dirDerivWithin_proj hf, h.dirDerivWithin_proj hf,
    u_eu, u_ev, mul_one, mul_zero, mul_zero, sub_zero] at e
  rw [dv, dirDerivWithin_post_v hf, e]

lemma recenter (h : Tri β f) (p) : Tri β (Geo.recenter f p) := by
  intro x
  simp [Geo.recenter, h _, mul_add]

end Tri

/-!
## Exact cat powers

The bases are positive; we freely take products and inverses. Each such power
gives a linear stretch preserving the lattice, fixing center classes.
-/

/-- Stretch factor for some integer cat power in range. -/
def CatSize (a : 𝓡) : Prop :=
  ∃ t, t ≼ₐ clogN ∧ t ∈ cInt ∧ advance t = a

namespace CatSize

variable {a b : 𝓡}

lemma pos (ha : CatSize a) : 0 < a := by
  obtain ⟨_, h, _, rfl⟩ := ha
  exact advance_pos h

lemma mul (ha : CatSize a) (hb : CatSize b) : CatSize (a * b) := by
  obtain ⟨s, hs, hs', rfl⟩ := ha
  obtain ⟨t, ht, ht', rfl⟩ := hb
  exact ⟨_, by ctrop [hs, ht], add_mem hs' ht', advance_add hs ht⟩

lemma inv (ha : CatSize a) : CatSize a⁻¹ := by
  obtain ⟨s, hs, hs', rfl⟩ := ha
  exact ⟨_, by ctrop [hs], neg_mem hs', advance_neg hs⟩

lemma one : CatSize 1 := ⟨_, by ctrop, zero_mem _, advance_zero⟩

lemma pow (ha : CatSize a) (n : ℕ) : CatSize (a ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact one
  | succ n ih => rw [pow_succ]; exact ih.mul ha

end CatSize

def expand (a : 𝓡) := stretch a a⁻¹

@[simp] lemma expand_advance (t) : expand (advance t) = cat t := rfl

@[simp] lemma expand_one (x) : expand 1 x = x := by
  rw [← advance_zero, expand_advance, cat_zero]

@[simp] lemma u_expand (a x) : u (expand a x) = a * u x := u_stretch ..

@[simp] lemma v_expand (a x) : v (expand a x) = a⁻¹ * v x := v_stretch ..

namespace CatSize

variable {a : 𝓡} {x : Plane}

lemma bij (ha : CatSize a) : Function.Bijective (expand a) := by
  obtain ⟨t, h, _, rfl⟩ := ha
  exact cat_bij h

lemma deck_iff (ha : CatSize a) : Deck (expand a x) ↔ Deck x := by
  obtain ⟨_, h, h', rfl⟩ := ha
  exact cat_deck_iff h h' x

lemma deck (ha : CatSize a) (hx : Deck x) : Deck (expand a x) := ha.deck_iff.mpr hx

lemma hit (ha : CatSize a) (hx : Center x) : Deck (expand a x - x) := by
  obtain ⟨_, h, h', rfl⟩ := ha
  exact cat_center h h' hx

end CatSize

lemma cdat_eigen {g : Plane → 𝓡} (hg : Regular g) {L : Plane →L[𝓡] Plane}
    {d} {r : 𝓡} (hd : L d = r • d) (x) :
    HasRegularDerivAlongAt x d (fun y => g (L y)) (r * dirDerivWithin univ d g (L x)) := by
  simpa [hd, dirDerivWithin_univ] using
    ((HasRegularDerivAlongAt.id (x := x) (v := d)).clm L).after g hg.atPoint

lemma stretch_eu (a b) : stretch a b eu = a • eu := by simp [stretch_apply]

lemma stretch_ev (a b) : stretch a b ev = b • ev := by simp [stretch_apply]

end HarmonicTransfer.FoldingLayer.Geo

end

end OAI.MathematicalPhysics.NavierStokes
