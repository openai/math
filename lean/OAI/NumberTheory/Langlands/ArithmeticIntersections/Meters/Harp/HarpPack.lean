module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Harp.HarpLens
public import OAI.NumberTheory.Langlands.Negative
import OAI.NumberTheory.Langlands.BLine.HarmBasic

/-! # Spinning an aperture for a literal request

At each station, make a camera kit for the blurred literal frames of a
request. Its possible lower aprons print on old crates exactly: the fan
is the matrix of the frame and the lattice is its imprint. -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Harp

variable {rawFog : UFrame ℕ} [RawFree rawFog]

open Arith Measurements Patchwork Reel BLine CameraEye
open Filter
open scoped Ac PF.PrimeCentral Topology

variable {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central] [Full B.R]
variable {p : Nat.Primes} {N D : Type}
variable (h : Harp B p N) (L : LabelCat B.R.Bs (Meters.Shelf D)) [L.Law]

section
variable {p' : ℕ} [Fact p'.Prime] {Q : Ac.{0}} [Tensor Q] {E : CameraEye p' Q} (g : E.Flash)
variable (a : Space Q)

@[instance_reducible]
private def clearKit (f : Mor g.port a.port) : Kit g a where
  X := ⟨.unit, g.port⟩
  state _ := ⊥
  score _ := 0
  color _ := true
  toPort _ := aid _
  back _ := aid _
  foot _ _ := f

private lemma clear_valid {S V} (q : E.Good) (hg : g.Shows S V) (ok : E.ok g.port)
    (f : Mor g.port a.port) : (clearKit g a f).Valid S V where
  shows := hg
  ok := ok
  cheap _ := q.lawful.valid.id ok
  cheap' _ := q.lawful.valid.id ok
  retract _ := by simp [clearKit]
  harmonic _ := harmOn_const _
  informed := .const q.tuned.law _

private lemma clear_apron (f : Mor g.port a.port) (z m) :
    (clearKit g a f).apron z m =
    ⟨panel _ g.port, fun _ _ => m ≫ₐ f⟩ := by
  suffices (clearKit g a f).fan m = fun _ _ => m ≫ₐ f by rw [Kit.apron,this]; rfl
  funext _ _
  simp [Kit.fan,clearKit,Kit.flag]
end

variable {d : ReelCase p (B.prime p)} {S : StudyOf p} {V : Region p}
variable {r : Request p}

lemma blurCost_nonneg (hr : r.Good S V) : 0 ≤ r.blurCost :=
  add_nonneg (Request.gain_nonneg hr.info.toClean) (Request.cost_nonneg hr.info.toClean)

/-- Row in the bounded-slope piece. -/
abbrev reelRow (hd : d.Valid) (hr : r.Good S V) : Row B.R.Bs :=
  (d.row r (hd.rank_pos hr)).asBs (hd.neutral _ _).boundedSlopes

@[instance_reducible]
def blurCrate {w : Reel.Shelf p (B.prime p).L}
    (hw : w.reel.Valid) (hr : r.Good S V)
    {t z F} (hf : F ∈ r.blur t z) : Crate (B.prime p) (w.reel.base r) where
  port := w.reel.base r
  x := w.reel.imprint r.a F r.blurCost
  g := {
    hom := (w r.a).map F.hom
    inv := (w r.a).map F.inv
    hom_inv := (hw.law.law _).hom_inv (Request.good_blur hr.info.toClean hf)
    inv_hom := (hw.law.law _).inv_hom (Request.good_blur hr.info.toClean hf) }
  act := by
    have g := Request.good_blur hr.info.toClean hf
    have b := Request.bound_blur hr.info.toClean hf
    exact ((Reel.Shelf.negative_imprint hw r.a (blurCost_nonneg hr) g b).trans
      ((Reel.Shelf.negative_ready hw).imprint_eq _ g b)).symm

variable (cash : h.Bank)

abbrev stringApron {A : Row B.R.Bs} (s) (c : Crate (B.prime p) A.asB.bdl) :
    (h.film L).Sleeve (L.inclR.row A) s :=
  (c.reed.patch _ _).apron

abbrev blurFlash (r : Request p) (s : ℕ) (t : ℝ) : ((h.camera L cash).eye s).Flash where
  W := r.wire (h.X s).s
  prints := r.printSet _ t

lemma pack (hd : d.Valid) (hr : r.Good S V)
    (s : ℕ) (m : d = ⟨h.spool s⟩) (t : ℝ) (ht : 0 < t) (ht' : t ≤ r.f.radius) :
    ∃ k : Kit (h.blurFlash L cash r s t)
        (((h.camera L cash).proj s).space (L.inclR.row (reelRow hd hr))),
      k.Active ∧
      (((h.camera L cash).eye s).Good → k.Valid S V) ∧
      ∀ z, ∀ u ∈ k.ink z, ∃ c : Crate (B.prime p) (d.base r),
        c.Good ∧
        h.stringApron L (A := reelRow hd hr) s c = u ∧
        ∃ F ∈ r.blur t z, c.x = d.imprint r.a F r.blurCost := by
  subst d
  have ok := (hd.neutral r.a r.block).boundedSlopes
  refine ⟨clearKit _ _ (aid _), fun _ => rfl, ?_, ?_⟩
  · intro good
    exact clear_valid _ _ good (.blur hr ht ht') ok _
  · rintro z u ⟨_, ⟨F, hf, rfl⟩, rfl⟩
    refine ⟨blurCrate (w := h.spool s) hd hr hf, ok, ?_, F,hf,rfl⟩
    rw [clear_apron]
    simp
    rfl

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Harp
