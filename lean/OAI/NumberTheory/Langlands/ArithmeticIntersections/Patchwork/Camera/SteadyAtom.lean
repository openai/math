module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Patchwork.Camera
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Patchwork.PatchMove
import OAI.NumberTheory.Langlands.BLine.HarmBasic

/-! # The steady-state atom criterion

For digit motions: states are locally constant about each classical point,
uniformly over stages. Assume every sequence of these states comes from a
zero-rank chart with control of prices against the origin. -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Patchwork.Camera

open scoped Ac
open Measurements CameraEye Reel BLine Charts.Price Filter Set

variable {p : ℕ} [Fact p.Prime]
variable {C : Ac.{0}} [Tensor C] [Rows C] {I : Type} {S : Specs I}
variable {L : LabelCat C S.sensors} [L.Law]
variable {A B : Row L.cat}
variable {c : Camera p L} {R : c.film.price.Recovery} {T : StudyOf p} {V : Region p}
variable {g f : c.Flashes}

open scoped Topology

variable (hc : c.Good)

include hc in
lemma left_aid_of_eq {x y : c.film.charts A}
    (h : ∀ᶠ i in c.U.f, x.strip.patch i = y.strip.patch i) :
    c.film.price.Left x (aid _) y := by
  apply hc.results.left
  refine ⟨1,?_⟩
  have good := (hc.results.admissible y).good
  filter_upwards [h, good, hc.lawful.tariff] with i e k p
  rw [e, Projection.map_aid]
  exact Patch.Move.id p.valid k

section

variable {D : Ac.{0}} [Tensor D]

@[instance_reducible] private def white (E : CameraEye p D) : E.Flash where
  W := .one
  prints _ := {aid _}

variable {E : CameraEye p D} {X : Space D}
variable (y : Ground p → State E.q.data X.abc) (d : ℝ) (e : IsoA X.port (tUnit D))

@[instance_reducible] private def basicKit : Kit (white E) X where
  X := X
  state := y
  score _ _ := d
  color _ := true
  toPort _ := e.hom
  back _ := e.inv
  foot i j := e.inv ≫ₐ Mat.id X i j

private lemma basicKit_valid (hx : E.ok X.port) (hf : E.canvas.Free e)
    (h : E.cash.Informed T V (fun z => (y z).val)) :
    (basicKit y d e).Valid T V where
  shows := .id _
  ok := hx
  cheap _ := hf.1
  cheap' _ := hf.2
  retract _ := e.inv_hom
  harmonic _ := harmOn_const d
  informed := h

private lemma ink_basicKit (z) :
    (basicKit y d e).ink z = {(E.q.singlePatch E.w X (y z) d).apron} := by
  rw [Kit.ink]
  change _ '' {aid _} = _
  have f : (basicKit y d e).fan (aid _) = Mat.id X := by
    funext i j
    change e.hom ≫ₐ aid _ ≫ₐ e.inv ≫ₐ Mat.id X i j = _
    simp
  rw [image_singleton, Kit.apron, f]
  rfl

end

include hc in
theorem steadyAtom (hA : A.lBase = 1)
    (y : (i : I) → Ground p → State (c.eye i).q.data ((c.proj i).space A).abc)
    (d : I → ℝ)
    (x : (I → Ground p) → c.film.charts A)
    (info : ∀ᶠ i in c.U.f, (c.eye i).cash.Informed T V (fun z => (y i z).val))
    (local_y : ∀ z, pt z ∈ V → ∃ D ∈ 𝓝 z, ∀ᶠ i in c.U.f, ∀ b ∈ D, y i b = y i z)
    (patch : ∀ v, ∀ᶠ i in c.U.f,
      (x v).strip.patch i = (c.eye i).q.singlePatch (c.eye i).w _ (y i (v i)) (d i))
    (mild : ∃ M, ∀ v, c.film.price.Mild M (x v))
    (rank : ∀ v, R.r (x v) = 0)
    {u : Ground p → R.S A}
    (maps : ∀ z, pt z ∈ V → R.map (x (fun _ => z)) = u z) :
    c.IsAtom R T V u := by
  obtain ⟨M,m⟩ := mild
  obtain ⟨e,he⟩ : ∃ e : (i : I) → IsoA ((c.proj i).F A.lBase.obj) (tUnit (c.proj i).D),
      ∀ᶠ i in c.U.f, (c.eye i).canvas.Free (e i) := by

    rw [hA]
    exact ⟨fun i => (c.proj i).F.unit.symm,
      hc.lawful.fits.mono fun _ w => ⟨w.unit.2,w.unit.1⟩⟩
  let l : c.Marks A := ⟨fun z => x (fun _ => z), fun v => {x v}⟩
  have soft : l.Soft R c.U.ultra V M := by
    refine ⟨fun _ => m _,fun {v} _ w hx => (show w = x v from hx).symm ▸ m v, ?_⟩
    intro z hz δ hd
    obtain ⟨D,dD,j⟩ := local_y z hz
    refine ⟨D,dD,?_⟩
    intro v hv w hw
    rw [show w = x v from hw]
    change R.Joint _ _ (x (fun _ => z)) _
    refine ⟨x v,m v,left_aid_of_eq hc ?_,left_aid_of_eq hc (Eventually.of_forall fun _ => rfl),
      by rw [rank, rank]; simpa using hd.le, le_add_of_nonneg_right hd.le⟩
    filter_upwards [j,hv,patch v,patch (fun _ => z)] with i loc b f g
    rw [f,g,loc _ b.1]
  have light : l.Light R c.U.ultra V := by
    refine ⟨?_,?_, M, soft⟩
    · simpa only [l, rank] using (harmOn_const (S := V) 0)
    · intro v _ w hw
      simp only [show w = x v from hw, l, rank]
      exact tendsto_const_nhds
  refine ⟨fun i => white _, fun i => basicKit (y i) (d i) (e i), l,
    ⟨?_,light,?_⟩, Eventually.of_forall (fun _ _ => rfl), maps⟩
  · filter_upwards [hc.lawful.fits,he,info] with i f h j
    exact basicKit_valid _ _ _ (f.ok _) h j
  · intro v a b
    refine ⟨x v,rfl,.exact ?_⟩
    filter_upwards [b,patch v] with i t j
    have z := t.2
    rw [ink, ink_basicKit] at z
    rw [j]
    exact (mem_singleton_iff.mp z).symm

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Patchwork.Camera
