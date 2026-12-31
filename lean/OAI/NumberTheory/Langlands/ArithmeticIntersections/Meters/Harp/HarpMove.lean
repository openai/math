module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Glass
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Crate.CrateBound
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Harp.StringPlay

/-!
# Bare-patch moves when lattice frames are bounded
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog]

open Arith Measurements Filter
open scoped Ac PF.PrimeCentral Topology

variable {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]
variable {p : Nat.Primes} {N : Type}
open Patchwork

namespace Harp

variable [Full B.R] {D : Type} (h : Harp B p N)
variable (L : LabelCat B.R.Bs (Shelf D)) [L.Law]
variable {A A' : Row B.R.Bs}

@[instance_reducible] def K (s) := ((h.film L).tariff s).K

@[instance_reducible] def oldSpace (s) (A : Row B.R.Bs) :=
  ((h.film L).proj s).space (L.inclR.row A)

@[instance_reducible] def glass (s) (c : Crate (B.prime p) A.asB.bdl) :
    Glass (h.K L s) (h.oldSpace L s A) :=
  ⟨panel _ c.P, c.g⟩

lemma lyre_patch (c : Chord p A) (s) :
    (h.lyre L c).patch s = (h.glass L s (c s)).patch := rfl

lemma glass_clear (s) (c : Crate (B.prime p) A.asB.bdl) :
    (h.glass L s c).Clear 0 where
  domain := ⟨inferInstanceAs (Unique Unit)⟩
  edge := ⟨inferInstanceAs (Unique Unit)⟩
  score _ := rfl
  state := Panel.state_of ..


@[instance_reducible] def glassOn (s) (A : Row L.cat) :=
  Glass (h.K L s) (((h.film L).proj s).space A)

lemma glass_move {s} {X Y : Row L.cat} {x : h.glassOn L s X} {y : h.glassOn L s Y}
    {u v} (hx : Glass.Clear x u) (hy : Glass.Clear y v)
    (gx : Bundle.BoundedSlopes x.panel.space.port)
    (gy : Bundle.BoundedSlopes y.panel.space.port)
    (g : GA X.lLab Y.lLab) (f : Mor X.lBase.obj Y.lBase.obj) {a : ℝ}
    (fee : scale s * a ≤ v-u)
    (hf : (B.prime p).HasBound (x.g.hom ≫ₐ (atBs (B.prime p)).map f ≫ₐ y.g.inv) a) :
    x.patch.Move
      (((h.film L).proj s).map X Y (L.single X.pure Y.pure g f))
      y.patch 1 := by
  let := hy.domain.some
  rw [Projection.map_single, jump_plain (fun _ _ => Subsingleton.elim ..)]
  apply Glass.move hx hy
  exact (h.size_le s gx gy hf).trans (WithBot.coe_le_coe.mpr fee)

variable {c : Chord p A} {d : Chord p A'}

lemma move_map {f : Mor A.obj A'.obj}
    (hc : ∀ᶠ s in haze.f, (c s).Good) (hd : ∀ᶠ s in haze.f, (d s).Good)
    (hint : ∀ᶠ s in haze.f,
      (c s).x.form.Integral (d s).x.form (A.asB.bdl.map A'.asB.bdl f)) :
    (h.lyre L c).Move (L.inclR.map f) (h.lyre L d) := by
  refine ⟨1, ?_⟩
  change ∀ᶠ s in haze.f, _
  filter_upwards [hc, hd, hint] with s hc hd hi
  refine h.glass_move L (X := L.inclR.row A) (Y := L.inclR.row A')
    (h.glass_clear L s (c s)) (h.glass_clear L s (d s)) hc hd (.id _) f (a := 0) (by simp) ?_
  exact (c s).bound_integral (d s) (f := f) (by simpa)


end Harp
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
