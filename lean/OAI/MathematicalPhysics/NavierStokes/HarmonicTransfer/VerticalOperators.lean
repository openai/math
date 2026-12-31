module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PackPacket
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Rate

/-!
# Vertical operators

We capture the useful properties of many vertical integration operations
on cells:

* linear;
* commute with two distinguished horizontal derivatives;
* commute with complex conjugation (or packet reality);
* estimate pointwise with unit cost, indeed **fiberwise** over time/axial
  variables.

Thus they preserve horizontal estimates even with region-dependent costs.
In the packet version we ask additionally for the same operator to act on
each coefficient. This also gives other commutations (angular and reduced
derivatives, projections).

We set up properties and closure here; applications in `OpVert`.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer

open Analysis.AsymptoticField Set Filter Topology

variable [Scale]

open scoped FastPack

variable {X Y Z : Type} {X₀ Y₀ Z₀ : ℕ → Type}
  [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  [Model Y Y₀] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
  [Model Z Z₀] [NormedAddCommGroup Z] [NormedSpace 𝓡 Z]
variable {a : Tile X} {b : Tile Y} {c : Tile Z}

variable {ι R : Type} [Fintype ι]

/-- Weaker coordinate data for vertical operators. Normally the instance
is supplied by a frame; the generalization also permits arbitrary choices
of fibers and derivative directions, e.g. a fixed point in a base tile of
higher dimension. -/
class Fiber (X : Type) where
  t : X → 𝓡
  z : X → 𝓡
  et : X
  ez : X

@[reducible] instance {X : Type} [NormedAddCommGroup X] [NormedSpace 𝓡 X] [Frame X] :
    Fiber X where
  t := Frame.t
  z := Frame.z
  et := Frame.et
  ez := Frame.ez

/-- Enabled locally. With a frame, agrees definitionally with frame on the product. -/
abbrev Fiber.prod {X Y : Type} [Fiber X] [Zero Y] : Fiber (X × Y) where
  t x := t x.1
  z x := z x.1
  et := (et, 0)
  ez := (ez, 0)

section
open Fiber (t z et ez)
variable [Fiber X] [Fiber Y] [Fiber Z]

/-- Vertical field operation. `point'` does not require nonnegativity of the bound:
so implicitly, wherever we have output points, the input fiber must be nonempty. -/
structure FVert (m : TrigonometricField a →L[𝓒] TrigonometricField b) : Prop where
  star_eq : ∀ f, m (star f) = star (m f)
  dt' : ∀ f, m (TrigonometricField.pd et f) = TrigonometricField.pd et (m f)
  dz' : ∀ f, m (TrigonometricField.pd ez f) = TrigonometricField.pd ez (m f)
  point' : ∀ (f : TrigonometricField a) {y}, y ∈ b.dom → ∀ {r : ℝ},
    (∀ x ∈ a.dom, t x = t y → z x = z y → ‖f x‖ ≤ r) → ‖m f y‖ ≤ r

/-- Coefficient-wise extension of a vertical operation to packets.
The definition implies `u` is itself continuous linear, but we accept an unbundled
function to ease working with different expressions for the same operator. -/
def Vert (u : Packet a → Packet b) : Prop :=
  ∃ m : TrigonometricField a →L[𝓒] TrigonometricField b, FVert m ∧ ∀ f i, u f i = m (f i)

/-- Multiple-input version. Uses a finite index; the argument is bundled into
some type `R`. We record which action sends a packet endomap to an endomap
on `R`, typically a pointwise operation. -/
structure VertVia (site : R → ι → Packet a)
    (act : (Packet a → Packet a) → R → R) (u : R → Packet b) : Prop where
  action : ∀ f r i, site (act f r) i = f (site r i)
  decomp : ∃ v : ι → Packet a → Packet b, (∀ i, Vert (v i)) ∧
    ∀ r, u r = ∑ i, v i (site r i)

abbrev VertMany (u : (ι → Packet a) → Packet b) : Prop :=
  VertVia (fun r => r) (fun f r i => f (r i)) u

/-! ## Closure and bounds -/

namespace FVert

variable {l m : TrigonometricField a →L[𝓒] TrigonometricField b}

theorem pack (h : FVert l) : Vert (Pack.map l) := ⟨l, h, fun _ _ => rfl⟩

theorem comp {n : TrigonometricField b →L[𝓒] TrigonometricField c}
    (hn : FVert n) (hl : FVert l) : FVert (n.comp l) where
  star_eq f := by rw [ContinuousLinearMap.comp_apply, hl.star_eq, hn.star_eq]; rfl
  dt' f := by rw [ContinuousLinearMap.comp_apply, hl.dt', hn.dt']; rfl
  dz' f := by rw [ContinuousLinearMap.comp_apply, hl.dz', hn.dz']; rfl
  point' f _ hx _ hf := hn.point' _ hx fun _ hy ht hz =>
    hl.point' _ hy fun x hx htx hzx => hf x hx (htx.trans ht) (hzx.trans hz)

open ContinuousLinearMap

theorem add (hl : FVert l) (hm : FVert m) : FVert (l + m) where
  star_eq f := by rw [add_apply, hl.star_eq, hm.star_eq, add_apply, star_add]
  dt' f := by rw [add_apply, hl.dt', hm.dt', add_apply, map_add]
  dz' f := by rw [add_apply, hl.dz', hm.dz', add_apply, map_add]
  point' f _ hy _ hf := um_add (hl.point' _ hy hf) (hm.point' _ hy hf)

theorem id : FVert (ContinuousLinearMap.id 𝓒 (TrigonometricField a)) :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ hy _ h => h _ hy rfl rfl⟩

theorem smul (hl : FVert l) {x : 𝓡} (hx : ‖x‖ ≤ 1) : FVert (x • l) where
  star_eq f := by rw [smul_apply, hl.star_eq, smul_apply, star_smul, star_trivial x]
  dt' f := by rw [smul_apply, hl.dt', smul_apply, map_smul_of_tower]
  dz' f := by rw [smul_apply, hl.dz', smul_apply, map_smul_of_tower]
  point' f y hy _ hf := by
    rw [smul_apply, TrigonometricField.smul_apply]
    exact um_smul_left hx (hl.point' f hy hf)

theorem neg (hl : FVert l) : FVert (-l) := by
  simpa using hl.smul (x := -1) (by simp)

end FVert

namespace Vert
variable {m n : Packet a → Packet b}

theorem id : Vert (fun f : Packet a => f) := ⟨_, FVert.id, fun _ _ => rfl⟩

theorem comp {k : Packet b → Packet c} (hk : Vert k) (hm : Vert m) : Vert (fun f => k (m f)) := by
  obtain ⟨_, lk, ek⟩ := hk
  obtain ⟨_, lm, em⟩ := hm
  exact ⟨_, lk.comp lm, fun f i => by rw [ek, em]; rfl⟩

theorem add (hm : Vert m) (hn : Vert n) : Vert (fun f => m f + n f) := by
  obtain ⟨_, lm, em⟩ := hm
  obtain ⟨_, ln, en⟩ := hn
  exact ⟨_, lm.add ln, fun f i => by rw [Pack.add_apply, em, en]; rfl⟩

theorem neg (hm : Vert m) : Vert (fun f => -m f) := by
  obtain ⟨_, lm, em⟩ := hm
  exact ⟨_, lm.neg, fun f i => by rw [Pack.neg_apply, em]; rfl⟩

theorem point' (h : Vert m) (f : Packet a) {y} (hy : y ∈ b.dom) {i : Label} {r : ℝ}
    (hf : ∀ x ∈ a.dom, t x = t y → z x = z y → ‖f i x‖ ≤ r) :
    ‖m f i y‖ ≤ r := by
  obtain ⟨_, lm, em⟩ := h
  rw [em]
  exact lm.point' _ hy hf

theorem norm_coeff (h : Vert m) (f : Packet a) (i : Label) :
    ‖m f i‖ ≤ ‖f i‖ :=
  TrigonometricField.norm_le fun _ hy => h.point' _ hy
    fun _ _ _ _ => TrigonometricField.norm_apply_le _ _

theorem norm (h : Vert m) (f : Packet a) : ‖m f‖ ≤ ‖f‖ :=
  Pack.norm_le fun _ => (h.norm_coeff _ _).trans (Pack.norm_apply_le _ _)

theorem exists_clm (h : Vert m) :
    ∃ l : Packet a →L[𝓒] Packet b, m = l := by
  obtain ⟨l, -, em⟩ := h
  exact ⟨Pack.map l, funext fun f => Pack.ext (em f)⟩

theorem map_zero (h : Vert m) : m 0 = 0 := by
  obtain ⟨_, rfl⟩ := h.exists_clm
  exact _root_.map_zero _

theorem map_sum {ι : Type} (h : Vert m) (s : Finset ι) (f : ι → Packet a) :
    m (∑ i ∈ s, f i) = ∑ i ∈ s, m (f i) := by
  obtain ⟨_, rfl⟩ := h.exists_clm
  exact _root_.map_sum ..

theorem star (h : Vert m) (f : Packet a) : m (star f) = star (m f) := by
  obtain ⟨_, lm, em⟩ := h
  exact Pack.ext fun i => by rw [em, Pack.star_apply, lm.star_eq, Pack.star_apply, em]

theorem smul (hm : Vert m) {x : 𝓡} (hx : ‖x‖ ≤ 1) : Vert (fun f => x • m f) := by
  obtain ⟨_, lm, em⟩ := hm
  exact ⟨_, lm.smul hx, fun f i => by rw [Pack.smul_apply, em]; rfl⟩

theorem to_zero (hm : Vert m) : Vert (fun _ : Packet a => (0 : Packet b)) := by
  simpa only [add_neg_cancel] using hm.add hm.neg

end Vert

namespace VertVia

variable {site : R → ι → Packet a} {act : (Packet a → Packet a) → R → R}
variable {u v : R → Packet b}

theorem add (hu : VertVia site act u) (hv : VertVia site act v) :
    VertVia site act (fun r => u r + v r) where
  action := hu.action
  decomp := by
    obtain ⟨m, hm, em⟩ := hu.decomp
    obtain ⟨n, hn, en⟩ := hv.decomp
    exact ⟨_, fun i => (hm i).add (hn i),
      fun r => by rw [em, en, Finset.sum_add_distrib]⟩

theorem neg (hu : VertVia site act u) : VertVia site act (fun r => -u r) where
  action := hu.action
  decomp := by
    obtain ⟨m, hm, em⟩ := hu.decomp
    exact ⟨_, fun i => (hm i).neg, fun r => by rw [em, Finset.sum_neg_distrib]⟩

theorem post (hu : VertVia site act u) {g : Packet b → Packet c} (hg : Vert g) :
    VertVia site act (fun r => g (u r)) where
  action := hu.action
  decomp := by
    obtain ⟨m, hm, em⟩ := hu.decomp
    exact ⟨_, fun i => hg.comp (hm i), fun r => by rw [em, hg.map_sum]⟩

theorem smul (hu : VertVia site act u) {x : 𝓡} (hx : ‖x‖ ≤ 1) :
    VertVia site act (fun r => x • u r) :=
  hu.post (Vert.id.smul hx)

theorem single (h : ∀ f r i, site (act f r) i = f (site r i))
    {m : Packet a → Packet b} (hm : Vert m) (i : ι) :
    VertVia site act (fun r => m (site r i)) := by
  classical
  refine ⟨h, fun j => if i = j then m else fun _ => 0,
    fun j => by dsimp only; split; exact hm; exact hm.to_zero, fun r => ?_⟩
  simp only [ite_apply, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- To prove a property of the output, it suffices to prove it on
each input slot and show it is preserved by sums. -/
theorem via_sum (hu : VertVia site act u) {r : R} {P : Packet b → Prop}
    (hs : ∀ f : ι → Packet b, (∀ i, P (f i)) → P (∑ i, f i))
    (hm : ∀ i, ∀ m : Packet a → Packet b, Vert m → P (m (site r i))) :
    P (u r) := by
  obtain ⟨m, hv, em⟩ := hu.decomp
  rw [em]
  exact hs _ fun i => hm i _ (hv i)

theorem sum_nonempty {κ : Type} {s : Finset κ} (hs : s.Nonempty) {F : κ → R → Packet b}
    (hf : ∀ k ∈ s, VertVia site act (F k)) :
    VertVia site act (fun r => ∑ k ∈ s, F k r) := by
  obtain ⟨k, hk⟩ := hs
  have h0 : VertVia site act (0 : R → Packet b) := by
    simpa only [add_neg_cancel] using! (hf k hk).add (hf k hk).neg
  simp only [← Finset.sum_apply]
  exact Finset.sum_induction _ (VertVia site act) (fun _ _ => add) h0 hf

variable [Nonempty ι]

theorem point' (hu : VertVia site act u) (r : R) {y} (hy : y ∈ b.dom) {i : Label} {d : ℝ}
    (hr : ∀ j x, x ∈ a.dom → t x = t y → z x = z y → ‖site r j i x‖ ≤ d) :
    ‖u r i y‖ ≤ d := by
  obtain ⟨m, hm, em⟩ := hu.decomp
  rw [em, Pack.sum_apply]
  change ‖TrigonometricField.evL y _‖ ≤ _
  rw [map_sum]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonempty Finset.univ_nonempty
    fun j _ => (hm j).point' _ hy (hr j)

theorem norm (hu : VertVia site act u) (r : R) {d : ℝ}
    (hr : ∀ j, ‖site r j‖ ≤ d) : ‖u r‖ ≤ d := by
  exact hu.via_sum (P := fun z => ‖z‖ ≤ d)
    (fun _ h => IsUltrametricDist.norm_sum_le_of_forall_le_of_nonempty Finset.univ_nonempty
      (fun i _ => h i))
    (fun j _ h => (h.norm _).trans (hr j))

end VertVia

theorem VertMany.after {κ : Type} [Fintype κ] [Nonempty κ]
    {site : R → ι → Packet a} {act : (Packet a → Packet a) → R → R}
    {u : R → κ → Packet b} {v : (κ → Packet b) → Packet c}
    (hv : VertMany v)
    (hu : ∀ k, VertVia site act (fun r => u r k)) :
    VertVia site act (fun r => v (u r)) := by
  obtain ⟨m, hm, em⟩ := hv.decomp
  simp only [em]
  exact VertVia.sum_nonempty (F := fun k r => m k (u r k)) Finset.univ_nonempty
    fun k _ => (hu k).post (hm k)

theorem Vert.atIndex {u : Packet a → Packet b} (hu : Vert u) (i : ι) :
    VertMany (fun f => u (f i)) :=
  VertVia.single (fun _ _ _ => rfl) hu i

theorem VertMany.sumIndices {u : ι → Packet a → Packet b} (hu : ∀ i, Vert (u i)) (s : Finset ι) :
    VertMany (fun f => ∑ i ∈ s, u i (f i)) := by
  classical
  refine ⟨fun _ _ _ => rfl, fun i => if i ∈ s then u i else fun _ => 0, ?_, ?_⟩
  · intro i; dsimp only; split; exact hu i; exact (hu i).to_zero
  · intro r
    simp only [ite_apply, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

/-! ## Vertical maps commute with packet operations -/

open Packet

namespace Vert
variable {m : Packet a → Packet b}

theorem scale (h : Vert m) (r : Label → 𝓒) {C} (hr : ∀ i, ‖r i‖ ≤ C) (f) :
    m (Pack.scale r hr f) = Pack.scale r hr (m f) := by
  obtain ⟨_, _, em⟩ := h
  exact Pack.ext fun _ => by simp only [em, Pack.scale_apply, map_smul]

theorem da (h : Vert m) (f : Packet a) : m (da f) = da (m f) := h.scale ..

theorem part (h : Vert m) (p : Label → Prop) (f : Packet a) :
    m (f.part p) = (m f).part p := by
  obtain ⟨l, -, em⟩ := h
  have e : m = Pack.map l := funext fun _ => Pack.ext (em _)
  rw [e, Pack.map_part]

theorem mean (h : Vert m) (f : Packet a) : m (mean f) = mean (m f) := h.part ..

theorem pane (h : Vert m) (f : Packet a) : m (pane f) = pane (m f) := h.part ..

theorem map_add (h : Vert m) (f g : Packet a) : m (f + g) = m f + m g := by
  obtain ⟨_, rfl⟩ := h.exists_clm
  exact _root_.map_add ..

theorem kp (h : Vert m) (f : Packet a) : m (kp f) = kp (m f) := h.part ..

theorem boost (h : Vert m) (f : Packet a) : m (boost f) = boost (m f) := h.scale ..

theorem relax (h : Vert m) (f : Packet a) : m (relax f) = relax (m f) := h.scale ..

end Vert

namespace VertVia
variable {site : R → ι → Packet a} {act : (Packet a → Packet a) → R → R}
  {u : R → Packet b}

theorem commute (hu : VertVia site act u)
    (f : Packet a → Packet a) (g : Packet b →ₗ[𝓒] Packet b)
    (h : ∀ m : Packet a → Packet b, Vert m → ∀ p, m (f p) = g (m p))
    (r : R) :
    u (act f r) = g (u r) := by
  obtain ⟨m, hm, em⟩ := hu.decomp
  rw [em, em, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [hu.action, h _ (hm i)]

theorem star (hu : VertVia site act u) (r : R) : u (act star r) = star (u r) := by
  obtain ⟨m, hm, em⟩ := hu.decomp
  rw [em, em, star_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [hu.action, (hm i).star]

theorem da (hu : VertVia site act u) (r : R) : u (act da r) = da (u r) :=
  hu.commute _ Packet.da.toLinearMap (fun _ h => h.da) _

theorem mean (hu : VertVia site act u) (r : R) : u (act mean r) = mean (u r) :=
  hu.commute _ Packet.mean.toLinearMap (fun _ h => h.mean) _

theorem pane (hu : VertVia site act u) (r : R) : u (act pane r) = pane (u r) :=
  hu.commute _ Packet.pane.toLinearMap (fun _ h => h.pane) _

theorem kp (hu : VertVia site act u) (r : R) : u (act kp r) = kp (u r) :=
  hu.commute _ Packet.kp.toLinearMap (fun _ h => h.kp) _

theorem boost (hu : VertVia site act u) (r : R) : u (act boost r) = boost (u r) :=
  hu.commute _ Packet.boost.toLinearMap (fun _ h => h.boost) _

theorem relax (hu : VertVia site act u) (r : R) : u (act relax r) = relax (u r) :=
  hu.commute _ Packet.relax.toLinearMap (fun _ h => h.relax) _

end VertVia
end

/-! ## Specialize to horizontal frames

Wrappers (`point` vs `point'` etc.) because this is the principal application
and in proofs it's useful to avoid the conversion between product of fibers
and fiber of the product frame.
-/

section
open HarmonicTransfer.Frame (t z et ez)
open Packet
variable [Frame X] [Frame Y]

namespace FVert

variable {l : TrigonometricField a →L[𝓒] TrigonometricField b}

theorem dt (h : FVert l) (f) : l (TrigonometricField.pd et f) =
    TrigonometricField.pd et (l f) := h.dt' f
theorem dz (h : FVert l) (f) : l (TrigonometricField.pd ez f) =
    TrigonometricField.pd ez (l f) := h.dz' f

theorem point (h : FVert l) (f : TrigonometricField a) {y} (hy : y ∈ b.dom) {r : ℝ}
    (hf : ∀ x ∈ a.dom, t x = t y → z x = z y → ‖f x‖ ≤ r) :
    ‖l f y‖ ≤ r := h.point' f hy hf

end FVert

namespace Vert
variable {m : Packet a → Packet b}

theorem point (h : Vert m) (f : Packet a) {y} (hy : y ∈ b.dom) {i : Label} {r : ℝ}
    (hf : ∀ x ∈ a.dom, t x = t y → z x = z y → ‖f i x‖ ≤ r) :
    ‖m f i y‖ ≤ r :=
  h.point' f hy hf

theorem dt (h : Vert m) (f : Packet a) : m (dt f) = dt (m f) := by
  obtain ⟨_, lm, em⟩ := h
  exact Pack.ext fun i => by rw [em, pd_apply, lm.dt, pd_apply, em]

theorem dz (h : Vert m) (f : Packet a) : m (dz f) = dz (m f) := by
  obtain ⟨_, lm, em⟩ := h
  exact Pack.ext fun i => by rw [em, pd_apply, lm.dz, pd_apply, em]

theorem red (h : Vert m) (f : Packet a) : m (red f) = red (m f) := by
  rw [red_eq, h.map_add, h.relax, h.dz, h.mean, h.pane, red_eq]

theorem gz (h : Vert m) (f : Packet a) : m (gz f) = gz (m f) := by
  rw [gz_eq, h.map_add, h.boost, h.mean, h.dz, h.pane, gz_eq]

end Vert

namespace VertVia

variable {site : R → ι → Packet a} {act : (Packet a → Packet a) → R → R}
variable {u v : R → Packet b}

theorem dt (hu : VertVia site act u) (r : R) : u (act dt r) = dt (u r) :=
  hu.commute _ Packet.dt.toLinearMap (fun _ h => h.dt) _

theorem dz (hu : VertVia site act u) (r : R) : u (act dz r) = dz (u r) :=
  hu.commute _ Packet.dz.toLinearMap (fun _ h => h.dz) _

theorem red (hu : VertVia site act u) (r : R) : u (act red r) = red (u r) :=
  hu.commute _ Packet.red.toLinearMap (fun _ h => h.red) _

theorem gz (hu : VertVia site act u) (r : R) : u (act gz r) = gz (u r) :=
  hu.commute _ Packet.gz.toLinearMap (fun _ h => h.gz) _

variable [Nonempty ι]

theorem point (hu : VertVia site act u) (r : R) {y} (hy : y ∈ b.dom) {i : Label} {d : ℝ}
    (hr : ∀ j x, x ∈ a.dom → t x = t y → z x = z y → ‖site r j i x‖ ≤ d) :
    ‖u r i y‖ ≤ d :=
  hu.point' r hy hr

end VertVia
end

/-! ## Rates -/

variable [Frame X] [Frame Y]
open HarmonicTransfer.Frame (t z)

namespace FVert

open TrigonometricField
variable {l : TrigonometricField a →L[𝓒] TrigonometricField b}

theorem congr_mul (h : FVert l) (f g : TrigonometricField a) {y} (hy : y ∈ b.dom) (c : 𝓒)
    (he : ∀ x ∈ a.dom, t x = t y → z x = z y → f x = c * g x) :
    l f y = c * l g y := by
  have hz : ‖l (f - c • g) y‖ ≤ 0 :=
    h.point _ hy fun x hx ht hz => norm_le_zero_iff.mpr (sub_eq_zero.mpr (he x hx ht hz))
  rw [map_sub, map_smul] at hz
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hz)

theorem rate (h : FVert l) {v w} (ρ : 𝓡 → 𝓡 → ℝ)
    (hd : ∀ f, l (pd v f) = pd w (l f)) {f}
    (hf : Rate v (fun x => ρ (t x) (z x)) f) :
    Rate w (fun y => ρ (t y) (z y)) (l f) := by
  obtain ⟨r, hb⟩ := hf
  refine ⟨r, fun y hy n => ?_⟩
  rw [pdn_map (fun g => (hd g).symm)]
  exact h.point _ hy fun x hx ht hz => by
    dsimp only
    rw [← ht, ← hz]
    exact hb x hx n

end FVert
end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
