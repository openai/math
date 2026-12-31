module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Play.Act
public import OAI.NumberTheory.Langlands.Fly
public import OAI.NumberTheory.Langlands.Jensen.Stile
import OAI.NumberTheory.Langlands.TitsMap

/-!
Thermal and local feedback.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel

namespace Play

open CategoryTheory.Langlands

open scoped Ac
open LForm BLine Jensen Rack

variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LocalCore C]
    [SemTensor C] [TailTensor C] [LengthComplete C]
  {D : Ac.{0}} [Abel D] [TauDepth D] [Measured D] [LocalCore D]
    [SemTensor D] [TailTensor D] [LengthComplete D]
  [GenericKit.{0}]
  [LMS.CompletionTheory.{0}] [FBComplement D]
  {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
  {P Q R : FG C} {L N : LForm P} {M : LForm Q}
variable {p : Play C D} {U V : Set (BLine K)} {g : Gens (FB.system D) K} {i : Side}
  {x x' : K → Cell L} {y : K → Cell M} {d d' : K → ℝ}

namespace Star

open Geometry.Langlands

lemma sum (hx : p.Star U g x) (hy : p.Star U g y) :
    p.Star U g (fun z => Cell.sum (x z) (y z)) := by
  unfold Star at *
  simp only [echo_sum]
  exact ((hx.sum hy).reframe _).rebase _

lemma tensor (hx : p.Star U g x) (hy : p.Star U g y) :
    p.Star U g (fun z => Cell.tensor (x z) (y z)) := by
  unfold Star at *
  simp only [echo_tensor]
  exact ((hx.tensor hy).reframe _).rebase _

lemma reframe (hx : p.Star U g x) (e : IsoA P Q) :
    p.Star U g (fun z => Cell.reframe e (x z)) := by
  unfold Star at *
  simp only [echo_reframe]
  exact (hx.reframe _).rebase _

lemma rebase (hx : p.Star U g x) (e : EBT.Same (Finish.mk L) (Finish.mk N)) :
    p.Star U g (fun z => EBT.Cell.rebase e (x z)) := by
  unfold Star at *
  simp only [echo_rebase]
  exact hx.rebase _

lemma shift [IsAlgClosed K] (hx : p.Star U g x) {f} (hf : HarmOn U f) :
    p.Star U g (fun z => shift (x z) (f z)) := by
  unfold Star at *
  simp only [echo_shift]
  exact hx.shift hf

end Star

lemma Star.congr (hx : p.Star U g x) (o : IsOpen U)
    (h : ∀ z, pt z ∈ U → x z = x' z) : p.Star U g x' :=
  CellMarkOn.congr hx o fun z hz => congrArg _ (h z hz)

lemma Star.reg (hx : p.Star U g x) : RegOn U x := by
  unfold Star at hx
  refine ⟨fun z hz =>
    p.isometry_echo.isEmbedding.isInducing.continuousAt_iff.mpr (hx.reg.cont z hz), ?_⟩
  intro a ha
  simpa only [← p.echo_zero, p.isometry_echo.dist_eq] using hx.reg.bounded a ha

variable [NatTransferWorks.{0,0}]

lemma Star.ray_const [BT.AptAPI.{0}] [MarkGeoAPI.{0,0}]
    (hx : p.Star U g x) (ξ : Tits (Cell L)) (o : Cell L)
    (h : HarmOn U (fun z => ξ.busemann o (x z))) (t : ℝ) :
    p.Star U g (fun z => ξ.ray (x z) t) := by
  have := BT.cat (Cell L)
  have := BT.cat (Cell (p.form L))
  unfold Star at *
  simp only [← titsMap_ray p.isometry_echo]
  exact hx.ray_const _ (p.echo o) (by simpa only [titsMap_busemann p.isometry_echo]) t

omit [NatTransferWorks] in
lemma Star.of_both (hx : ∀ i, p.Lit U g i x) (r : RegOn U x) : p.Star U g x :=
  cellMarkOn_of_signed fun i => CellWeakOn.signed (hx i) (r.map p.isometry_echo.lipschitzWith)

lemma Lit.star (hx : p.Lit U g i x) (r : RegOn U x)
    (h : HarmOn U (fun z => rk (x z))) : p.Star U g x :=
  (CellWeakOn.signed hx (r.map p.isometry_echo.lipschitzWith)).mark (by simpa only [rk_echo])

omit [NatTransferWorks] in
lemma Star.limit [IsAlgClosed K]
    (o : IsOpen U)
    (h : ∀ b : Box K, b.set ⊆ U → ∀ ε > 0, ∃ w, p.Star b.set g w ∧
      ∀ z, pt z ∈ b.set → dist (x z) (w z) ≤ ε) : p.Star U g x :=
  CellMarkOn.of_approx o fun b hb ε he =>
    let ⟨_,hw,k⟩ := h b hb ε he
    ⟨_, hw, fun z hz => (p.isometry_echo.dist_eq _ _).trans_le (k z hz)⟩

variable {G : Set (BLine K) → Gens (FB.system D) K} {S : Set (BLine K)}

lemma Star.of_locally (c : Stile.Closed S G) (o : IsOpen U) (s : U ⊆ S)
    (h : ∀ a ∈ U, ∃ V, a ∈ V ∧ IsOpen V ∧ V ⊆ U ∧ p.Star V (G V) x) :
    p.Star U (G U) x := by
  obtain ⟨_, M, _, ⟨r⟩⟩ := (p.form L).slot
  suffices k : CellMarkOn U (G U) (fun z => Cell.sum (0 : Cell M) (p.echo (x z))) from
    cellMarkOn_of_signed fun i => (k.signed i).snd
  apply (cellMarkOn_coord r).mpr
  apply (c.mem_iff o s).mp
  apply c.localMem o s
  intro a ha
  obtain ⟨V,va,vo,vs,hx⟩ := h a ha
  exact ⟨V,va,vo,vs,(cellMarkOn_coord r).mp (CellMarkOn.sum (.const _) hx)⟩

lemma Star.mono (c : Stile.Closed S G) (o : IsOpen U) (s : U ⊆ S) (hx : p.Star U (G U) x)
    (vo : IsOpen V) (vs : V ⊆ U) : p.Star V (G V) x := by
  obtain ⟨_, M, _, ⟨r⟩⟩ := (p.form L).slot
  suffices k : CellMarkOn V (G V) (fun z => Cell.sum (0 : Cell M) (p.echo (x z))) from
    cellMarkOn_of_signed fun i => (k.signed i).snd
  apply (cellMarkOn_coord r).mpr
  apply (c.mem_iff vo (vs.trans s)).mp
  exact c.anti o s vo vs _
    ((c.mem_iff o s).mpr ((cellMarkOn_coord r).mp (CellMarkOn.sum (.const _) hx)))

lemma star_asCell (c : Stile.Closed S G) (o : IsOpen U) (s : U ⊆ S)
    {A : Row (FB C)} {u} :
    p.Star U (G U) (fun z => A.asCell (u z)) ↔ u ∈ p.cast (G U) A := by
  refine ⟨?_, Star.gen (c.onOpen o s)⟩
  unfold Star
  simp only [echo_asCell]
  intro h
  apply (c.mem_iff o s).mpr
  apply cellMarkOn_asCell.mp
  exact h.rebase (back (p.good.form_base _ _).symm)

end Play

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel
