module
public import OAI.NumberTheory.EllipticRank.FQ.Kiln.Pick

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Forge
open FQ Gems OAI.NumberTheory.RankCircuits NSA Growth Flow Press Engine
set_option synthInstance.maxSize 4096

set_option allowUnsafeReducibility true
attribute [local reducible] HX.Knobs.prod HX.Knobs.pi FQ.Input.pair FQ.Input.pairShape FQ.Input.reg
open HX.Knobs

variable {z : Input} {a b : z.sig.Wire}

namespace Batch
variable (x : Batch (prod a b))

@[internal] def low : Stamp a := ★[F := z.f](Pick.k F x)
@[internal] def high : Stamp b := ★[F := z.f](Pick.i F x)

@[simp] theorem depth_low : x.low.depth = x.depth + 1 := by
  fqstd; rw [Coin.depth]; exact Pick.depth F x

@[simp] theorem depth_high : x.high.depth = x.depth + 1 := by
  fqstd; rw [Coin.depth]; exact Pick.depth F x

variable {x}
namespace Ready

theorem goodPick (h : x.Ready) :
    ★[F := z.f](F.toPalette.GoodFork (Pick.fork F x)) := by
  have m : z.sz (prod a b) ≤ z.M := by trop
  have d : x.depth + 1 ≤ z.J := by trop [h.depth]
  std_named [F := z.f,f := h.fits,s := h.good] with m d
  rw [← Pick.depth] at d
  exact ⟨Pick.fits F x s.1 m f, by exact_mod_cast d⟩

theorem low (h : x.Ready) : x.low.Ready :=
  x.low.ready (by std_named [g := h.goodPick]; exact fun _ => g.1)
    (by rw [depth_low]; trop [h.depth])

theorem high (h : x.Ready) : x.high.Ready :=
  x.high.ready (by std_named [g := h.goodPick]; exact fun _ => g.1)
    (by rw [depth_high]; trop [h.depth])

end Ready

@[internal] def cutting (x : Batch (prod a b)) (w : Oracle.Worlds) :=
  ★[F := z.f](Pick.Cut F x (F.reader.table w))

theorem cut_on (h : x.Ready) : On z x.cutting := by
  unfold On
  std_named [F := z.f, g := h.goodPick]
  exact ⟨.cut _ g,trivial,fun w => Pick.cut _ _ (F.reader.blanket w).toInvariant⟩

end Batch

@[internal] def slack (a : z.Reg) := z.M⁻¹ + z.sz a / z.Gbig

theorem reads_slack {ω : Oracle.Eye} {r s : Oracle.Read} {x y : z.G.R}
    {p : Oracle.Worlds → Prop} (hr : Reads z ω r x) (hs : Reads z ω s y) (hp : On z p)
    (a : z.Reg) (h : ∀ w, p w → r w ≤ s w + slack a) : x ≤ y := by
  unfold slack at h
  exact hr.ale hs hp fun w e => by trop [h w e]

theorem reads_exact {ω : Oracle.Eye} {r s : Oracle.Read} {x y : z.G.R}
    {p : Oracle.Worlds → Prop} (hr : Reads z ω r x) (hs : Reads z ω s y) (hp : On z p)
    (h : ∀ w, p w → |r w - s w| ≤ z.M⁻¹) : x = y :=
  hr.aeq hs hp fun w e => by trop [h w e]

namespace Batch
variable {x : Batch (prod a b)} (ω : Oracle.Eye)

theorem dim_split (h : x.Ready) :
    (x.sale ω h).dim =
      (x.low.batch.sale ω h.low).dim + (x.high.batch.sale ω h.high).dim := by
  refine reads_exact (dim_reads ..) ((dim_reads ..).add (dim_reads ..)) (cut_on h) ?_
  standardize; exact fun _ k => k.rate

theorem high_eq (h : x.Ready) :
    x.high.batch.sale ω h.high = (x.sale ω h).image (snd a b) := by
  symm
  apply HX.Zone.eq_of_le_of_dim_ge
  · rw [← sup_dim_test]
    refine reads_slack (fringe_sale ..).reads (dim_reads ..) (cut_on h) (prod a b) ?_
    standardize; exact fun _ k => k.abs_img
  · refine ge_of_eq (reads_exact (sale_record ..).reads (dim_reads ..) (cut_on h) ?_)
    standardize; exact fun _ k => k.proj

theorem low_eq (h : x.Ready) :
    (x.low.batch.sale ω h.low).image (inl a b) = (x.sale ω h).ker (snd a b) := by
  apply HX.Zone.eq_of_le_of_dim_ge
  · have le : (x.low.batch.sale ω h.low).image (inl a b) ≤ x.sale ω h := by
      rw [← sup_dim_test]
      refine reads_slack (fringe_sale ..).reads (dim_reads ..) (cut_on h) (prod a b) ?_
      standardize; exact fun _ k => k.abs_ker
    rw [HX.Zone.image_le_iff] at *
    intro p hp; exact HX.Zone.mem_ker.mpr ⟨le hp,by simp⟩
  · rw [HX.dim_isWeight.image_retract _ _ (fst a b) (by standardize; rfl)]
    apply le_of_eq
    apply add_right_cancel (b := ((x.sale ω h).image (snd a b)).dim)
    rw [HX.Zone.dim_ker_add_image, ← high_eq, dim_split]
