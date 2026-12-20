module
public import OAI.NumberTheory.EllipticRank.FQ.IndexLaw
public import OAI.NumberTheory.EllipticRank.Flux.Pool

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Flux

open Gems FQ OAI.NumberTheory.RankCircuits NSA HX Growth
open scoped OAI.NumberTheory.EllipticRank.FQ
set_option synthInstance.maxSize 4096
set_option allowUnsafeReducibility true
attribute [local reducible] HX.Knobs.prod HX.Knobs.pi Input.reg

variable {z : FQ.Input}

namespace Blend

/-- Boxing to ease transfer at dependent input. -/
def packer (F : Frame) (I : Type) (W : I → Shape F.g)
    (x : I → NSA.GermKit.D.{1})
    (B : Shape F.g) (h : ∀ i, (x i).type = Bundle F.C (W i))
    (e : ∃ _ : Finite I, B = Shape.pi W) :
    Bundle F.C B :=
  haveI : Finite I := e.choose
  letI := Fintype.ofFinite I
  (show B = _ from e.choose_spec) ▸ Bundle.pi (fun i => cast (h i) (x i).val)

variable {I : NSA.Obj.{0}} {W : I → z.Reg}

@[internal] def box (x : ∀ i, z.Ore (W i)) : I ⟶ᵢ Dyn.{1} :=
  opack fun i => ibox (x i)

variable [z.G.Small I]

theorem box_wt (x : ∀ i, z.Ore (W i)) (hw : Legal W) (hx : Legal x) :
    ★[F := z.f, W := z.skeleton W, x := box x](∀ i, (x i).type = Bundle F.C (W i)) := by
  obtain ⟨W,h,rfl⟩ := z.unpack hw
  obtain ⟨x,e,rfl⟩ := hx.sections
  standardize
  intro i; rfl

/-- Product ore. -/
@[internal] def orePi (x : ∀ i, z.Ore (W i))
    (hw : Legal W := by legal) (hx : Legal x := by legal) :
    z.Ore (z.many W) :=
  ★[F := z.f, w := z.skeleton W, x := box x, B := (z.many W).val,
    ht := box_wt x hw hx, e := z.packs W hw](packer F I w x B ht e)

@[legal] theorem legal_orePi :
    Legal (fun (W : I → z.Reg) (x : ∀ i, z.Ore (W i)) (hw : Legal W) (hx : Legal x) =>
      orePi x hw hx) := by
  legal_intro P W hW x hx hw h hw' hx'
  have hI := (plot_internal (A := fixed (Type 0)) (fun _ : P => I)).mpr (isInternal_const P I)
  legal

variable (x : ∀ i, z.Ore (W i))

theorem proj (i : I) (hw : Legal W := by legal) (hx : Legal x := by legal) :
    ★[y := orePi x hw hx, u := x i, f := z.eval W i](Projects y u f) := by
  obtain ⟨W,h,rfl⟩ := z.unpack hw
  obtain ⟨x,e,rfl⟩ := hx.sections
  std_named [pw := z.packs (z.reg W h)]
  rcases pw with ⟨fin,rfl⟩
  simp [packer]
  exact ⟨⟨Sigma.mk (β := fun i => (x i).l.I) i, sigma_mk_injective⟩, fun _ => rfl,fun _ _ => rfl⟩

/-- Meets noise eligibility (same test as `Quote.Eligible` in `Normalize`). -/
@[internal] def Admits (r : Pool z) {a : z.Reg} (y : z.Ore a) : Prop :=
  ★[book := r.book](∀ i, book (y.l.slot i))

theorem admits (r : Pool z) (he : ∀ i, Admits r (x i))
    (hw : Legal W := by legal) (hx : Legal x := by legal) :
    Admits r (orePi x hw hx) := by
  obtain ⟨W,h,rfl⟩ := z.unpack hw
  obtain ⟨x,e,rfl⟩ := hx.sections
  std_named [pw := z.packs (z.reg W h)] with he
  rcases pw with ⟨fin,rfl⟩
  rintro ⟨i,s⟩
  exact he i s

private theorem sizes (hw : Legal W) (hx : Legal x) :
    letI := z.G.small_hFinite I
    z.countOre (orePi x hw hx) = hsum (fun i => z.countOre (x i)) ∧
    z.normOre (orePi x hw hx) = hsum (fun i => z.normOre (x i)) := by
  obtain ⟨W,h,rfl⟩ := z.unpack hw
  obtain ⟨x,e,rfl⟩ := hx.sections
  std_named [pw := z.packs (z.reg W h)]
  rcases pw with ⟨fin,rfl⟩
  let := Fintype.ofFinite I
  simp [packer,Frame.normOre,SlotList.total,SlotList.size,Bundle.pi,SlotList.pi,SlotList.ofFamily]
  constructor
  · change ((Fintype.card ((i : I) × (x i).l.I)) : ℝ) = _
    rw [Fintype.card_sigma, Nat.cast_sum]
  · exact Fintype.sum_sigma _

theorem fine (hf : ∀ i, z.Fine (x i))
    (hw : Legal W := by legal) (hx : Legal x := by legal) : z.Fine (orePi x hw hx) := by
  have := z.G.small_hFinite I
  have := Scale.sum_approx (f := fun i => z.G.res (z.countOre (x i)))
    (by legal) (fun i => Scale.res_approx (hf i))
  rw [←(sizes x hw hx).1] at this
  trop

/-- Projections give one inclusion, then dimension count (ore norms). -/
theorem ingot (m : Mill z) (hf : ∀ i, z.Fine (x i))
    (hw : Legal W := by legal) (hx : Legal x := by legal) :
    m.ingot (orePi x hw hx) = Zone.pi (fun i => m.useOre (x i) (hf i)) := by
  have := z.G.small_hFinite I
  have f := fine x hf
  apply Zone.eq_of_le_of_dim_ge
  · apply Zone.le_iff.mpr
    intro p hp
    simp (disch := licit) only [Zone.mem_pi]
    intro i
    have p := proj x i
    rw [Mill.useOre,←m.proj_ingot (y := x i) f (z.eval W i) (by standardize with p; exact p)]
    exact Zone.act_mem_image _ hp
  · rw [Zone.dim_pi _ hw (by legal)]
    have e := Scale.sum_approx (f := fun i => (m.useOre (x i) (hf i)).dim)
      (by legal) (fun i => m.dim_ingot (hf i))
    rw [←(sizes x hw hx).2] at e
    exact le_of_eq (Scale.R.eq_iff.mpr (e.symm.trans (m.dim_ingot f)))
