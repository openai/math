module
public import OAI.NumberTheory.EllipticRank.FQ.Kiln.Edge

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Forge
open FQ Gems OAI.NumberTheory.RankCircuits NSA Growth Flow Press Engine
set_option synthInstance.maxSize 4096

abbrev Coin (F : Frame) (a : Shape F.g) :=
  Σ t : F.C.Tok, t.shape.Iso a

namespace Coin

variable {F : Frame} {a : Shape F.g}

abbrev batch (s : Coin F a) : Bundle F.C.tokens a :=
  (Bundle.single F.C.tokens s.1).turn s.2

@[simp] theorem total (s : Coin F a) (g : F.C.Tok → ℝ) :
    s.batch.l.total g = g s.1 :=
  Fintype.sum_unique (fun _ : Unit => g s.1)

@[simp] theorem depth (s : Coin F a) :
    dmax F s.batch.l = s.1.depth := by
  apply eq_of_forall_ge_iff; intro d
  rw [dmax_le]
  exact ⟨fun h => h.2 (),fun h => ⟨(Nat.cast_nonneg _).trans h,fun _ => h⟩⟩

variable (F) (a) (h : a.vol ≤ F.s.M)

def pad : Coin F a :=
  ⟨.seed (F.zero a h).choose, (F.zero a h).choose_spec.1.some⟩

@[simp] theorem depth_pad : (pad F a h).1.depth = 0 := rfl

theorem fits_pad : (pad F a h).1.Fits F.s.M := F.vol_le _

theorem rate_pad (w) :
    |(F.reader.table w).rkey (pad F a h).1| ≤ (F.s.M : ℝ)⁻¹ := by
  have p := (F.reader.blanket w).fresh (.key (F.zero a h).choose)
  rw [(F.zero a h).choose_spec.2.1,sub_zero] at p
  exact p

theorem fee_pad (w) :
    F.reader.fee w (pad F a h).1 = 0 :=
  le_antisymm ((F.reader.cap w).offer (F.zero a h).choose |>.trans_eq
    (F.zero a h).choose_spec.2.2) ((F.reader.cap w).nn _)

end Coin

attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi
open HX.Knobs

variable {z : Input} {a b : z.sig.Wire}

@[internal] def stamps (a : z.sig.Wire) : Obj.{0} :=
  ★[F := z.f, a := a.val](Coin F a)

/-- One token with wiring isomorphism. -/
abbrev Stamp (a : z.sig.Wire) : Type := stamps a

namespace Stamp
variable (s : Stamp a)

@[internal] def batch : Batch a := ★(s.batch)
@[internal] def depth := s.batch.depth
@[internal] def Fits := s.batch.Fits
abbrev Ready := s.batch.Ready

@[simp] theorem count : s.batch.count = 1 := by
  standardize; simp only [Coin.batch,slot_simp]; norm_num

@[trop_trigger depth] theorem depth_nn : 0 ≤ s.depth := s.batch.depth_nn

theorem ready (f : s.Fits) (d : s.depth ≼ z.A) : s.Ready :=
  s.batch.ready (by rw [count]; trop) d f

/-- Depth-zero presentation of bottom. -/
@[internal] def pad (a : z.sig.Wire) : Stamp a :=
  ★[F := z.f, a := a.val, h := show z.sz a ≤ z.M by trop](Coin.pad F a h)

@[legal] theorem legal_pad : Legal (@pad z) := by legal

@[simp] theorem depth_pad : (pad a).depth = 0 := by standardize; simp

theorem pad_fits : (pad a).Fits := by standardize; exact fun _ => Coin.fits_pad _ _ (by assumption)

theorem pad_ready (a : z.sig.Wire) : (pad a).Ready :=
  ready _ pad_fits (by rw [depth_pad]; trop)

end Stamp

namespace Batch

@[internal] def pad (a : z.sig.Wire) := (Stamp.pad a).batch

@[legal] theorem legal_pad : Legal (@pad z) := by legal

theorem pad_ready (a : z.sig.Wire) : (pad a).Ready := Stamp.pad_ready _

@[simp] theorem depth_pad : (pad a).depth = 0 := Stamp.depth_pad

theorem rate_pad (ω : Oracle.Eye) : (pad a).rate ω = 0 := by
  refine ((pad_ready a).rate_reads ω).aeq reads_zero on_true ?_
  intro w _
  rw [iconst_apply]
  have : |(pad a).stage.rateRead w| ≤ z.M⁻¹ := by
    std_named [F := z.f,a := a.val,h := show z.sz a ≤ z.M from by trop]
    change |(Coin.pad F a h).batch.l.total (F.reader.table w).rkey| ≤ _
    rw [Coin.total]; exact Coin.rate_pad F a h w
  trop

@[simp] theorem pane_pad (ω : Oracle.Eye) (v : Mode z) :
    (pad a).pane ω v (pad_ready _) = ⊥ := by
  rw [← HX.Zone.dim_eq_zero, pane_dim,rate_pad,mul_zero]

@[simp] theorem sale_pad (ω : Oracle.Eye) :
    (pad a).sale ω (pad_ready _) = ⊥ := pane_pad ..

@[simp] theorem zone_pad : (pad a).zone (pad_ready _) = ⊥ := sale_pad ..
