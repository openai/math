module
public import OAI.NumberTheory.BSD.RADCOM.C02.Book.Enc
import OAI.NumberTheory.BSD.RADCOM.C02.Book.Arrow
import OAI.NumberTheory.BSD.RADCOM.C02.Book.Flip
import OAI.NumberTheory.BSD.RADCOM.C14.Back.Register
import OAI.NumberTheory.BSD.RADCOM.C14.NFlag.Tensor
import OAI.NumberTheory.HeckeWeil.Information.Law

/-!
# Transport to encoded readings
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.Book.Enc

open OAI.NumberTheory.HeckeWeil AR Information BookData Sheet

variable {W : Coh} [W.Metric] (B : W.Book)

lemma r_bit (n : ℕ) : W.r (B.bit ^ n) = 1 := by
  induction n with
  | zero => rw [pow_zero, r_one]
  | succ n ih => rw [pow_succ, r_mul, ih, B.rank, mul_one]

lemma rk_bit (n : ℕ) : (W.η.ob (B.bit ^ n)).rk = 1 := r_bit B n

lemma neutral_pow [W.TensorCompat] (n : ℕ) : W.Neutral (B.bit ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact W.neutral_one
  | succ n ih => rw [pow_succ]; exact ih.mul B.neutral

variable {B} {α β γ α' β' : Type} (e : B.Enc α) (f : B.Enc β)

attribute [local wt] src_link tgt_link iso src_perm tgt_perm perm_iso

public lemma rank' : W.r e.box = 1 := (W.r_iso e.on e.iso).trans (r_bit ..)

public lemma register' [W.Strict] [W.TensorCompat] : W.Register e.box :=
  ⟨(neutral_pow B e.n).of_iso (by wt) (e.iso.inv), by rw [rank']; exact zero_lt_one⟩

def send (x : (W.η.ob (B.bit ^ e.n)).Flag) : W.G.Back.NFlag :=
  (W.Harr e.link.back).act (flip x)

lemma read_send (r : α → β) :
    e.read r = e.send ((B.page e.n).read (r ∘ e.label.symm)) :=
  (e.readAux r).prop

variable [BackAPI]

@[local wt] lemma host_send (x) : (e.send x).host = W.H e.box := by
  unfold send; wt

public lemma host_read' (r : α → β) : (e.read r).host = W.H e.box := by
  rw [read_send]; wt

attribute [local wt] host_read'

lemma iso_Harr_link : (W.Harr e.link.back).Iso := by wt

lemma send_zero : e.send 0 = (W.H e.box).anchor 0 := by
  rwₒ [send, flip_zero (rk_bit ..), e.iso_Harr_link.push.anchor]
  congr 1; wt

lemma send_cadd [StrikeAPI] (x y) :
    e.send (cadd x y) = e.send x + e.send y := by
  rwₒ [send, flip_cadd (rk_bit ..), e.iso_Harr_link.push.add]; rfl

lemma send_displ [StrikeAPI] (x y) :
    (e.send x).displ (e.send y) = displ y x := by
  rwₒ [send, send, e.iso_Harr_link.push.displ, flip_displ (rk_bit ..)]

lemma send_d₂ [StrikeAPI] (x y) :
    (e.send x).d₂ (e.send y) = dist x y := by
  rwₒ [send, send, e.iso_Harr_link.push.d₂, flip_dist (rk_bit ..)]

lemma free_flip {A : W.C.Ob} (r : (W.η.ob A).rk = 1) (a : W.Neutral A)
    {x : (W.η.ob A).Flag} (h : W.BookClear A x) (t : ℝ) :
    W.Free A ((flip x).cut t) := by
  rw [cut_flip r]
  refine a.closed_free.mem_of_tendsto
    ((((W.η.ob A).continuous_perp.comp continuous_subtype_val).tendsto _).comp
      (tendsto_cut_right x (-t)))
    (.of_forall (fun s => ?_))
  exact Clear.free_perp ⟨(h s).1, a, (h s).2⟩

lemma send_free [W.Strict] [W.TensorCompat] {x} (h : W.BookClear (B.bit ^ e.n) x) :
    W.FreeF e.box (e.send x) := by
  refine ⟨by wt, fun t => ?_⟩
  rwₒ [send, Arr.Iso.cut_act]
  exact (free_flip (rk_bit ..) (neutral_pow ..) h t).map (register' _).neutral (by wt)

open ProbabilityTheory

lemma send_law [StrikeAPI] {x v} (h : displ 0 x = gaussianReal 0 v) :
    (e.send x).law = gaussianReal 0 v := by
  have a : (e.send x).law = (e.send 0).displ (e.send x) := by
    rw [send_zero]
    flag_at (W.H e.box)
    rw [anchor_zero]
  rw [a, send_displ, ← displ_rev, h, gaussianReal_map_neg, neg_zero]

lemma act_flip {A D : W.C.Ob} {a : W.C.Arr} (on : a :ₒ A ⟶ D) (i : a.Iso)
    (ra : (W.η.ob A).rk = 1) (rd : (W.η.ob D).rk = 1)
    (x : (W.η.ob A).Flag) (y : (W.η.ob D).Flag)
    (h : ∀ t, (W.η.arr a).map (x.atCut t) = y.atCut t) :
    (W.Harr a.back).act (flip y) = flip x := by
  apply ae_ext (by wt)
  have ha : W.η.arr a :ₒ W.η.ob A ⟶ W.η.ob D := by wt
  filter_upwards [ae_flip ra x, ae_flip rd y] with t hx hy
  have hu : x.atCut t ≤ (W.η.arr a).src.full := by rw [ha.src]; exact x.atCut_le t
  rwₒ [Arr.Iso.cut_act, hy, hx, Harr_back, ← ha.perp_comap, ← h, Arr.Mono.comap_map _ hu]

lemma act_send (g : α ≃ β)
    (x : (W.η.ob (B.bit ^ e.n)).Flag) (y : (W.η.ob (B.bit ^ f.n)).Flag)
    (h : ∀ t, (W.η.arr (perm B (e.code f g))).map (x.atCut t) = y.atCut t) :
    (W.Harr (e.arrow f g)).act (f.send y) = e.send x := by
  rwₒ [arrow_eq, send, ← Arr.act_comp, ← Harr_comp, ← Arr.back_comp,
    ← Arr.comp_assoc, f.iso.comp_inv, Arr.id_comp, Arr.back_comp, Harr_comp, Arr.act_comp,
    act_flip (perm_on ..) (perm_iso ..) (rk_bit ..) (rk_bit ..) x y h]
  rfl

omit [BackAPI] in
lemma uniform_label {r : α → β} (hr : Uniform r) :
    Uniform (r ∘ e.label.symm) :=
  hr.comp (uniform_equiv _)

public lemma act_read' (g : α ≃ β) {r : β → γ} (hr : Uniform r) :
    (W.Harr (e.arrow f g)).act (f.read r) = e.read (r ∘ g) := by
  rw [read_send, read_send]
  apply act_send
  have eq : (r ∘ g) ∘ e.label.symm = (r ∘ f.label.symm) ∘ e.code f g := by
    ext z; simp [code]
  rw [eq]
  exact perm_read B _ (f.uniform_label hr)

section Prod

variable [W.Strict]

lemma flip_pad {A D Z : W.C.Ob} (e : Z = A * D)
    (rz : (W.η.ob Z).rk = 1) (ra : (W.η.ob A).rk = 1)
    (z : (W.η.ob Z).Flag) (x : (W.η.ob A).Flag)
    (h : ∀ t, z.atCut t = x.atCut t * (W.η.ob D).full) :
    flip z = (flip x).rr (W.H D) := by
  apply ae_ext (by wt)
  filter_upwards [ae_flip rz z, ae_flip ra x] with t hz hx
  rwₒ [hz, h, NFlag.cut_rr, hx, e, W.η.ob_mul, Ob.perp_mul_full (x.atCut_le t),
    Cut.rmul_eq_mul]
  rfl

lemma send_pad (z) (x)
    (h : ∀ t, OAI.NumberTheory.ShaFiniteness.F.atCut z t = OAI.NumberTheory.ShaFiniteness.F.atCut x t * (W.η.ob (B.bit ^ f.n)).full) :
    (e.prod f).send z = (e.send x).rr (W.H f.box) := by
  have prod : B.bit ^ (e.prod f).n = B.bit ^ e.n * B.bit ^ f.n := pow_add ..
  have d : (W.Harr f.link.back).tgt = W.H f.box := by wt
  rwₒ [send, flip_pad prod (rk_bit ..) (rk_bit ..) _ x h,
    link_prod, Arr.back_mul, Harr_mul, NFlag.rr_eq,
    NFlag.act_mul, f.iso_Harr_link.push.anchor, d, NFlag.rr_eq]
  rfl

public lemma read_fst' {r : α → γ} (hr : Uniform r) :
    (e.prod f).read (fun z => r z.1) = (e.read r).rr (W.H f.box) := by
  rw [read_send, read_send]
  apply send_pad
  exact B.read_pad (m := f.n) rfl (e.uniform_label hr)

public lemma read_snd' {r : β → γ} (hr : Uniform r) :
    (e.prod f).read (fun z => r z.2) = (f.read r).ll (W.H e.box) := by
  have := (f.prod e).finite
  have := (f.prod e).nonempty
  have h : Uniform (fun z : β × α => r z.1) := hr.comp (uniform_fst _ _)
  refine ((e.prod f).act_read' (f.prod e) (Equiv.prodComm _ _) h).symm.trans ?_
  rwₒ [arrow_prodComm', Harr_swap, read_fst' _ _ hr, NFlag.rr_eq, NFlag.act_swap, NFlag.ll_eq]

end Prod

omit [BackAPI] in
public lemma read_map' {r : α → β} (hr : Uniform r) (g : β ≃ γ) :
    e.read (fun a => g (r a)) = e.read r := by
  rw [read_send, read_send]
  exact congrArg _ ((B.page e.n).read_map (e.uniform_label hr) g)

variable [StrikeAPI]

public lemma read_joint' {r : α → β} {s : α → γ}
    (hrs : Uniform (fun a => (r a, s a))) :
    e.read (fun a => (r a, s a)) = e.read r + e.read s := by
  rw [read_send, read_send, read_send, ← send_cadd]
  exact congrArg _ ((B.page e.n).read_joint (f := r ∘ e.label.symm) (g := s ∘ e.label.symm)
    (e.uniform_label hrs))

public lemma read_prod' [W.Strict]
    {r : α → α'} {s : β → β'} (hr : Uniform r) (hs : Uniform s) :
    (e.prod f).read (fun z => (r z.1, s z.2)) = e.read r * f.read s := by
  have := e.finite; have := e.nonempty; have := hr.finite
  have := f.finite; have := f.nonempty; have := hs.finite
  rw [read_joint' (e.prod f) (r := fun z => r z.1) (s := fun z => s z.2) (hr.prod hs),
    read_fst' _ _ hr, read_snd' _ _ hs, NFlag.mul_def, host_read', host_read']

open scoped Real

public lemma law_read' {r : α → β} (hr : Uniform r) :
    (e.read r).law = gaussianReal 0 (Real.log (Nat.card β)).toNNReal := by
  rw [read_send]
  exact send_law e ((B.page e.n).displ_zero (e.uniform_label hr))

public lemma displ_read' {r : α → β} {s : α → γ} (hr : Uniform r) (hs : Uniform s) :
    (e.read r).displ (e.read s) =
      gaussianReal 0 ((e.read r).d₂ (e.read s) ^ 2).toNNReal := by
  rw [read_send, read_send, send_displ, send_d₂, dist_comm]
  exact (B.page e.n).displ_read (e.uniform_label hs) (e.uniform_label hr)

public lemma d₂_le_info' [AddCommGroup β] {r s : α → β} (hr : Uniform r) (hs : Uniform s) :
    (e.read r).d₂ (e.read s) ≤ 8 * √(info (fun a => r a - s a)) := by
  rw [read_send, read_send, send_d₂, ← (uniform_equiv e.label.symm).info_comp]
  exact (B.page e.n).dist_le_info (e.uniform_label hr) (e.uniform_label hs)

variable [W.Strict] [W.TensorCompat]

omit [StrikeAPI] in
public lemma freeF_read' {r : α → β} (hr : Uniform r) : W.FreeF e.box (e.read r) := by
  rw [read_send]
  exact send_free e ((B.page e.n).read_ok (e.uniform_label hr))

public lemma opp_read' {r : α → β} (hr : Uniform r) :
    ∃ y, W.FreeF e.box y ∧ y.law = (e.read r).law ∧
      e.read r + y = (W.H e.box).anchor 0 := by
  obtain ⟨y,hy,l,a⟩ := (B.page e.n).opp (e.uniform_label hr)
  rw [law_read' e hr, read_send]
  exact ⟨e.send y, send_free e hy, send_law e l, by rw [← send_cadd, a, send_zero]⟩

end OAI.NumberTheory.BSD.RADCOM.Coh.Book.Enc
