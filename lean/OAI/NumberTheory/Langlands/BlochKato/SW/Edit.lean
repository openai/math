module

public import OAI.NumberTheory.Langlands.BlochKato.SW.Saturate
public import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity

/-!
# Editing ordinary returns

Clip signal blocks into the thermal interval. Delete off-life segments.
This preserves all spot radials, yet enforces pointwise shape for beam pulls.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SW

open Probability.Langlands

open Filter _root_.MeasureTheory _root_.Matrix
open scoped Classical ComplexOrder Topology

namespace Edit

open scoped MatrixOrder Matrix.Norms.L2Operator

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def above (A : Matrix ι ι ℂ) := cfc (max (0:ℝ)) A

variable {A : Matrix ι ι ℂ}

lemma above_nonneg : 0 ≤ above A := cfc_nonneg fun _ _ => le_max_left ..

lemma above_pos : (above A).PosSemidef :=
  nonneg_iff_posSemidef.mp above_nonneg

lemma above_eq (h : A.PosSemidef) : above A = A :=
  (cfc_congr fun _ hx => max_eq_right (spectrum_nonneg_of_nonneg h.nonneg hx)).trans
    (cfc_id ℝ A h.isHermitian.isSelfAdjoint)

lemma above_le {d : ℝ} (hd : 0 ≤ d) (h : A ≤ d • 1) (hA : IsSelfAdjoint A) :
    above A ≤ d • 1 := by
  rw [Algebra.smul_def,mul_one] at h ⊢
  exact cfc_le_algebraMap _ _ _ (fun x hx =>
    max_le hd ((le_algebraMap_iff_spectrum_le hA).mp h x hx))

lemma continuous_above {X : Type} [TopologicalSpace X]
    {f : X → Matrix ι ι ℂ} (hf : Continuous f) (h : ∀ x, (f x).IsHermitian) :
    Continuous (fun x => above (f x)) :=
  Continuous.cfc_of_mem_nhdsSet _ univ_mem hf fun x => (h x).isSelfAdjoint

def clip (d : ℝ) (A : Matrix ι ι ℂ) := above (d • 1 - above (d • 1 - A))

variable {d : ℝ}

lemma clip_pos : (clip d A).PosSemidef := above_pos

omit [Fintype ι] in
private lemma isHerm (h : A.IsHermitian) : (d • 1 - A).IsHermitian := by
  simp [IsHermitian,h.eq]

lemma clip_cap (hd : 0 ≤ d) : (d • 1 - clip d A).PosSemidef :=
  nonneg_iff_posSemidef.mp (sub_nonneg.mpr (above_le hd
    (sub_le_self _ above_nonneg)
    ((isHerm above_pos.isHermitian).isSelfAdjoint)))

lemma clip_zero : clip 0 A = 0 := by
  have : (0 : ℝ) • 1 - clip 0 A ≥ 0 := (clip_cap le_rfl).nonneg
  exact le_antisymm (by simpa using sub_nonneg.mp this) clip_pos.nonneg

lemma clip_eq (h : A.PosSemidef) (g : (d • 1 - A).PosSemidef) :
    clip d A = A := by rw [clip,above_eq g,sub_sub_cancel,above_eq h]

lemma continuous_clip {X : Type} [TopologicalSpace X] {b : X → ℝ}
    {f : X → Matrix ι ι ℂ} (hb : Continuous b) (hf : Continuous f)
    (h : ∀ x, (f x).IsHermitian) :
    Continuous (fun x => clip (b x) (f x)) :=
  continuous_above ((hb.smul continuous_const).sub
    (continuous_above ((hb.smul continuous_const).sub hf) fun x => isHerm (h x)))
    fun _ => isHerm above_pos.isHermitian

end Edit

open scoped Norms.Frobenius _root_.OAI.NumberTheory.Langlands.Matrix.Norms.Frobenius

namespace Edit

variable {n : ℕ} {T : Type} [Fintype T]

variable (d live : T → ℝ) (R : Return n T)

def diagonal (c : Cable T) : Box n :=
  if c.2 then d c.1 • 1 else clip (d c.1) (segment R.val c c)

def block (c e : Cable T) : Box n :=
  if c = e then diagonal d R c
  else if c.1 = e.1 then 0
  else (live c.1 * live e.1) • segment R.val c e

def whole : Matrix (ReelIx n T) (ReelIx n T) ℂ :=
  .of fun i j => block d live R i.1 j.1 i.2 j.2

def play : Return n T := Herm.mk (whole d live R) (by
  refine segment_ext fun c e => ?_
  rw [segment_adj]
  change (block _ _ _ _ _)ᴴ = block _ _ _ _ _
  unfold block
  by_cases h : c = e
  · subst e
    simp only [↓reduceIte]
    unfold diagonal
    split
    · simp
    · exact clip_pos.isHermitian
  · simp only [ite_eq_right h, ite_eq_right (Ne.symm h), eq_comm (a:=e.1)]
    split
    · simp
    · simp [adj_segment, mul_comm])

lemma segment_play (c e) : segment (play d live R).val c e = block d live R c e := rfl

@[simp] lemma diagonal_play (c) :
    segment (play d live R).val c c = diagonal d R c := by simp [segment_play,block]

section

variable {X : Type} [TopologicalSpace X] {d live : X → T → ℝ} {R : X → Return n T}

lemma continuous_diagonal (hd : Continuous d) (hr : Continuous R) (c) :
    Continuous (fun x => diagonal (d x) (R x) c) := by
  unfold diagonal
  split
  · fun_prop
  · exact continuous_clip (by fun_prop) (by fun_prop) (fun x => adj_segment ..)

lemma continuous_block (hd : Continuous d) (hl : Continuous live) (hr : Continuous R) (c e) :
    Continuous (fun x => block (d x) (live x) (R x) c e) := by
  unfold block
  split
  · exact continuous_diagonal hd hr c
  · split <;> fun_prop

@[fun_prop] lemma continuous_play (hd : Continuous d) (hl : Continuous live) (hr : Continuous R) :
    Continuous (fun x => play (d x) (live x) (R x)) := by
  suffices Continuous (fun x => whole (d x) (live x) (R x)) from
    this.subtype_mk _
  exact continuous_matrix fun i j => (continuous_block hd hl hr _ _).matrix_elem ..

end

variable {d live R}

lemma fixed (h : Saturated R d) (hl : ∀ s, d s = 0 ∨ live s = 1) :
    play d live R = R := by
  refine Herm.ext (segment_ext fun c e => ?_)
  rw [segment_play]
  unfold block
  split
  · subst e
    rcases c with ⟨s,_|_⟩
    · exact clip_eq (h.diag _) (h.cap _)
    · simpa [diagonal] using (h.dummy s true).symm
  · rename_i ne
    split
    · rename_i same
      rcases c with ⟨s,i⟩; rcases e with ⟨t,j⟩
      obtain rfl : s = t := same
      cases i <;> cases j
      · contradiction
      · exact (h.dummy s false).symm
      · rw [← adj_segment,h.dummy]; simp
      · contradiction
    · rcases hl c.1 with g|g
      · rw [h.off_left c e g, smul_zero]
      rcases hl e.1 with i|i
      · rw [h.off_right c e i, smul_zero]
      simp [g,i]

lemma off_left (c e : Cable T) (hl : live c.1 = 0) (hd : d c.1 = 0) :
    segment (play d live R).val c e = 0 := by
  by_cases g : c = e
  · rw [← g]
    simp [diagonal,hd,clip_zero]
  · simp [segment_play,block,g,hl]

end Edit

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n : ℕ} {B : Movie K n 1} {T : Type} {H : Hall B T} {W : Wave B}
variable [Fintype T]

namespace Hall

variable (H : Hall B T)

def live {k : ℕ} (a : Patch) (z : a.X B.C k) (s : T) : ℝ :=
  if z ∈ (H.seat s).life a then 1 else 0

variable (r : W.Air (Return n T))

def reply : W.Air (Return n T) :=
  fun a i z => Edit.play (H.temps a z) (H.live a z) (r a i z)

def bind : Shadow H W where
  R := H.reply r
  leak := ⟨fun s a i z => ((H.seat s).cost H.gear (a.y z))⁻¹ •
    (H.temps a z s • 1 - segment (H.reply r a i z).val (s,false) (s,false))⟩

lemma reply_off (a i) (z : W.X a i) (c e)
    (hc : z ∉ (H.seat c.1).life a) :
    segment (H.reply r a i z).val c e = 0 :=
  Edit.off_left c e (ite_eq_right hc) (Seat.depth_off hc)

variable {H r}

namespace Sound

variable (h : H.Sound) (hc : ∀ a, Calm (r a))
include h

lemma calm_live (W : Wave B) (a : Patch) :
    Calm (fun i (z : W.X a i) => H.live a z) :=
  Calm.pi _ fun s => Calm.ite (.const _) (.const _) (fun _ => (h.seat s).meas a)

lemma calm_temps (W : Wave B) (a : Patch) :
    Calm (fun i (z : W.X a i) => H.temps a z) :=
  Calm.pi _ fun s => ((h.seat s).tight W).calm a

include hc

lemma reply : H.Tight (H.reply r) := by
  refine ⟨fun a => (((h.calm_temps W a).pair (h.calm_live W a)).pair (hc a)).comp
    (Edit.continuous_play continuous_fst.fst continuous_fst.snd continuous_snd),?_⟩
  exact fun a i z hz => Herm.ext (segment_ext fun c e =>
    H.reply_off r a i z c e (fun hin => hz ((h.seat _).zone hin)))

lemma leak_tight (s) : H.Tight ((H.bind r).leak.d s) := by
  let g (_ : Patch) (y) (x : ℝ × Return n T) :=
    ((H.seat s).cost H.gear y)⁻¹ • (x.1 • 1 - segment x.2.val (s,false) (s,false))
  exact (((h.seat s).tight W).pair (h.reply hc)).liftPitch (r:=g)
    (fun _ => (((Seat.continuous_cost ..).comp continuous_fst).inv₀
      (fun _ => (h.cost ..).ne')).smul (by fun_prop))
    (by simp [g])

lemma leak_nice : (H.bind r).leak.Nice := by
  refine ⟨fun s => (h.leak_tight hc s).calm,fun s a i z hz => ?_,fun s a i z => ?_⟩
  · simp [bind,H.reply_off _ _ _ _ (s,false) _ hz,Hall.temps,Seat.depth_off hz]
  · simp only [bind,Hall.reply,Edit.diagonal_play]
    exact (Edit.clip_cap (h.temps ..)).smul (inv_nonneg.mpr (h.cost ..).le)

lemma valid_bind : (H.bind r).Valid := by
  refine ⟨h.leak_nice hc,h.reply hc,fun a i z => ⟨?_,?_,?_,?_⟩⟩
  · rintro c e (hz|hz)
    · exact H.reply_off _ _ _ _ _ _ hz
    · simp [bind,← adj_segment e c,H.reply_off _ _ _ _ e c hz]
  · intro s i j ne
    simp [bind,Hall.reply, Edit.segment_play,Edit.block,ne]
  · rintro s (_|_)
    · simp [bind,smul_smul,mul_inv_cancel₀ (h.cost ..).ne']
    · simp [bind,Hall.reply,Edit.diagonal]
  · intro c
    simp only [bind,Hall.reply,Edit.diagonal_play]
    unfold Edit.diagonal
    split
    · rw [tr_smul,tr_one]
      exact mul_nonneg (h.temps ..) (by positivity)
    · exact (Complex.nonneg_iff.mp Edit.clip_pos.trace_nonneg).1

lemma eval_bind [NeZero n] {a} (w : W.Pod a) (g : Guard H w (w.eval (r a))) :
    w.eval ((H.bind r).R a) = w.eval (r a) := by
  let l i (z : W.X a i) := H.live a z
  have e : ∀ s, heardTemp H w s = 0 ∨ w.eval l s = 1 := by
    intro s
    by_cases hs : ∀ᶠ z in w.f, z.2 ∈ (H.seat s).life a
    · have t : Tendsto (fun z => l z.1 z.2 s) w.f (𝓝 (w.eval l s)) :=
        tendsto_pi_nhds.mp ((h.calm_live W a).tendsto w) s
      exact .inr (tendsto_nhds_unique t
        (tendsto_const_nhds.congr' (hs.mono fun _ hz => (ite_eq_left hz).symm)))
    · exact .inl (h.heardTemp_off (w.1.compl_mem_iff_notMem.mpr hs))
  refine (w.eval_eq ?_).trans (Edit.fixed (h.saturation g) e)
  have c : Continuous (fun p : ((T → ℝ) × (T → ℝ)) × Return n T =>
      Edit.play p.1.1 p.1.2 p.2) := by fun_prop
  have f : Tendsto (fun z => H.temps a z.2) w.f (𝓝 (heardTemp H w)) :=
    tendsto_pi_nhds.mpr (h.tendsto_heardTemp w)
  have t : Tendsto (fun z => l z.1 z.2) w.f (𝓝 (w.eval l)) :=
    (h.calm_live W a).tendsto w
  have := c.continuousAt.tendsto.comp ((f.prodMk_nhds t).prodMk_nhds ((hc a).tendsto w))
  exact this

end Sound
end Hall

theorem ResponseLaw.proved [Cal.Hearing] [Cal.Compression] : ResponseLaw := by
  intro K _ _ _ _ B _ H W _ _ _ R E h y
  choose r hc hr hg using h.proto y
  have v := h.hall.valid_bind hc
  exact ⟨_,v,fun a _ => rates_replace (hr a) (v.tight.calm a)
    (fun w => h.hall.eval_bind hc w (hg a w)),
    fun _ hp => h.till y v hp⟩

end OAI.NumberTheory.Langlands.BlochKato.SW
