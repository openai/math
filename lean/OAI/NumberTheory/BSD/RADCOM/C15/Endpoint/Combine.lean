module
public import OAI.NumberTheory.BSD.RADCOM.C15.Endpoint.Desk
public import OAI.NumberTheory.BSD.RADCOM.LitMult.API
import OAI.NumberTheory.BSD.RADCOM.Mix.Variation
import OAI.NumberTheory.BSD.RADCOM.C14.Back.Generic
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Reg

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C15.Endpoint
open Mix LitMult Sheet OAI.NumberTheory.HeckeWeil.AR Filter

variable {T : Tower} {W : Coh} {a : ℕ} {M : Mix T W a}

namespace Ticket

variable {b c : Frame a} {A B d : HMat ℕ} {h g : ℝ} {m : LitMult T.E}

section
variable [W.Strict] [M.Laws]

def unit (M : Mix T W a) [M.Laws] : Ticket M ⊥ 0 0 where
  ok := .bot
  B := 1
  bundle := W.bundle_one
  pos := by simp
  low := by simp
  p := (1 : W.C.Ob).id
  on := by rw [M.unit]; wt
  epi := by wt

def tensor (s : Ticket M b A h) (t : Ticket M c B g) (ha : b.Apart c) :
    Ticket M (b ⊔ c) (A+B) (h+g) where
  ok := s.ok.add t.ok ha
  B := s.B * t.B
  bundle := s.bundle.mul t.bundle
  pos := by rw [W.r_mul]; exact mul_pos s.pos t.pos

  low := by
    rw [W.r_mul, W.d_mul s.bundle]
    refine (add_le_add (mul_le_mul_of_nonneg_left t.low s.pos.le)
      (mul_le_mul_of_nonneg_right s.low t.pos.le)).trans_eq ?_
    ring
  p := s.p * t.p
  on := by rw [M.obj_add ha s.ok t.ok]; exact s.on.mul t.on
  epi := s.epi.mul t.epi

end

section
variable [W.Here] [M.Laws] [M.Action]

variable {s : Ticket M b A h} {t : Ticket M c B g}

lemma Support.left (hs : s.Support d m) (ha : b.Apart c) :
    (s.tensor t ha).Support d m where
  adm := hs.adm
  fits := hs.fits.add_right t.ok ha
  kill := by
    have e := M.mult_tensor ha hs.fits t.ok.fits_zero hs.adm .one
    rw [mul_one, add_zero, M.mult_one t.ok] at e
    change _ ≤ (W.η.arr (s.p * t.p)).ker
    rwₒ [W.η.arr_mul]
    rw [e, Arr.im_mul, Ob.im_id]
    refine le_trans (mul_le_mul' hs.kill ?_) (Arr.ker_mul_le ..)
    rw [W.η.src_arr, t.on.src]

lemma Support.right (ht : t.Support d m) (ha : b.Apart c) :
    (s.tensor t ha).Support d m where
  adm := ht.adm
  fits := ht.fits.add_left s.ok ha
  kill := by
    have e := M.mult_tensor ha s.ok.fits_zero ht.fits .one ht.adm
    rw [one_mul, zero_add, M.mult_one s.ok] at e
    change _ ≤ (W.η.arr (s.p * t.p)).ker
    rwₒ [W.η.arr_mul]
    rw [e, Arr.im_mul, Ob.im_id]
    refine le_trans (mul_le_mul' ?_ ht.kill) (Arr.mul_ker_le ..)
    rw [W.η.src_arr, s.on.src]

/-- Combine tickets on pairwise disjoint frames, preserving
all support conditions. -/
lemma many {ι : Type*} {f : ι → Frame a} {q : ι → HMat ℕ} {h : ι → ℝ}
    (ha : Pairwise fun i j => (f i).Apart (f j))
    (t : ∀ i, Ticket M (f i) (q i) (h i)) (u : Finset ι) :
    ∃ t' : Ticket M (u.sup f) (∑ i ∈ u, q i) (∑ i ∈ u, h i),
      ∀ i ∈ u, ∀ d m, (t i).Support d m → t'.Support d m := by
  classical
  induction u using Finset.induction_on with
  | empty =>
    rw [Finset.sup_empty, Finset.sum_empty, Finset.sum_empty]
    exact ⟨unit M, by simp⟩
  | @insert i u hi ih =>
    rw [Finset.sup_insert, Finset.sum_insert hi, Finset.sum_insert hi]
    have hia : (f i).Apart (u.sup f) :=
      Frame.apart_finset_sup (t i).ok.valid
        (fun _ hj => ha (ne_of_mem_of_not_mem hj hi).symm) (fun _ _ _ _ h => ha h)
    obtain ⟨t',ht'⟩ := ih
    refine ⟨(t i).tensor t' hia, fun j hj d m hm => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl|hju
    · exact hm.left hia
    · exact (ht' j hju d m hm).right hia

end

variable [BackAPI] [W.Strict] {U : W.G.Back.Cut}

/-- Convert support expressed via a dual regular cut to a primal ticket. -/
lemma of_regular (ok : b.OK A) (hc : W.Regular (M.obj b A) U)
    (hne : U ≠ ⊥) (hl : W.cost (M.obj b A) U ≤ h * len U) :
    ∃ t : Ticket M b A h, ∀ d m,
      b.Fits A d → Adm d m → U ≤ (M.short b A d m).ker → t.Support d m := by
  let p := (W.binc (M.obj b A) U).front
  have hp : p :ₒ M.obj b A ⟶ W.bpre (M.obj b A) U := by unfold p; wt
  have him : (W.η.arr p).back.im = U := hc.im_Harr_binc
  refine ⟨⟨ok, _, hc.bpre, ?_, ?_, p, hp, by unfold p; wt⟩, ?_⟩
  · rw [hc.r_bpre]
    exact U.len_nonneg.lt_of_ne (Ne.symm (Cut.len_eq_zero.not.mpr hne))
  · rw [hc.r_bpre, hc.d_bpre]
    exact hl
  · intro d m hf ha hk
    refine ⟨hf,ha,?_⟩
    change _ ≤ (W.η.arr p).ker
    rw [← Arr.orth_ker, ← Arr.orth_im (W.η.arr p), tgt_mult, W.η.src_arr, hp.src, him]
    exact Ob.orth_anti _ hk

end Ticket


lemma rational_site {E : Curve} {x : Coord → Option KB}
    (hx : ∀ d, RationalLabel (x d)) :
    ∃ P : E.Point ℚ, Site x (E.map (algebraMap ℚ KB) P) := by
  classical
  by_cases h : ∃ Q : E.Point KB, ∀ d : Coord, d.label Q = x d
  · obtain ⟨Q,hQ⟩ := h
    obtain ⟨P,rfl⟩ := Coord.rational_point (P := Q) (fun d => (hQ d).symm ▸ hx d)
    exact ⟨P, fun _ h => Coord.ext_label (fun d => (h d).trans (hQ d).symm)⟩
  · exact ⟨0, fun Q hQ => (h ⟨Q,hQ⟩).elim⟩

section
variable [BackAPI] [Arithmetic]
section
variable [W.Strict]

lemma axis {R : ℝ} {p : Post a} {c : ℚ} (h : M.SupportedAt p R c) :
    ∃ x : Coord → Option KB, ∃ P : T.E.Point ℚ,
      Site x (T.E.map (algebraMap ℚ KB) P) ∧
      ∀ᶠ N : ℕ in atTop, ∃ m : ℕ, N ≤ m ∧ m ≤ 2*N ∧
        ∃ t : Ticket M p.fr ((m : ℚ) • p.ray c) (R * m),
          ∀ d : Coord, t.Support (d.width p.z 2) (d.ell T.E p.z (x d) 2) := by
  obtain ⟨x,hx,he⟩ := h
  obtain ⟨P,hP⟩ := rational_site (E := T.E) hx
  refine ⟨x,P,hP,?_⟩

  filter_upwards [he, eventually_gt_atTop 6] with N h h6
  obtain ⟨m,hl,hu,U,hU,hne,hc,hk⟩ := h
  have hm : 6 < (m : ℚ) := by exact_mod_cast h6.trans_le hl
  have ho := p.ok_ray c ((by norm_num : (0 : ℚ)<6).trans hm)
  obtain ⟨t,ht⟩ := Ticket.of_regular ho.ok hU hne hc
  refine ⟨m,hl,hu,t,fun d => ht _ _ ?_ (d.adm_ell _ p.color_z _ (by norm_num)) (hk d)⟩
  apply ho.fits
  have : (d.deg : ℚ) ≤ 3 := by exact_mod_cast d.le_three
  linarith only [hm,this]

end

/-- Simultaneous support on all axes, retaining fixed rational
sites. -/
structure Track (M : Mix T W a) where
  R : ℝ
  pos : 0 < R
  c : Fin a → ℚ
  big (i) : 200 * (a : ℝ) * R ≤ (c i : ℝ)^2
  x : Fin a → Coord → Option KB
  P : Fin a → T.E.Point ℚ
  site (i) : Site (x i) (T.E.map (algebraMap ℚ KB) (P i))
  available : ∀ᶠ N : ℕ in atTop, ∃ m : Fin a → ℕ, (∀ i, N ≤ m i) ∧ (∀ i, m i ≤ 2*N) ∧
    ∃ t : Ticket M (fr a) (Q m c) (∑ i, R * m i),
      ∀ p, t.Support (dec z p) (sh T.E z x p)

lemma track [W.Here] [M.Laws] [M.Action] (h : M.Supported) : Nonempty (Track M) := by
  obtain ⟨R,hR,hc⟩ := h 1
  choose c hc ha using hc
  choose x P hP he using fun i => axis (ha i)
  refine ⟨⟨R, one_pos.trans_le hR, c, hc, x, P, hP, ?_⟩⟩
  filter_upwards [eventually_all.mpr he] with N hN
  choose m hl hu ht using hN
  choose t ht using ht
  obtain ⟨t', ht'⟩ := Ticket.many (fun _ _ h => apart h) t Finset.univ
  exact ⟨m,hl,hu,t',fun p => ht' p.1 (Finset.mem_univ _) _ _ (ht p.1 p.2)⟩

end

namespace Track

variable (r : Track M)

lemma enough (ha : 0 < a) (C : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ m : Fin a → ℕ, (∀ i, m i ≤ 2*N) →
      (∑ i, r.R * m i) + C < 10*(a:ℝ)*r.R*N := by
  have : 0 < 8*(a:ℝ)*r.R := mul_pos (by positivity) r.pos
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop (C / (8*a*r.R)))] with N h m hm
  have lower := (div_lt_iff₀ this).mp h
  have upper : (∑ i, r.R * m i) ≤ ∑ _i : Fin a, r.R * (2*N) :=
    Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (by exact_mod_cast hm i) r.pos.le
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at upper
  linarith only [lower, upper]

variable [Splitting] [Descent]
variable [T.Laws] [T.Levels] [T.Bridge] [W.Coords]
variable [M.Core] [M.Energy] [M.Transfer]

lemma independent (ha : 0 < a) (v : Fin a → ℤ) (hv : ∑ i, v i • r.P i = 0) : v = 0 := by
  obtain ⟨C,hC⟩ := Splitting.split T ha
  by_contra hn
  obtain ⟨w,hw,h10,he,m,hl,hu,t,ht⟩ := fresh ha hn hv <|
    (eventually_gt_atTop 10).and ((r.enough ha C).and r.available)

  have hm i := h10.trans_le (hl i)
  have hm0 : ∀ i, 0 < m i := fun i => Nat.zero_lt_of_lt (hm i)
  let toKB := T.E.map (algebraMap ℚ KB)
  have hz : ∑ i, w i • toKB (r.P i) = 0 := by
    simpa only [map_sum, map_zsmul, map_zero] using congrArg toKB hw
  have hs : Nonempty (Pair T ((Q m r.c).onSet (fr a).mark)
      (S w) (dec z) (sh T.E z r.x) C) := by
    rw [mark_Q hm0]
    exact hC w m r.x _ hm r.site hz
  have ceiling := Descent.bound t hs.some (step_S w) (width_S w) (fits_four hm0 hl) ht
  obtain ⟨G,hG,gq,pay⟩ := gain hl r.R r.big
  exact (he m hu).not_ge (pay.trans (((ok_gain hm0).le_energy hG gq).trans ceiling))

end Track

public theorem independence [BackAPI] [Arithmetic] [Splitting] [Descent] :
    Mix.Independence where
  independent M := by
    intros _ _ _ ha h
    obtain ⟨r⟩ := track h
    exact ⟨r.P, r.independent ha⟩

end OAI.NumberTheory.BSD.RADCOM.C15.Endpoint
