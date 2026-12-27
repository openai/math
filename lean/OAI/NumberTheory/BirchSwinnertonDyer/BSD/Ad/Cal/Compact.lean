module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Cal.Dispatch
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Macro.Roll.March
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Laws
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Action
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Sky.Estimates
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Sky.Temperature

/-!
# Compact-position length accounting

At the fixed auxiliary position, Hodge state length on the band
is no more than that of a repeated marker (in fact it is equal).
Reason: fixed frame preserves the full cold corner, and the
corner-to-marker length is retained in the band. Thus we can afford
to estimate compact Hodge norm from above by width times length.

The repeated marker itself is a good surrogate for the calibration
marker, by grid center step property.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Cal

open H.Row _root_.Filter Filter Topology World Door Sample Common.TruncPath Macro

/-! ## General conventions for band copy -/

section
variable {S : World} (T : Tile) {α β : Type}

section
variable [Finite α] [Finite β]

lemma dist_copy_le (x y : S.Pad Span.core α) :
    dist (copy T x) (copy T y) ≤ dist x y := by
  rw [copy,copy,Sky.dist_shift_shift]
  exact World.Ambient.dist_view_le _ x.val y.val

lemma caps_copy (x : S.Pad Span.core α) :
    (copy T x).Caps 0 (1/2) := by
  have h := (x.caps_view (fun _ => T.B)).shift (-Span.core.lo)
  norm_num at h
  exact h

lemma copy_ten (x : S.Pad Span.core α) (y : S.Pad Span.core β) :
    copy T (x.ten y) = Sky.pairBand (fun _ => T.B) (copy T x) (copy T y) := by
  rw [copy,Pad.view_ten,Sky.pairBand,←Sky.perm_shift,Sky.shift_ten]
  rfl

end

lemma copy_act [Fintype α] [DecidableEq α] {g : Matrix α α ℝ}
    (h : FitsBands g (fun _ => T.B) (fun _ => T.B)) (x : S.Pad Span.core α) :
    copy T (x.act g) = h.map.toEquiv ◂ₛ copy T x := by
  rw [copy,Pad.view_act h, ←Sky.perm_shift]
  rfl

end

variable {L : Latch} {t : Tip L.U} {a : Arc t.base L.one}
    (b : Batch L t a)
    {v : Ultrafilter ℕ} {m : ℕ → ℕ} {hm : Tendsto m v atTop} {ω : ℕ → Draw spine}
    {N : ℤ} {C : ℝ}

/-! ## Macroscopic bookkeeping -/

variable {e : Macro ℕ}

def replicas (x : e.Roll Span.core (Fin 2)) : e.Roll Span.core (Wires b) :=
  Roll.multi (fun _ : b.I => x)

/-- A repetition in fixed frame gives the same full order.
Use this at the cold corner only. -/
def FixedInk : Prop :=
  ∀ {L : Latch} {t : Tip L.U} {a : Arc t.base L.one} (b : Batch L t a)
    {e : Macro ℕ} (x : e.Roll Span.core (Fin 2)), x.Node →
    ∀ (g : Matrix b.I b.I ℂ), IsUnit g →
      ((replicas b x).turn (fun _ => g)).full = (replicas b x).full

section
variable {W : Canvas e}

lemma neg_weight (hw : ∀ i, b.w i ∈ Set.Icc (-N) N) (i) :
    -b.w i ∈ Set.Icc (-N) N :=
  ⟨neg_le_neg (hw i).2, neg_le.mp (hw i).1⟩

private lemma corner_le (fixed : FixedInk) (h : Grid N C W)
    (hw : ∀ i, b.w i ∈ Set.Icc (-N) N) (u : Position b) :
    (replicas b (W (-N) (-N))).full ≤ (ink b W (fun _ => u)).full := by
  rw [←fixed b _ (h.nodes h.bottom h.bottom) _ (b.unit_g u),ink,Roll.turn,Roll.turn,
    Roll.act_full_le,replicas,Roll.multi_full_le]
  exact fun i => (h.mem (hw i) (neg_weight b hw i)).1

private lemma len_compact (h : Grid N C W)
    (hw : ∀ i, b.w i ∈ Set.Icc (-N) N) (u : Position b) :
    (ink b W (fun _ => u)).full.len = (replicas b (W 0 0)).full.len := by
  rw [ink, Roll.turn, Roll.len_full_act, e.dense_const,smul_zero,sub_zero, replicas,
    ←(Roll.full_multi _).len,Obj.len_multi,←(Roll.full_multi _).len,Obj.len_multi]
  refine Finset.sum_congr rfl fun i _ => ?_
  simpa using h.len (hw i) (neg_weight b hw i)

abbrev strip (T : ℕ → Tile) (α : Type) : Macro.Strip ℕ α := fun n _ => (T n).B

private lemma len_view_compact (fixed : FixedInk) (h : Grid N C W)
    (hw : ∀ i, b.w i ∈ Set.Icc (-N) N) (u : Position b) {T : ℕ → Tile}
    (wide : e.Fits (e.test (resolution N)) (strip T _)) :
    ((ink b W (fun _ => u)).restrict (strip T _)).len ≤
      ((replicas b (W 0 0)).restrict (strip T _)).len := by
  let A := strip T (Fin 2)
  have hF := (Obj.digits_lens (e.fits_film A)).toFocus
  have hG := (Obj.digits_lens wide.outer).toFocus
  have h₁ : Obj.Sharp (·.digits A.outer) (W (-N) (-N)).full (W N N).full := by
    refine ((hF.sharp_comp hG).mp ⟨h.retain.le,?_⟩).1
    simpa only [Function.comp_apply,Obj.digits_comp _ (e.fits_film A) wide.outer]
      using h.retain.len
  have h₂ := h.mem h.zero h.zero
  have h₃ : Obj.Sharp (·.digits A.outer) (W (-N) (-N)).full (W 0 0).full :=
    hF.sub h₁ le_rfl h₂.1 h₂.2
  let R := strip T (Wires b)
  have h₄ :
      ((replicas b (W 0 0)).restrict R).len -
        ((replicas b (W (-N) (-N))).restrict R).len =
        (replicas b (W 0 0)).full.len - (replicas b (W (-N) (-N))).full.len := by
    rw [replicas,replicas,←(Roll.restrict_multi _ _).len,←(Roll.restrict_multi _ _).len,
      ←(Roll.full_multi _).len,←(Roll.full_multi _).len]
    simp only [Obj.len_multi,←Finset.sum_sub_distrib,Roll.restrict_eq_digits]
    exact Finset.sum_congr rfl fun _ _ => h₃.len
  rw [← sub_le_sub_iff_right ((replicas b (W (-N) (-N))).restrict R).len,h₄,
      ← len_compact b h hw u, Roll.restrict_eq_digits, Roll.restrict_eq_digits]
  exact (Obj.digits_lens (e.fits_film R)).len_le (corner_le b fixed h hw u)

private lemma has_width {l r : ℕ} (hl : resolution N ≤ l) (hr : resolution N ≤ r) :
    (dialOf hm ω).Fits ((dialOf hm ω).test (resolution N)) (strip (tiles l r m) _) := by
  apply Eventually.of_forall
  intro n _
  rw [Band.le_iff]
  rw [strip,Macro.test,Macro.testBand,dialOf,dial_k,Nat.log_pow (by decide),
    Band.symm_lo,Band.symm_hi,Tile.B,band_lo,band_hi,tiles]
  constructor <;> gcongr

end

/-! ## Step markers -/

def ghost (T : Tile) (d : Draw spine)
    (A : (T.world d).Pad Span.core (Fin 2)) : Pitch b T d :=
  copy T (Pad.multi (fun _ : b.I => A))

lemma caps_ghost (T : Tile) (d : Draw spine)
    (A : (T.world d).Pad Span.core (Fin 2)) : (ghost b T d A).Caps 0 (1/2) := caps_copy ..

private lemma ghost_step {T : Tile} {d : Draw spine}
    {A : (T.world d).Pad Span.core (Fin 2)} {K : ℝ} (hc : A.Cool K 0) (hw : A.Warm K 0) :
    dist (ghost b T d A) (halo b T d) ≤
      8 * max 1 (decay.total K) * √(Nat.card (Wires b)) := by
  let B := fun _ : Wires b => T.B
  have E : halo b T d = ((T.world d).stepBand Span.core B 0).shift (-Span.core.lo) := by
    rw [stepBand,Sky.stack,←Sky.perm_shift,Sky.shift_ten,shift_beacon,shift_beacon]
    norm_num
    rfl
  let x := Pad.multi (fun _ : b.I => A)
  have hcx : x.Cool K ↑(0:ℤ) := Pad.Cool.multi (fun _ => by simpa using hc)
  have hwx : x.Warm K ↑(0:ℤ) := Pad.Warm.multi (fun _ => by simpa using hw)
  rw [ghost,copy,E,Sky.dist_shift_shift]
  exact Sky.dist_step (x.caps_view B) (hcx _) (hwx _)

private lemma len_halo (T : Tile) (d : Draw spine) :
    (halo b T d).len = 2 * shin b T := by
  rw [halo,Sky.len_perm,Sky.len_ten,len_beacon,len_beacon,shin]
  ring

variable (l r : ℕ) {ε : ℝ} {W : Canvas (dialOf hm ω)}

lemma ghost_close (h : Painted N C W) (he : 0 < ε) :
    ∀ᶠ n in v, dist (ghost b (tiles l r m n) (ω n) (pen W n 0))
      (halo b (tiles l r m n) (ω n)) ≤ ε * (tiles l r m n).w := by
  obtain ⟨M,hM,e⟩ := h.2
  let e' := dialOf hm ω
  let Y := replicas b M
  let X := replicas b (W 0 0)
  let T := tiles l r m
  have ee : Y.full = X.full := (Roll.multi_full_eq _ _).mpr (fun _ => e)
  obtain ⟨kc,hc⟩ := hM.cool
  obtain ⟨kw,hw⟩ := hM.warm
  let K := max kc kw
  have h0 : e'.dense (fun i => dist (X.p i) (Y.p i) ^ 2) ≤ e'.dense (fun _ => 0) := by
    rw [←Roll.d2_full,ee,Obj.d2_self,dense_const]
  have h₁ := e'.dense_le.mp h0 ((ε/2)^2) (by positivity)
  have h₂ : Tendsto (fun n => ε/2 * (T n).w) v atTop :=
    (Real.tendsto_sqrt_atTop.comp e'.tendsto_r).const_mul_atTop (by positivity)
  filter_upwards [hc,hw,h₁,h₂.eventually_ge_atTop
    (8 * max 1 (decay.total K) * √(Nat.card (Wires b)))] with n hc hw h₁ h₂
  have h₃ : dist (X.p n) (Y.p n) ≤ ε/2 * (T n).w := by
    apply le_of_sq_le_sq _ (mul_nonneg (by positivity) (T n).w_pos.le)
    rw [mul_pow, Tile.w_sq]
    exact h₁.le.trans (zero_add _).le
  have h₄ := ghost_step b (T:=T n) (d:=ω n) (A:=M.p n)
    (hc.mono (le_max_left kc kw) le_rfl) (hw.mono (le_max_right kc kw) le_rfl)
  exact (dist_triangle _ (copy (T n) (Y.p n)) _).trans
    ((add_le_add ((dist_copy_le (T n) (X.p n) (Y.p n)).trans h₃) (h₄.trans h₂)).trans
       (le_of_eq (by change _ = ε * (T n).w; ring)))

private lemma ghost_len (h : Painted N C W) (he : 0 < ε) :
    ∀ᶠ n in v, (ghost b (tiles l r m n) (ω n) (pen W n 0)).len ≤
      2 * shin b (tiles l r m n) + ε * (tiles l r m n).r := by
  have hd := one_pos.trans_le (one_le_density b l r)
  filter_upwards [ghost_close b l r h (show 0 < ε/√(density b l r) by positivity)] with n hn
  let T := tiles l r m n
  have hs : √(Info.bits (T.mail b.I)) ≤ √(density b l r) * T.w :=
    (Real.sqrt_le_sqrt (bits_le b T)).trans (Real.sqrt_mul hd.le _).le
  rw [← len_halo b T (ω n), ← sub_le_iff_le_add']
  refine ((le_abs_self _).trans (Sky.abs_len_sub _ _)).trans ?_
  refine (mul_le_mul hs hn dist_nonneg
    (mul_nonneg (Real.sqrt_nonneg _) T.w_pos.le)).trans ?_
  apply le_of_eq
  change _ = ε * T.r
  rw [← T.w_sq]
  field_simp
  exact (sq T.w).symm

private lemma len_copy_dense {α : Type} [Fintype α] [DecidableEq α]
    (x : e.Roll Span.core α) (T : ℕ → Tile) :
    e.dense (fun n => (copy (T n) (x.p n)).len) =
      ((x.restrict (strip T _)).shift (-Span.core.lo)).len :=
  (((x.rep_restrict (strip T _)).shift (-Span.core.lo)).len).symm

lemma compact_size (fixed : FixedInk) (h : Painted N C W)
    (hw : ∀ i, b.w i ∈ Set.Icc (-N) N) (hl : resolution N ≤ l) (hr : resolution N ≤ r)
    (he : 0 < ε) (u : Position b) :
    ∀ᶠ n in v, dist (music b l r W n u) (cold b (tiles l r m n) (ω n)) ^ 2 ≤
      shin b (tiles l r m n) + ε * (tiles l r m n).r := by
  let T := tiles l r m
  let e := dialOf hm ω
  let Y n := music b l r W n u
  let X n := ghost b (T n) (ω n) (pen W n 0)
  let A := ink b W (fun _ => u)
  let M := replicas b (W 0 0)
  have h₁ : e.dense (fun n => (Y n).len) ≤ e.dense (fun n => (X n).len) := by
    refine (len_copy_dense A T).trans_le (le_trans ?_ (len_copy_dense M T).symm.le)
    rw [Obj.len_shift,Obj.len_shift]
    exact add_le_add (len_view_compact b fixed h.1 hw u (has_width hl hr)) le_rfl
  filter_upwards [e.dense_le.mp h₁ ε he,ghost_len b l r h he] with n h₁ h₂
  have hc : (Y n).Caps 0 (1/2) := caps_copy _ (A.p n)
  refine hc.dist_cold_sq.trans ?_
  rw [zero_mul,sub_zero,sub_zero]
  change _ ≤ shin b (T n) + ε * (T n).r
  change _ < _ + ε * (T n).r at h₁
  change (X n).len ≤ 2 * shin b (T n) + ε * (T n).r at h₂
  linarith only [h₁,h₂]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Cal
