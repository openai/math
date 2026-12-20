module

public import OAI.NumberTheory.BSD.RADCOM.C14.Beacon.Flame.Family

/-!
# Separator output

Prove Flame assuming Seeds, Stabilize. Select a thin level using movement
of the folded flag. Sensitivity survives; clipping gives stability;
lights along all digit shifts give the lens bounds.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C14.Beacon
open Sheet NFlag OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.HeckeWeil.AR

variable {W : Coh} [W.Metric] {G : Type} {p q : Param}

theorem binary_digits (p : Param) : Binary p.Digits :=
  Binary.arrow ⟨_, (by rw [Nat.card_eq_fintype_card, ZMod.card]; exact p.W_dyadic)⟩ _

def make (S : Pad W G) (p : Param) (y : Fl W) (s : ℝ) : Gadget W p G where
  toPad := S
  pkt := S.book.encode ((binary_digits p).prod S.u.binary)
  X := y.cut s

variable [AddCommGroup G] {S : Pad W G} {α : Type}
  [Coh.Book.Enc.Laws S.book] [BackAPI] [W.Strict]
  {y : Fl W} {s : ℝ}

theorem make_out (hy : y.host = W.H S.sep)
    (e : S.book.Enc α) (f : α → G) :
    (make S p y s).out e f =
      ((S.shift e f).act (y.ll (W.H e.box))).cut s := by
  rwₒ [(S.iso_shift ..).cut_act, cut_ll]; rfl

theorem make_zero {B : ℕ} (hy : y.host = W.H S.sep)
    (e : S.book.Enc (ZMod B)) :
    (make S p y s).probe e 0 = (y.ll (W.H e.box)).cut s := by
  rw [Gadget.probe, make_out hy, show
    (fun a : ZMod B => (a.val : ℤ) • (0 : G)) = (fun _ => 0) by funext; rw [smul_zero]]
  rwₒ [Pad.shift_zero, Arr.act_id]

omit [AddCommGroup G] in
theorem ll_len (hy : y.host = W.H S.sep)
    (e : S.book.Enc α) (s : ℝ) :
    len ((y.ll (W.H e.box)).cut s) / W.r (e.box * S.sep)
      = len (y.cut s) / W.r S.sep := by
  have h := frac_ll e.box_rk_pos y s
  rwa [host_ll, hy, ← W.H_mul, W.rk_H, W.rk_H] at h

variable {σ : Type} {P : Polar W G p.D σ} {x : σ → Fl W} [W.TensorCompat]

theorem flare {m} (valid : P.P.Valid) (hx : S.Bright q P x m)
    (hs : -1 ≤ s) (thin : (P.P S.sep x).Thin s (1e-21)⁻¹) :
    Flare q P (make S p (P.P S.sep x) s) where
  bound {d} hd {a} ha {J w L} lights {t err} fit {α} e z hz := by
    change S.book.Enc α at e
    have hy := valid.host hx.toFamily
    simp_rw [make_out hy, ← hx.toPlain.fold_aimed valid]
    have frac g r :
        len ((P.P (e.box*S.sep) (S.aimed x e z g)).cut r) / W.r (e.box*S.sep)
          = len ((P.P S.sep x).cut r) / W.r S.sep := by
      rwₒ [hx.toPlain.fold_aimed valid, (S.iso_shift ..).cut_act,
        (S.iso_shift ..).mono.len_map, ll_len hy]
    refine lights.bound (hx.shines hd ha e z hz) fit s _ hs (fun g => frac g s) ?_
    intro g r hr
    rw [frac]
    have h := thin r hr
    rw [hy, W.rk_H] at h
    exact h

def tol (q p : Param) : ℝ := 1 / (β q * p.L^2)

omit [BackAPI] in
theorem tol_pos (q p : Param) : 0 < tol q p :=
  one_div_pos.mpr (mul_pos (β_pos q) (sq_pos_of_pos p.L_pos))

omit [BackAPI] in
theorem tolerance (q p : Param) :
    (β q * p.L/2) * tol q p + 2 * ((1e-21)⁻¹ * (β q * p.L/2)⁻¹) ≤ 1e30 / p.L := by
  have := p.L_pos; have := β_pos q
  unfold tol
  field_simp
  linarith only [β_one q]

theorem stable (valid : P.P.Valid) (hx : S.Plain x)
    (thin : (P.P S.sep x).Thin s (1e-21)⁻¹)
    (calm : S.Calm q (tol q p) x)
    (γ : Type) [AddCommGroup γ] :
    (make S p (P.P S.sep x) s).Stable γ (1e30 / p.L) := by
  intro α e r hr f
  change S.book.Enc α at e
  change let z := ((p.L/2) • e.read r) * (W.H S.sep).indic ((P.P S.sep x).cut s)
         ((S.shift e (f ∘ r)).act z).d₁ z ≤ _
  have hd : 0 < β q * p.L / 2 := div_pos (mul_pos (β_pos q) p.L_pos) (by norm_num)
  have he : (p.L/2) • e.read r = (β q * p.L / 2) • e.scaled q r := by
    rw [Coh.Book.Enc.scaled, NFlag.smul_smul hd.le (inv_nonneg.mpr (β_pos q).le)]
    congr 1
    field_simp [(β_pos q).ne']
  dsimp only
  rw [he, d₁_comm (by wt)]
  exact (thin.displace hd (valid.host hx.toFamily) (by wt) (S.iso_shift ..)
    (by wt) (posH hx.reg) (e.scaled_pos ..) (S.shift_scaled e q hr _)).trans
    ((add_le_add (mul_le_mul_of_nonneg_left (calm.fold hx valid e hr f) hd.le) le_rfl).trans
      (tolerance ..))

theorem output [Nonempty σ] (valid : P.P.Valid) (hx : S.Bright q P x 1e-19)
    (calm : S.Calm q (tol q p) x) :
    ∃ (g : Gadget W p G) (b : g.book.Enc (ZMod (B q))),
      g.Spark b ∧ Flare q P g := by
  obtain ⟨b,t,hmove⟩ := hx.moves
  have hy := valid.host hx.toFamily
  have reg := b.register.mul hx.reg
  unfold Pad.movement at hmove
  dsimp only at hmove
  obtain ⟨s,hs,thin,sensitive⟩ := select_thin (c := 1e-21)
    (by wt) (S.iso_shift ..) (by wt) (posFlag reg (by wt))
    ((push_ll ..).inCap hy (valid.small hx.toGood)) (by norm_num)
    (lt_of_lt_of_le (by norm_num) hmove)
  rw [thin_ll b.box_rk_pos] at thin
  have aff := valid.affordable hx.toGood s hs.1
  refine ⟨_,b,?_,flare valid hx hs.1 thin⟩
  refine ⟨⟨?_,hx.aux,aff.toRegular,stable valid hx.toPlain thin calm _,
    stable valid hx.toPlain thin calm _⟩,aff,t,?_⟩
  · let c := P.c Classical.ofNonempty
    exact (Grid.top c.kill_self).card c dvd_rfl
  · rw [make_zero hy, Gadget.probe, make_out hy, (S.iso_shift ..).cut_act (by wt)]
    rw [host_ll, hy, ← W.H_mul, W.rk_H, ll_len hy] at sensitive
    exact (le_div_iff₀' reg.pos).mp sensitive

public theorem flame [Coh.Book.EncAPI] [Seeds] [Stabilize] : Flame where
  kindle q p reach book _ hJ P ready := by
    obtain ⟨_,_,hx,calm⟩ := Seeds.seed q reach book hJ P ready
    obtain ⟨_,_,hx',calm'⟩ := Stabilize.calm ready.valid hx calm (tol_pos q p)
    exact output ready.valid hx' calm'

end OAI.NumberTheory.BSD.RADCOM.C14.Beacon
