module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Visit.Airlift.Mirror

/-! Two rounding guards and their cost. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Visit.Airlift

open Gait

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

open Studio Filter

variable {D : Cadre K} {dye : D.Pigment}
  (B : Braid D dye) (T : TanShift D.E)

def noise (l : ℕ) := (pad B.loudness l)^4

lemma noise_nonneg (l : ℕ) : 0 ≤ noise B l := by
  unfold noise; positivity

variable {B T} {l : ℕ}
variable {v w : ℕ →₀ Pole K}

lemma Shade.stair (ok : B.Endorsed T) (hl : 2 ≤ l) {f : Stair v w}
    (s : f.Sound D.b) (c : Broad B.loudness l (boxVol D.b w))
    {d N P}
    (h : Shade (B.cloud T w) (pad B.loudness l) (coupon l) (d+1) N P) :
    Shade (B.cloud T v) (pad B.loudness l) (coupon l) d (1+N)
      (fun z => P (f.clip B T z)) := by
  obtain ⟨_,_,_,q⟩ := s
  exact h.pre (ok.cut_bound q (lever_two hl))
    (pad_one (loud B) hl) coupon_nonneg (pad_large (loud B)) (c.price hl)

lemma Shade.launch (hl : 2 ≤ l)
    (c : Broad B.loudness l (boxVol D.b v)) (p : ℕ)
    {N P}
    (h : Shade (B.cloud T v) (pad B.loudness l) (coupon l) 1 N P)
    (z : B.Plot T v) :
    T.target.Force ((1+N)*coupon l) (fun a => ∃ g, P (diff B T p (a • z) g)) := by
  have high : 1 ≤ lever l := le_trans (by norm_num) (lever_two hl)
  have big : ((B.bass v).C : ℝ) ≤ B.loudness := by exact_mod_cast adequate B v
  have margin : (B.bass v).margin (lever l) ≤ pad B.loudness l :=
    mul_le_mul (pow_le_pow_left₀ (by positivity) big _)
      (pow_le_pow_right₀ high (adequate B v))
      (pow_nonneg (zero_le_one.trans high) _) (by positivity)
  have price : (B.bass v).v / lever l ≤ coupon l := by
    rw [B.bass_v, ← B.bass_C v]
    refine le_trans ?_ (c.price hl)
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right big (capacity_nonneg D.pos _))
      (zero_le_one.trans high)
  refine (h.round (lever_two hl) margin price (p • z)).imp ?_
  rintro a ⟨g,hg⟩
  exact ⟨g,by rw [diff, smul_comm]; exact hg⟩

namespace Trip

variable (B T)
variable (t : Trip K)

abbrev Xt (l) := t.top t.x l
abbrev Yt (l) := t.top t.y l

def captain (z : B.Plot T (t.Xt l)) :=
  t.port.clip B T ((t.pref t.x l t.h).clip B T z)

def Xguard (z : B.Plot T (t.Xt l)) : Prop :=
  Within B T (noise B l) z ∧
  Within B T (noise B l) (t.captain B T z) ∧
  Within B T (noise B l) (t.slit.clip B T (t.captain B T z))

def Yguard (z : B.Plot T (t.Yt l)) : Prop :=
  Within B T (noise B l) z ∧
  ∀ i : Fin l, Within B T (noise B l)
    ((t.pref t.y l (i.val+1)).clip B T z)

def Guard (p : ℕ) (x : B.Plot T (t.Xt l)) (y : B.Plot T (t.Yt l))
    (gx : Form D T (t.Xt l)) (gy : Form D T (t.Yt l)) : Prop :=
  t.Xguard B T (diff B T p x gx) ∧ t.Yguard B T (diff B T p y gy)

variable {t B T} (ok : B.Endorsed T)
  (vld : t.Valid D.b) (s : t.Space D.b B.loudness l)

include s in
private lemma stop (v) (d : ℕ) (hd : d ≤ 4) :
    Shade (B.cloud T v) (pad B.loudness l) (coupon l)
      d 0 (Within B T (noise B l)) :=
  shade_stop _ (pad_one (loud B) s.two) hd

include ok vld s

lemma xShade :
    Shade (B.cloud T (t.Xt l)) (pad B.loudness l) (coupon l)
      1 3 (t.Xguard B T) := by
  rw [show (3:ℝ) = 0+(1+(1+(0+(1+0)))) by norm_num]
  exact (stop s _ _ (by norm_num)).both (
    Shade.stair ok s.two (vld.pref t.x s.le) (s.x _ s.le) (
    Shade.stair ok s.two vld.port s.port (
      (stop s _ _ (by norm_num)).both (
        Shade.stair ok s.two vld.slit s.slit (stop s _ _ (by norm_num))))))

lemma yShade :
    Shade (B.cloud T (t.Yt l)) (pad B.loudness l) (coupon l)
      1 l (t.Yguard B T) := by
  rw [show (l:ℝ) = 0 + (Fintype.card (Fin l) : ℝ)*(1+0) by simp]
  exact (stop s _ _ (by norm_num)).both (shade_many fun i =>
    Shade.stair ok s.two (vld.pref t.y i.isLt) (s.y _ i.isLt) (stop s _ _ (by norm_num)))


lemma Guard.act {p} {x : B.Plot T (t.Xt l)} {y gx gy}
    (h : t.Guard B T p x y gx gy) (a : T.target.M) :
    t.Guard B T p (a • x) (a • y) (a • gx) (a • gy) := by
  rw [Guard, diff_act, diff_act]
  exact ⟨(xShade ok vld s).stable a h.1, (yShade ok vld s).stable a h.2⟩

lemma launch {J : Type} [Fintype J] (p : ℕ)
    (x : J → B.Plot T (t.Xt l)) (y : J → B.Plot T (t.Yt l)) :
    T.target.Force (toll (Fintype.card J) l)
      (fun a => ∀ j, ∃ gx gy, t.Guard B T p (a • x j) (a • y j) gx gy) := by
  apply pay_many
  intro j
  have left := (xShade ok vld s).launch s.two (s.x _ le_rfl) p (x j)
  have right := (yShade ok vld s).launch s.two (s.y _ le_rfl) p (y j)
  exact (left.and right).imp fun _ ⟨⟨_,hx⟩,_,hy⟩ => ⟨_,_,hx,hy⟩

end Trip

end OAI.NumberTheory.Langlands.BlochKato.TP.Visit.Airlift
