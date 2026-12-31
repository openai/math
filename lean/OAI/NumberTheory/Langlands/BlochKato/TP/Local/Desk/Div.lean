module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Desk.Division
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Desk.Panel
public import OAI.NumberTheory.Langlands.BlochKato.TP.Shape.Fill
import OAI.NumberTheory.Langlands.BlochKato.TP.MeasuredOps
import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Basic
import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Stone

/-! # Divisibility shape -/

@[expose] public section

noncomputable section

/-! ## Thin plates have small cost -/

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local

open scoped ENNReal

open Pad Binomial MPoly MvPolynomial
namespace Desk

variable {D : Desk} {p : Needle} {I : Band} {a c : D.U} {w s W : ℝ} {v : D.R}

/-- Cost of imposing zero. -/
def dot (D : Desk) (v : D.R) := D.E.cost {m | m • v = 0}

theorem zero_of_dot (h : D.dot v = 0) : v = 0 := by
  have h' : D.E.h (MulAction.orbit D.E.M v) {0} = 0 := by
    rw [D.E.h_orbit]; exact h
  exact D.stone.reflect (Point.compact_singleton fun _ => smul_zero _) h'
    (MulAction.mem_orbit_self v)

theorem dot_le {L : AddSubgroup D.R} (hv : v ∈ L) : D.dot v ≤ D.E.size L :=
  D.E.le_h (show v ∈ (L : Set D.R) from hv) {0}

theorem dot_mul (D : Desk) (v w) : D.dot (v*w) ≤ D.dot w :=
  D.E.valid.anti (by
    intro m hm
    change m • w = 0 at hm
    change m • (v*w) = 0
    rw [D.B.smul_mul D.E,hm,mul_zero])

theorem dot_pow (D : Desk) (v) {n : ℕ} (hn : 0 < n) : D.dot (v^n) = D.dot v := by
  unfold dot
  congr 1
  ext m
  simp [D.B.smul_pow D.E, pow_eq_zero_iff hn.ne']

/-- Divisibility almost through the full width is cheap. -/
theorem thin (h : I.Pos) (hp : D.Plate p.x a) (hw : D.wid p.x c = w)
    (hs : 0 ≤ s) (hsw : s ≤ w) (hwW : w ≤ W)
    (hv : v ∈ D.B.ribbon I a c) (hm : v ∈ D.may p s (D.lo p.x c)) :
    D.dot v ≤ ENNReal.ofReal (D.mulity p.x I a (c + W • D.waste p) * (w - s)) := by
  obtain ⟨u,hu,rfl⟩ := mem_divImage.mp (divide h hp hw hs hv hm)
  have hu' : u ∈ D.B.ribbon I a (c + W • D.waste p + -s • D.top p.x) := by
    refine D.rmono ?_ hu
    rw [sub_eq_add_neg,neg_smul s (D.top p.x)]
    exact add_le_add (add_le_add le_rfl (smul_le_smul_of_nonneg_right hwW (D.waste_nonneg p)))
      (neg_le_neg (smul_le_smul_of_nonneg_left
        (show D.top _ ≤ D.rod p from le_add_of_nonneg_right (D.dust_nonneg p)) hs))
  have := (D.dot_mul (D.mon p s) u).trans (dot_le hu')
  rw [(D.B.ribbon_tidy D.E h ..).size_ofReal,hp.dime h,mulity_top] at this
  simpa [hw, ← sub_eq_add_neg, max_eq_left (sub_nonneg.mpr hsw)] using this

theorem thin_sequence (C : ℝ) (b : ℝ) (hb : 0 < b)
    (h : ∀ k : ℕ, D.dot v ≤ ENNReal.ofReal (C / (k + b))) :
    v = 0 := by
  apply zero_of_dot
  by_contra hz
  obtain ⟨a,ha,ha'⟩ := exists_between (pos_iff_ne_zero.mpr hz)
  have hfin : a ≠ ⊤ := (ha'.trans_le le_top).ne
  have ha0 := ENNReal.toReal_pos ha.ne' hfin
  obtain ⟨k,hk⟩ := exists_nat_gt (C/a.toReal)
  apply ha'.not_ge
  refine (h k).trans ?_
  rw [← ENNReal.ofReal_toReal hfin]
  exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ (by positivity : (0:ℝ) < k+b)).mpr (by
    have := (div_lt_iff₀ ha0).mp hk
    nlinarith))

end Desk
end OAI.NumberTheory.Langlands.BlochKato.TP.Local

/-! ## Rigidity of intrinsic divisibility -/

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local

open scoped ENNReal

open Pad Binomial MPoly MvPolynomial
namespace Desk

variable {D : Desk} {p : Needle} {I : Band} {a c : D.U} {s L : ℝ} {v : D.R}

/-- Upper closure of divisibility on positive bands. -/
theorem close_may (h : I.Pos) (hs : 0 ≤ s) (hv : v ∈ D.curb p.x L)
    (hi : v ∈ D.B.part I)
    (hm : ∀ δ, 0 < δ → δ ≤ s → v ∈ D.may p (s-δ) (L+δ)) :
    v ∈ D.may p s L := by
  rcases eq_or_lt_of_le hs with rfl|hs'
  · rwa [may_zero]
  obtain ⟨a,hp⟩ := D.exists_plate p.x
  obtain ⟨u,c,he,hw,hl,hu⟩ := remainder (p := p) h hp hs hv hi
  suffices u = 0 by rwa [this,sub_zero] at he
  -- Cost of imposing the remainder is zero under almost-divisibility.
  apply thin_sequence (D.mulity p.x I a (c + (s+s) • D.waste p) * (2*s)) 1 one_pos
  intro k
  let δ := s/((k:ℝ)+1)
  have hd : 0 < δ := by unfold δ; positivity
  have hsδ : δ ≤ s := div_le_self hs (le_add_of_nonneg_left (Nat.cast_nonneg k))
  have hmu : u ∈ D.may p (s-δ) (L+δ) := by
    rw [← sub_sub_cancel v u]
    exact AddSubgroup.sub_mem _ (hm δ hd hsδ)
      (D.may_mono p (by linarith) (by linarith) (by linarith) he)
  have := thin (p := p) (c := c + δ • D.bot p.x) (w := s+δ) (s := s-δ) (W := s+s)
    h hp (by simp [hw]) (by linarith) (by linarith) (by linarith)
    (D.rmono (le_add_of_nonneg_right (smul_nonneg hd.le (D.bot_nonneg _))) hu)
    (by simpa [hl] using hmu)
  rw [add_right_comm c,mulity_bot] at this
  apply this.trans
  exact ENNReal.ofReal_le_ofReal (by apply le_of_eq; unfold δ; ring)

theorem pow_ribbon (hv : v ∈ D.B.ribbon I a c) (n : ℕ) (hn : 0 < n) :
    v^n ∈ D.B.ribbon (I.stretch n hn) a ((n:ℝ) • c) := by
  induction n,hn using Nat.le_induction with
  | base => simpa [Band.stretch_one]
  | succ n hn ih =>
    rw [pow_succ,Band.stretch_add I n 1 hn Nat.one_pos,Band.stretch_one,
      Nat.cast_succ,add_smul (n:ℝ) 1 c,one_smul]
    exact Budget.mul_mem_ribbon D.closed ih hv

/-- Power reflection of the full divisibility order. -/
theorem reflect_may (h : I.Pos) (hs : 0 ≤ s) (hv : v ∈ D.curb p.x L)
    (hi : v ∈ D.B.part I) {m : ℕ} (hm : 0 < m)
    (hmv : v^m ∈ D.may p (m*s) (m*L)) :
    v ∈ D.may p s L := by
  obtain ⟨a,hp⟩ := D.exists_plate p.x
  obtain ⟨u,c,he,hw,hl,hu⟩ := remainder (p := p) h hp hs hv hi
  suffices u = 0 by rwa [this,sub_zero] at he
  -- Large powers of u almost meet the expected order,
  -- so have small cost by the thin estimate on stretched bands.
  apply thin_sequence (D.mulity p.x I a (c+s • D.waste p) * (m*s)) m (by positivity)
  intro k
  have hm' := may_power_expand hs hm hv hmv (AddSubgroup.neg_mem _ he) k
  rw [← sub_eq_add_neg, sub_sub_cancel] at hm'
  have hkm : 0 < k+m := by omega
  have hmul : k*s ≤ (↑(k+m) : ℝ)*s :=
    mul_le_mul_of_nonneg_right (by simp) hs
  have := thin (p := p) (h.stretch (k+m) hkm) hp (by simp [hw]) (by positivity) hmul
    le_rfl (pow_ribbon hu (k+m) hkm) (by simpa [hl] using hm')
  rw [dot_pow _ _ hkm,mul_smul (↑(k+m) : ℝ) s (D.waste p),
    ← smul_add (↑(k+m) : ℝ) c (s • D.waste p),Band.stretch,mulity_scale] at this
  apply this.trans
  exact ENNReal.ofReal_le_ofReal (by apply le_of_eq; rw [Nat.cast_add]; ring)

end Desk
end OAI.NumberTheory.Langlands.BlochKato.TP.Local

/-! ## Divisibility shape -/

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local

open scoped ENNReal

open Pad Binomial MPoly MvPolynomial
namespace Desk

variable (D : Desk) (p : Needle)

def divRaw : Shape D.B ℝ where
  level I c s := D.B.wire I c ⊓ D.may p s⁺ (D.lo p.x c)

/-- Divisibility flag by order in the principal marker-polynomial direction. -/
def div := (D.divRaw p).fill

theorem divRaw_zero (I c) : (D.divRaw p).level I c 0 = D.B.wire I c := by
  simp only [divRaw,posPart_zero,may_zero]
  exact inf_eq_left.mpr fun _ h => ⟨c,le_rfl,h.2⟩

variable {D p} {I J : Band} {c d : D.U} {s t : ℝ} {u v : D.R}

theorem divRaw_mul (h : u ∈ (D.divRaw p).level I c s)
    (g : v ∈ (D.divRaw p).level J d t) :
    u*v ∈ (D.divRaw p).level (I+J) (c+d) (s+t) :=
  ⟨D.B.mul_mem_wire h.1 g.1,
    D.may_mono p (posPart_nonneg _) (sup_le (add_le_add (le_posPart s) (le_posPart t))
      (add_nonneg (posPart_nonneg _) (posPart_nonneg _))) (map_add (D.lo p.x) c d).ge
      (may_mul (posPart_nonneg _) (posPart_nonneg _) h.2 g.2)⟩

private theorem two {s t δ : ℝ} (hd : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ε*s ≤ δ ∧ ε*t ≤ δ := by
  let w := max (max s t) 1
  have hw : 0 < w := one_pos.trans_le (le_max_right ..)
  have h := div_pos hd hw
  refine ⟨_,h,?_,?_⟩ <;>
    exact (mul_le_mul_of_nonneg_left (by simp [w] : _ ≤ w) h.le).trans
      (div_mul_cancel₀ δ hw.ne').le

theorem divRaw_close {e : ℝ} (hi : I.Pos) (hd : 0 ≤ d) (he : 0 ≤ e)
    (h : ∀ ε : ℝ, 0 < ε → v ∈ (D.divRaw p).level I (c+ε • d) (s-ε • e)) :
    v ∈ (D.divRaw p).level I c s := by
  have hv := D.closed hd (fun ε hε => (h ε hε).1)
  refine ⟨hv,close_may hi (posPart_nonneg _) ⟨c,le_rfl,hv.2⟩ hv.1 ?_⟩
  intro δ hδ hδs
  obtain ⟨ε,hε,hd',he'⟩ := two (s := D.lo p.x d) (t := e) hδ
  refine D.may_mono p (sub_nonneg.mpr hδs)
    ((sub_le_sub_left he' _).trans (Shape.pos_sub_le (mul_nonneg hε.le he) _))
    (by simpa) (h ε hε).2

variable (D p)

theorem div_raw : (D.divRaw p).OnPos where
  zero _ := D.divRaw_zero p _
  pos _ _ _ := by simp [divRaw]
  mono _ hc hs _ hu := ⟨D.B.wire_mono le_rfl hc hu.1,
    D.may_mono p (posPart_nonneg _) (sup_le_sup hs le_rfl) (D.lo_mono _ hc) hu.2⟩
  slice_mem _ _ hu := ⟨D.B.slice_mem_wire _ hu.1.2,may_slice (posPart_nonneg _) _ hu.2⟩
  closed := divRaw_close
  mul _ _ := divRaw_mul
  mul_wire _ hx hy := by
    rw [← D.divRaw_zero p] at hy
    simpa using divRaw_mul hx hy

theorem div_regular : (D.div p).Regular := (D.div_raw p).fill_regular D.closed

theorem div_level (h : I.Pos) (c s) :
    (D.div p).level I c s = D.B.wire I c ⊓ D.may p s⁺ (D.lo p.x c) :=
  (D.div_raw p).fill_level h c s

theorem divRaw_compact (h : I.Pos) (c s) :
    D.E.Compact ((D.divRaw p).level I c s : Set D.R) := by
  obtain ⟨a,d,hp,hd,he⟩ := D.wire_to_plate p.x I c
  change D.E.Compact ((D.B.wire I c : Set D.R) ∩ D.may p s⁺ (D.lo p.x c))
  have he' : (D.B.wire I c : Set D.R) ⊆ D.B.ribbon I a d := he
  rw [← Set.inter_eq_self_of_subset_left he',Set.inter_assoc,← hd]
  exact D.stone.inter (D.B.wire_compact ..) (compact_may h hp (posPart_nonneg s) d)

theorem mem_div (h : I.Pos) (hs : 0 ≤ s) :
    v ∈ (D.div p).level I c s ↔ v ∈ D.B.wire I c ∧ v ∈ D.may p s (D.lo p.x c) := by
  rw [D.div_level p h,posPart_of_nonneg hs,AddSubgroup.mem_inf]

theorem div_reflect (h : I.Pos) (m : ℕ) (hm : 0 < m)
    (hv : v ∈ D.B.wire I c)
    (hp : v^m ∈ (D.div p).level (I.stretch m hm) (m • c) (m • s)) :
    v ∈ (D.div p).level I c s := by
  rcases le_total s 0 with h0|hs
  · rwa [(D.div_regular p).nonpos h0]
  rw [D.mem_div p h hs]
  refine ⟨hv,reflect_may h hs ⟨c,le_rfl,hv.2⟩ hv.1 hm ?_⟩
  rw [D.mem_div p (h.stretch ..) (nsmul_nonneg hs _), map_nsmul] at hp
  simpa [nsmul_eq_mul] using hp.2

end Desk
end OAI.NumberTheory.Langlands.BlochKato.TP.Local

/-! ## Divisibility on plates -/

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local

open scoped ENNReal

open Pad Binomial MPoly MvPolynomial
namespace Desk

variable {D : Desk} {p : Needle} {I : Band} {a c : D.U} {s : ℝ} {v : D.R}

/-- Upper support preserving lower marker charge. -/
theorem profile_upper {x : Q} (ha : D.lo x a = 0) (I : Band) (c : D.U) :
    ∃ d, D.lo x d = D.lo x c ∧ ∀ r ∈ I.range, r • a + c ≤ d := by
  refine ⟨I.hi • (a ⊔ 0) + c, by simp [ha], fun _ hr => add_le_add ?_ le_rfl⟩
  exact (smul_le_smul_of_nonneg_left le_sup_left (I.lo_nonneg.trans hr.1)).trans
    (smul_le_smul_of_nonneg_right hr.2 le_sup_right)

theorem panel_div (hi : I.Pos) (ha : D.lo p.x a = 0) (hs : 0 ≤ s) (c) :
    panel (D.div p) I a c s = D.B.ribbon I a c ⊓ D.may p s (D.lo p.x c) := by
  have h := D.div_regular p
  apply le_antisymm
  · obtain ⟨d,hd,hcd⟩ := profile_upper ha I c
    rw [← hd]
    refine le_inf (h.family_le ..) ?_
    intro v hv
    exact ((D.mem_div p hi hs).mp (h.family_le_level hcd
      (fun _ _ => le_posPart s) hv)).2
  · rintro v ⟨hv,hm⟩
    refine ⟨hv.1, fun J hj d t hd ht => h.mono' le_rfl le_rfl
      (ht J.lo J.lo_mem) ((D.mem_div p (hi.mono hj) hs).mpr ⟨hv.2 J hj d hd,
        D.may_mono p hs le_rfl ?_ (may_slice hs J hm)⟩)⟩
    simpa [ha] using D.lo_mono p.x (hd J.lo J.lo_mem)

/-- Div ignores all spectral fees but the lower degree on its marker.
In particular, given a second panel, meet! -/
theorem panel_div_meet (hi : I.Pos) (ha : D.lo p.x a = 0) (hs : 0 ≤ s)
    {d : D.U} (hv : v ∈ panel (D.div p) I a c s)
    (hr : v ∈ D.B.ribbon I a d) (hl : D.lo p.x c ≤ D.lo p.x d) :
    v ∈ panel (D.div p) I a d s := by
  rw [panel_div hi ha hs] at hv ⊢
  exact ⟨hr,D.may_mono p hs le_rfl hl hv.2⟩

/-- Uniqueness/null. -/
theorem panel_div_gone (hi : I.Pos) (hp : D.Plate p.x a) (hs : 0 ≤ s)
    (hw : D.wid p.x c ≤ s) : panel (D.div p) I a c s = ⊥ := by
  rw [panel_div hi hp.lo hs]
  refine bot_unique fun _ hv => ?_
  exact kill_may hi hp hs ⟨_,le_rfl,hv.1⟩ hv.2 hw

/-- Witness with controlled quotient. -/
theorem panel_div_bleed (hi : I.Pos) (hp : D.Plate p.x a) (hs : 0 ≤ s)
    {w : ℝ} (hw : D.wid p.x c = w) :
    panel (D.div p) I a c s ≤
      D.divImage p s (D.B.ribbon I a (c + w • D.waste p - s • D.rod p)) := by
  rw [panel_div hi hp.lo hs]
  exact fun _ hv => divide hi hp hw hs hv.1 hv.2

variable (D p)

/-- The monic write gains order on Div. -/
theorem div_move {r : ℝ} (hr : 0 ≤ r) :
    Move (D.div p) (D.mon p r) (r • D.rod p) r := by
  intro I hi c s v hv
  rw [D.div_level p hi] at hv
  refine (D.div_regular p).mono le_rfl le_rfl (add_le_add le_rfl (le_posPart s))
    ((D.mem_div p hi (add_nonneg hr (posPart_nonneg s))).mpr
      ⟨D.B.static_mul_mem_wire (D.mon_ok p hr).static (D.mon_ok p hr).mem hv.1,?_⟩)
  have hm : D.mon p r ∈ D.may p r 0 := by
    simpa using D.may_mon p r (D.curb_one p.x)
  simpa using may_mul hr (posPart_nonneg s) hm hv.2

theorem tariff_div :
    Tariff (D.div p) p.i p.f ((p.n:ℝ) • D.rod p) p.n := by
  refine ⟨p.int,?_⟩
  intro r hr
  have hn : (0:ℝ) < p.n := by exact_mod_cast p.pos
  rw [smul_eq_mul, smul_smul]
  simpa [mon,mul_div_cancel_right₀ _ hn.ne'] using D.div_move p (mul_nonneg hr hn.le)

end Desk
end OAI.NumberTheory.Langlands.BlochKato.TP.Local
