module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Catalyst.API
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.RawModel
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Process
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Helpers
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.World.WorldPurchase
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.WorldRecord
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Assembly.Basic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.World.WorldReflect

/-!
# From catalyst estimates to addition

Compact addends. Also restricted to one branch of an available record.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

noncomputable section

open Oscillator Literal Filter
open scoped NNRat

namespace Catalyst

variable {p : ℕ} [Fact p.Prime] {N L Ω : Type} {Ls : Ω → Type} {κ : Casting Ls L}
variable [Finite L] [∀ n, Finite (Ls n)]
variable {D : Stage p N κ} {w v : World D}
variable {X Y : Raw p Ls} {x : Book N} {e : Set L} {t b d W S : ℝ}

variable [Process] [Helpers]

private theorem fullOfVal (hx : w.Val t X b) (h : d < b) :
    ∀ᶠ i in w.market, i.k.Full (D.c i.n).frame (0,t) (X i.n) d :=
  ((World.Read.full hx.2 hx.1) d h).market_stock

private theorem end_of {l r : ℝ} {j : Bool}
    (hs : 1 ≤ S) (hl : w.Left t X (d+4) l) (hr : w.Right t X (d+4) r)
    (ha : (if j then d - 2*S*W else d+1) < d+4 + 2*S*l)
    (hb : (if j then d+1 else d - 2*S*W) < d+4 - 2*S*r) :
    ∀ᶠ i in w.market, Endpoints (D.c i.n) i.k t S d W j (X i.n) := by
  have live {t b} (h : w.Val t X b) := World.LiveAt.market h.1.liveAt
  have L := hl (t - 2*S) (by linarith)
  have R := hr (t + 2*S) (by linarith)

  rw [show t-2*S-t = -(2*S) by ring, neg_mul, sub_neg_eq_add] at L
  rw [show t+2*S-t = 2*S by ring] at R
  filter_upwards [live L, live (hl (t-S) (by linarith)), live hl.val,
    live (hr (t+S) (by linarith)), live R, fullOfVal L ha, fullOfVal R hb,
    fullOfVal hl.val (show d < d+4 by linarith)] with i h1 h2 h3 h4 h5 h6 h7 h8
  exact ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩

@[expose] def Foot (w : World D) (d W : ℝ) (X : Raw p Ls) : Prop :=
  w.Left 0 X (d+4) (-W) ∧ w.Right 0 X (d+4) W

variable [Assembly.CoreLaw D.rawData]

theorem Foot.plan (h : Foot w d W X) (hW : 1 ≤ W) (hS : 1 ≤ S) :
    ∃ v, w.Free v ∧ ∀ u : World D, v ≤ u → ∀ᶠ i in u.market,
      Split (D.c i.n) i.k 0 S d W (X i.n) := by
  have hpos : 0 < 2*S := by linarith
  have lo : -W ≤ (2*S)⁻¹ := by linarith [inv_pos.mpr hpos]
  have hi : (2*S)⁻¹ ≤ W :=
    le_trans (inv_le_one_of_one_le₀ (by linarith)) hW
  obtain ⟨v, hv, y, z, heq, ⟨yl,yr⟩, zl, zr⟩ :=
    Assembly.Data.split_band h.1 h.2 lo hi (inv_pos.mpr hpos).ne'
  refine ⟨v,hv,fun u hu => ?_⟩
  have hm := mul_inv_cancel₀ hpos.ne'
  filter_upwards [
    end_of (j := false) (W := W) hS (zl.extend hu) (zr.extend hu)
      (by dsimp; linarith) (by dsimp; linarith),
    end_of (j := true) (W := W) hS (yl.extend hu) (yr.extend hu)
      (by dsimp; linarith) (by dsimp; linarith)] with i ez ey
  refine ⟨_,_,ez,ey,?_⟩
  rw [add_comm, heq]; rfl

variable [Nontrivial N]

omit [Process] [Helpers] in
theorem footprint (hx : w.Compact X) : ∀ᶠ W in (atTop : Filter ℝ), Foot w (-W) W X := by
  obtain ⟨b,l,r,hl,hr⟩ := hx.at_time 0
  filter_upwards [eventually_ge_atTop (4-b), eventually_ge_atTop (-l),
    eventually_ge_atTop r] with W h1 h2 h3
  exact ⟨hl.mono (by linarith) (by linarith), hr.mono (by linarith) h3⟩

variable [AddTheorem]

private theorem bit_add (he : w.Holds x e) (hx : w.Compact X) (hy : w.Compact Y)
    (h : w.Read x (Raw.bit κ e * X) b) (h' : w.Read x (Raw.bit κ e * Y) b) :
    w.Read x (Raw.bit κ e * (X + Y)) b := by
  obtain ⟨W,hW,fx,fy⟩ :=
    ((eventually_ge_atTop 1).and ((footprint hx).and (footprint hy))).exists
  obtain ⟨a,⟨z,hz⟩,_⟩ := Book.exists_apt x x
  have ex : (((a.site z).1, z.im + 0) : Book N) = x := by
    rw [add_zero, ← hz]
    rfl
  intro b' hb'
  obtain ⟨c,hl,hc⟩ := exists_between hb'
  refine World.Firm.of_pos fun q hq => ?_
  intro ε hε
  obtain ⟨r,_,hr⟩ := AddTheorem.charge_add z c hq
    (show -W < 0 by linarith) (show 0 < W by linarith)
    (sub_pos_of_lt hl) (half_pos hε)
  obtain ⟨S,hS,charge⟩ := ((eventually_ge_atTop 1).and hr).exists
  obtain ⟨u,hu,px⟩ := fx.plan hW hS
  have fy' : Foot u (-W) W Y := ⟨fy.1.extend hu.le, fy.2.extend hu.le⟩
  obtain ⟨v,hv,py⟩ := fy'.plan hW hS
  have hf := hu.trans hv
  have buy : v.Afford (D.step x (Raw.bit κ e * (X + Y)) b' q) (ε/2) := by
    refine World.Afford.of_market ?_
    filter_upwards [px v hv.le, py v le_rfl, (he.extend hf.le).market_stock,
      (h.extend hf.le c hc r).market_step, (h'.extend hf.le c hc r).market_step, v.market_good]
      with i sx sy recd xav yav gi
    specialize charge 0 a (D.c i.n) (D.bg i.n) i.k (κ i.n ⁻¹' e) (X i.n) (Y i.n)
    rw [ex, sub_sub_cancel] at charge
    exact charge gi recd sx sy xav yav
  have ls : w.Live 0 (X+Y) := (hx.add hy).live 0
  exact buy.reflect hf
    ((World.here_bit e).mul ls.here).isOpen.legal_step _ (by linarith)

omit [Nontrivial N] [Assembly.CoreLaw D.rawData] [AddTheorem] in
private theorem unmask (he : w.Holds x e)
    (h : w.Read x (Raw.bit κ e * X) b) (h' : w.Read x (Raw.bit κ eᶜ * X) b) :
    w.Read x X b := by
  intro d hd q
  refine World.has_step ?_
  filter_upwards [(h d hd q).market_step, (h' d hd q).market_step,
    he.has.market, he.compl.has.market] with i hi hj ei ej
  let e := κ i.n ⁻¹' e
  change Available _ _ _ (.record _ e) at ei
  change Available _ _ _ (.record _ eᶜ) at ej
  have h1 := ei.mul hi
  have h2 := ej.mul hj
  rw [zero_add] at h1 h2
  let mask (e : Set (Ls i.n)) : Waves (D.c i.n).s p (Ls i.n) := fun l _ => bit e l
  let pw := power (s := (D.c i.n).s) (p := p) (L := Ls i.n) (D.c i.n).frame q
  have eq : pw (X i.n) = mask e * pw (bit e * X i.n) + mask eᶜ * pw (bit eᶜ * X i.n) := by
    funext l k
    by_cases hl : l ∈ e <;> simp [mask,bit,pw,power,hl]
  change Available _ _ _ ⟨_,_,pw (X i.n)⟩
  rw [eq]
  apply Available.add
  · exact h1
  · exact h2
  rw [← eq]
  intro l
  by_cases hl : l ∈ e
  · rw [show pw (X i.n) l = pw (bit e * X i.n) l by funext k; simp [bit,pw,power,hl]]
    exact hi.proper l
  rw [show pw (X i.n) l = pw (bit eᶜ * X i.n) l by funext k; simp [bit,pw,power,hl]]
  exact hj.proper l

/-- Addition for raw compact signals at any site. -/
theorem read_add (hx : w.Compact X) (hy : w.Compact Y)
    (h : w.Read x X b) (h' : w.Read x Y b) : w.Read x (X+Y) b := by
  simpa using (bit_add World.holds_univ hx hy (by simpa using h) (by simpa using h'))

theorem conditional (he : w.Holds x e)
    (hx : ∃ r s, w.Compact r ∧ w.Compact s ∧ X = r + s * Raw.bit κ e)
    (hy : ∃ r s, w.Compact r ∧ w.Compact s ∧ Y = r + s * Raw.bit κ e)
    (h : w.Read x X b) (h' : w.Read x Y b) :
    w.Read x (X+Y) b := by
  have arg {f} (hf : w.Holds x f) {Z V}
      (hz : w.Compact Z) (hv : w.Compact V)
      (px : Raw.bit κ f * X = Raw.bit κ f * Z)
      (py : Raw.bit κ f * Y = Raw.bit κ f * V) :
      w.Read x (Raw.bit κ f * (X+Y)) b := by
    rw [mul_add, px, py, ← mul_add]
    exact bit_add hf hz hv (by rw [← px]; simpa using hf.read.mul h)
      (by rw [← py]; simpa using hf.read.mul h')
  obtain ⟨r,s,hr,hs,hx⟩ := hx
  obtain ⟨r',s',hr',hs',hy⟩ := hy
  apply unmask he
  · refine arg he (hr.add hs) (hr'.add hs') ?_ ?_
    · rw [hx]
      linear_combination s * Raw.bit_mul_self (κ := κ) (p := p) e
    · rw [hy]
      linear_combination s' * Raw.bit_mul_self (κ := κ) (p := p) e
  · refine arg he.compl hr hr' ?_ ?_
    · rw [hx, Raw.bit_compl]
      linear_combination -s * Raw.bit_mul_self (κ := κ) (p := p) e
    · rw [hy, Raw.bit_compl]
      linear_combination -s' * Raw.bit_mul_self (κ := κ) (p := p) e

end Catalyst
end
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
