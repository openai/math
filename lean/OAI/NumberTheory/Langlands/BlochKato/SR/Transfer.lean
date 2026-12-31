module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Legs
public import OAI.NumberTheory.Langlands.BlochKato.SR.Passive
public import OAI.Probability.Langlands.Cov.Dual

/-!
# Transfer from geometric routes

The two stations involved are always reported at the same fixed
dummy covariance 1, but we need to run the trip at different
dummy covariances. Passive insertion gives compatible costs
(plus a fee for distance in dummy space times the square root of
the destination surplus).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Analysis.Langlands Probability.Langlands

open scoped _root_.Matrix ComplexOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {G : Ground}

abbrev MainCov (ι : Type) := Cov.Point (PairIx ι)

namespace Ports

variable (p : Ports ι G) (x : G.X)

/-- At a main covariance, with the standard dummy. -/
def main (Q : MainCov ι) := p.atCov x (Q.prod 1)

/-- All choices of dummy at the given times. -/
def group (j : Station p.D) (Q U : MainCov ι) : Station p.D :=
  { j with x := p.atCov x (Q.prod U) }

private lemma has (Q U : MainCov ι) : HasDummy Q⁻¹ (Q.prod U)⁻¹ :=
  ⟨U⁻¹, by rw [Cov.inv_prod]; rfl⟩

private lemma bh (Q U V : MainCov ι) :
    BlockLE ixH (Q.prod U)⁻¹ (Q.prod V)⁻¹ := by
  unfold BlockLE
  rw [Cov.inv_prod, Cov.inv_prod]
  change (Q⁻¹.val.submatrix Sum.inl Sum.inl - Q⁻¹.val.submatrix Sum.inl Sum.inl).PosSemidef
  rw [sub_self]
  exact Matrix.PosSemidef.zero

private lemma bv (Q U V : MainCov ι) :
    BlockLE ixV (Q.prod U)⁻¹ (Q.prod V)⁻¹ := by
  unfold BlockLE
  rw [Cov.inv_prod, Cov.inv_prod]
  change (Q⁻¹.val.submatrix Sum.inr Sum.inr - Q⁻¹.val.submatrix Sum.inr Sum.inr).PosSemidef
  rw [sub_self]
  exact Matrix.PosSemidef.zero

lemma passive (j : Station p.D) (Q) : Passive Cov.line (p.group x j Q) where
  peer _ _ := ⟨rfl,rfl⟩
  h i k := le_antisymm (p.horiz x (bh Q k i) j.ha) (p.horiz x (bh Q i k) j.ha)
  v i k := le_antisymm (p.vert x (bv Q k i) j.hb) (p.vert x (bv Q i k) j.hb)
  s i k := p.dummy x _ (has Q i) (has Q k) j.ha j.hb
  seg i k t ht ht' := by
    have := p.at_line x (Q.prod i) (Q.prod k) ht ht'
    rw [Cov.line_prod, Cov.line_self] at this
    exact this

lemma group_one (j) (Q) (e : j.x = p.main x Q) : p.group x j Q 1 = j := by
  unfold group
  unfold main at e
  rw [← e]

lemma group_space (i j : Station p.D) (P Q U V) :
    dist (p.group x i P U).x (p.group x j Q U).x =
      dist (p.group x i P V).x (p.group x j Q V).x := by
  simp only [group]
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  simp only [at_sq, Cov.dist_prod_sq, Cov.Point.dist_self]

lemma group_dist [Nonempty ι] (j : Station p.D) (P U V) :
    dist (p.group x j P U).x (p.group x j P V).x ≤ dist U V := by
  apply (p.at_dist_le x (P.prod U) (P.prod V)).trans
  apply le_of_sq_le_sq _ (Cov.Point.dist_nonneg ..)
  rw [Cov.dist_prod_sq, Cov.Point.dist_self]
  simp

end Ports

lemma past_line (U V : MainCov ι) : ∃ W, Cov.line U W (1/2) = V := by
  use Cov.line U V 2
  have := Cov.line_line U V 0 2 (1/2)
  rw [Cov.line_zero, show (0:ℝ)+(2-0)*(1/2) = 1 by norm_num, Cov.line_one] at this
  exact this

def Station.span {D : Deck} (j : Station D) :=
  2 * (dist j.x j.p + dist j.x j.q)

/-- Allowances for an oriented trip from i to j. -/
structure Terms {D : Deck} (i j : Station D) (E ℓ d m r : ℝ) : Prop where
  scale : 1 ≤ E
  src : i.span ≤ ℓ
  dst : j.span ≤ d
  mpos : 0 ≤ m
  saving : 2 * dist j.x j.q * d ≤ m^2
  space : 1 ≤ r
  size : E * (ℓ + d) ≤ r
  aspect : j.b ≤ j.a
  ratio : j.a ≤ E * j.b

lemma Station.span_nn {D : Deck} (j : Station D) : 0 ≤ j.span := by
  unfold span
  positivity

lemma Station.caps {D : Deck} (j : Station D) {d m}
    (hd : j.span ≤ d) (hm : 0 ≤ m)
    (v : 2 * dist j.x j.q * d ≤ m^2) : j.Caps d m := by
  have xz := j.dist_z.trans hd
  have hp := dist_nonneg (x := j.x) (y := j.p)
  have hq := dist_nonneg (x := j.x) (y := j.q)
  unfold span at hd
  refine ⟨by linarith, xz, le_of_sq_le_sq ?_ hm, le_of_sq_le_sq ?_ hm⟩
  · rw [sq]
    exact le_trans (mul_le_mul (by linarith) (by linarith) hq (by positivity)) v
  · have := j.p_z
    unfold halfDist at this
    linear_combination 2 * this + 2*dist j.x j.q * xz + v

lemma Passive.span {D : Deck} {I : Type*} {line : I → I → ℝ → I} {p : I → Station D}
    (h : Passive line p) (i j : I) : (p i).span = (p j).span := by
  unfold Station.span
  rw [h.length_p i j, h.length_q i j]

variable {R : Spectrum ι}

lemma Spectrum.rate_le (R : Spectrum ι) {f} (hf : R.Tile f)
    {D : Deck} (w : D.X → R.M.Space) (j : Station D) :
    R.rate w f j ≤ R.fare w f j.z := by
  unfold rate fare
  have := hf.H
  have := hf.V
  linear_combination Age.V f * j.h_le + Age.H f * j.v_le

/-- Comparing the main covariances P,Q with allowances ℓ and r.
Every setting with these parameters, if certified at P and every dummy
(with a cost for distance to a fixed U), is certified at Q with dummy U.
-/
def Mission (R : Spectrum ι) (K B : ℝ) (f : Age R.G) (P Q : MainCov ι)
    (ℓ r C : ℝ) : Prop :=
  ∃ U : MainCov ι, ∀ F : Flight R K B, F.s.f = f → F.T.ℓ = ℓ → F.T.r = r →
    (∀ V, F.Leg (fun _ => P.prod V) (1 + B * dist U V)) →
    F.Leg (fun _ => Q.prod U) C

variable [Nonempty ι] {K B E ℓ d m r C : ℝ} {P Q : MainCov ι} {f : Age R.G}
variable {p : Ports ι G} {x : G.X}

private lemma leaf (i j : Station p.D)
    {w : p.D.X → R.M.Space} {L : Layer R p.D} (h : L.Responds w)
    (F : Parcel R f B E) (U V : MainCov ι) :
    let I := p.group x i P
    let J := p.group x j Q
    R.rate w f (I U) - (1+B*dist U V) * Real.sqrt (2*(J U).S) ≤
      R.fare w f (I V).z := by
  intro I J
  apply le_trans _ (R.rate_le F.tile w (I V))
  have ip : Passive Cov.line I := p.passive ..
  have jp : Passive Cov.line J := p.passive ..
  have step : R.rate w f (I U) - R.rate w f (I V) =
      R.rate w f (J U) - R.rate w f (J V) := by

    linear_combination ip.cross h F.tile jp past_line (p.group_space x i j P Q) U V
  rw [sub_le_comm, step]
  apply (jp.rate_le h.1 f U V).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul F.vec (p.group_dist x j Q U V) dist_nonneg F.b).trans
      (le_add_of_nonneg_left zero_le_one))
    (Real.sqrt_nonneg _)

theorem Mission.transfer
    (M : Mission R K B f P Q ℓ r C)
    (F : Parcel R f B E) (hk : 0 ≤ K)
    {w : p.D.X → R.M.Space} (hb : p.Bright K w)
    {i j : Station p.D} (hi : i.x = p.main x P) (hj : j.x = p.main x Q)
    (H : Terms i j E ℓ d m r) :
    R.rate w f i - R.rate w f j ≤
      Trip.Cover.shield C B *
        (r * Real.sqrt (2*j.S) + (E/j.a) * (d*(ℓ + m))) := by
  obtain ⟨U,M⟩ := M
  obtain ⟨L,hl,h⟩ := hb
  obtain ⟨pane,hp⟩ := hl f F.tile F.tiny
  let I := p.group x i P
  let J := p.group x j Q
  have ip : Passive Cov.line I := p.passive ..
  have jp : Passive Cov.line J := p.passive ..
  have i₁ : I 1 = i := p.group_one _ _ _ hi
  have j₁ : J 1 = j := p.group_one _ _ _ hj
  have js : (J U).S = j.S := (jp.s U 1).trans (congrArg _ j₁)
  have esc := lt_of_lt_of_le zero_lt_one H.scale
  have nd := j.span_nn.trans H.dst
  have nl := i.span_nn.trans H.src

  have src (V) : dist (I V).z (I V).x ≤ ℓ := by
    rw [dist_comm]
    apply (I V).dist_z.trans
    change (I V).span ≤ ℓ
    rw [ip.span V 1, i₁]
    exact H.src
  have dst : (J U).Caps d m := by
    apply Station.caps _ _ H.mpos
    · rw [jp.length_q U 1, j₁]
      exact H.saving
    · rw [jp.span U 1, j₁]
      exact H.dst
  let s : Slot L := ⟨f, F.tile, pane⟩
  let T : Trip s w :=
    { ex := h.2.some
      ℓ := ℓ
      r := r
      z := E*B
      u := Real.sqrt (2*(J U).S)
      price := R.rate w f (I U)
      nh := nl
      nz := mul_nonneg esc.le F.b
      nu := Real.sqrt_nonneg _
      le := (le_add_of_nonneg_right nd).trans
        ((le_mul_of_one_le_left (add_nonneg nl nd) H.scale).trans H.size)
      tax := fun y hy => (neg_le_abs _).trans (F.tax y hy) }
  have p0 : T.Cover (J U) d m E B := by
    refine ⟨H.scale, F.b, F.h, F.v, le_rfl, ?_, H.aspect, H.ratio, dst, H.space, H.size⟩
    have := (J U).S_nonneg
    change _ ≤ Real.sqrt (2*(J U).S) ^ 2
    rw [Real.sq_sqrt (by positivity)]
    linarith
  let A : Flight R K B := ⟨_,p,x,w,L,s,T,H.space,hk,hp,E,F⟩
  have rt : T.Route (fun _ => (J U).x) C := by
    refine M A rfl rfl rfl (fun V => ?_)

    exact T.leaf (I V).z_mem (src V)
      (le_add_of_nonneg_right (mul_nonneg F.b (Cov.Point.dist_nonneg ..)))
      (leaf (x := x) (P := P) (Q := Q) i j h F U V)
  have cross := ip.cross h F.tile jp past_line (p.group_space x i j P Q) 1 U
  rw [i₁, j₁] at cross
  rw [cross, ← js]
  exact p0.protect rt

end OAI.NumberTheory.Langlands.BlochKato.SR
