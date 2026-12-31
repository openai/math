module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.ID.Estimates
public import OAI.NumberTheory.Langlands.OCGlobal
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithNeutral
public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Ink
import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.ID.Lens.Leak
import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.ID.Drill
import OAI.NumberTheory.Langlands.PlacesRational
import OAI.NumberTheory.Langlands.WeightSum

/-!
# Arch-ID beam estimate

The arithmetic core: matching the block beams.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch.ID

open ArithmeticIntersections Filter _root_.NumberField Lens
open scoped Ac

variable {B : Base} {T : B.R.Bundle}
variable {w r : ℝ} {χ : Pin → T.Cut} {anchor : T.Cut → ℝ → Prop} {f : Filter (Lens T)}
variable {F : GField} {σ : F.G}

private lemma priorDate {b w β r : ℝ} (hb : 0 < b) (hw : 0 < w) (hβ : 0 < β) (hr : 0 < r) :
    ∃ d D, 0 < d ∧ β*d < w ∧ 0 < D ∧ D < r*d ∧ r*w < b + β*D := by
  obtain ⟨D,lo,hi⟩ := exists_between
    (show max 0 ((r*w-b)/β) < r*w/β from max_lt (by positivity)
      ((div_lt_div_iff_of_pos_right hβ).mpr (by linarith)))
  rw [max_lt_iff,div_lt_iff₀ hβ] at lo
  rw [lt_div_iff₀ hβ] at hi
  obtain ⟨d,h₁,h₂⟩ := exists_between (show D/r < w/β by rw [div_lt_div_iff₀ hr hβ]; linarith)
  have pos := (div_pos lo.1 hr).trans h₁
  rw [div_lt_iff₀ hr] at h₁
  rw [lt_div_iff₀ hβ] at h₂
  exact ⟨d,D,pos,by linarith,lo.1,by linarith,by linarith⟩

variable [B.Regular]

/-- A prior covering almost all reduction extent at v: use all but
the desired slack at a different place first. -/
private lemma bank (h : Tests w χ anchor r f) (cold : Cold χ r f F σ)
    (hw : 0 < w) (v : InfinitePlace F) (u : FinPlace F)
    (t b : ℝ) (ht : 0 ≤ t) (hb : 0 < b) :
    let V := B.place F (.infinite (σ • v))
    ∃ p₀ : Pin, 0 ≤ p₀ ∧ p₀.Through F ∧ Pin.width p₀ < w ∧
      ∀ p, p₀ ≤ p → Pin.width p < w →
        ∀ᶠ l in f, V.weight*t*l.S.rank - b*l.S.rank ≤ rk (l.beam V t (χ p)) := by
  intro V
  let U := B.place F (σ • u.toPlace)
  have β : U.weight = u.toPlace.weight :=
    (Base.Regular.weight ..).trans (Place.weight_smul ..)
  have cop : V.Coprime U := by
    apply Base.Regular.coprime
    rw [Place.smul_finite]
    exact fun e => by cases e
  obtain ⟨d,D,dp,dw,Dp,Dr,g⟩ := priorDate hb hw u.toPlace.weight_pos h.r_pos
  refine ⟨dot F u.toPlace d,dot_nn dp.le,dot_through ..,by rwa [dot_width],?_⟩
  intro p le lt
  have pp : 0 ≤ p := (dot_nn dp.le).trans le
  filter_upwards [cold u d D Dp Dr, h.gap pp lt, h.cheap _ g] with l dark gap deg
  have z : l.beam U D (χ p) = ⊥ :=
    le_bot_iff.mp ((l.beam_mono _ _ (rat (h.wick.clean _ pp))
      (rat (h.wick.clean _ (dot_nn dp.le))) (h.wick.anti (dot_nn dp.le) le)).trans dark.le)
  refine le_trans ?_ (l.spend V cop ht Dp.le (h.wick.clean _ pp) gap z)
  rw [β]; linarith

/-- Debt inclusion + cold vanishing pays off poles in a block. -/
private lemma pay (h : Tests w χ anchor r f) (cold : Cold χ r f F σ)
    (p : Pascal.PriceList F) {q i j : ℕ} {η : ℝ} {D : F}
    (credit : Credit σ r q η D i j p)
    {X Y : T.Cut} (hx : T.Clear X) (hy : T.Clear Y)
    (inc : ∀ z, 0 < debt η D i j z →
      X ≤ Y ⊔ χ (dot F z.toPlace ((1/2-2/q)*debt η D i j z))) :
    ∀ᶠ l in f, (arb X).Budget (l.Q Y) ((arb X).map _ (l.hit X ≫ₐ l.q Y)) (-p.twist B) := by
  have one (z) (hz : z ∈ p.set) :
      ∀ᶠ l in f, ((B.place F z.toPlace).reduce (-p.fee z) 0).map (l.hit X ≫ₐ l.q Y) = 0 := by
    obtain ⟨pos,fee,lt⟩ := credit z hz
    filter_upwards [cold (σ⁻¹ • z) _ _ fee lt] with l dark
    rw [Place.smul_finite,smul_inv_smul] at dark
    exact l.collision _ _ hx hy (h.wick.clean _ (dot_nn
      (pos_of_mul_pos_right (fee.trans lt) h.r_pos.le).le)) (inc _ pos) dark
  filter_upwards [(eventually_all_finset p.set).mpr one] with l van
  exact vanishes_many
    (fun _ _ ne => Base.Regular.coprime _ (fun e => ne (Place.finite.inj e)))
    _ p.set (fun z hz => (credit z hz).2.1.le) van

private lemma tune (cost w q μ a : ℝ) (hq : 0 < q) (hμ : 0 < μ) (ha : 0 < a) :
    ∃ b d : ℝ, 0 < b ∧ 0 < d ∧ ∀ m : ℝ, ∃ N : ℕ, 0 < N ∧
      q*b + cost*m/N + cost*q*w/(μ*d) ≤ a := by
  have h₃ : 0 < a/3 := by positivity
  obtain ⟨d,hd⟩ := exists_gt (max 0 (cost*q*w/((a/3)*μ)))
  rw [max_lt_iff,div_lt_iff₀ (mul_pos h₃ hμ)] at hd
  refine ⟨(a/3)/q,d,div_pos h₃ hq,hd.1,fun m => ?_⟩
  have d' : cost*q*w/(μ*d) < a/3 := by
    rw [div_lt_iff₀ (mul_pos hμ hd.1)]; linarith
  obtain ⟨N,hN⟩ := exists_nat_gt (max 0 (cost*m/(a/3)))
  rw [max_lt_iff,div_lt_iff₀ h₃] at hN
  have n : cost*m/N < a/3 := by rw [div_lt_iff₀ hN.1]; linarith
  exact ⟨N,Nat.cast_pos.mp hN.1,by rw [mul_div_cancel₀ _ hq.ne']; linarith⟩

public theorem estimates [InkAPI] [OC.PathAPI] [OC.WireAPI] [B.R.NeutralTensor]
    (ord : B.Ordinary) : Estimates B := by
  intro T w χ anchor r f F σ h cold v s δ hs hd cap a ha
  obtain ⟨u,_⟩ := FinPlace.restrict_surjective (algebraMap ℚ F)
    (FinPlace.ratEquiv.symm ⟨2,Nat.prime_two⟩)
  have hw : 0 < w := (add_pos (mul_pos (Place.weight_pos _) hs) hd).trans cap
  obtain ⟨q,hq,hot⟩ := h.wick.hot.drill ord hs hd cap u σ h.r_pos
  let U := B.place F (σ • u).toPlace
  let V := B.place F (.infinite (σ • v))
  obtain ⟨w',hw'⟩ := exists_gt (r*w)
  have hu : 0 < U.weight := by unfold U; rw [Base.Regular.weight]; exact Place.weight_pos _
  obtain ⟨b,d,hb,hd',tune'⟩ :=
    tune (V.weight*(r*s)) w' q _ _ (Nat.cast_pos.mpr hq) hu ha
  obtain ⟨m,_,hot⟩ := hot d hd'
  obtain ⟨N,hN,mild⟩ := tune' m
  have rs := (mul_pos h.r_pos hs).le
  obtain ⟨p₀,pp,pf,pw,bank⟩ := bank h cold hw v u _ _ rs hb
  obtain ⟨η,D,⟨p,c,z,k,credit⟩,W,X,Q,wcl,xcl,le,lt,pair,span,inc,e,he,upper⟩ :=
    hot (N*q) p₀ pp pf pw
  have budget : ∀ᶠ l in f, ∀ j i : Fin (N*q), j ≠ i →
      (arb (X i)).Budget (l.Q (W j))
        ((arb (X i)).map _ (l.hit (X i) ≫ₐ l.q (W j))) (-(p j i).twist B) := by
    refine eventually_all.mpr fun j => eventually_all.mpr fun i =>
      eventually_all.mpr fun ne => pay h cold _ (credit j i ne) (xcl _) (wcl _) (inc i j ne.symm)
  filter_upwards [bank Q le lt,budget,h.positive,h.small e he,h.cheap w' hw',h.anchor]
    with l lower paid pos small cheap atL
  have clear := h.wick.clean (markHot v s δ) (mark_nn hs.le hd.le)
  exact (l.leak hq hN (Fintype.card_fin _) c rs hd' z k clear wcl xcl
    (h.wick.clean _ (pp.trans le)) pair span lower
    (upper _ _ pos small atL) cheap paid).trans (mul_le_mul_of_nonneg_right mild pos.le)

end OAI.NumberTheory.Langlands.BlochKato.TP.Torch.ID
