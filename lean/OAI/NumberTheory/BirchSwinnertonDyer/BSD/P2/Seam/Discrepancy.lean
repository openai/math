module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Seam.Nulls
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Mass
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Padding.Interpolation
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PadderCore
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Allowance
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.FourierTransform
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PaddingCut


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

namespace Seam

open Set

variable (F : Level) {η : ℝ}

private lemma halfPads (hη : 0 < η) (hη' : η < 1/2) :
    ∃ k, ∃ C > 0, ∀ (f : F.G → ℝ → ℝ), P1.HasDecay η f →
      ∀ q : Seam, q.AtLevel F → P1.PacketEq F f (q.signalDown F) →
      ∀ b : Bool, ∃ p : Seam, 0 ≤ p ∧ p - q ∈ nulls Seam ∧
        (∀ z, p z ≠ 0 → if b then z.t ≤ -1 else 1 ≤ z.t) ∧
        max p.mu p.nu ≤ C * P1.decayNorm η k f := by
  have h1 : (1:ℝ)/2 < 1 := by norm_num
  obtain ⟨R,hR,hr⟩ := Padding.disjoint_supports 1
  obtain ⟨k,M,hM,pad⟩ := Padding.interpolate F hη hη' h1 hR
  refine ⟨k, M 0 * (2/(1-1/2)), mul_pos (hM 0) (by norm_num), fun f hf q hq he b => ?_⟩
  obtain ⟨E,hE,room,hs,-⟩ := hr 0 (fun _ => b)
  obtain ⟨P,hP,cost⟩ := (pad (hE 0) (room 0) hf).1
  obtain ⟨p,hp,down,up,hn,hz⟩ := PadderCore.seam h1 hP.decay hP.nonneg
    (E := E 0) (fun g x h => image_eq_zero_of_notMem_tsupport (mt (@hP.support g x) h))
  refine ⟨p,hn,?_,fun z h => ?_,?_⟩
  · rw [mem_nulls,toProfile_sub,hp.isNull_sub_iff_packetEq hq,down]
    exact fun r y hy => (hP.packet r y hy).trans (he r y hy)
  · simpa using (hs _ _ (hz z h)).1
  have hd : p.HasDecay 1 := by
    rw [Profile.HasDecay,up]
    exact hP.decay.reindex F.res
  have hco : p.decayNorm 1 0 ≤ M 0 * P1.decayNorm η k f := by
    rw [Profile.decayNorm,up]
    refine (hP.decay.norm_reindex F.res _).trans ?_
    have e : P1.Interpolation.shift 0 P = P := by ext; simp [P1.Interpolation.shift]
    simpa [e] using cost 0
  rw [mul_right_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hco (by norm_num))
  exact max_le ((le_abs_self _).trans (hd.abs_mu_le h1))
    ((le_abs_self _).trans (hd.abs_nu_le h1))

theorem allowance_by_packet (hη : 0 < η) (hη' : η < 1/2) :
    ∃ k, ∃ C > 0, ∀ (f : F.G → ℝ → ℝ), P1.HasDecay η f →
      ∀ q : Seam, q.AtLevel F → P1.PacketEq F f (q.signalDown F) →
      ∃ a b, Allowance q a b ∧ max a b ≤ C * P1.decayNorm η k f := by
  obtain ⟨k,C,hC,h⟩ := halfPads F hη hη'
  refine ⟨k,4*C,by positivity,fun f hf q hq he => ?_⟩
  have neg : P1.PacketEq F (-f) ((-q).signalDown F) := by
    intro r y hy
    rw [P1.fourier_neg,he r y hy]
    exact (Profile.fourier_neg ..).symm
  choose u hu ue uz uc using h f hf q hq he
  choose v hv ve vz vc using h (-f) hf.neg (-q) hq.neg neg
  let s : SwitchPair Seam := ⟨u,v⟩
  have fits : s.Fits q := by
    refine ⟨hu,hv,ue,by simpa [s] using ve,fun z => ?_⟩
    have side (b : Bool) (hb : s.part b z ≠ 0) : if b then z.t ≤ -1 else 1 ≤ z.t := by
      by_contra ht
      exact hb (by simp [SwitchPair.part,s,not_not.mp (mt (uz b z) ht),
        not_not.mp (mt (vz b z) ht)])
    by_contra! hz
    have h₁ := side _ hz.1
    have h₂ := side _ hz.2
    simp at h₁ h₂
    linarith
  refine ⟨s.total.mu,s.total.nu,⟨s,fits,rfl,mass_rev _⟩,?_⟩
  have vn (b) := max_le_iff.mp ((vc b).trans (mul_le_mul_of_nonneg_left
    (hf.norm_neg _) hC.le))
  simp only [SwitchPair.total,SwitchPair.part,s,toProfile_add,Profile.mu_add,Profile.nu_add]
  apply max_le <;> linarith only [max_le_iff.mp (uc true), max_le_iff.mp (uc false),
    vn true, vn false]

theorem rr_packet (hη : 0 < η) (hη' : η < 1/2) :
    ∃ k, ∃ C > 0, ∀ c : Seam → ℝ, (∀ p, 0 ≤ c p) →
      (∀ (p : Seam) (a b : ℝ), Allowance p a b → c p ≤ a*b) →
      ∀ (f : F.G → ℝ → ℝ), P1.HasDecay η f →
      ∀ q : Seam, q.AtLevel F → P1.PacketEq F f (q.signalDown F) →
      ∀ p : Seam, p - q ∈ nulls Seam → |c p - p.energy| ≤ C * P1.decayNorm η k f ^ 2 := by
  obtain ⟨k,A,hA,ha⟩ := allowance_by_packet F hη hη'
  obtain ⟨B,hB,hb⟩ := P1.spectralEnergy_bound hη F
  refine ⟨max k 2, A^2+B, by positivity, fun c h₀ hc f hf q hq he p hpq => ?_⟩
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg (h₀ p), abs_of_nonneg (Profile.energy_nonneg _), add_mul]
  refine add_le_add ?_ ?_
  · obtain ⟨a,b,h,h'⟩ := ha f hf q hq he
    obtain ⟨h₁,h₂⟩ := max_le_iff.mp (h'.trans (mul_le_mul_of_nonneg_left
      (hf.monotone_norm (le_max_left k 2)) hA.le))
    refine (hc _ _ _ (h.congr hpq)).trans ?_
    rw [← mul_pow, sq]
    exact mul_le_mul h₁ h₂ h.nonneg_right
      (mul_nonneg hA.le (P1.decayNorm_nonneg ..))
  · rw [energy_eq_of_sub_mem_nulls hpq,hq.energy_eq_spectral,← he.spectralEnergy_eq]
    exact (hb _ hf).2.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (P1.decayNorm_nonneg ..) (hf.monotone_norm (le_max_right ..)) _) hB.le)

/-- Quadratic cost bound at every fixed level. -/
def PacketBound (Ψ : Seam → ℝ) : Prop :=
  ∀ F : Level, ∃ k, ∃ C > 0, ∀ p q : Seam, q.AtLevel F → p - q ∈ nulls Seam →
    |Ψ p| ≤ C * q.decayNorm (1/4) k ^ 2

lemma discrepancy_packetBound (c : Seam → ℝ)
    (h₀ : ∀ p, 0 ≤ c p)
    (hc : ∀ (p : Seam) (a b : ℝ), Allowance p a b → c p ≤ a*b) :
    PacketBound (fun p => c p - p.energy) := by
  intro F
  obtain ⟨k,C,hC,h⟩ := rr_packet F (by norm_num : (0:ℝ) < 1/4) (by norm_num)
  refine ⟨k,C,hC,fun p q hq hpq => ?_⟩
  let j (g : F.G) := (F.surjective_res g).choose
  have hd := (q.smooth.hasDecay (by norm_num : (1:ℝ)/4 ≤ 1/2)).decay
  exact (h c h₀ hc (q.signalDown F) (hd.reindex j) q hq (fun _ _ _ => rfl) p hpq).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (P1.decayNorm_nonneg ..)
      (hd.norm_reindex j _) _) hC.le)

namespace Telescope

/-! Asymptotic cost calculus for discrepancy arguments. -/

open Filter Topology

/-- A variable seam differs from q by the packet of a seam family small in
all the relevant norms at fixed level. -/
def Near (R : ℝ → Seam) (q : Seam) : Prop :=
  ∃ e : ℝ → Seam, (∀ L, (e L).AtLevel F) ∧ (∀ L, R L - (q + e L) ∈ nulls Seam) ∧
    ∀ k, Tendsto (fun L => (e L).decayNorm (1/4) k) atTop (𝓝 0)

private lemma rate (p : Seam) : p.HasDecay (1/4) :=
  p.smooth.hasDecay (by norm_num)

variable {F} {p q : Seam} {R S : ℝ → Seam}

lemma Near.const (p : Seam) : Near F (fun _ => p) p :=
  ⟨fun _ => 0,by simp,by simp,fun k => by simp⟩

lemma Near.add (hr : Near F R p) (hs : Near F S q) : Near F (fun L => R L + S L) (p+q) := by
  obtain ⟨e,he,h,le⟩ := hr
  obtain ⟨d,hd,g,ld⟩ := hs
  refine ⟨fun L => e L + d L,fun L => (he L).add (hd L),fun L => ?_,fun k => ?_⟩
  · rw [add_add_add_comm,add_sub_add_comm]
    exact (nulls Seam).add_mem (h L) (g L)
  · refine squeeze_zero (fun L => Profile.decayNorm_nonneg ..)
      (fun L => (rate _).norm_add (rate _) k) ?_
    simpa using (le k).add (ld k)

lemma Near.sub (hr : Near F R p) (hs : Near F S q) : Near F (fun L => R L - S L) (p-q) := by
  obtain ⟨e,he,h,le⟩ := hr
  obtain ⟨d,hd,g,ld⟩ := hs
  refine ⟨fun L => e L - d L,fun L => (he L).sub (hd L),fun L => ?_,fun k => ?_⟩
  · rw [← add_sub_add_comm,sub_sub_sub_comm]
    exact (nulls Seam).sub_mem (h L) (g L)
  · refine squeeze_zero (fun L => Profile.decayNorm_nonneg ..)
      (fun L => (rate _).norm_sub (rate _) k) ?_
    simpa using (le k).add (ld k)

lemma Near.sum {ι : Type*} {R : ι → ℝ → Seam} {q : ι → Seam}
    (h : ∀ i, Near F (R i) (q i)) (s : Finset ι) :
    Near F (fun L => ∑ i ∈ s, R i L) (∑ i ∈ s, q i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Near.const (F := F) 0
  | @insert i s hi ih => simpa [hi] using (h i).add ih

variable {Ψ : Seam → ℝ}

lemma cost (h : PacketBound Ψ) (F : Level) :
    ∃ k, ∃ C > 0, ∀ R q, Near F R q → q.AtLevel F →
      ∃ g : ℝ → ℝ, (∀ L, |Ψ (R L)| ≤ g L) ∧ Tendsto g atTop (𝓝 (C * q.decayNorm (1/4) k ^ 2)) := by
  obtain ⟨k,C,hC,h⟩ := h F
  refine ⟨k,C,hC,?_⟩
  rintro R q ⟨e,he,g,le⟩ hq
  let N := q.decayNorm (1/4) k
  refine ⟨fun L => C * (N + (e L).decayNorm (1/4) k)^2,fun L => ?_,?_⟩
  · exact (h _ _ (hq.add (he L)) (g L)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Profile.decayNorm_nonneg ..)
        ((rate _).norm_add (rate _) k) _) hC.le)
  · simpa only [add_zero] using (((le k).const_add N).pow 2).const_mul C

lemma Near.tendsto (h : Near F R 0) (hb : PacketBound Ψ) :
    Tendsto (fun L => Ψ (R L)) atTop (𝓝 0) := by
  obtain ⟨_,_,_,c⟩ := cost hb F
  obtain ⟨g,hg,lim⟩ := c R 0 h (by simp)
  exact squeeze_zero_norm hg (by simpa using lim)

end Telescope

/-- Distant time supports. -/
def DistantTime (r s : Seam) : Prop :=
  ∃ δ > 0, ∀ x y, r x ≠ 0 → s y ≠ 0 → δ ≤ |x.t - y.t|

def mixed (Ψ : Seam → ℝ) (p r s : Seam) : ℝ :=
  Ψ (p+r+s) - Ψ (p+r) - Ψ (p+s) + Ψ p

/-- Nonnegative mixed differences for effective compact increments with
separated time supports. -/
def PositiveMixed (Ψ : Seam → ℝ) : Prop :=
  ∀ p r s : Seam, 0 ≤ r → 0 ≤ s → r.Compact → s.Compact →
    DistantTime r s → 0 ≤ mixed Ψ p r s

variable {F} {Ψ : Seam → ℝ} {p r s : Seam}

namespace Telescope

open Filter Topology

private lemma padded (n : ℕ) (p : Fin n → Seam)
    (hp : ∀ i, (p i).AtLevel F) (T : ℝ) :
    ∃ U : Fin n → ℝ → Seam,
      (∀ i, Near F (U i) (p i)) ∧ (∀ i L, 0 ≤ U i L) ∧ (∀ i L, (U i L).Compact) ∧
      (∀ i L z, U i L z ≠ 0 → T + 1 ≤ z.t) ∧
      ∀ i j, i ≠ j → ∀ L, DistantTime (U i L) (U j L) := by
  obtain ⟨R,hR,hr⟩ := Padding.disjoint_supports n
  obtain ⟨E,hE,room,hside,hsep⟩ := hr T (fun _ => false)
  have h1 : (1:ℝ)/2 < 1 := by norm_num
  obtain ⟨_,_,_,pad⟩ := Padding.interpolate F (by norm_num : (0:ℝ) < 1/4) (by norm_num) h1 hR
  have one (i : Fin n) : ∃ u : Seam, 0 ≤ u ∧ (∀ z, u z ≠ 0 → z.t ∈ E i) ∧
      Near F (u.cut) (p i) := by
    have d : P1.HasDecay (1/4) ((p i).signalDown F) :=
      (rate (p i)).decay.reindex (fun g => (F.surjective_res g).choose)
    obtain ⟨P,hP,-⟩ := (pad (hE i) (room i) d).1
    obtain ⟨u,hu,hd,-,hn,hz⟩ := PadderCore.seam h1 hP.decay hP.nonneg
      (E := E i) (fun g x h => image_eq_zero_of_notMem_tsupport (mt (@hP.support g x) h))
    refine ⟨u,hn,hz,fun L => -(u - u.cut L),fun L => (hu.sub (cut_atLevel hu _)).neg,
      fun L => ?_,fun k => ?_⟩
    · rw [show u.cut L - (p i + -(u-u.cut L)) = u - p i by abel,mem_nulls,toProfile_sub,
          hu.isNull_sub_iff_packetEq (hp i),hd]
      exact hP.packet
    · exact squeeze_zero (fun L => Profile.decayNorm_nonneg ..)
        (fun L => (rate _).norm_neg k) (tendsto_cut_tail_norm u (by norm_num) k)
  choose u hu hz near using one
  have side i L z (h : (u i).cut L z ≠ 0) : z.t ∈ E i := by
    rw [cut_apply] at h
    exact hz _ _ (right_ne_zero_of_mul h)
  exact ⟨fun i => (u i).cut,near,fun i => cut_nonneg (hu i),fun i => cut_compact _,
    fun _ _ _ h => (hside _ _ (side _ _ _ h)).1,
    fun _ _ hij _ => ⟨1,zero_lt_one,fun _ _ hx hy =>
      hsep _ _ hij _ (side _ _ _ hx) _ (side _ _ _ hy)⟩⟩

private lemma row (p r s u : Seam) :
    mixed Ψ p (r+u) s = mixed Ψ p r s + mixed Ψ (p+r) u s := by
  unfold mixed
  rw [← add_assoc]
  ring

private lemma col (p r s w : Seam) :
    mixed Ψ p r (s+w) = mixed Ψ p r s + mixed Ψ (p+s) r w := by
  unfold mixed
  rw [add_right_comm p s r, ← add_assoc, ← add_assoc p s w]
  ring

private lemma grid (p r s u v w : Seam)
    (uw : ∀ p, 0 ≤ mixed Ψ p u w)
    (rw' : ∀ p, 0 ≤ mixed Ψ p r w)
    (vw : ∀ p, 0 ≤ mixed Ψ p v w)
    (us : ∀ p, 0 ≤ mixed Ψ p u s)
    (vs : ∀ p, 0 ≤ mixed Ψ p v s) :
    mixed Ψ p r s ≤ Ψ (p+r+v+(s+w)) - Ψ (p+r+v) - Ψ (p-u+(s+w)) + Ψ (p-u) := by
  rw [show p+r+v = p-u + (u+r+v) by abel, ← mixed,col,row,row,sub_add_cancel,row,row]
  exact le_add_of_le_of_nonneg
    (le_add_of_le_of_nonneg (le_add_of_nonneg_left (us _)) (vs _))
    (add_nonneg (add_nonneg (uw _) (rw' _)) (vw _))

/-- Mixed differences vanish whenever nonnegative by the criterion. -/
theorem vanish (hb : PacketBound Ψ) (hm : PositiveMixed Ψ)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (cr : r.Compact) (cs : s.Compact)
    (d : DistantTime r s) (p : Seam) : mixed Ψ p r s = 0 := by
  apply le_antisymm _ (hm _ _ _ hr hs cr cs d)
  obtain ⟨R,hR⟩ := cr
  obtain ⟨S,hS⟩ := cs
  obtain ⟨F,hp,fr⟩ := p.common_level r
  obtain ⟨F',fs⟩ := s.level
  let t (i : Fin 3) : Seam := if i=0 then p else if i=1 then -(p+r) else -s
  have ht (i) : (t i).AtLevel (F ⊔ F') := by
    unfold t; split
    · exact hp.mono le_sup_left
    split
    · exact (hp.add fr).neg.mono le_sup_left
    · exact fs.neg.mono le_sup_right
  obtain ⟨U,h,nn,cp,side,dis⟩ := padded 3 t ht (max R S + 1)
  have left := (Near.const p).sub (show Near _ _ p from h 0)
  have right := (Near.const (p+r)).add (show Near _ _ (-(p+r)) from h 1)
  have height := (Near.const s).add (show Near _ _ (-s) from h 2)
  rw [sub_self] at left
  rw [add_neg_cancel] at right height
  have ul := left.add height
  have ur := right.add height
  rw [add_zero] at ul ur
  have lim := (((ur.tendsto hb).sub (right.tendsto hb)).sub (ul.tendsto hb)).add (left.tendsto hb)
  refine (ge_of_tendsto' lim (fun L => ?_)).trans (by simp)
  have both (i j) (hij : i ≠ j) z := hm z _ _ (nn i L) (nn j L)
    (cp ..) (cp ..) (dis _ _ hij _)
  have d₁ : DistantTime r (U 2 L) := by
    refine ⟨1,zero_lt_one,fun x y hx hy => le_trans ?_ (neg_le_abs _)⟩
    linarith only [(le_abs_self _).trans (hR x hx),side _ _ _ hy,le_max_left R S]
  have d₂ (i) : DistantTime (U i L) s := by
    refine ⟨1,zero_lt_one,fun x y hx hy => le_trans ?_ (le_abs_self _)⟩
    linarith only [(le_abs_self _).trans (hS y hy),side _ _ _ hx,le_max_right R S]
  have vs (i) z := hm z _ _ (nn i L) hs (cp ..) ⟨_,hS⟩ (d₂ i)
  exact grid _ _ _ _ _ _ (both _ _ (by decide))
    (fun _ => hm _ _ _ hr (nn _ _) ⟨_,hR⟩ (cp ..) d₁) (both _ _ (by decide)) (vs _) (vs _)

private lemma fractions {ι : Type*} (u : ι → Seam)
    (zero : ∀ i j, i ≠ j → ∀ p, mixed Ψ p (u i) (u j) = 0)
    (Y : Seam) (s : Finset ι) :
    Ψ (Y - ∑ i ∈ s, u i) = Ψ Y + ∑ i ∈ s, (Ψ (Y - u i) - Ψ Y) := by
  classical
  induction s using Finset.induction_on generalizing Y with
  | empty => simp
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi,Finset.sum_insert hi,← sub_sub,ih,← add_assoc]
      congr 1
      · ring
      · refine Finset.sum_congr rfl (fun j hj => ?_)
        have h := zero j i (by rintro rfl; exact hi hj) (Y-u i-u j)
        rw [mixed,sub_add_cancel,sub_add_cancel,
            show Y-u i-u j+u i = Y-u j by abel] at h
        linarith

theorem identify (hb : PacketBound Ψ) (hm : PositiveMixed Ψ) (p : Seam) : Ψ p = 0 := by
  obtain ⟨F,hp⟩ := p.level
  obtain ⟨k,C,hC,hcost⟩ := cost hb F
  let N (p : Seam) := p.decayNorm (1/4) k
  apply abs_nonpos_iff.mp
  have lim : Tendsto (fun m : ℕ => C * N p ^ 2 / m) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  apply ge_of_tendsto lim
  filter_upwards [eventually_gt_atTop 0] with m hm₀
  let q := (m : ℝ)⁻¹ • p
  have hq := hp.smul (m : ℝ)⁻¹
  obtain ⟨U,hU,nn,cp,-,dis⟩ := padded m (fun _ => -q) (fun _ => hq.neg) 0
  let Y (L : ℝ) := p + ∑ i, U i L
  have bal : p + ∑ _ : Fin m, -q = 0 := by
    rw [Finset.sum_neg_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
        ← Nat.cast_smul_eq_nsmul ℝ,_root_.smul_smul,mul_inv_cancel₀ (by positivity),
        one_smul,add_neg_cancel]
  have hY : Near F Y 0 :=
    bal ▸ (Near.const p).add (Near.sum hU Finset.univ)
  have vz : Tendsto (fun L => |Ψ (Y L)|) atTop (𝓝 0) := by simpa using (hY.tendsto hb).abs
  choose g hg lg using fun i => hcost (fun L => Y L - U i L) q
    (by simpa using hY.sub (hU i)) hq
  have vf : Tendsto (fun L => |Ψ (Y L)| + ∑ i, (g i L + |Ψ (Y L)|)) atTop
      (𝓝 (m * (C * N q ^ 2))) := by
    simpa [N] using vz.add (tendsto_finsetSum Finset.univ (fun i _ => (lg i).add vz))
  refine (ge_of_tendsto' vf ?_).trans ?_
  · intro L
    have h := fractions (fun i => U i L)
      (fun i j hij => vanish hb hm (nn i L) (nn j L) (cp ..) (cp ..) (dis _ _ hij L))
      (Y L) Finset.univ
    rw [show Y L - _ = p from add_sub_cancel_right ..] at h
    rw [h]
    refine (abs_add_le ..).trans (add_le_add le_rfl ((Finset.abs_sum_le_sum_abs ..).trans
      (Finset.sum_le_sum (fun i _ => (abs_sub ..).trans (add_le_add (hg i L) le_rfl)))))
  · have : N q ≤ N p / m := by
      simpa [q,N,div_eq_inv_mul] using (rate p).norm_smul (m : ℝ)⁻¹ k
    calc
      _ ≤ m * (C * (N p/m)^2) := by
        have : 0 ≤ N q := Profile.decayNorm_nonneg ..
        gcongr
      _ = C * N p ^ 2 / m := by field_simp

end Telescope

/-- Eliminating the discrepancy via positive mixed differences. -/
theorem eliminate_discrepancy (c : Seam → ℝ)
    (h₀ : ∀ p, 0 ≤ c p)
    (hc : ∀ (p : Seam) (a b : ℝ), Allowance p a b → c p ≤ a*b)
    (hmix : PositiveMixed (fun p => c p - p.energy)) (p : Seam) :
    c p = p.energy :=
  sub_eq_zero.mp (Telescope.identify (discrepancy_packetBound c h₀ hc) hmix p)

end Seam
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
