module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.Bands
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Factorial.Factorial

/-!
## Whole-fiber splitting

Here `b` typically denotes total mass in units of an auxiliary fiber
(thus width is `b` times auxiliary degree).
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

public noncomputable section
namespace BSD.P2.Pencil.Prism

open Diagonal Pattern Filter

variable {P : Pencil} {k : ℕ} {r : Prism P k} {b : ℚ} {m : Pole}

lemma power (P : Pencil) (hb : 0 ≤ b) :
    ∀ᶠ n : ℕ in atTop, (P.power (b*P.deg) n.factorial : ℚ) = b*n.factorial :=
  (Factorial.eventually_floor hb).mono (by
    intro n h
    rwa [Pencil.power,mul_right_comm, mul_div_cancel_right₀ _
      (by exact_mod_cast P.deg_pos.ne')])

private lemma power_base (r : Prism P k) (hb : 0 ≤ b) :
    ∀ᶠ n : ℕ in atTop, P.power (b*r.Q.deg) n.factorial =
      k * r.Q.power (b*r.Q.deg) n.factorial := by
  filter_upwards [power P (show 0 ≤ b*k by positivity), power r.Q hb] with n p q
  rw [← Nat.cast_inj (R := ℚ), Nat.cast_mul, q, r.deg,Nat.cast_mul, ← mul_assoc,p]
  ring

@[expose] def changeFee (b : ℚ) (m : Pole) : Pole :=
  (2 * (b : ℝ)) • m

private lemma back_realizes {K d : ℕ} {s} (hs : r.Q.At d s) {D}
    (h : Realizes r.point K s D) : Realizes id K (r.back d s) D :=
  fun x => (h x).trans (r.order_back hs x).ge

lemma Rates.issue (h : r.Rates m) (hb : 0 ≤ b)
    {S} (offer : Offers r.point (b*r.Q.deg) S) {t u : ℚ}
    (ht : 0 ≤ t) (hu : 0 ≤ u) (htu : t + u ≤ 1) :
    Plan (b*r.Q.deg) (changeFee b m + S.net u) (t • S.left)
      (u • S.right ⊔ S.keep) S.need := by
  let U := {S with base := changeFee b m + S.base}
  have net z : U.net z = changeFee b m + S.net z := by
    simp [U,SplitSpec.net,SplitSpec.full,add_assoc,add_sub_assoc]
  rw [← net]
  refine Plan.offer (S:=U) ⟨⟨offer.left,offer.right,offer.need,offer.keep,
    .add (h.isFee.smul (by positivity)) offer.base,offer.extra⟩,?_⟩ ht hu htu
  obtain ⟨c,_,p⟩ := h.works
  filter_upwards [offer.cert,p] with F ofr rt ε hε
  obtain ⟨I,fi,tag,q,rat,buckets⟩ := ofr ε hε
  refine ⟨I,fi,tag,c+c+q,rat,?_⟩
  filter_upwards [buckets,power_base r hb,power r.Q hb] with n bk e pw
  rw [e]
  clear e
  generalize n.factorial = K at *
  generalize r.Q.power (b*r.Q.deg) K = d at *
  obtain ⟨L,sp⟩ := bk
  obtain ⟨f,g⟩ := rt d
  refine ⟨fun i => r.back d ∘ₗ L i ∘ₗ r.send d, ?_, ?_, ?_⟩
  · intro i j
    have hm : P.At (k*d) (P.uMon j.1) := by simpa [j.2] using! P.pure_uMon j.1
    refine (g.run (sp.piece (r.at_send hm) i).1 ((sp.tint i).run (r.at_send hm) (f j))).mono
      (le_of_eq ?_)
    rw [show (d : ℝ) = b*K by exact_mod_cast pw, net, changeFee]
    module
  · intro s hs i
    obtain ⟨l,x,y,z⟩ := sp.piece (r.at_send hs) i
    exact ⟨r.at_back l,back_realizes l x,back_realizes l y,back_realizes l z⟩
  · intro s hs need
    simp_rw [LinearMap.comp_apply]
    rw [← map_sum,sp.sum (r.at_send hs) (fun x => (need x).trans (r.order_send hs x).ge),
      r.back_send hs]

lemma realizes_ink {K J : ℕ} {t : ℚ} (e : (J : ℚ) = t*K)
    {s : r.Q.USec} (hs : r.Q.At 1 s) (hne : s ≠ 0) (g) :
    Realizes r.point K g (ink (r.back 1 s) t) ↔ r.Q.Through g J s := by
  unfold Realizes
  simp_rw [ink_apply, r.zeros_back hs hne, ← mul_assoc, mul_comm (K : ℚ) t, ← e,
    ← Nat.cast_mul, Nat.floor_natCast, Nat.cast_mul, hs.zeros_eq hne]
  simp only [Through,nsmul_eq_mul]
  constructor
  · intro h y; obtain ⟨x,rfl⟩ := r.point.surjective y; exact h x
  · intro h x; exact h _

lemma realizes_zero {K} (g) : Realizes r.point K g 0 := by intro; simp

private def stripe (N : ℕ) (h : 0 < N) (i : Fin (N+1)) : Tag where
  t := i.val / (N : ℚ)
  u := ((N-i.val-2 : ℕ) : ℚ) / N
  tl := by positivity
  th := (div_le_one (by positivity)).mpr (by exact_mod_cast Nat.le_of_lt_succ i.isLt)
  ul := by positivity
  uh := (div_le_one (by positivity)).mpr (by norm_cast; omega)

private lemma stripe_cover {N M B : ℕ} (hm : 0 < M) (hb : B ≤ M)
    (j : ℕ) (hj : j ≤ N*M) : ∃ i : Fin (N+1),
      i.val*M ≤ j ∧ (N-i.val-2)*M ≤ N*M-B-j ∧ (N-i.val-2)*M+j ≤ N*M := by
  let i : Fin (N+1) := ⟨j/M, by rw [Nat.div_lt_iff_lt_mul hm,add_mul]; omega⟩
  have : j < (i.val+1)*M := by rw [← Nat.div_lt_iff_lt_mul hm]; exact Nat.lt_succ_self _
  refine ⟨i,Nat.div_mul_le_self _ _,?_⟩
  rw [Nat.sub_mul,Nat.sub_mul]
  rw [add_mul] at this
  omega

private def truncate (r : Prism P k) (z : Qbar) (b s : ℚ) (p c : Pole) : SplitSpec P where
  left := ink (r.U z) b
  right := ink r.T b
  need := ink r.T (b-s)
  keep := 0
  base := (s:ℝ) • p
  extra := (b:ℝ) • c

variable {z : Qbar} {p c : Pole} {s : ℚ}

private lemma truncate_offers (hb : 0 < b) (hs : 0 ≤ s) (le : s ≤ b) (h : r.Q.Band z p c) :
    Offers r.point (b*r.Q.deg) (truncate r z b s p c) := by
  refine ⟨⟨ink_nonneg hb.le, ink_nonneg hb.le, ink_nonneg (sub_nonneg.mpr le), le_rfl,
    h.base.smul (by positivity), h.premium.smul (by positivity)⟩,?_⟩
  filter_upwards [r.Q.eventually_atLevel, Level.eventually_mem z] with F hF hz ε hε
  obtain ⟨N,hN⟩ := exists_nat_gt (2/ε)
  have hn : 0 < N := Nat.cast_pos.mp (lt_trans (by positivity) hN)
  refine ⟨_,inferInstance,stripe N hn,0,?_,?_⟩
  · intro i
    rw [stripe]
    dsimp
    rw [← add_div,le_div_iff₀ (by positivity)]
    have h' : (N : ℚ) ≤ i.val + ((N-i.val-2 : ℕ) : ℚ) + 2 := by norm_cast; omega
    linarith [(div_lt_iff₀ hε).mp hN]
  have pos : 0 < b/N := by positivity
  have t : Tendsto (fun n => b/N * (Nat.factorial n : ℚ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono Nat.self_le_factorial tendsto_id)
      ).const_mul_atTop pos
  filter_upwards [power r.Q hb.le,Factorial.eventually_nat pos.le,
    t.eventually (eventually_gt_atTop (P.very : ℚ)),Factorial.eventually_nat (sub_nonneg.mpr le)]
    with n pow ⟨M,em⟩ hm ⟨J,eJ⟩
  change (P.very : ℚ) < _*_ at hm
  rw [← em] at hm
  generalize n.factorial = K at *
  have ed : (N : ℚ)*M = b*K := by rw [em]; field_simp
  rw [show r.Q.power (b*r.Q.deg) K = N*M by rw [← Nat.cast_inj (R := ℚ),Nat.cast_mul,pow,ed]]
  have hj : J ≤ N*M := by
    rw [← Nat.cast_le (α := ℚ),eJ,Nat.cast_mul,ed]
    exact mul_le_mul_of_nonneg_right (sub_le_self _ hs) (by positivity)
  replace hm := Nat.cast_lt.mp hm
  have key (j : ℕ) : ((j*M : ℕ) : ℚ) = (j / (N:ℚ))*b*K := by rw [Nat.cast_mul,em]; ring
  let w (i : Fin (N+1)) := (N-i.val-2)*M
  have ew (i) : (w i : ℚ) = (stripe N hn i).u*b*K := key _
  obtain ⟨L,tint,split⟩ := h.bins hF hz r.start_le hj
    (fun i : Fin (N+1) => i.val*M) w
    (fun i => ((N*M:ℕ) : ℝ) - w i) (by
      intro j hj
      obtain ⟨i,x,y,z⟩ := stripe_cover (by omega) hm.le j hj
      exact ⟨i,x,y,le_sub_iff_add_le'.mpr (by exact_mod_cast z)⟩)
  refine ⟨L,fun i => ?_,?_,?_⟩
  · apply (tint i).mono
    apply le_of_eq
    simp only [SplitSpec.net,SplitSpec.full,truncate]
    rw [show ((N*M:ℕ) : ℝ) = b*K by rw [Nat.cast_mul]; exact_mod_cast ed,
      show (J:ℝ) = (b - (s : ℝ))*K by exact_mod_cast eJ,
      show (w i:ℝ) = (stripe N hn i).u*(b:ℝ)*K by exact_mod_cast ew i]
    module
  · intro g hg i
    obtain ⟨hg',x,y⟩ := (split g hg).1 i
    simp only [truncate,smul_ink]
    exact ⟨hg', (realizes_ink (key i.val) (r.Q.pure_linearForm z)
      (r.Q.linearForm_ne_zero z) _).mpr x,
      (realizes_ink (ew i) r.Q.pure_uY r.Q.uY_ne_zero _).mpr y,
      realizes_zero _⟩
  · intro g hg ht
    exact (split g hg).2 ((realizes_ink eJ r.Q.pure_uY r.Q.uY_ne_zero g).mp ht)

lemma U_zero (r : Prism P k) : r.U 0 = r.S := by simp [U_eq]

lemma zeros_U (r : Prism P k) (z) (x) :
    (r.U z).zeros x = (r.Q.linearForm z).zeros (r.point x) :=
  r.zeros_back (r.Q.pure_linearForm z) (r.Q.linearForm_ne_zero z) x

lemma ink_support {x t} (hx : x ∈ (ink (r.U z) t).support) :
    r.point x ∈ r.Q.affineFiber z := by
  rw [← r.Q.zeros_linearForm_support, Finset.mem_coe, Finsupp.mem_support_iff,
    ← r.zeros_U]
  exact Finsupp.mem_support_iff.mp (mem_zeros_of_ink hx)

lemma ink_disjoint (r : Prism P k) (z) (t u) :
    Disjoint (ink (r.U z) t).support (ink r.T u).support := by
  refine Finset.disjoint_left.mpr fun x hx => ?_
  have e : r.Q.uY.zeros (r.point x) = 0 := by
    simpa [infy,r.Q.deg_pos.ne'] using infy_zero (ink_support hx).1 (r.Q.deg : ℚ)
  simp [T,r.zeros_back r.Q.pure_uY r.Q.uY_ne_zero,e]

/-- Whole-fiber projection on inputs of degree bound s. -/
lemma Rates.cut (h : r.Rates m) (hb : 0 < b)
    (band : r.Q.Band z p c) (hs : 0 ≤ s) (le : s ≤ b)
    {u : ℚ} (hu : 0 ≤ u) (hu' : u ≤ b) :
    Duplex (b*r.Q.deg) (changeFee b m + ((s:ℝ) • p + (u:ℝ) • c))
      (ink (r.U z) u) (ink r.T (b-u)) (ink r.T (b-s)) := by
  refine ⟨ink_nonneg hu, ink_nonneg (by linarith), r.ink_disjoint .., ?_, ?_⟩
  · rw [mass_ink (r.at_U z) (r.ne_U z),mass_ink r.at_T r.ne_T,r.deg]
    push_cast; ring
  have pl := h.issue hb.le (truncate_offers hb hs le band)
    (t:=u/b) (u:=(b-u)/b) (by positivity) (div_nonneg (by linarith) hb.le)
    (by rw [← add_div,add_sub_cancel,div_self hb.ne'])
  simp only [truncate,SplitSpec.net,SplitSpec.full,smul_ink,
    div_mul_cancel₀ _ hb.ne'] at pl
  rw [sup_eq_left.mpr (ink_nonneg (by linarith)),smul_smul,
    show ((↑((b-u)/b) : ℝ) * b) = b-u by exact_mod_cast div_mul_cancel₀ (b-u) hb.ne',
    sub_smul,add_sub_assoc,sub_sub_cancel] at pl
  exact pl

lemma Rates.split (h : r.Rates m) {t u : ℚ} (ht : 0 ≤ t) (hu : 0 ≤ u) (hpos : 0 < t + u) :
    Duplex ((t+u)*r.Q.deg) (changeFee (t+u) m)
      (ink r.S t) (ink r.T u) 0 := by
  simpa [U_zero] using h.cut hpos (r.Q.band_zero) hpos.le le_rfl ht (by linarith)

end BSD.P2.Pencil.Prism

end

/-!
## Isolating cheaply

Project onto whole fiber, split there to isolate, project again.
-/

public noncomputable section

namespace BSD.P2.Pencil.Prism
open Diagonal Filter

variable {P : Pencil} {k : ℕ} {r : Prism P k}
  {x : P.Point} {b u : ℚ} {z : Qbar}

lemma ink_fiber (hz : r.Q.Clean z) (hx : r.point x ∈ r.Q.affineFiber z) (t : ℚ) :
    ink (r.U z) t x = t := by
  have : (r.Q.linearForm z).zeros (r.point x) = 1 := by
    rw [← _root_.ENat.natCast_inj, (r.Q.pure_linearForm z).zeros_eq (r.Q.linearForm_ne_zero z),
      hz.order_linearForm hx]; simp
  simp [zeros_U,this]

private def tags : Bool → Tag
  | false => ⟨0,1,le_rfl,zero_le_one,zero_le_one,le_rfl⟩
  | true => ⟨1,0,zero_le_one,le_rfl,le_rfl,zero_le_one⟩

variable (P) in
@[expose] def swell : ℚ := 1 + 4 * P.very

lemma one_le_swell : 1 ≤ swell P := le_add_of_nonneg_right (by positivity)

private def color (r : Prism P k) (z : Qbar) (x : P.Point)
    (b u : ℚ) (p : Pole) : SplitSpec P where
  left := (2 : ℚ) • Finsupp.single x u
  right := (2 : ℚ) • (ink (r.U z) u).erase x
  need := ink r.T (b-u)
  keep := ink r.T (b-swell P*u)
  base := (2 * (u:ℝ)) • r.Q.bernFee p
  extra := 0

variable {p : Pole} {G : r.Q.USec}

private lemma stain (hz : r.Q.Clean z) (hx : r.point x ∈ r.Q.affineFiber z)
    (dye : r.Q.Dye P.very (r.point x) G p)
    (hu : 0 ≤ u) (hb : swell P*u ≤ b) :
    Offers r.point (b*r.Q.deg) (color r z x b u p) := by
  have ub : u ≤ b := le_trans (le_mul_of_one_le_left hu one_le_swell) hb
  refine ⟨⟨smul_nonneg (by norm_num) (Finsupp.single_nonneg.mpr hu),
    smul_nonneg (by norm_num) (Duplex.erase_nonneg (ink_nonneg hu)),
    ink_nonneg (by linarith),ink_nonneg (by linarith),
    (bernFee_isFee dye.fee).smul (by positivity),.zero⟩,?_⟩
  filter_upwards [G.eventually_atLevel,r.Q.eventually_atLevel] with F hg hF ε hε
  refine ⟨Bool,inferInstance,tags,r.Q.lFee+r.Q.lFee+Pole.H,
    by rintro (_|_) <;> simp [tags,hε.le],?_⟩
  filter_upwards [power r.Q (hu.trans ub),Factorial.eventually_nat (sub_nonneg.mpr ub),
    Factorial.eventually_nat (by positivity : 0 ≤ 2*u)]
    with n pw ⟨J,hJ⟩ ⟨m,hm⟩
  generalize n.factorial = K at *
  generalize r.Q.power (b*r.Q.deg) K = d at *
  have jd : J ≤ d := by
    rw [← Nat.cast_le (α := ℚ),pw,hJ]
    gcongr;linarith
  have eq : (J:ℚ) - ↑(2*m*P.very : ℕ) = (b-swell P*u)*K := by
    push_cast; rw [hJ,hm]; unfold swell; ring
  have mj : 2*m*P.very ≤ J := by
    rw [← Nat.cast_le (α := ℚ),← sub_nonneg,eq]
    exact mul_nonneg (sub_nonneg.mpr hb) (by positivity)
  rw [← Nat.cast_sub mj] at eq
  obtain ⟨L,tint,split⟩ := dye.split hx.1 hF hg mj jd
  refine ⟨L,fun i => ?_,?_,?_⟩
  · simpa [color,SplitSpec.net,SplitSpec.full,smul_smul,
      show (m:ℝ) = K*(2*(u:ℝ)) by rw [mul_comm]; exact_mod_cast hm] using tint i
  · intro s hs i
    obtain ⟨g,h,peer,here,_⟩ := split s hs
    rw [hx.2] at peer
    have keep := (realizes_ink eq r.Q.pure_uY r.Q.uY_ne_zero _).mpr (h i)
    have e : ⌊(K:ℚ)*(2*u)⌋₊ = m := by rw [mul_comm, ← hm,Nat.floor_natCast]
    refine ⟨g i, ?_, ?_,keep⟩
    · cases i
      · simp [tags,Realizes]
      intro y
      rcases eq_or_ne y x with rfl|ne
      · simpa [tags,color,e] using here
      · simp [tags,color,ne]
    · cases i
      · intro y
        rcases eq_or_ne y x with rfl|ne
        · simp [tags,color]
        simp only [tags,color,one_smul,Finsupp.smul_apply,Finsupp.erase_ne ne,smul_eq_mul]
        by_cases zero : ink (r.U z) u y = 0
        · simp [zero]
        have fy := ink_support (Finsupp.mem_support_iff.mpr zero)
        rw [ink_fiber hz fy,e]
        exact peer _ fy (r.point.injective.ne ne)
      · simp [tags,Realizes]
  · intro s hs need
    rw [Fintype.sum_bool,add_comm]
    exact (split s hs).2.2.2.2 ((realizes_ink hJ r.Q.pure_uY r.Q.uY_ne_zero _).mp need)

@[expose] def bill (r : Prism P k) (b u : ℚ) (m p A c : Pole) :=
  (3:ℝ) • changeFee b m + ((b:ℝ) + (swell P:ℝ)*u) • A +
    (2*(u:ℝ)) • (c + r.Q.bernFee p)

private lemma focus {m A c} (rates : r.Rates m)
    (hz : r.Q.Clean z) (hx : r.point x ∈ r.Q.affineFiber z)
    (band : r.Q.Band z A c) (dye : r.Q.Dye P.very (r.point x) G p)
    (hb : 0 < b) (hu : 0 ≤ u) (hs : swell P*u ≤ b) :
    ∃ k : Card P (b*r.Q.deg), k.x = x ∧ k.t = u ∧
      k.fee = r.bill b u m p A c := by
  have le : u ≤ swell P*u := le_mul_of_one_le_left hu one_le_swell
  have ub := le.trans hs
  have fst := rates.cut hb band hb.le le_rfl hu ub
  rw [sub_self,ink_zero] at fst
  have mid := rates.issue hb.le (stain hz hx dye hu hs)
    (t:=1/2) (u:=1/2) (by norm_num) (by norm_num) (by norm_num)
  norm_num only [color,SplitSpec.net,SplitSpec.full,smul_smul,one_smul,
    add_zero,smul_zero,sub_zero] at mid
  have lst := rates.cut hb band (hu.trans le) hs hu ub
  have atx := ink_fiber hz hx u
  have plane := (fst.plan.mono (le_sup_left.trans (Duplex.sup_erase fst.left atx).le)
    le_rfl le_rfl).thenDo mid le_rfl fst.right (Finsupp.single_nonneg.mpr hu)
  obtain ⟨k,hx',hu',fee,_⟩ := lst.finish atx (plane.mono le_rfl le_sup_right le_rfl)
  refine ⟨k,hx',hu',?_⟩
  rw [fee,bill,Rat.cast_mul]
  module

open Real

private def loss (r : Prism P k) :=
  2*(2*(r.Q.dyeFee+1+r.Q.lLoss)+5)

private lemma loss_nonneg (r : Prism P k) : 0 ≤ loss r := by
  unfold loss
  have := r.Q.dyeFee_nonneg
  have := r.Q.lLoss_nonneg
  positivity

variable (P k)

@[expose] def slope : ℝ :=
  (k * (P.deg:ℝ)) * (swell P + 4 * (k * P.deg : ℝ) * P.very)

lemma slope_nonneg : 0 ≤ slope P k := by
  have h : (0:ℝ) ≤ swell P := by exact_mod_cast zero_le_one.trans (one_le_swell (P:=P))
  unfold slope; positivity

@[expose] def edge (a : ℚ) := a / (k * (P.deg : ℚ)) / swell P

variable {k} {a : ℚ}

lemma edge_pos (hk : 0 < k) (ha : 0 < a) : 0 < edge P k a := by
  have := P.deg_pos
  have : 0 < swell P := zero_lt_one.trans_le one_le_swell
  unfold edge; positivity

variable {P} {m : Pole}

private lemma budget (rates : r.Rates m) (ha : 0 < a)
    (hz : r.Q.Clean z) (hx : r.point x ∈ r.Q.affineFiber z)
    {δ : ℝ} (hδ : 0 < δ) (h1 : δ ≤ 1)
    (hu : 0 ≤ u) (he : u ≤ edge P k a) :
    ∃ j : Card P a, j.x = x ∧ j.t = u ∧ j.fee.width ≤
      (a + slope P k * u) * (hgt z / r.Q.deg) +
      (a / (r.Q.deg:ℝ)) * (6*m.width + 2*δ) +
      u*(2*log (2/δ) + loss r) := by
  let b := a / r.Q.deg
  have pos : 0 < swell P := zero_lt_one.trans_le one_le_swell
  have hd : (0:ℚ) < r.Q.deg := by exact_mod_cast r.Q.deg_pos
  have hd' : (0:ℝ) < r.Q.deg := by exact_mod_cast r.Q.deg_pos
  have hb : 0 < b := div_pos ha hd
  rw [edge,←Nat.cast_mul,← r.deg,le_div_iff₀' pos] at he
  obtain ⟨G,p,dye,w⟩ := exists_dye r.full P.very_pos r.start_le hz hx
  have h := focus rates hz hx (band_regular _ _ hδ h1) dye hb hu he
  rw [show b*r.Q.deg = a from div_mul_cancel₀ _ hd.ne'] at h
  obtain ⟨j,hx',hu',e⟩ := h
  refine ⟨j,hx',hu',?_⟩
  rw [e]
  simp only [bill, changeFee,Pole.width_add,Pole.width_smul,Pole.width_H,
    bernFee_width,w,mul_one]
  have eq : (a + slope P k * u) / (r.Q.deg:ℝ) =
      a / (r.Q.deg:ℝ) + (swell P + 4 * (r.Q.deg:ℝ) * P.very)*u := by
    rw [slope,← Nat.cast_mul,←r.deg,add_div,mul_assoc,mul_div_cancel_left₀ _ hd'.ne']
  rw [← mul_div_assoc,mul_div_right_comm,eq, show (a:ℝ) / (r.Q.deg:ℝ) = b by simp [b],
    show (Pole.growth z)⁺.width = hgt z by rfl,loss]
  have h₁ : (swell P : ℝ) * u ≤ b := by exact_mod_cast he
  have h₂ : log (1+δ) ≤ δ := by simpa using log_le_sub_one_of_pos (by linarith : 0 < 1+δ)
  linarith only [mul_le_mul_of_nonneg_left h₂
      (by positivity : (0:ℝ) ≤ b + (swell P : ℝ) * u),
    mul_le_mul_of_nonneg_right h₁ hδ.le]

lemma Rates.high (rates : r.Rates m) (ha : 0 < a) :
    ∃ e : ℝ, ∀ z, r.Q.Clean z →
      ∀ x, r.point x ∈ r.Q.affineFiber z →
      ∀ u : ℚ, 0 ≤ u → u ≤ edge P k a →
        ∃ j : Card P a, j.x = x ∧ j.t = u ∧ j.fee.width ≤
          (a + slope P k * u) * (hgt z / r.Q.deg) + e := by
  refine ⟨(a / (r.Q.deg:ℝ)) * (6*m.width + 2*1) +
    edge P k a * (2*log (2/1) + loss r),?_⟩
  intro z hz x hx u hu he
  obtain ⟨j,hx',t,w⟩ := budget rates ha hz hx zero_lt_one le_rfl hu he
  refine ⟨j,hx',t,w.trans ?_⟩
  rw [← add_assoc]
  exact add_le_add_right (mul_le_mul_of_nonneg_right (by exact_mod_cast he)
    (add_nonneg (mul_nonneg (by norm_num) (log_nonneg (by norm_num))) r.loss_nonneg)) _

lemma low (full : P.IsFull) (ha : 0 < a) :
    ∃ d : ℚ, 0 < d ∧ ∃ C : ℝ, 0 < C ∧
      ∀ α : ℚ, 0 < α → α ≤ d →
      ∀ x, P.Regular x → P.ht x = 0 →
      ∀ u : ℚ, 0 ≤ u → u ≤ α →
        ∃ j : Card P a, j.x = x ∧ j.t = u ∧
          j.fee.width ≤ C*α*log (2/(α:ℝ)) := by
  let r := native full
  have := r.loss_nonneg
  have hd : (0:ℝ) < P.deg := by exact_mod_cast P.deg_pos
  refine ⟨min (edge P 1 a) (1/2), lt_min (edge_pos P Nat.one_pos ha) (by norm_num),
    2*((a:ℝ)/P.deg)+2+loss r, by positivity,?_⟩
  intro α hα le x hx zero u hu hua
  obtain ⟨edge',half⟩ := le_min_iff.mp le
  have half' : (α:ℝ) ≤ 1/2 := by simpa using Rat.cast_le (K:=ℝ) |>.mpr half
  have hl : 1 ≤ log (2/(α:ℝ)) := by
    have half : (1:ℝ)/2 ≤ log 2 := by
      linarith [log_inv 2, log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)]
    have : log (2*2) ≤ log (2/(α:ℝ)) :=
      log_le_log (by norm_num) ((le_div_iff₀ (by positivity)).mpr (by linarith))
    rw [log_mul (by norm_num) (by norm_num)] at this
    linarith
  obtain ⟨j,hx',t,w⟩ := budget (rates_native full) ha (z:=P.x0 x) hx.2
    (x:=x) ⟨hx.1,rfl⟩ (δ:=(α:ℝ)) (by positivity) (by linarith) hu (hua.trans edge')
  rw [show hgt (P.x0 x) / ((native full).Q.deg : ℝ) = 0 from zero,
    mul_zero,zero_add,Pole.width_zero,mul_zero,zero_add] at w
  rw [show (native full).Q.deg = P.deg from rfl] at w
  refine ⟨j,hx',t,w.trans ?_⟩
  linarith only [
    mul_le_mul_of_nonneg_left hl
      (by positivity : (0:ℝ) ≤ (2*((a:ℝ)/P.deg)+loss r) * α),
    mul_le_mul_of_nonneg_right (by exact_mod_cast hua : (u:ℝ) ≤ α)
      (show 0 ≤ 2*log (2/(α:ℝ)) + loss r by linarith)]

end BSD.P2.Pencil.Prism

end
end OAI.NumberTheory.BirchSwinnertonDyer
