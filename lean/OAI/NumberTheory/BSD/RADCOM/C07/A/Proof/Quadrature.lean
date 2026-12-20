module

public import OAI.NumberTheory.BSD.RADCOM.C07.A.Proof.Stage
import OAI.NumberTheory.BSD.RADCOM.C07.A.Single.Basic
import OAI.NumberTheory.BSD.RADCOM.C07.A.CellAnalysis

/-!
# Lower relation and quadrature

Relate a cut X to a monotone family F(t) of cuts neutral in one
chosen pair. A containment criterion with test rectangles guarantees
a lower bound on the weight of X, even relative to a slab.

Proof on a small band: use directness to reduce to estimates per label.
There, by telescoping along horizontal depth with a little slack, the
weight is bounded below by an integral.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Cones.Stage
open OAI.NumberTheory.HeckeWeil.AR Set MeasureTheory


public theorem advance {P : ℝ → Prop} {a b δ : ℝ} (hab : a ≤ b) (hδ : 0 < δ)
    (start : P a)
    (step : ∀ ⦃l r⦄, a ≤ l → l ≤ r → r ≤ b → r-l ≤ δ → P l → P r) :
    P b := by
  obtain ⟨n,hn⟩ := exists_nat_gt ((b-a) / δ)
  have aux (m : ℕ) : P (min b (a + m*δ)) := by
    induction m with
    | zero => simpa [hab] using start
    | succ m ih =>
      refine step (le_min hab (le_add_of_nonneg_right (by positivity))) ?_
        (min_le_left ..) ?_ ih
      · gcongr; exact Nat.le_succ _
      · rw [sub_le_iff_le_add', ← min_add_add_right]
        push_cast
        exact min_le_min (by linarith) (by linarith)
  simpa [min_eq_left (by linarith [(div_lt_iff₀ hδ).mp hn] : b ≤ a + n * δ)] using aux n


theorem integral_le {f w : ℝ → ℝ} (hf : Antitone f)
    {a b k δ : ℝ} (hab : a ≤ b) (hk : 0 ≤ k) (hδ : 0 < δ)
    (start : 0 ≤ w a)
    (step : ∀ ⦃l r⦄, a ≤ l → l ≤ r → r ≤ b → r-l ≤ δ →
      k * ((r-l) * f l) ≤ w r - w l) :
    k * (∫ t in a..b, f t) ≤ w b := by
  apply advance (P := fun x => k * (∫ t in a..x, f t) ≤ w x) hab hδ
  · simpa using start
  · intro l r hal hlr hrb gap h
    have hi : (∫ t in l..r, f t) ≤ (r-l) * f l := by
      rw [← smul_eq_mul, ← intervalIntegral.integral_const]
      exact intervalIntegral.integral_mono_on hlr hf.intervalIntegrable intervalIntegrable_const
        (fun _ ht => hf ht.1)
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := l)
      hf.intervalIntegrable hf.intervalIntegrable, mul_add]
    exact (add_le_add h ((mul_le_mul_of_nonneg_left hi hk).trans
      (step hal hlr hrb gap))).trans (by rw [add_sub_cancel])

variable {L : Type*} [RankLat L]

/-- How much weight is lost on joining with x is subadditive on meets. -/
theorem loss_inf (x u v : L) :
    wt (u ⊓ v) - wt (x ⊔ (u ⊓ v)) ≤
      (wt u - wt (x ⊔ u)) + (wt v - wt (x ⊔ v)) := by
  linarith only [
    wt_val u v, wt_val (x ⊔ u) (x ⊔ v),
    wt_anti (show u ⊔ v ≤ (x ⊔ u) ⊔ (x ⊔ v) from sup_le_sup le_sup_right le_sup_right),
    wt_anti (show x ⊔ (u ⊓ v) ≤ (x ⊔ u) ⊓ (x ⊔ v) from
      le_inf (sup_le_sup le_rfl inf_le_left) (sup_le_sup le_rfl inf_le_right))]

theorem indep_fmeet {ι : Type*} (x d : L) (s : Finset ι) (f : ι → L)
    (h : wt (d ⊓ fmeet ⊤ s f) = wt d + ∑ i ∈ s, wt (f i)) :
    ∑ i ∈ s, wt (x ⊔ f i) ≤ wt x - wt (x ⊔ d) := by
  classical
  have loss : wt (fmeet ⊤ s f) - wt (x ⊔ fmeet ⊤ s f) ≤
      ∑ i ∈ s, (wt (f i) - wt (x ⊔ f i)) := by
    clear h
    induction s using Finset.induction_on with
    | empty => simp
    | insert _ _ hs ih =>
      rw [fmeet_insert, Finset.sum_insert hs]
      exact (loss_inf ..).trans (add_le_add le_rfl ih)
  rw [Finset.sum_sub_distrib] at loss
  linarith only [loss, h, loss_inf x d (fmeet ⊤ s f),
    wt_anti (show x ≤ x ⊔ (d ⊓ fmeet ⊤ s f) from le_sup_left)]

variable {Λ : Type*} (S : Stage Λ L)


public theorem wt_y [Infinite Λ] {i : ℕ} (hi : i ∈ S.p.s)
    {x} (hx : S.Spec {i} x) (g : Λ) {y} (hy : y ∈ Icc 0 (S.a i)) :
    wt (x ⊔ S.n.y i g y) = wt x * (y / S.a i) := by
  rw [S.wt_eq, S.wt_eq, (S.law.vert hi).rank_sup S.law.isRank.toIsValOn
    (hx.vert (Finset.mem_singleton_self _)), max_eq_left hy.1, min_eq_left hy.2]

theorem wt_frame_rect [Infinite Λ] {i : ℕ} (hi : i ∈ S.p.s)
    {x} (hx : S.Spec {i} x) {b : Box} (hb : b ≤ S.B)
    (g : Λ) {y z} (hy : y ∈ Icc 0 (S.a i)) (hz : z ∈ Icc 0 (S.c i)) :
    wt (x ⊔ (S.n.frame S.p i).rect g y z b) =
      wt (x ⊔ S.box b) * (y / S.a i) * (z / S.c i) := by
  have xb := hx.sup (S.law.invariant_box (Finset.singleton_subset_iff.mpr hi) hb)
  have hzax := Shape.inr_axes.mpr (S.law.pairing.right i hi)
  have hyax := Shape.inl_axes.mpr (S.law.pairing.left hi)
  have xyz := (xb.horiz (Finset.mem_singleton_self _)).sup
    (S.law.fans.stable hzax hyax (by simp) g y)
  rw [← S.wt_y hi xb g hy, S.wt_eq, S.wt_eq]
  rw [Single.Frame.rect, ← sup_assoc, ← sup_assoc]
  have e := (S.law.horiz hi).rank_sup S.law.isRank.toIsValOn xyz (S.p.tag i g) z
  rw [max_eq_left hz.1, min_eq_left hz.2] at e
  exact e

/-- Choice of a pair, vertical slab, and label set. -/
public structure Zoom where
  i : ℕ
  mem : i ∈ S.p.s
  g : Λ
  d : ℝ
  d0 : 0 ≤ d
  d4 : d ≤ S.a i / 4
  U : Set Λ
  infinite : U.Infinite

namespace Zoom

variable {S} (q : S.Zoom)

@[expose] public section

abbrev D := S.n.y q.i q.g q.d
abbrev a := S.a q.i
abbrev c := S.c q.i
abbrev short := q.a - q.d
abbrev K := cap q.short q.c
abbrev factor := q.short / q.a
abbrev Spec := S.Spec {q.i}

theorem sub : {q.i} ⊆ S.p.s := Finset.singleton_subset_iff.mpr q.mem
theorem ap : 0 < q.a := S.a_pos q.mem
theorem cp : 0 < q.c := S.c_pos q.mem
theorem sp : 0 < q.short := sub_pos.mpr (q.d4.trans_lt (by linarith [q.ap]))
theorem K_pos (t) : 0 < q.K t := cap_pos q.sp q.cp _
theorem factor_pos : 0 < q.factor := div_pos q.sp q.ap
theorem K_cont : Continuous q.K := continuous_cap q.sp q.cp
theorem d_mem : q.d ∈ Icc 0 q.a := ⟨q.d0, (sub_pos.mp q.sp).le⟩


/-- Test rectangle for lower relation. -/
structure Probe (t : ℝ) (r : Grant Λ) : Prop where
  valid : r.Valid S.B {q.i}
  label : r.g q.i ∈ q.U
  height : r.b.h = S.B.h
  cost : ∀ v ∈ r.b.cc, r.cost {q.i} v ≤ t * q.K v

/-- Lower relation: the probes at charge t and the spectator
F(t) give rectangles inside x (dual). -/
structure Lower (x : L) (F : ℝ → L) : Prop where
  spec (t : ℝ) : q.Spec (F t)
  mono : Monotone F
  probe ⦃t : ℝ⦄ ⦃r : Grant Λ⦄ : q.Probe t r → x ≤ S.rect {q.i} r ⊔ F t

/-- Weight relative to slab. -/
def value (x : L) := wt (x ⊓ q.D) - wt q.D

def score (F : ℝ → L) := q.factor * ∫ t in (0 : ℝ)..1, wt (F t)

end

def bandValue (x : L) (I : Band) :=
  wt ((x ⊓ q.D) ⊔ S.band I) - wt (q.D ⊔ S.band I)

variable {x : L} {F : ℝ → L} {I : Band}

abbrev frame := S.n.frame S.p q.i

def R (I : Band) (g : Λ) (y z : ℝ) :=
  q.frame.rect g y z (S.B.withBand I)


variable [Infinite Λ]

/-- Use directness to reduce a band lower bound to weights by label. -/
theorem pack_band (x : L) (hI : I ≤ S.B.band)
    {y z} (hy : y ∈ Icc 0 q.a) (hz : z ∈ Icc 0 q.c)
    {s : Finset Λ} (fresh : q.g ∉ s)
    (pack : Single.Pack I q.a q.c q.d s (fun _ => y) (fun _ => z)) :
    (∑ g ∈ s, wt (x ⊔ q.R I g y z)) ≤ q.bandValue x I := by
  let b := S.B.withBand I
  have hb : b ≤ S.B := ⟨hI,le_rfl⟩
  let r g := q.R I g y z
  let d := S.band I ⊔ q.D
  let v := (x ⊓ q.D) ⊔ S.band I
  have vd : v ⊔ d = d := sup_eq_right.mpr
    (sup_le (inf_le_right.trans le_sup_right) le_sup_left)
  calc
    _ ≤ ∑ g ∈ s, wt (v ⊔ r g) := Finset.sum_le_sum fun g _ =>
      wt_anti (sup_le
        (sup_le (inf_le_left.trans le_sup_left)
          (le_sup_of_le_right (le_sup_of_le_left le_sup_left))) le_sup_right)
    _ ≤ wt v - wt (v ⊔ d) := indep_fmeet v d s r ?_
    _ = _ := by rw [vd, bandValue, sup_comm q.D]
  have dr := (S.law.single q.mem).direct (D := b.cell) hb pack fresh
  have reg := S.law.regular q.mem
  rw [(reg.nested_slab.inf reg.nested_pack).amount_cell reg.grid hb, reg.pack_eq hb] at dr
  change len S.n.hi - len (d ⊓ fmeet S.n.hi s r) = _ at dr
  rw [S.hi] at dr
  have mass : S.m * b.cell.area = wt (S.band I) := by
    rw [S.wt_eq]
    exact (by simp [Cell.area, Box.mass, mul_comm] :
      S.m * b.cell.area = S.m * b.mass).trans (S.law.mass.mass hb).symm
  have wd : wt d = wt (S.band I) * (q.d / q.a) :=
    S.wt_y q.mem (S.law.invariant_box q.sub hb) q.g q.d_mem
  refine dr.trans ?_
  rw [mass, wd, mul_add, Finset.mul_sum]
  refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun g _ => ?_)
  have e := S.wt_frame_rect q.mem (S.spec_bot q.sub) hb g hy hz
  rw [bot_sup_eq, bot_sup_eq, mul_assoc] at e
  exact e.symm


namespace Lower

variable {q} (h : q.Lower x F)
include h

theorem increment (hI : I ≤ S.B.band) {g : Λ} (hg : g ∈ q.U)
    {y z z' t : ℝ} (hy : y ∈ Icc 0 q.a)
    (hz : z ∈ Icc 0 q.c) (hz' : z' ∈ Icc 0 q.c) (le : z ≤ z')
    (pay : ∀ v ∈ I.cc, Real.exp v * y + z' ≤ t * q.K v) :
    wt (F t ⊔ S.band I) * (y / q.a) * ((z'-z) / q.c) ≤
      wt (x ⊔ q.R I g y z') - wt (x ⊔ q.R I g y z) := by
  have hb : S.B.withBand I ≤ S.B := ⟨hI,le_rfl⟩
  let r : Grant Λ := ⟨S.B.withBand I,fun _ => g,fun _ => y,fun _ => z'⟩
  have p : q.Probe t r :=
    ⟨⟨hb,fun _ _ => hy.1,fun _ _ => hz'.1⟩, hg, rfl,
      fun v hv => by rw [Grant.cost, Finset.sum_singleton]; exact pay v hv⟩
  have hx := h.probe p
  rw [rect, Net.rect_singleton, sup_comm] at hx
  change x ≤ F t ⊔ q.R I g y z' at hx
  have rr : q.R I g y z' ≤ q.R I g y z :=
    sup_le_sup le_rfl ((S.law.horiz q.mem).anti _ le)
  apply le_trans _ (wt_sub_sup_le (sup_le_sup (le_refl x) rr) (F t))
  rw [sup_assoc, sup_assoc, sup_comm _ (F t), sup_comm (q.R I g y z) (F t),
    sup_eq_right.mpr hx, sup_eq_right.mpr (hx.trans (sup_le_sup le_rfl rr))]
  unfold R frame
  rw [S.wt_frame_rect q.mem (h.spec t) hb g hy hz,
    S.wt_frame_rect q.mem (h.spec t) hb g hy hz', sub_div, mul_sub]

variable {ε y Z : ℝ}

theorem per_label (he : ε ∈ Ioo 0 1) (hy : y ∈ Icc 0 q.a) (hz : Z ∈ Icc 0 q.c)
    (hI : I ≤ S.B.band) (low : ∀ v ∈ I.cc, Z ≤ q.K v)
    (tiny : ∀ v ∈ I.cc, Real.exp v * y ≤ ε/2 * Z)
    {g : Λ} (hg : g ∈ q.U) :
    (y/q.a * (Z/q.c)) * (∫ t in ε..1, wt (F t ⊔ S.band I)) ≤
      wt (x ⊔ q.R I g y ((1-ε)*Z)) := by
  have z_mem {t} (ht : ε ≤ t) (ht' : t ≤ 1) : (t-ε)*Z ∈ Icc 0 q.c :=
    ⟨mul_nonneg (sub_nonneg.mpr ht) hz.1,
      (mul_le_of_le_one_left hz.1 (by linarith [he.1])).trans hz.2⟩
  refine integral_le (w := fun t => wt (x ⊔ q.R I g y ((t-ε)*Z)))
    (fun _ _ le => wt_anti (sup_le_sup (h.mono le) le_rfl)) he.2.le
    (mul_nonneg (div_nonneg hy.1 q.ap.le) (div_nonneg hz.1 q.cp.le))
    (half_pos he.1) (wt_nonneg _) ?_
  intro l r hl lr hr gap
  refine le_trans ?_ (h.increment hI hg hy (z_mem hl (lr.trans hr))
    (z_mem (hl.trans lr) hr)
    (mul_le_mul_of_nonneg_right (sub_le_sub lr le_rfl) hz.1) (t := l) ?_)
  · exact le_of_eq (by ring)
  · intro v hv
    apply le_trans _ (mul_le_mul_of_nonneg_left (low v hv) (he.1.le.trans hl))
    linarith only [tiny v hv, mul_le_mul_of_nonneg_right gap hz.1]

theorem per_band (he : ε ∈ Ioo 0 1) {A : ℝ} (hA : 0 < A) (hz : Z ∈ Ioc 0 q.c)
    (hI : I ≤ S.B.band) (low : ∀ v ∈ I.cc, Z ≤ q.K v)
    (total : ∀ v ∈ I.cc, Real.exp v * A ≤ Real.exp v * q.short + q.c) :
    (A/q.a * (Z/q.c)) * (∫ t in ε..1, wt (F t ⊔ S.band I)) ≤
      q.bandValue x I := by
  let δ := min (q.a/2) (ε/2*Z / Real.exp I.hi)
  have pos : 0 < δ := lt_min (half_pos q.ap)
    (div_pos (mul_pos (half_pos he.1) hz.1) (Real.exp_pos I.hi))
  obtain ⟨n,hn⟩ := exists_nat_gt (A / δ)
  have hn0 := lt_trans (div_pos hA pos) hn
  obtain ⟨s,hs,card⟩ := (q.infinite.sdiff (finite_singleton q.g)).exists_subset_card_eq n
  let y := A / (n : ℝ)
  have hy := div_pos hA hn0
  obtain ⟨ys,yt⟩ := lt_min_iff.mp ((div_lt_comm₀ pos hn0).mp hn)
  have mem : y ∈ Icc 0 q.a := ⟨hy.le,ys.le.trans (half_le_self q.ap.le)⟩
  have tiny (v) (hv : v ∈ I.cc) : Real.exp v * y ≤ ε/2 * Z :=
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hv.2) hy.le).trans
      ((le_div_iff₀' (Real.exp_pos I.hi)).mp yt.le)
  have eq : (s.card : ℝ) * y = A := card ▸ mul_div_cancel₀ _ hn0.ne'
  have mz : (1-ε)*Z ∈ Icc 0 q.c := ⟨mul_nonneg (by linarith [he.2]) hz.1.le,
    (mul_le_of_le_one_left hz.1.le (by linarith [he.1])).trans hz.2⟩
  refine le_trans ?_ (q.pack_band x hI mem mz (s := s) (fun hg => (hs hg).2 rfl)
    ⟨q.d0, q.d4.trans (by linarith [q.ap]), fun _ _ => hy.le, fun _ _ => ys.le,
      fun _ _ => mz.1, ?_, ?_⟩)
  · refine le_trans ?_ (Finset.sum_le_sum fun _ hg =>
      h.per_label he mem ⟨hz.1.le,hz.2⟩ hI low tiny (hs hg).1)
    rw [Finset.sum_const, nsmul_eq_mul, ← eq]
    exact le_of_eq (by ring)
  · intro v hv _ _
    apply le_trans _ (low v hv)
    linarith only [tiny v hv, mul_pos he.1 hz.1]
  · intro v hv
    rw [Finset.sum_const, nsmul_eq_mul, eq]
    exact total v hv

open Filter Topology

theorem near (he : ε ∈ Ioo 0 1) (t : ℝ) :
    ∃ u ∈ 𝓝 t, ∀ ⦃I : Band⦄, I ≤ S.B.band → I.cc ⊆ u →
      ((1-ε)^2 * q.factor) * (∫ t in ε..1, wt (F t ⊔ S.band I)) ≤ q.bandValue x I := by
  let Z := (1-ε)*q.K t
  let A := (1-ε)*(q.short + q.c / Real.exp t)
  have k := sub_pos.mpr he.2
  have kl := sub_lt_self 1 he.1
  have p := Real.exp_pos t
  have add := add_pos q.sp (div_pos q.cp p)
  have zl : Z < q.K t := mul_lt_of_lt_one_left (q.K_pos t) kl
  have al : Real.exp t * A < Real.exp t * q.short + q.c := by
    apply lt_of_lt_of_eq
      ((mul_lt_mul_of_pos_left (mul_lt_of_lt_one_left add kl) p))
    rw [mul_add, mul_div_cancel₀ _ p.ne']
  have eq : (1-ε)^2 * q.factor = A/q.a * (Z/q.c) := by
    unfold A Z factor K cap harm
    have ha := q.ap
    have hs := q.sp
    have hc := q.cp
    generalize q.short = u at hs ⊢
    field_simp
  have hz : Z ∈ Ioc 0 q.c :=
    ⟨mul_pos k (q.K_pos t), (zl.trans (harm_lt_right (mul_pos p q.sp) q.cp)).le⟩
  rw [eq]
  have m : {v | Real.exp v * A < Real.exp v * q.short + q.c} ∈ 𝓝 t :=
    (isOpen_lt (by fun_prop) (by fun_prop)).mem_nhds al
  exact ⟨_, inter_mem (q.K_cont.continuousAt (Ioi_mem_nhds zl)) m, fun _ hI sub =>
    h.per_band he (mul_pos k add) hz hI
      (fun _ hv => le_of_lt (sub hv).1) (fun _ hv => le_of_lt (sub hv).2)⟩

end Lower

theorem bandValue_split {l r} (hI : I ≤ S.B.band) (s : I.Bin l r) :
    q.bandValue x l + q.bandValue x r ≤ q.bandValue x I := by
  have hd : S.Stable q.D :=
    S.law.band_packet (Shape.inl_axes.mpr (S.law.pairing.left q.mem)) _ _
  have hb : S.B.withBand I ≤ S.B := ⟨hI,le_rfl⟩
  have sp : (S.B.withBand I).Bin (S.B.withBand l) (S.B.withBand r) := ⟨s,rfl,rfl⟩
  unfold bandValue band
  rw [sub_add_sub_comm, S.wt_box_add hd hb sp]
  apply sub_le_sub_right
  rw [← wt_indep]
  · exact wt_anti (le_inf (sup_le_sup le_rfl (S.box_anti sp.left hb))
      (sup_le_sup le_rfl (S.box_anti sp.right hb)))
  · rw [sup_sup_sup_comm, box, S.law.grid.split_sup hb sp, S.hi, sup_top_eq]

open Filter Topology

public theorem Lower.bound {q : S.Zoom} (h : q.Lower x F) : q.score F ≤ q.value x := by
  have cont : Continuous (fun ε : ℝ =>
      ((1-ε)^2 * q.factor) * (∫ t in ε..1, wt (F t))) := by
    refine Continuous.mul (by fun_prop) ?_
    have hf : Antitone (fun t => wt (F t)) := wt_anti.comp_monotone h.mono
    simp_rw [intervalIntegral.integral_symm 1]
    exact (intervalIntegral.continuous_primitive (fun _ _ => hf.intervalIntegrable) _).neg
  unfold score
  rw [show q.factor = (1-0)^2 * q.factor by simp]
  apply le_of_tendsto (cont.continuousAt.continuousWithinAt (s := Ioi 0))
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε he
  have claim := Band.patch (I := S.B.band)
    (P := fun I => ((1-ε)^2 * q.factor) * (∫ t in ε..1, wt (F t ⊔ S.band I))
      ≤ q.bandValue x I)
  suffices result : ((1-ε)^2 * q.factor) * (∫ t in ε..1, wt (F t ⊔ S.band S.B.band))
      ≤ q.bandValue x S.B.band from by simpa [bandValue,value] using result
  apply claim
  · intro I l r hI s hl hr
    apply le_trans _ (q.bandValue_split hI s)
    apply le_trans _ (add_le_add hl hr)
    have int (I : Band) : IntervalIntegrable (fun t => wt (F t ⊔ S.band I)) volume ε 1 :=
      Antitone.intervalIntegrable (fun _ _ le => wt_anti (sup_le_sup (h.mono le) le_rfl))
    rw [← mul_add, ← intervalIntegral.integral_add (int l) (int r)]
    exact le_of_eq (congrArg (_ * ·) (intervalIntegral.integral_congr fun t _ =>
      S.wt_box_add (b := S.B.withBand I) (l := S.B.withBand l) (r := S.B.withBand r)
         (h.spec t).band ⟨hI,le_rfl⟩ ⟨s,rfl,rfl⟩))
  · intro t _
    obtain ⟨_,m,p⟩ := h.near he t
    exact ⟨_,m,fun _ hi _ => p hi⟩

end Zoom
end OAI.NumberTheory.BSD.RADCOM.Cones.Stage
