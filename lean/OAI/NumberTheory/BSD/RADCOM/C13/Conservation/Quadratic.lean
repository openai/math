module
public import OAI.NumberTheory.BSD.RADCOM.C13.Conservation.RuleDefs
public import OAI.NumberTheory.BSD.RADCOM.C13.Conservation.ExpansionDefs
import OAI.NumberTheory.BSD.RADCOM.C13.Conservation.Rules

/-!
# Powered implies fibrewise quadraticity
-/

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C13.Conservation

open Finset (subset_union_left subset_union_right)

variable {m u s : Finset ℕ} {t b x y : HMat ℕ} {c : Color} {p v : QRow ℕ}
variable {T : Tower} {W : Coh} {F : Pen T W.C} {L H X : HMat ℕ → W.G.Cut}

namespace Engine
variable [W.Linear KB] (e : Engine F m u t) (pow : Powered F m u)
include e pow

/-- The hypotheses for directional squeeze. The cut and the complementary
quotient have sound meters with affine total rank and degree. -/
theorem squeeze (h : Lex F X) (hx : Step (m ∪ u) x) (hy : Step u y) :
    Squeeze F.dom (shifts m u) x y (cutMeter F X)
      (pairMeter F X F.gen.full) where
  stable := e.stable
  vm := e.shift hy.width
  up := e.upward hx
  down _ hb := e.down hb hx.width
  ra := by
    simp only [cutMeter,pairMeter,add_sub_cancel]
    exact fun _ hb _ hs => e.rule.rank_affine e.rule.full hb (hx.smul hs.le)
  da := by
    simp only [cutMeter,pairMeter,add_sub_cancel]
    exact fun _ hb _ hs => e.rule.ambient_affine hb (hx.smul hs.le)
  cut _ hb := e.cut_sound h hb
  quot _ hb := e.sound (e.top h) hb
  rk := e.fibre_rank h
  growth _ hb s := (e.free pow h).smul hb hy.width s
  inc _ _ hb hz := (e.free pow h).inc hb hz hy.width
  mono _ hb s _ hr := e.rule.mono (e.bottom h) hb (e.upward hx hb hr)
    (le_add_of_nonneg_right (hx.smul hr).nonneg) s
  mono' _ hb s _ hr := e.rule.mono (e.top h) hb (e.upward hx hb hr)
    (le_add_of_nonneg_right (hx.smul hr).nonneg) s

  slow _ hb s _ hr := sub_le_iff_le_add'.mp
    (e.slow h hb (hy.smul hr).width (hy.smul hr).nonneg s)
  convex _ hb s _ hr := e.rule.convex h hb (hx.smul hr.le) s

/-- Pure fiber squares have zero second difference. Decomposable
cross directions also have constant second difference, by the
directional squeeze applied with the mixed-step comparison. -/
theorem good (h : Lex F X) (hx : x ∈ gens m u) :
    GoodDir F.dom (shifts m u) (F.cutDeg X) x := by
  rcases hx with hx|⟨c,p,v,hp,hv,rfl⟩
  · intro b y hb hy
    have k := e.free pow h
    rw [k.zero_d2 (e.stable hb hy) (e.shift hx) hx, k.zero_d2 hb (e.shift hx) hx]
  · exact (e.squeeze pow h hp.sq.left hv.sq).good_dir (e.cross hp hv)
      (e.rule.mixedStep h hp hv)


omit pow in
/-- To force concavity where second differences are constant,
use fiberwise free gain and the boundedness above on lower sets. -/
private theorem concave {f : HMat ℕ → ℝ} (hf : Free F.dom m u f)
    (bd : ∀ z ∈ F.dom, ∃ C, ∀ b ∈ F.dom, b ≤ z → f b ≤ C) :
    ConcaveTest F.dom (shifts m u) f := by
  refine concaveTest_of_growth e.stable ?_
  intro b x hb hx
  let I := HMat.diagId u
  let y := x.onSet u
  have hI : I.Width u := .diagId _
  have hy : y.Width u := hx.1.allowed.onSet_width _
  have hxy := (shifts m u).sub_mem hx (e.shift hy)
  have h0 : (x-y).onSet u = 0 := by simp [y]
  refine ⟨diff f b I,fun ε he => ?_⟩
  obtain ⟨r,hr,h⟩ := hxy.1.on.le_add_smul_sq e.disjoint hxy.2 h0 he
  let z := r • HMat.diagId m
  have hz : b + z ∈ F.dom := e.add hb
    (((HMat.Width.diagId _).rat_smul r).mono subset_union_left)
    (smul_nonneg hr.le (HMat.diagId_nonneg _))
  obtain ⟨A,hA⟩ := bd _ hz
  refine ⟨A,diff f b y,fun n => ?_⟩
  let t : ℚ := n
  let v := t • y + t^2 • ε • I
  have hv : v.Width u := (hy.rat_smul t).add ((hI.rat_smul _).rat_smul _)

  let w := t • x - v
  have hw := (shifts m u).sub_mem ((shifts m u).smul_mem t hx) (e.shift hv)
  have hwz : w ≤ z := by
    rw [show w = t • (x-y) - t^2 • ε • I by dsimp [w,v]; rw [smul_sub]; abel]
    exact sub_le_iff_le_add.mpr (h t)
  have hwv : b+w+v = b+n • x := by simp [w,t,add_assoc,Nat.cast_smul_eq_nsmul]
  calc
    f (b+n • x) = f (b+w) + diff f b v := by
      rw [← hf.inc hb hw hv,diff,hwv]; abel
    _ ≤ A + diff f b v :=
      add_le_add (hA _ (e.stable hb hw) (by gcongr)) le_rfl
    _ = _ := by
      dsimp only [v]
      rw [hf.add hb (hy.rat_smul t) ((hI.rat_smul _).rat_smul _), hf.smul hb hy,
        hf.smul hb (hI.rat_smul _), hf.smul hb hI, Rat.cast_pow, show (t:ℝ) = n by simp [t]]
      ring


theorem quadratic (h : Lex F X) :
    Quadratic F.dom (shifts m u) (F.cutDeg X) := by
  refine sparse e.stable (generates e.disjoint) (fun _ _ => e.good pow h)
    (e.concave (e.free pow h) (fun z hz => ⟨call F ⊥ X 0 z,fun b hb hbz => ?_⟩))
  apply le_trans _ (e.rule.mono (e.bottom h) hb hz hbz 0)
  simpa only [deg_bot e.bun hb, sub_zero] using e.le_call (e.bottom h) hb

theorem q_mono (h : Pair F L H) (hb : b ∈ F.dom) (hx : x ∈ shifts m u) :
    q (F.cutDeg L) b x x ≤ q (F.cutDeg H) b x x := by
  let f a := F.cutDeg H a - F.cutDeg L a
  have c : ConcaveTest F.dom (shifts m u) f :=
    e.concave ((e.free pow h.hi).sub (e.free pow h.lo)) fun z hz =>
      ⟨call F L H 0 z,fun _ ha haz => (e.le_call h ha).trans (e.rule.mono h ha hz haz 0)⟩
  have s (a) (ha : a ∈ F.dom) : d2 f (a+x) x x = d2 f a x x := by
    dsimp only [f]
    rw [d2_eq_q,d2_eq_q,sub_q,sub_q,(e.quadratic pow h.hi).const ha hx hx hx,
      (e.quadratic pow h.lo).const ha hx hx hx]
  have i := c hx s b hb
  dsimp only [f] at i
  rw [d2_eq_q,sub_q] at i
  linear_combination i/2


omit e pow in
theorem slope_zero (a c : ℝ) (h : ∀ r : ℚ, 0 ≤ c + r * a) : a = 0 := by
  rcases lt_trichotomy a 0 with ha|ha|ha
  · obtain ⟨r,hr⟩ := exists_rat_gt (c / -a)
    have i := (div_lt_iff₀ (neg_pos.mpr ha)).mp hr
    linarith [h r]
  · exact ha
  · obtain ⟨r,hr⟩ := exists_rat_lt (-c / a)
    have i := (lt_div_iff₀ ha).mp hr
    linarith [h r]

/-- Free increments are step affine: otherwise negative second
differences could be forced at a large free twist. -/
theorem d2_gain (h : Flat F X) (hb : b ∈ F.dom) (hx : Step (m ∪ u) x)
    (hy : y.Width u) :
    d2 (fun a => diff (F.cutDeg X) a y) b x x = 0 := by
  refine slope_zero _ (d2 (F.cutDeg X) b x x) (fun r => ?_)
  have i := e.deg_convex h (e.twist hb (hy.rat_smul r)) hx
  have hb₁ := e.step hb hx
  have hb₂ := e.step hb₁ hx
  have k := e.free pow h.lex
  have k0 := k.smul hb hy r
  have k1 := k.smul hb₁ hy r
  have k2 := k.smul hb₂ hy r
  simp only [d2,diff] at *
  rw [add_right_comm b _ x, add_right_comm (b+x) _ x] at i
  linear_combination i + k0 - 2*k1 + k2


theorem along_gain (h : Flat F X) (hx : Step (m ∪ u) x) (hy : y.Width u) :
    Along F.dom x (fun a => diff (F.cutDeg X) a y) :=
  fun _ hb _ hs => e.d2_gain pow h hb (hx.smul hs.le) hy

/-- Exact local mixed coefficient identity. -/
theorem cross_eq (h : Flat F X) (hb : b ∈ F.dom) (hp : Row m c p) (hv : Row u c v) :
    q (F.cutDeg X) b (p.cross v) (p.cross v) =
      diff (F.cutDeg X) (b+p.sq) v.sq - diff (F.cutDeg X) b v.sq :=
  (e.squeeze pow h.lex hp.sq.left hv.sq).q_eq_unit (e.cross hp hv)
    (e.rule.mixedStep h.lex hp hv) (e.along_gain pow h hp.sq.left hv.sq.width) hb

/-- Curvature in basic fibre directions varies affinely along steps. -/
theorem curvature (h : Flat F X) (hb : b ∈ F.dom) (hx : Step (m ∪ u) x)
    (hy : y ∈ gens m u) :
    d2 (fun a => q (F.cutDeg X) a y y) b x x = 0 := by
  have hb₁ := e.step hb hx
  have hb₂ := e.step hb₁ hx
  simp only [d2,diff]
  rcases hy with hy|⟨c,p,v,hp,hv,rfl⟩
  · have k := e.free pow h.lex
    rw [k.zero_q hb₂ (e.shift hy) hy, k.zero_q hb₁ (e.shift hy) hy,
      k.zero_q hb (e.shift hy) hy]; ring
  · rw [e.cross_eq pow h hb₂ hp hv,e.cross_eq pow h hb₁ hp hv,e.cross_eq pow h hb hp hv]

    rw [add_right_comm (b+x) x p.sq, add_right_comm b x p.sq]
    have k := e.d2_gain pow h hb hx hv.sq.width
    have k' := e.d2_gain pow h (e.step hb hp.sq.left) hx hv.sq.width
    simp only [d2,diff] at k k' ⊢
    linear_combination k' - k

theorem fibre_second (h : Flat F X) (hb : b ∈ F.dom) (hx : Step (m ∪ u) x)
    (hy : y ∈ shifts m u) :
    d2 (F.cutDeg X) (b+y) x x = d2 (F.cutDeg X) b x x := by
  apply neg_injective
  refine fibreConst_of_d2_nonneg (f := fun a => -d2 (F.cutDeg X) a x x)
    e.stable (generates e.disjoint) ?_
    ⟨0,fun _ ha => neg_nonpos.mpr (e.deg_convex h ha hx)⟩ hb hy
  intro z _ hz a ha
  have c := e.curvature pow h ha hx hz
  simp only [q] at c
  have k : d2 (fun a => d2 (F.cutDeg X) a x x) a z z = 0 := by
    rw [d2_d2]
    simp only [d2,diff] at c ⊢
    linear_combination -2*c
  apply le_of_eq
  simp only [d2,diff] at k ⊢
  linear_combination k


/-- Add the step s·(p + n v)². As a polynomial in n the quadratic
coefficient simplifies to s times the original v-gain. -/
private theorem step_poly (h : Flat F X) (hb : b ∈ F.dom)
    (hp : Row m c p) (hv : Row u c v) {s : ℚ} (hs : 0 ≤ s) :
    ∃ A : ℝ, ∀ n : ℚ,
      F.cutDeg X (b + s • (p + n • v).sq) =
        F.cutDeg X (b + s • p.sq) + n*A +
          (n:ℝ)^2 * s * diff (F.cutDeg X) b v.sq := by
  let g a := diff (F.cutDeg X) a v.sq
  have hu := e.upward hp.sq.left
  have hb₁ := hu hb hs
  have k := e.along_gain pow h hp.sq.left hv.sq.width
  have ga : g (b+s • p.sq) = g b + s * diff g b p.sq := k.secant hu hb hb₁
  have qa : q (F.cutDeg X) (b+s • p.sq) (p.cross v) (p.cross v) =
      diff g b p.sq := by
    rw [e.cross_eq pow h hb₁ hp hv]
    change g _ - g _ = _
    have gb : g (b+(s+1) • p.sq) = g b + ((s+1 : ℚ):ℝ) * diff g b p.sq :=
      k.secant hu hb (hu hb (show 0 ≤ s+1 by positivity))
    rw [add_smul,one_smul,← add_assoc,Rat.cast_add,Rat.cast_one] at gb
    rw [gb,ga]
    ring

  refine ⟨s * (diff (F.cutDeg X) (b+s • p.sq) (p.cross v) + diff g b p.sq),fun n => ?_⟩
  have hw : b + s • (p + n • v).sq =
      (b + s • p.sq) + ((s*n) • p.cross v + (s*n^2) • v.sq) := by
    rw [QMat.sq_add,QMat.sq_rat_smul,QMat.cross_rat_smul,
      smul_add,smul_add,smul_smul,smul_smul]
    abel
  rw [hw, add_assoc (F.cutDeg X (b+s • p.sq))]
  rw [← sub_eq_iff_eq_add',← diff]
  have hm := e.cross hp hv
  have f := e.free pow h.lex
  rw [f.add_shift hb₁ ((shifts m u).smul_mem _ hm) (hv.sq.width.rat_smul _),
    f.smul hb₁ hv.sq.width, (e.quadratic pow h.lex).on_line hb₁ hm, qa]
  unfold g at ga ⊢
  rw [ga]
  push_cast
  ring


theorem mask_step (h : Flat F X) (hb : b ∈ F.dom) (hx : Step (m ∪ u) x) :
    d2 (F.cutDeg X) b x x = d2 (F.cutDeg X) b (x.onSet m) (x.onSet m) := by
  obtain ⟨c,p,v,s,hp,hv,hs,rfl⟩ := hx.split e.disjoint
  obtain ⟨A,hA⟩ := e.step_poly pow h hb hp hv hs.le
  obtain ⟨B,hB⟩ := e.step_poly pow h hb hp hv (add_nonneg hs.le hs.le)
  let w (n : ℚ) := s • (p + n • v).sq
  let C := d2 (F.cutDeg X) b (s • p.sq) (s • p.sq)
  have hd (n : ℚ) : d2 (F.cutDeg X) b (w n) (w n) = C + n * (B-2*A) := by
    simp only [w,C,d2,diff,add_assoc,← add_smul]
    rw [hB,hA,Rat.cast_add]
    ring
  have hz := slope_zero (B-2*A) C (fun n => (hd n) ▸
    e.deg_convex h hb ((hp.add_union (hv.smul n)).sq.smul hs.le))
  rw [HMat.onSet_rat_smul,HMat.onSet_sq,hp.cols_split hv e.disjoint]
  simpa [w,hz] using hd 1


theorem second (h : Flat F X) (hb : b ∈ F.dom) (hx : Step (m ∪ u) x) :
    d2 (F.cutDeg X) b x x =
      d2 (F.cutDeg X) (b.onSet m) (x.onSet m) (x.onSet m) := by
  have k := e.fibre_second pow h (e.mask hb) hx (sub_shift (e.onWidth hb))
  rw [add_sub_cancel] at k
  exact k.trans (e.mask_step pow h (e.mask hb) hx)

end Engine


/-- Discharge degree expansion from cut calculus. -/
public theorem expansionService [RuleService] : ExpansionService where
  expand h pow := by
    have e := h.engine
    exact {
      free := fun hX _ hy => (h.free pow hX).const hy
      quad := e.quadratic pow
      mono := fun hh _ hb _ hx => e.q_mono pow hh hb hx
      cross := fun hX _ hb _ _ _ hp hv => e.cross_eq pow hX hb hp hv
      second := fun hX _ hb _ hx => e.second pow hX hb hx
    }

end OAI.NumberTheory.BSD.RADCOM.C13.Conservation
