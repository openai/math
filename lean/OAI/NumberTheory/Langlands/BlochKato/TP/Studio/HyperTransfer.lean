module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.HyperRaw
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Widths
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Wind

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Filter Scale

open scoped ENNReal

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
variable {E : ℕ → Point} {s : ℕ → ℝ≥0∞} {κ : ℕ → Cardinal.{0}}
variable {P : Packets K} {b : ℕ → ℝ} {T : Point.Transfer E uf.ultra s κ}

open scoped Slices
variable {I : ℕ → Type}

local notation "t" => P.hbar I b
local notation "t'" => P.bar b


lemma hbar_arms {x y : HS I K} (h : (t).Arms x y) :
    ∀ᶠ n in uf.f, ∀ i, (t').Arms (reps x n i) (reps y n i) := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := h
  rw [Packets.hbar_mem_null] at h₃ h₄
  change x.Apart y at h₅
  ultra [h₁,h₂,h₃,h₄,h₅] with n h₁ h₂ h₃ h₄ h₅ i
  exact ⟨h₁ i,h₂ i,h₃ i,h₄ i,h₅ i⟩

namespace Raw

variable (U : Raw P b T)

lemma touch {a c : HD I K} {a' c' : RowSeq I (Paint K)}
    (ha : Draw a a') (hc : Draw c c')
    (h : ∀ᶠ n in uf.f, ∀ i, (t').Touch (U.X n) (a' n i) (c' n i)) :
    (t).Touch U.w a c := by
  intro d hd
  rw [U.w_eq ((draw d).add ha), U.w_eq ((draw d).add hc)]
  unfold take
  rw [← T.lane_inf]
  refine T.lane_mono ?_
  ultra [hd,h] with n hd h i
  exact h i _ (hd i)

variable {U}

lemma OK.w_source (h : U.OK) : (t).Source U.w where
  ok := P.hbar_ok (fun i => (h.pos i).le)
  mono {d} hd {e} he l := by
    change (t).High d at hd
    change (t).High e at he
    refine T.lane_mono ?_
    ultra [hd,he,l] with n hd he l i
    exact (h.source n).mono (hd i) (he i) (l i)
  unary j {x y} hx hy e := by
    refine U.touch ((draw x).mark j) ((draw y).mark j) ?_
    ultra [hx,hy,e] with n hx hy e i
    exact (h.source n).unary j (hx i) (hy i) (e i)
  arms r {x y} xy :=
    U.touch ((draw x).stitch r) ((draw y).stitch r)
      ((hbar_arms xy).mono fun n k i => (h.source n).arms r (k i))
  cross r {x y} hx hy hy' := by
    refine U.touch ((draw x).mark _) ((draw y).stitch _) ?_
    rw [Packets.hbar_mem_null] at hy'
    ultra [hx,hy,hy'] with n hx hy hy' i
    exact (h.source n).cross r (hx i) (hy i) (hy' i)
  zero j d hd hw := by
    rw [Packets.hbar_bed] at hw
    rw [← T.lane_bot]
    refine T.lane_congr ?_
    ultra [hd,hw] with n hd hw i
    exact (h.source n).zero j _ (hd i) (hw i)
  crt j {x y} hx hy e d hd := by
    have k := (draw d).add ((draw x).mark j)
    rw [Bar.Cover, U.w_eq (k.add ((draw y).mark j)), U.w_eq k,
      U.w_eq ((draw d).add ((draw y).mark j))]
    unfold take
    rw [← T.lane_sup]
    refine T.lane_mono ?_
    ultra [hx,hy,e,hd] with n hx hy e hd i
    exact (h.source n).crt j (hx i) (hy i) (e i) _ (hd i)

lemma OK.sat_w_eq (h : U.OK) :
    ∀ (d : HD I K) (f : RowSeq I (Paint K)), Draw d f →
      (t).sat U.w d = U.take (fun n i => (t').sat (U.X n) (f n i)) := by
  have s := (h.w_source (I := I)).toSeed
  apply s.ok.induct
  · intro d hd f k
    rw [s.sat_eq hd, U.w_eq k]
    exact T.lane_congr (((k.high P b).mp hd).mono fun n e i =>
      ((h.source n).toSeed.sat_eq (e i)).symm)
  · intro d j x y hx hy e ihx ihy f k
    rw [s.sat_mark j hx hy e d, ihx _ (k.add ((draw x).mark j)), ihy _ (k.add ((draw y).mark j))]
    unfold take
    rw [← T.lane_inf]
    refine T.lane_congr ?_
    ultra [hx,hy,e] with n hx hy e i
    exact ((h.source n).toSeed.sat_mark j (hx i) (hy i) (e i) _).symm
  · intro d r p q x y pq hx xp hy yq ihx ihy f k
    rw [s.sat_stitch r pq hx xp hy yq d,
      ihx _ (k.add ((draw x).stitch r)), ihy _ (k.add ((draw y).stitch r))]
    unfold take
    rw [← T.lane_inf]
    refine T.lane_congr ?_
    ultra [hbar_arms pq,hx,xp,hy,yq] with n pq hx xp hy yq i
    exact ((h.source n).toSeed.sat_stitch r (pq i) (hx i) (xp i) (hy i) (yq i) _).symm

lemma OK.sat_w (h : U.OK) (d : HD I K) :
    (t).sat U.w d = U.take (fun n i => (t').sat (U.X n) (reps d n i)) :=
  h.sat_w_eq d _ (draw d)

lemma OK.meet (h : U.OK) {a c : HD I K}
    (ha : ∀ᶠ n in uf.f, ∀ i, Bar.Meet ((t').sat (U.X n)) (reps a n i) (reps c n i)) :
    Bar.Meet ((t).sat U.w) a c := by
  intro d
  rw [h.sat_w_eq _ _ ((draw d).add (draw a)), h.sat_w_eq _ _ ((draw d).add (draw c)),
    h.sat_w d]
  unfold take
  rw [← T.lane_inf]
  exact T.lane_mono (ha.mono fun n e i => e i _)

end Raw

lemma Draw.le_w (P : Packets K) (b : ℕ → ℝ) {d : HD I K} {f : RowSeq I (Paint K)}
    (h : Draw d f) {v : ℕ →₀ HB I} {g} (k : Draw v g) :
    (∀ j, v j ≤ (P.hbed I b).w d j) ↔
      ∀ᶠ n in uf.f, ∀ i j, g n i j ≤ (P.bed b).w (f n i) j := by
  refine (forall_congr' fun j => (k.get j).le (h.w P b j)).trans
    (uniform_ae (v.support ∪ ((P.hbed I b).shift d).support) (fun j => 0 ≤ b j) ?_)
  filter_upwards [k.support, (h.shift P b).support] with n kn hn i j hj
  simp only [Finset.mem_union, not_or] at hj
  rw [Finsupp.notMem_support_iff.mp (fun e => hj.1 (kn i e)),
    Bed.w, Finsupp.notMem_support_iff.mp (fun e => hj.2 (hn i e)), add_zero]
  exact Iff.rfl

namespace Raw

variable {U : Raw P b T}

lemma OK.hit (h : U.OK) {x y z : HD I K} {v : ℕ →₀ HB I}
    (ha : ∀ᶠ n in uf.f, ∀ i,
      (t').Hit (U.X n) (reps x n i) (reps y n i) (reps z n i) (reps v n i)) :
    (t).Hit U.w x y z v := by
  intro d hd l
  have k := (draw d).add (draw z)
  rw [h.sat_w_eq _ _ (k.sub (draw x)), h.sat_w_eq _ _ (k.sub (draw y))]
  unfold take
  rw [← T.lane_sup]
  refine T.lane_mono ?_
  filter_upwards [ha, ((draw d).high P b).mp hd, ((draw d).le_w P b (draw v)).mp l]
    with n hn hd hl i
  exact hn i _ (hd i) (hl i)

lemma OK.seal (h : U.OK) {x y z : HD I K} (v : ℕ →₀ HB I)
    (ha : ∀ᶠ n in uf.f, ∀ i c, reps z n i ≤ c → (t').Null c →
      (t').Hit (U.X n) (reps x n i) (reps y n i) c (reps v n i)) :
    (t).Seal U.w x y z := by
  refine ⟨v,fun c l hc => h.hit ?_⟩
  ultra [ha,l,hc] with n ha l hc i
  exact ha i _ (l i) (hc i)

end Raw
end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
