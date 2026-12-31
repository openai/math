module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Twin
public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Boost

/-!
# Slit-coordinate index and estimates (§20)
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox

open Filter Set Street _root_.Topology

namespace Engine

variable {K : Type} [Group K] [TopologicalSpace K] [MeasurableSpace K] [BorelSpace K]
    [IsTopologicalGroup K] [CompactSpace K] [SecondCountableTopology K] [T2Space K]
    {S : Site K} [HasRoll] (E : Engine S)
    {I ι : Type} [Fintype I] {U : UFrame ι} [U.CI] {V : ι → Tray K I}

/-- The one special input from an arithmetic presentation:
the prefix bound via mixed erosion. -/
structure ChartInput : Prop where
  standard : S.Standard
  high {F A Y : Light K} {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    s < S.toll A → t ≤ S.toll Y.back → A.Clears F Y → E.Fills F hs ht

/-- $k_f(s,t)$ of slit coordinates. Fixing the conditioned engine;
independent of the joint thinning. -/
def index (F : Light K) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :=
  sInf {c | 0 ≤ c ∧ E.Fills (F.boost c) hs ht}

variable {E} {F G : Light K} {s t : ℝ} {hs : 0 < s} {ht : 0 < t}

lemma shutter_mono (c : Catalog U V) {i j : I} (ne : i ≠ j) (h : S.On F G) :
    E.shutter c i j F ≤ E.shutter c i j G :=
  (E.catalogLab c).ker_le (fun h => absurd h ne) (fun h => absurd h ne) (by simpa)

lemma Fills.mono (hf : E.Fills F hs ht) (h : S.On F G) : E.Fills G hs ht :=
  top_unique (hf.ge.trans (shutter_mono _ (by decide) h _))

lemma Fills.back (hf : E.Fills F hs ht) : E.Fills F.back ht hs := by
  have e := E.pairLab.test_rev (i := false) (j := true) (F := F) (by simp)
  exact (E.full_catalog (((chartPool K).base 0).catalog Bool)
    (show true ≠ false by decide) _ (twin hs ht)).mp
      ((congrArg (fun m : E.pairLab.B.Mark => m.val (twin hs ht)) e.symm).trans hf)

lemma Fills.bound (h : E.Fills F hs ht) : s ≤ S.toll F := by
  let w := twin hs ht
  have b := E.pairLab.test_upper (i := false) (j := true) (F := F) (by simp) w
  rw [h, Frame.rk_top, S.cost_ne (by decide)] at b
  apply le_of_mul_le_mul_left _ (div_pos w.vol_pos hs)
  rw [div_mul_cancel₀ _ hs.ne']
  exact b

private lemma closed_from_right {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ d > c, E.Fills (F.boost d) hs ht) : E.Fills (F.boost c) hs ht := by
  let w := twin hs ht
  let x (b) := E.pairLab.test false true (F.boost b)
  apply eq_of_le_of_rk_ge le_top
  have tnd : Tendsto (fun ε => rk ((x c).ker w) + w.vol / w false * (ε * S.toll F))
      (𝓝[>] (0 : ℝ)) (𝓝 (rk ((x c).ker w))) := by
    simpa using
      (tendsto_const_nhds (x := rk ((x c).ker w))).add
        ((tendsto_nhdsWithin_of_tendsto_nhds
          (a := 0) (s := Ioi (0 : ℝ)) tendsto_id).mul_const (S.toll F) |>.const_mul (w.vol / w false))
  apply ge_of_tendsto tnd
  filter_upwards [eventually_mem_nhdsWithin] with ε he
  have he : 0 < ε := he
  have e : F.boost (c + ε) = F.boost c + F.boost ε := by
    ext
    rw [F.boost_apply (add_nonneg hc he.le),Light.add_apply,
      F.boost_apply hc,F.boost_apply he.le,add_mul]
  have p := h (c + ε) (lt_add_of_pos_right _ he)
  rw [e] at p
  have mp : ((x c * x ε).kerMark).val w = ⊤ := by
    rw [show (x c * x ε).kerMark = _ from (E.pairLab.test_add (by simp) (by simp)).symm]
    exact p
  rw [← mp]
  refine ((x c).rk_mul_ker_le (x ε) w).trans (add_le_add le_rfl ?_)
  simpa [S.cost_ne (show false ≠ true by decide), S.toll_boost _ he.le] using
    E.pairLab.test_upper (i := false) (j := true) (F := F.boost ε) (by simp) w

namespace ChartInput

variable (h : E.ChartInput) (hp : 0 < S.toll F)

include h hp

private lemma least (hs : 0 < s) (ht : 0 < t) :
    IsLeast {c | 0 ≤ c ∧ E.Fills (F.boost c) hs ht} (E.index F hs ht) := by
  let u := {c | 0 ≤ c ∧ E.Fills (F.boost c) hs ht}
  have ex : u.Nonempty := by
    obtain ⟨r,hr⟩ := exists_gt (S.toll F)⁻¹
    obtain ⟨C,hC,hc⟩ := h.standard.exists_clearance hp hr
    obtain ⟨A,Y,ha,hy,hf⟩ := hc s t hs ht
    have := (inv_pos.mpr hp).trans hr
    exact ⟨r*s + C*t, by positivity, h.high _ _ ha hy hf⟩
  have bd : 0 ∈ lowerBounds u := fun _ hx => hx.1
  have pos := le_csInf ex bd
  refine ⟨⟨pos,closed_from_right pos ?_⟩,isGLB_csInf ex ⟨0,bd⟩ |>.1⟩
  intro d hd
  obtain ⟨_,ha,lt⟩ := exists_lt_of_csInf_lt ex hd
  exact ha.2.mono (S.on_of_le (F.boost_mono lt.le))

/-- Attainment. -/
theorem threshold {c} (hc : 0 ≤ c) :
    E.Fills (F.boost c) hs ht ↔ E.index F hs ht ≤ c :=
  ⟨fun hf => (h.least hp hs ht).2 ⟨hc,hf⟩, fun hl =>
    (h.least hp hs ht).1.2.mono (S.on_of_le (F.boost_mono hl))⟩

theorem lower (hs : 0 < s) (ht : 0 < t) :
    max (s / S.toll F) (t / S.toll F.back) ≤ E.index F hs ht := by
  obtain ⟨p,f⟩ := (h.least hp hs ht).1
  rw [max_le_iff,div_le_iff₀ hp,div_le_iff₀ (h.standard.back_pos hp),
    ← S.toll_boost _ p, ← S.toll_boost _ p, ← Light.boost_back]
  exact ⟨f.bound,f.back.bound⟩

end ChartInput

/-- Constants uniform even in the engine. -/
theorem ceilings (h : S.Standard) (hp : 0 < S.toll F) {ε : ℝ} (he : 0 < ε) :
    ∃ C C' : ℝ, 0 < C ∧ 0 < C' ∧
      ∀ (E : Engine S), E.ChartInput → ∀ {s t : ℝ} (hs : 0 < s) (ht : 0 < t),
      E.index F hs ht ≤
        min ((1 + ε)*s / S.toll F + C*t) ((1 + ε)*t / S.toll F.back + C'*s) := by
  have bp := h.back_pos hp
  have p {x : ℝ} (h : 0 < x) : x⁻¹ < (1 + ε) / x :=
    (one_div _).symm.trans_lt (by gcongr; linarith)
  obtain ⟨C,hC,hc⟩ := h.exists_clearance hp (p hp)
  obtain ⟨D,hD,hd⟩ := h.exists_clearance bp (p bp)
  refine ⟨C,D,hC,hD,?_⟩
  intro E h s t hs ht
  apply le_min
  · obtain ⟨A,Y,ha,hy,hf⟩ := hc s t hs ht
    rw [mul_div_right_comm]
    exact (h.threshold hp (by positivity)).mp (h.high _ _ ha hy hf)
  · obtain ⟨A,Y,ha,hy,hf⟩ := hd t s ht hs
    rw [mul_div_right_comm]
    refine (h.threshold hp (by positivity)).mp ?_
    simpa [Light.boost_back] using (h.high ht hs ha hy hf).back

variable {i j : I} {T : (E.street U V).Action}

omit [T2Space K] in
lemma Play.repeat_test (p : E.Play i j F T) (n : ℕ) : E.Play i j (n • F) (T^n) := by
  induction n with
  | zero => rw [zero_smul,pow_zero]; exact .zero i j
  | succ n ih => rw [succ_nsmul,pow_succ]; exact ih.add p

/-- Nilpotence index, as a kernel certificate (same catalog conventions as
for the edge theorem). Any extension and even products, including reversals. -/
theorem ChartInput.nil_index (h : E.ChartInput) (hp : 0 < S.toll F) (c : Catalog U V)
    (ne : i ≠ j) (p : E.Play i j G T) (e : ∀ z ∈ S.D, G z = F z)
    (w : Shape I) (n : ℕ) :
    (T^n).ker w = ⊤ ↔ ⌈E.index F (w.pos i) (w.pos j)⌉₊ ≤ n := by
  have e' : (T^n).kerMark = E.shutter c i j (F.boost n) := by
    rw [(p.repeat_test n).kernel c]
    refine (E.catalogLab c).ker_congr (fun h => absurd h ne) (fun h => absurd h ne) ?_
    intro z hz
    simp [Light.boost_nat,e z hz]
  rw [← Action.kerMark_val,e',Nat.ceil_le, ← h.threshold hp (Nat.cast_nonneg n)]
  exact E.full_catalog c ne _ w

lemma index_congr (e : ∀ z ∈ S.D, G z = F z) :
    E.index G hs ht = E.index F hs ht := by
  unfold index
  congr 1
  ext c
  simp only [mem_ofPred_eq]
  refine and_congr_right fun _ => ⟨fun h => h.mono ?_,fun h => h.mono ?_⟩
  all_goals intro z hz; rw [Light.boost_apply',Light.boost_apply',e z hz]

/-- Invertibility certificate. -/
theorem Play.null_kernel (c : Catalog U V) (p : E.Play i j F T)
    (e : ∀ z ∈ S.D, F z = 0) (w : Shape I) :
    T.ker w = ⊥ := by
  have h : T.kerMark = (E.shutter c i j 0) := by
    rw [p.kernel c]
    exact (E.catalogLab c).ker_congr (by simpa using p.away) (by simp [Light.away_zero])
      (by simpa using e)
  rw [shutter,(E.catalogLab c).test_zero] at h
  rw [← Action.kerMark_val,h]
  rfl

end Engine

end OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox
