module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Level.Discrim
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Period
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Chebotarev

/-!
# Moving frequency windows

For a given precision, lower width, range, and ambient Galois level,
a sufficiently high destination zone permits Frobenius jumps to
there from the source range, with enough total duration. This is
a compactness version of `P1.chebotarev_mul`.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Prepare
open Filter Real Finset
open scoped Classical Topology

variable {F : Level} {U : Set Nat.Primes} {ε : ℝ}

/-- Availability for all buckets and windows, using a finite set B
of primes. -/
@[expose] public def Wind (F : Level) (U : Set Nat.Primes) (ε m R Z : ℝ)
    (B : Finset Nat.Primes) :=
  ∀ (x l r : ℝ), |x| ≤ R → -1 ≤ l → r ≤ 1 → m ≤ r-l →
    ∀ C : Finset F.G,
      let target := (C.card / (Fintype.card F.G : ℝ)) * (exp r-exp l) * exp (Z-x)
      ∃ T : Finset (FPlace F),
        (∀ v ∈ T, v.p ∈ B ∧ v.p ∈ U ∧ F.Unram v.p ∧ v.frobOver ℚ ∈ C ∧
          x + logPeriod v.p - Z ∈ Set.Ioc l r) ∧
        |(∑ v ∈ T, F.mass (.finite v) * logPeriod v.p) - target| ≤ ε * target

def piece (F : Level) (t : ℝ) := (exp t - 1) / F.degree

lemma one_width (hU : U ∈ cofinite) (g : F.G) {t : ℝ} (ht : 0 < t) :
    ∃ T : ℝ → Finset (FPlace F),
      (∀ z, ∀ v ∈ T z, v.p ∈ U ∧ F.Unram v.p ∧ v.frobOver ℚ = g ∧
        logPeriod v.p ∈ Set.Ioo z (t + z)) ∧
      Tendsto (fun z ↦ (∑ v ∈ T z, F.mass (.finite v) * logPeriod v.p) / exp z)
        atTop (𝓝 (piece F t)) := by
  let S := U ∩ {p | F.Unram p}
  let V z := {v : FPlace F | v.p ∈ S ∧ v.frobOver ℚ = g ∧
    (v.p : ℝ) ∈ Set.Ioo (1*exp z) (exp t * exp z)}
  have ok z v (hv : v ∈ V z) : v.p ∈ U ∧ F.Unram v.p ∧ v.frobOver ℚ = g ∧
      logPeriod v.p ∈ Set.Ioo z (t+z) := by
    obtain ⟨⟨hU,hF⟩,e,a,b⟩ := hv
    have hp : (0:ℝ) < v.p := by exact_mod_cast v.p.prop.pos
    refine ⟨hU,hF,e,?_,?_⟩
    · rw [← exp_lt_exp,logPeriod,exp_log hp]
      simpa using a
    · rw [← exp_lt_exp,logPeriod,exp_log hp,exp_add]
      exact b
  have fin z : (V z).Finite := (P1.finite_place_log_le F (t+z)).subset
    (fun v hv ↦ (ok z v hv).2.2.2.2.le)

  refine ⟨fun z ↦ (fin z).toFinset,fun z v hv ↦ ok z v ((fin z).mem_toFinset.mp hv),?_⟩
  have a := P1.chebotarev_mul (show S ∈ cofinite from inter_mem hU F.eventually_unram) g
    zero_lt_one (one_le_exp_iff.mpr ht.le)
  refine (a.comp tendsto_exp_atTop).congr fun z ↦ ?_
  simp only [Function.comp_apply]
  rw [tsum_eq_sum (s := (fin z).toFinset)]
  · exact congrArg (·/exp z) (sum_congr rfl fun v hv ↦
      Set.indicator_of_mem ((fin z).mem_toFinset.mp hv) _)
  · exact fun v hv ↦ Set.indicator_of_notMem (mt (fin z).mem_toFinset.mpr hv) _

def Window (U : Set Nat.Primes) (ε : ℝ) (g : F.G) (z t : ℝ) :=
  ∃ T : Finset (FPlace F),
    (∀ v ∈ T, v.p ∈ U ∧ F.Unram v.p ∧ v.frobOver ℚ = g ∧
      logPeriod v.p ∈ Set.Ioo z (t+z)) ∧
    |(∑ v ∈ T, F.mass (.finite v) * logPeriod v.p) - piece F t * exp z| ≤
      ε * (piece F t * exp z)

lemma widths (hU : U ∈ cofinite) (he : 0 < ε) {m : ℝ} (hm : 0 < m) :
    ∀ᶠ z in atTop, ∀ g : F.G, ∀ t ∈ Set.Icc m 2, Window U ε g z t := by
  refine eventually_all.mpr fun g ↦ isCompact_Icc.induction_on
    (p := fun K ↦ ∀ᶠ z in atTop, ∀ t ∈ K, Window U ε g z t) (by simp) ?_ ?_ ?_
  · exact fun _ _ sub h ↦ h.mono fun _ hz t ht ↦ hz t (sub ht)
  · exact fun _ _ h k ↦ (h.and k).mono fun _ hz t ht ↦ Or.elim ht (hz.1 t) (hz.2 t)
  intro x hx
  suffices a : ∀ᶠ p in (atTop : Filter ℝ) ×ˢ 𝓝 x, Window U ε g p.1 p.2 by
    obtain ⟨_,hz,pt,ht,h⟩ := eventually_prod_iff.mp a
    exact ⟨{t | pt t},mem_nhdsWithin_of_mem_nhds ht,hz.mono fun _ h₁ _ h₂ ↦ h h₁ h₂⟩
  have pos := hm.trans_le hx.1
  have px : 0 < piece F x := div_pos (sub_pos.mpr (one_lt_exp_iff.mpr pos))
    (Nat.cast_pos.mpr F.degree_pos)
  have ct : Tendsto (piece F) (𝓝 x) (𝓝 (piece F x)) := by unfold piece; exact
    (((continuous_exp.sub continuous_const).div_const _).tendsto x)
  have choose : ∀ᶠ w in 𝓝[<] x, 0 < w ∧ w < x ∧ |piece F w - piece F x| < ε * piece F x :=
    ((eventually_gt_nhds pos).filter_mono nhdsWithin_le_nhds).and
      (eventually_mem_nhdsWithin.and (((ct.sub_const _).abs.eventually (eventually_lt_nhds
        (by simpa using mul_pos he px))).filter_mono nhdsWithin_le_nhds))
  obtain ⟨w,wp,wx,small⟩ := choose.exists
  obtain ⟨T,ok,lim⟩ := one_width hU g wp
  filter_upwards [tendsto_snd.eventually (eventually_ge_nhds wx),
    ((lim.comp tendsto_fst).sub (ct.comp tendsto_snd)).abs.eventually_lt
      ((ct.comp tendsto_snd).const_mul ε) small] with p hp sum
  refine ⟨T p.1,fun v hv ↦ ?_,?_⟩
  · obtain ⟨a,b,c,d,e⟩ := ok p.1 v hv
    exact ⟨a,b,c,d,e.trans_le (by gcongr)⟩
  · rw [← mul_assoc,← div_le_iff₀ (exp_pos p.1),← abs_of_pos (exp_pos p.1),
      ← abs_div, abs_of_pos (exp_pos p.1), sub_div,mul_div_cancel_right₀ _ (exp_pos _).ne']
    exact sum.le

public theorem windy (F : Level) (hU : U ∈ cofinite) (he : 0 < ε) {m : ℝ} (hm : 0 < m) (R : ℝ) :
    ∀ᶠ Z in atTop, ∃ B, Wind F U ε m R Z B := by
  obtain ⟨a,ha⟩ := eventually_atTop.mp (widths (F := F) hU he hm)
  filter_upwards [eventually_ge_atTop (a+R+1)] with Z hZ
  have bd := P1.finite_place_log_le F (Z+R+1)
  refine ⟨bd.toFinset.image FPlace.p,fun x l r hx hl hr len C ↦ ?_⟩
  let z := Z-x+l
  have hz : a ≤ z := by unfold z; linarith only [hl,(abs_le.mp hx).2,hZ]
  choose T ok sum using fun g ↦ ha z hz g (r-l) ⟨len,by linarith only [hl,hr]⟩
  intro target
  refine ⟨C.biUnion T,fun v hv ↦ ?_,?_⟩
  · obtain ⟨g,hg,hv⟩ := mem_biUnion.mp hv
    obtain ⟨u,n,e,lo,hi⟩ := ok g v hv
    unfold z at lo hi
    have mem : logPeriod v.p ≤ Z+R+1 := by linarith only [hr,(abs_le.mp hx).1,hi]
    exact ⟨mem_image_of_mem _ (bd.mem_toFinset.mpr mem),u,n,e.symm ▸ hg,
      by linarith only [lo],by linarith only [hi]⟩
  · have disj : (C : Set F.G).PairwiseDisjoint T := fun g _ h _ ne ↦ disjoint_left.mpr
      fun v hg hh ↦ ne ((ok g v hg).2.2.1.symm.trans (ok h v hh).2.2.1)
    have eq : target = ∑ _ ∈ C, piece F (r-l) * exp z := by
      unfold z target piece
      rw [← Nat.card_eq_fintype_card,F.card_G,sum_const,nsmul_eq_mul,exp_sub r,exp_add]
      field_simp
    rw [sum_biUnion disj,eq,mul_sum, ← sum_sub_distrib]
    exact (abs_sum_le_sum_abs ..).trans (sum_le_sum fun _ _ ↦ sum _)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Prepare
