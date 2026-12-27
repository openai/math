module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Germ.Impl.Drift
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.ArcCat.Recurrence
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.ArcCat.Model
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.ArcCat.Charts
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.ArcCat.SmallBound


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Germ.Impl

open _root_.CategoryTheory CategoryTheory Filter Real
open Vol Vol.Ban Probe
open scoped ENNReal Topology

variable {S : Probe} [S.Saturated] {X Y : Ban ℂ S}

open TopologicalSpace Metric Potential MeasureTheory ArcCat

open Jensen Jensen.JImpl

abbrev inside (c : ℂ) (a : ℝ) : Opens ℂ := ⟨ball c a,isOpen_ball⟩

variable {c : ℂ} {a : ℝ}

lemma normalized_lt (ha : 0 < a) {z : ℂ} (hz : z ∈ inside c a) : ‖(z-c)/a‖ < 1 := by
  rw [norm_div,Complex.norm_real,norm_of_nonneg ha.le,div_lt_one ha,← dist_eq_norm]
  exact hz

/-- A single disk expansion with recurrence (even lacking the
marker, and on any source ball) gives nuclear arc on the whole interior. -/
lemma thin_inside (c : ℂ) (ha : 0 < a) (b : Series X Y) (hb : Thin b) :
    ∃ f : of (U := inside c a) X ⟶ of Y,
      NColumn f ∧
      Set.EqOn (value f) (fun z => ∑' k, ((z-c)/a)^k • b k) (inside c a) ∧
      incline (f.raw ⟨c,mem_ball_self ha⟩) a = b := by
  have hw : Warm (fun z => ∑' k, ((z-c)/a)^k • b k) (inside c a) := by
    obtain ⟨q,hq,hb⟩ := hb.exists_col
    conv => lhs; rw [← hb]
    intro z hz
    refine ⟨q, ⟨fun w => (w-c)/a, by fun_prop (disch := exact_mod_cast ha.ne'),
      normalized_lt ha hz,?_⟩,hq⟩
    filter_upwards [(inside c a).isOpen.mem_nhds hz] with w hw
    exact (hasSum_pre_boxEval _ (normalized_lt ha hw)).tsum_eq
  obtain ⟨f,hf,hv⟩ := hw.exists_arc
  refine ⟨f,hf,hv,?_⟩
  let D : Disk := ⟨c,a/2,by positivity⟩
  have hi : D.set ⊆ inside c a := closedBall_subset_ball (half_lt_self ha)
  have ht : Thin ((expands D hi).map f) := by
    obtain ⟨W,g,hg,-,hm⟩ := hf.smallBound D hi
    exact ⟨W,asIso g,PV.Marked.recurs hm⟩
  have h2 : ‖(1/2 : ℂ)‖ ≤ 1 := by norm_num
  have h : (expands D hi).map f = fun k => (1/2 : ℂ)^k • b k := by
    have hq := hb.scale h2
    refine ht.ext hq fun z hz => ⟨_, hf.column.hasSum_value D hi hz.le,?_⟩
    have hw : (D.c + D.r*z-c)/a = z*(1/2) := by
      have h : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
      dsimp [D]; push_cast; field_simp; ring
    rw [hv (hi (mem_disk D hz.le))]
    simp only [hw]
    simp_rw [mul_pow, mul_smul]
    exact (hq.scale hz.le).summable.hasSum
  refine Formal.ext fun k => ?_
  have he := congrFun h k
  rw [expands_apply] at he
  rw [incline]
  apply (smul_right_injective _ (by norm_num : (1/2 : ℂ)^k ≠ 0))
  beta_reduce
  rw [← he,smul_smul,← mul_pow]
  simp [D,div_eq_mul_inv,mul_comm]

section

variable {U : Opens ℂ} {A : ArcCat U S} {f : A ⟶ A} {d : ℂ → EReal}

/-- Subharmonicity of log-det on an open. -/
lemma nuclear_sh (hf : NColumn (f - 𝟙 _))
    (hv : ∀ z (hz : z ∈ U), Det.D ((eval z hz).map f) = d z) :
    Potential.Local.SH d U := by
  have e (z) (hz : z ∈ U) : Det.D (value f z) = d z := by rw [value_mem _ hz,hv]
  refine ⟨U.isOpen, fun hz => (e _ hz).symm.trans_ne (Det.D_ne_top _),
    fun {z} hz b hb => ?_, fun {z r} hz hr hi =>
      (Local.disk hf hv ⟨z,r,hr.le⟩ hi hr hz).1⟩
  filter_upwards [U.isOpen.mem_nhds hz,
    Local.uscAt hf hz b (by simpa only [e _ hz])] with w hw hwb
  rwa [← e w hw]

end

variable {r : ℕ} {b : Series X X} {d : ℂ → EReal} {e : Y ⟶ X} [IsIso e]

theorem edge_frame (he : ocost e 0 = 0)
    (hb : Mark r (X := Y) (Y := X) (fun k => e ≫ b k))
    (ha : 0 < a)
    (hv : ∀ z : ℂ, ‖z‖ ≤ 1 → Det.D (pivotValue b z) = d (c + a*z))
    (hc : d c ≠ ⊥) :
    ∃ s : Series X X, ∃ h : Frame d c s a, h.U = inside c a ∧ incline s a = 𝟙 _ + b := by
  obtain ⟨g,hg,lg,hraw⟩ := thin_inside c ha b ⟨_,asIso e,hb.marked.recurs⟩
  let f := 𝟙 _ + g
  have hf : NColumn (f - 𝟙 _) := by simpa [f]
  have logs (z : ℂ) (hz : z ∈ inside c a) : Det.D ((eval z hz).map f) = d z := by
    have eq : c + a * ((z-c)/a) = z := by rw [mul_div_cancel₀] <;> simp [ha.ne']
    rw [Functor.map_add,CategoryTheory.Functor.map_id,← value_mem,lg hz]
    exact (hv _ (normalized_lt ha hz).le).trans (congrArg d eq)
  have proper := (nuclear_sh hf logs).proper (convex_ball c a).isPreconnected
    ⟨c,mem_ball_self ha,hc⟩
  obtain ⟨w,hw⟩ := proper.exists_riesz
  let s := f.raw ⟨c,mem_ball_self ha⟩
  have eq : incline s a = 𝟙 _ + b := by
    rw [← hraw]
    refine Formal.ext fun k => ?_
    cases k <;> simp [s,f,incline,Formal.id_apply]
  refine ⟨s, ⟨ha,hc,?_,inside c a,le_rfl,w,f,⟨hf,hw,logs⟩,rfl⟩,rfl,eq⟩
  rw [eq]
  exact ⟨_,(disk_identity b e he hb).formula ha hv hc⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Germ.Impl
