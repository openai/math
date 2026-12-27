module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Edges.Opp.Stage.Claims
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.CoreDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Good
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pulse
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.VoiceAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Sections
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Focus
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Exact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.CutGrade
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Frequency

/-!
# Specialization

Specialize the Stage to a good tape.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Filter Topology MeasureTheory

namespace BSD.P2.Edges.Opp

open H hiding Cut
open SharedCat

variable {A : Arith} [Shifts A] [H.Good A] (T : Tape A) [T.Good] (F : Level)
variable {a b : ℝ} {p : Profile} {z : TimeAxis}

variable (r : Nat.Primes)

def stage : Stage A where
  F := F
  T w := ⟨T.obj w⟩
  slot w p := T.kernel w p
  tri a b p := T.diag a b p
  rad {a b} h := @Drop.mk _ _ _ (T.radix r b a) (by exact T.mono_radix r h)
  Shift z x y := ∃ f, T.Orbit F (pr x) f ∧ y = du _ (f z)

omit [H.Good A] in
private theorem push_ker (h : b ≤ a) (hp : 0 ≤ p) :
    pushCut (T.radix r b a) (T.kernel b p) =
      T.kernel a p ⊓ pushCut (T.radix r b a) ⊤ := by
  rw [← T.pull_radix_kernel r h hp, inf_comm]
  unfold pullCut pushCut
  rw [Subobject.push_pull, Subobject.push_top]

instance : (stage T F r).Laws where
  dim_T a := by rw [dim_mass]; exact T.mass_obj a
  cod_slot a p hp := by rw [cod_pr]; exact T.size_kernel a hp
  slot_sup a p q hp hq := T.kernel_sup a hp hq
  free_tri a b p hp := free_pr.mpr (T.clear_diag a b hp)
  tri_sup a b p q hp hq := T.diag_sup a b hp hq
  cod_tri a b p hp := by rw [cod_pr,put_top]; exact T.size_diag a b hp
  swap_tri_lsc a b p hp := T.transpose_diag a b hp
  delete_lsc a b p f g hp hf hg := by
    rw [cod_pr,cod_pr]
    exact T.size_diag_inf_tensor_kernel a b hp hf hg
  rect_le_tri a b p f g hp hf hg h := T.diag_le_rect a b hp hf hg h
  tri_gen hp hpF _ h := T.le_diag_of_packets hp hpF h
  rad_refl a := Drop.ext (T.radix_self r a)
  rad_chain h g := Drop.ext (T.radix_comp r g h)
  pre_slot h _ hp := push_ker T r h hp
  shift_slot z a p hp := ⟨_,T.orbit_kernel a hp.nonneg hp.level,rfl⟩
  shift_free z U x hx := ⟨_,T.orbit_clear F (free_pr.mp hx),rfl⟩
  shift_sup := by
    rintro z U x x' y y' ⟨f,hf,rfl⟩ ⟨g,hg,rfl⟩
    exact ⟨_,hf.inf hg,rfl⟩
  shift_inf := by
    rintro z U x x' y y' ⟨f,hf,rfl⟩ ⟨g,hg,rfl⟩
    exact ⟨_,hf.sup hg,rfl⟩
  shift_plus := by
    rintro z U V x x' y y' ⟨f,hf,rfl⟩ ⟨g,hg,rfl⟩
    exact ⟨_,hf.tensor hg,rfl⟩
  shift_size := by
    rintro z U x x' ⟨f,hf,rfl⟩
    rw [size_pr,size_pr]
    exact congrArg _ (hf.size z)
  shift_cost := by
    rintro z U x x' ⟨f,hf,rfl⟩ hr
    obtain ⟨q,e⟩ := hf.degree hr z
    refine ⟨q,?_⟩
    rw [cost,cost,mul_neg]
    exact congrArg _ e
  shift_put := by
    rintro z U x x' y y' ⟨f,hf,rfl⟩ ⟨g,hg,rfl⟩ hy i d
    change betweenH (g z) (f z) _ - cutChi (g z) _ = _
    rw [(((T.translations _).translation _).optimize hg hf hy i d).1]
    rw [put,cutChi,cutChi,(hg.degree hy z).2,hg.size]
    ring
  shift_high := by
    rintro z U x x' ⟨f,hf,rfl⟩ d
    rw [high, high, ← mul_neg]
    exact ⟨_,hf.betweenGE (-d),rfl⟩

/-- The fixed slot cost bound via evaluation into a literal block. -/
private lemma via_eval (hp : T.Spoken p) (w : ℝ) (hw : p.mu ≤ w) :
    -cutDeg (T.kernel w p) ≤ w * p.nu + deg (T.slot 0 p) := by
  rw [hp.slot_degree,zero_mul,zero_add,← hp.slot_degree,← deg_face]
  have := hp.mono_toSlot w
  exact deg_le_of_mono (T.toSlot w p) ((hp.mass_face hw).trans (hp.mass_slot w).symm)

-- Unit-height arithmetic adapted from an earlier pulse bound.
private lemma zero_fee (B : FreqBox) (g : F.G) (h : B.h = 1) :
    deg (T.slot 0 (B.pulse F g)) ≤
      (1 + |T.rates (some F)|) * Real.exp B.y - (B.pulse F g).mu * (B.pulse F g).nu := by
  have hl := B.len_pos
  have hl' : B.len ≤ 1 := B.len_le.trans (by norm_num)
  have hF : (1 : ℝ) ≤ F.degree := by exact_mod_cast F.degree_pos
  have e : B.μ = B.len := by rw [FreqBox.μ,h,one_mul]
  have hm : (B.pulse F g).mu ≤ 1 := by
    rw [FreqBox.mu_pulse,e]
    exact (div_le_self hl.le hF).trans hl'
  have hn : (B.pulse F g).nu ≤ B.len * Real.exp B.y := by
    rw [FreqBox.nu_pulse,← e]
    exact (div_le_self B.ν_pos.le hF).trans B.ν_le_μ_mul_exp
  refine (T.deg_slot_pulse_le B F g 0).trans ?_
  rw [le_sub_iff_add_le',h,zero_add,mul_one,mul_comm _ (B.pulse F g).nu, ← mul_add]
  apply le_trans (mul_le_mul_of_nonneg_left
    (add_le_add hm (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)))
    (B.nu_pulse_pos F g).le)
  apply le_trans (mul_le_mul_of_nonneg_right hn (by positivity))
  field_simp
  exact add_le_add_left hl' _

instance : (stage T F r).Short where
  bound := by
    refine ⟨1 + |T.rates (some F)|, by positivity, fun B g h => ?_⟩
    have hp := T.spoken_pulse B F g
    filter_upwards [eventually_ge_atTop (B.pulse F g).mu] with w hw
    refine ⟨hp.rational _, (via_eval T hp w hw).trans ?_⟩
    rw [add_comm]
    exact add_le_add_left (zero_fee T F B g h) _

omit [H.Good A] in
private lemma dev_pulse (w : ℝ) (B : FreqBox) (g : F.G) (d : ℝ) :
    deviation (layer ⊥ ((stage T F r).slot w (B.pulse F g))) d =
      deviation (face (T.cut w (B.pole (.single F g)))) d := by
  rw [← T.kernel_pulse,deviation,deviation]
  let e := cutGradeTopIso (T.kernel w (B.pulse F g))
  exact congrArg₂ _ (H0_iso e _) (H1_iso e _)

lemma local_of_compare (h : (stage T F r).Compares) : (stage T F r).Local where
  compares := h
  focus N _ hw := by
    let g := F.res (1 : TimeAxis).g
    have eq n : (N.B n).pulse F g = N.pulse n := rfl
    simp only [← eq, dev_pulse]
    have lim := T.tendsto_deviation_face_single F g N.thin hw
    simp only [show (1 : TimeAxis).t = 0 from rfl,Real.exp_zero,one_mul,FreqBox.width_pole_single,
      ← FreqBox.mu_pulse _ _ g,eq,N.mass] at lim
    exact lim

end BSD.P2.Edges.Opp

end OAI.NumberTheory.BirchSwinnertonDyer
