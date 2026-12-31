module

public import OAI.ArithmeticGeometry.Langlands.Pack.Height
public import OAI.ArithmeticGeometry.Langlands.Pack.Peak
import OAI.ArithmeticGeometry.Langlands.Pack.NF.Frame.NumberThin
import OAI.Analysis.Langlands.Growth.Tactic

/-!
# Height growth in a number field

Band robustness gives polynomial growth. Chain transfer improves
to a linear recurrence up to a cutoff ratio.
-/

noncomputable section
namespace OAI.ArithmeticGeometry.Langlands.Pack.NF
open scoped _root_.OAI.Analysis.Langlands
open Analysis.Langlands NumberTheory.Langlands
open Filter

variable {K E : Type} [NontriviallyNormedField K] [Field E] [NumberField E]

@[expose] public section

def Realizes (f : E →+* K) (s : Seq K) (t : Seq E) : Prop :=
  ∀ p j, 0 < j → f (t p j) = s p j

/-- Peak with time baseline. -/
def B (t : Seq E) (T : ℝ) :=
  max T (peak (fun p j ↦ htE (t p j)) T)

theorem B_time (t : Seq E) (T : ℝ) : T ≤ B t T := le_max_left ..

theorem B_one (t : Seq E) (T : ℝ) : 1 ≤ B t T :=
  (peak_one ..).trans (le_max_right ..)

theorem B_mono (t : Seq E) : Monotone (B t) :=
  fun _ _ h ↦ max_le_max h (peak_mono _ h)

theorem B_ge (t : Seq E) {T p j} (h : InRange T p j) : htE (t p j) ≤ B t T :=
  (le_peak (fun p j ↦ htE (t p j)) h).trans (le_max_right ..)

/-- Recurrence for sharp growth. -/
def Rule (B : ℝ → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ T in atTop, B T ≤ C * (B (cutoff T) * T / cutoff T)

end

variable {f : E →+* K} {s : Seq K} {t : Seq E}

theorem twist_high {p j T} (h : InRange T p j) (d : ℤ) :
    htE (twisted d t p j) ≤ |(d : ℝ)| * T + htE (t p j) := by
  rw [tw_eq,← Rat.smul_def]
  apply (htE_smul ..).trans
  exact add_le_add ((factor_bound ..).trans
    (mul_le_mul_of_nonneg_left h.2 (abs_nonneg _))) le_rfl

theorem twist_low {p j T} (h : InRange T p j) (d : ℤ) :
    htE (t p j) ≤ |(d : ℝ)| * T + htE (twisted d t p j) := by
  have eq : twisted (-d) (twisted d t) p j = t p j := by
    have ne : ((p:ℕ) : E) ≠ 0 := by exact_mod_cast p.prop.pos.ne'
    unfold twisted
    rw [zpow_neg, inv_mul_cancel_left₀ (zpow_ne_zero _ (pow_ne_zero _ ne))]
  simpa only [eq,Int.cast_neg,abs_neg] using twist_high (t := twisted d t) h (-d)

omit [NumberField E] in
theorem realized (r : Realizes f s t) (d : ℤ) {p j} (jp : 0 < j) :
    f (twisted d t p j) = twisted d s p j := by
  unfold twisted
  rw [map_mul,map_zpow₀,map_pow,map_natCast,r p j jp]

variable {I : Type} {U : UFrame I} {T : I → ℝ}


def fee (r D : ℝ) (d : ℤ) (R H : ℝ) : ℝ :=
  let V := |(d : ℝ)| * R + H
  max D (r*(12 + V + r*V))

def loss (D : ℝ) (d : ℤ) (T c : ℝ) : ℝ :=
  |(d : ℝ)| * T + (c + D)

structure Checks (d : ℤ) (s : Seq K) (t : Seq E) (T : ℝ) (b : Box K) (r D : ℝ) : Prop where
  err : b.err ≤ D
  near {R p j H} : InRange R p j → htE (t p j) ≤ H →
    Near b (fee r D d R H) (twisted d s p j)
  thin {p j c} : InRange T p j → Thin b c (twisted d s p j) →
    htE (t p j) ≤ loss D d T c

variable [Ground K] [CharZero K]

theorem boxes (r : Realizes f s t) (d : ℤ) (ht : Huge (U.cls T))
    (gap : U.cls T ≺ₙ U.cls (fun i ↦ B t (T i))) :
    ∃ (b : I → Box K) (D : ℝ),
      Ready U T b ∧
      U.cls (fun i ↦ (b i).m) ≼ₙ U.cls (fun i ↦ B t (T i)) ∧
      U.cls (fun i ↦ B t (T i)) ≼ₙ U.cls (fun i ↦ (b i).m) ∧
      ∀ i, Checks d s t (T i) (b i) (rank E) D := by
  obtain ⟨C,h⟩ := overhead f
  let L i := rank E * (|(d : ℝ)|+1) * B t (T i)
  let a i := h.frame (L i)
  let b i := (a i).box
  let D := max (err E C) (rank E * (4*C) + C + 3)
  have rp : (0:ℝ) < rank E := one_pos.trans_le (rank_one E)
  have lp i : 0 ≤ L i := mul_nonneg (by positivity) (zero_le_one.trans (B_one ..))
  have sz : ∀ᶠ i in U.f, (b i).m = rank E * (L i + 4*C) := by
    exact Eventually.of_forall (fun _ ↦ rfl)
  have er : ∀ᶠ i in U.f, (b i).err = err E C := Eventually.of_forall (fun _ ↦ rfl)
  have bp : ∀ᶠ i in U.f, 1 ≤ B t (T i) := Eventually.of_forall (fun _ ↦ B_one ..)
  have up : U.cls (fun i ↦ (b i).m) ≼ₙ U.cls (fun i ↦ B t (T i)) := by
    growth [bp,sz]
  have lo : U.cls (fun i ↦ B t (T i)) ≼ₙ U.cls (fun i ↦ (b i).m) := by
    growth [bp,sz,h.one,rp]
  refine ⟨b,D,⟨ht,Eventually.of_forall (fun i ↦ (a i).valid (lp i)),
    by growth [gap,lo], by growth [er,gap,lo,ht]⟩,up,lo,fun i ↦ ?_⟩
  constructor
  · exact le_max_left ..
  · intro R p j H hj le
    rw [← realized r d hj.1]
    apply (a i).small_box (lp i)
    have htw := (twist_high hj d).trans (add_le_add le_rfl le)
    apply le_trans _ (le_max_right ..)
    gcongr
  · intro p j c hj test
    rw [← realized r d hj.1] at test
    apply (twist_low hj d).trans
    refine add_le_add le_rfl (((a i).thin_box ?_ test).trans (add_le_add le_rfl (le_max_right ..)))
    rw [show L i = rank E * ((|(d : ℝ)|+1) * B t (T i)) from mul_assoc ..]
    apply mul_le_mul_of_nonneg_left _ rp.le
    apply (twist_high hj d).trans
    rw [add_mul,one_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (B_time ..) (abs_nonneg _)) (B_ge t hj)

variable {d : ℤ}

/-- Robustness: if B dominates baseline T, no low-height bound
outside small band exceptions. -/
theorem no_low (r : Realizes f s t) (tr : Transfer (twisted d s))
    (ht : Huge (U.cls T)) (gap : U.cls T ≺ₙ U.cls (fun i ↦ B t (T i)))
    (exc : I → Finset Nat.Primes) (H : I → ℝ)
    (tiny : U.cls (fun i ↦ mass (exc i)) ≺ₙ U.cls T)
    (low : U.cls H ≺ₙ U.cls (fun i ↦ B t (T i)))
    (band : ∀ᶠ i in U.f, ∀ p ∈ source (T i), p ∉ exc i → htE (t p 1) ≤ H i) :
    False := by
  obtain ⟨b,D,ready,up,lo,chk⟩ := boxes r d ht gap
  have src : OnBand U T b (twisted d s) Near := by
    refine ⟨exc,fun i ↦ fee (rank E) D d (3*T i/4) (H i),tiny,?_,?_⟩
    · growth unfold [fee] [ht,gap,lo,low]
    · filter_upwards [band] with i hb
      exact fun p hp good ↦ (chk i).near (source_range hp) (hb p hp good)
  have bp : ∀ᶠ i in U.f, 1 ≤ B t (T i) := Eventually.of_forall (fun _ ↦ B_one ..)
  have high : ∀ᶠ i in U.f, max (T i) 1 < B t (T i) := by growth [bp,gap,ht]
  have exists_max : ∀ᶠ i in U.f,
      ∃ p j, InRange (T i) p j ∧ htE (t p j) = B t (T i) := by
    filter_upwards [high] with i hi
    unfold B at *
    rcases lt_max_iff.mp hi with g|g
    · exact ((le_max_left ..).not_gt g).elim
    · rw [max_eq_right (le_trans (le_max_left ..) g.le)]
      exact peak_max _ ((le_max_right ..).trans_lt g)
  obtain ⟨p,hp⟩ := witness exists_max
  obtain ⟨j,hj⟩ := witness hp
  obtain ⟨c,small,thin⟩ := tr _ _ _ _ ready src p j (hj.mono fun _ h ↦ h.1)
  have lt : ∀ᶠ i in U.f, loss D d (T i) (c i) < B t (T i) := by
    growth unfold [loss] [bp,ht,gap,up,small]
  obtain ⟨i,less,⟨mem,eq⟩,th⟩ := (lt.and (hj.and thin)).exists
  exact less.not_ge (eq.ge.trans ((chk i).thin mem th))

public theorem Realizes.doubles (r : Realizes f s t) (tr : Transfer (twisted d s)) :
    Doubles (B t) := by
  refine ⟨B_mono _,B_one _,?_⟩
  apply uniform_factor (Eventually.of_forall (fun T ↦ one_pos.trans_le (B_one t (3*T/4))))
  intro I U T ht low
  have bp : ∀ᶠ i in U.f, 3*T i/4 ≤ B t (3*T i/4) := Eventually.of_forall (fun _ ↦ B_time ..)
  apply no_low r tr ht (by growth [ht,bp,low]) (fun _ ↦ ∅) _ _ low
  · exact Eventually.of_forall (fun _ _ hp _ ↦ B_ge t (source_range hp))
  · simp only [mass_empty]; growth [ht]

public theorem Realizes.rule (r : Realizes f s t) (tr : Transfer (twisted d s))
    (d' : ℤ) (chain : Chain (twisted d' s)) : Rule (B t) := by
  let g T := B t (cutoff T) * T / cutoff T
  have gp : ∀ᶠ T in atTop, 0 < g T := by
    filter_upwards [eventually_gt_atTop 1] with T ht
    exact div_pos (mul_pos (one_pos.trans_le (B_one ..)) (one_pos.trans ht))
      (pow_pos (Real.log_pos ht) _)
  apply uniform_factor gp
  intro I U T ht low
  have bh : ∀ᶠ i in U.f, cutoff (T i) ≤ B t (cutoff (T i)) :=
    Eventually.of_forall (fun _ ↦ B_time ..)
  have big : Huge (U.cls (fun i ↦ cutoff (T i))) := by growth unfold [cutoff] [ht]
  have gap : U.cls T ≺ₙ U.cls (fun i ↦ B t (T i)) := by growth [ht,big,bh,low]
  obtain ⟨b,D,ready,up,lo,chk⟩ := boxes r d' ht gap
  have modB := (r.doubles tr).poly.moderate (fun _ ↦ zero_le_one.trans (B_one ..)) ht
  have md : Moderate (U.cls T) (U.cls (fun i ↦ (b i).m)) := by growth [up,ht,modB]
  have band : OnBand U T b (twisted d' s) Thin := by
    refine chain _ _ _ _ ready md
      (fun i ↦ fee (rank E) D d' (cutoff (T i)) (B t (cutoff (T i)))) ?_ ?_
    · growth unfold [fee] [ht,big,bh,low,lo]
    · apply Eventually.of_forall
      intro i
      exact ⟨(chk i).err.trans (le_max_left ..),fun p hp ↦ (chk i).near
        (band_range hp) (B_ge t (band_range hp))⟩
  obtain ⟨exc,c,tiny,small,thin⟩ := band
  refine no_low r tr ht gap exc (fun i ↦ loss D d' (T i) (c i)) tiny ?_ ?_
  · growth unfold [loss] [ht,gap,up,small]
  · filter_upwards [thin, at_large ht (eventually_ge_atTop 0)] with i th tp
    intro p hp good
    obtain ⟨jp,le⟩ := source_range hp
    exact (chk i).thin ⟨jp,le.trans (by linarith)⟩ (th p hp good)

end OAI.ArithmeticGeometry.Langlands.Pack.NF
