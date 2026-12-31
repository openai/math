module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Rhythm
import OAI.NumberTheory.Langlands.PrimeBasic
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Shade
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Deck
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mask
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Setlist.Resonate

/-! Chords through masks: AJ tape kernels restricted to an unramified
label set. -/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig

open CategoryTheory.Langlands

open ArithmeticIntersections Arith FundamentalCurve

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C] [GenericKit.{0}] [TensorMeasured (FG C)]
  [LMS.CompletionTheory.{0}]
variable {d : Donor T.K} {F : TFun B.R.N (FB C)} {w : Gig d F}
variable [Subsingleton (Eval C)] [Rack.NatTransferWorks.{0,0}] {X : B.R.N}

open Tower Cyc
local notation "L" => Level.full (T := T)

variable [B.Valid] [T.Valid] [SecondCountableTopology T.K] [LevelSourceAPI]
  [HaveUnaryTape] [HaveMask]
variable {A : T.Atlas} [A.Valid] {i j : Note} {s : Shade d} {u : NNReal}

section
omit [GenericKit.{0}] [LMS.CompletionTheory.{0}] [Rack.NatTransferWorks.{0,0}]

private lemma line {k : Note} (band : i.band = k.band) (age : i.age ≤ k.age)
    (hu : i.mass ≤ u) {r} (p : 0 ≤ r)
    (hv : r ≤ (k.age - i.age) * i.band.lower)
    {m : NNReal} (width : k.mass ≤ m) (grow : u ≤ m)
    {q : Nat.Primes} (hq : q ≠ d.p) :
    Line r (chord A s i u) (A.isTape.rad q u m) (chord A (whole d) i m)
      (whisper d (A.isTape.kernel m (k.bar s.ms))) := by
  have inq : q ∈ A.tape.uses := A.uses.symm ▸ Set.mem_univ _
  refine (A.isTape.pre_kernel inq (by simpa using hq : some q ≠ some d.p)
    d.eval (r*d.P) grow ((s.mass i).trans hu)).symm.trans (congrArg _ ?_)
  refine A.isTape.mask d.p d.eval s.ms ?_ i k band age
    (mul_nonneg p d.P_pos.le) ?_ width
  · intro z hz one x
    have : Nonempty (L).CompactPt := ⟨origin d⟩
    refine (s.steady z.2 (d.mem_good ?_) x).symm
    rw [d.ω.stab_eq, ← one]
    exact hz
  · rw [mul_right_comm (k.age-i.age)]
    exact mul_le_mul_of_nonneg_right hv d.P_pos.le

end

attribute [local instance_reducible] NNReal.toReal

variable [LengthComplete B.R.G] [A.Unit]

namespace Setlist

variable (b : w.Setlist)

include b

variable {c : ℝ} (band : i.band = j.band) (age : j.age < i.age)
    (wide : i.mass ≤ u)

include band age wide

theorem partials (p : 0 < c) (k : c < (i.age - j.age) * i.band.lower) :
    w.Deck c (chord A s i u) (chord A s j u) := by
  intro r pr t pt
  let n := (max r t)/i.band.lower
  let a : Note := ⟨i.band, i.age + n, add_pos_of_pos_of_nonneg i.pos
    (div_nonneg (pr.trans (le_max_left ..)) i.band.lower_pos.le)⟩
  have age' : i.age ≤ a.age :=
    le_add_of_nonneg_right (div_nonneg (pr.trans (le_max_left ..)) i.band.lower_pos.le)
  have offset : (a.age - i.age) * i.band.lower = max r t := by
    rw [show a.age = _ from rfl, add_sub_cancel_left]
    exact div_mul_cancel₀ _ i.band.lower_pos.ne'
  obtain ⟨m,wide',grow⟩ : ∃ m : NNReal, a.mass ≤ m ∧ (u : ℝ) < m :=
    let ⟨v,h⟩ := exists_gt (max a.mass u)
    let ⟨p,q⟩ := max_lt_iff.mp h
    ⟨⟨v,a.mass_pos.le.trans p.le⟩, p.le,q⟩
  obtain ⟨q,hq⟩ := exists_ne d.p
  have tune : SplitTune w.Tone c (hall d (chord A (whole d) i m))
      (hall d (chord A (whole d) j m)) := by
    rw [whole_hall,whole_hall]
    exact b.resonant A.tape A.tapeValid A.full A.uses A.mult i j band c p k
      m (wide.trans_lt grow) (A.tapeValid.neutral m.property)
  refine ⟨_,_,_,_,_,fixed_whisper d _,b.split_has tune,
    line (i := i) (k := a) rfl age' wide pr ((le_max_left ..).trans_eq offset.symm) wide' grow.le hq,
    line (k := a) band.symm (age.le.trans age') ?_ pt ?_ wide' grow.le hq,
    b.resonate tune⟩
  · refine le_trans ?_ wide
    rw [Box.mass,Box.mass,band]
    exact mul_le_mul_of_nonneg_right age.le j.band.len_pos.le
  · rw [← band]
    refine ((le_max_right ..).trans_eq offset.symm).trans ?_
    exact mul_le_mul_of_nonneg_right (sub_le_sub_left age.le _) i.band.lower_pos.le

lemma chord_cross :
    w.check.Crosses ((i.age - j.age)*i.band.lower) (chord A s i u) (chord A s j u) := by
  intro f hf z z' hz hz' q t con ht h
  have p := pos_of_mul_pos_right (ht.trans h)
    (mul_nonneg (sub_nonneg.mpr age.le) i.band.lower_pos.le)
  obtain ⟨c,hc,k⟩ := exists_between ((div_lt_iff₀ p).mpr h)
  exact b.deck_cross (b.partials band age wide ((div_pos ht p).trans hc) k)
    hf hz hz' con ht ((div_lt_iff₀ p).mp hc)

omit band age wide

omit [GenericKit.{0}] [LMS.CompletionTheory.{0}] [Rack.NatTransferWorks.{0,0}] b
  [LevelSourceAPI] [HaveUnaryTape] [HaveMask] in
private lemma longer {x : ℝ} (p : j.mass < x) :
    ∃ i : Note, i.band = j.band ∧ j.age < i.age ∧ i.mass = x := by
  have h := (lt_div_iff₀ j.band.len_pos).mpr p
  exact ⟨⟨j.band,_,j.pos.trans h⟩,rfl,h,div_mul_cancel₀ _ j.band.len_pos.ne'⟩

lemma chord_has (p : j.mass < u) : w.check.Has (chord A s j u) := by
  obtain ⟨i,band,age,m⟩ := longer p
  obtain ⟨c,p,k⟩ := exists_between (mul_pos (sub_pos.mpr age) i.band.lower_pos)
  exact b.deck_has (b.partials band age m.le p k)

lemma chord_jump {f} (hf : w.check.Shows f) (p : j.mass < u) :
    f.Jump (chord A s j u) := by
  intro ε he
  obtain ⟨i,band,age,m⟩ := longer (lt_min p (lt_add_of_pos_right _ (half_pos he)))
  have wide := m.trans_le (min_le_left ..)
  have pos := mul_pos (sub_pos.mpr age) i.band.lower_pos
  refine ⟨_,div_pos (by norm_num : (0:ℝ) < 2) pos,fun z z' hz hz' t ht con => ?_⟩
  have rank {X} y (x : (Choir d).pred X) : rk (f.cut y t x) = t*rk x := by
    rw [← (f.view y).rk_app x,Film.cut,Still.cut,rk_genRed,max_eq_left ht.le]
    rfl
  have bound {y} (hy : Good y)
      (con : Contact (2/((i.age-j.age)*i.band.lower)*t) z y) :
      dist (f.cut z t (chord A s i u)) (f.cut y t (chord A s j u)) ≤ t*(ε/2) := by
    rw [dist_eq_rdist,rdist_of_le (b.chord_cross band age wide hf hz hy con ht ?_),
      rank,rank, ← mul_sub]
    · exact mul_le_mul_of_nonneg_left ((chord_delta _ _ _ _ band.symm age.le).trans
        (sub_le_iff_le_add'.mpr (m.trans_le (min_le_right ..)))) ht.le
    rw [← mul_assoc,mul_div_cancel₀ _ pos.ne']
    linarith
  exact (dist_triangle_left _ _ _).trans ((add_le_add (bound hz (.refl _ _)) (bound hz' con)).trans_eq
    (by rw [← mul_add,add_halves,mul_comm]))

theorem rhythm {f} (hf : w.check.Shows f) : Rhythm d f A := by
  intro z z' hz hz' q con i j band age S ms steady m p hw x y hx hy t ht h
  have n : i.band.len ≤ d.P := i.band.len_le.trans
    ((show 1/50 ≤ Real.log 2 by linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)]).trans
      (log_two_le_logPrime d.p))
  have wide : i.mass ≤ m :=
    (mul_le_mul_of_nonneg_left n i.pos.le).trans ((mul_comm ..).trans_le p.le)
  let u : NNReal := ⟨m,i.mass_pos.le.trans wide⟩
  let s : Shade d := ⟨S,ms,steady⟩
  have x' : x = chord A s i u :=
    (hall d).injective (hx.trans (chord_hall s A i u).symm)
  have y' : y = chord A s j u :=
    (hall d).injective (hy.trans (chord_hall s A j u).symm)
  rw [x',y']
  exact b.chord_cross (u := u) band.symm age wide hf hz hz' con ht h

end Setlist
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig
