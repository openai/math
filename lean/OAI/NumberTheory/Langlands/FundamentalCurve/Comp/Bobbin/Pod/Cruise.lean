module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Bobbin.Pod.Cabin
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Bobbin.Pod.Roadstead
import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Pulse.Pop

/-! Choosing slots for a cruise. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Bobbin.Pod
open ArithmeticIntersections Arith ArithmeticIntersections.Toric FundamentalCurve.Toric Ripple
open scoped Ac

variable {B : Base} {L : ℝ} {G : Type} {Y : Yard B L}
  {σ : Shirt Y G} {b : Bobbin σ Unit} {p q : Nat.Primes}
  {I : Box L}

variable {H : Axes B.R} {w : ℝ}

open Filter _root_.Topology


variable {ℓ R : ℝ}

lemma short_len (n : 0 < L) : ∃ ℓ ∈ Set.Ioc 0 L, Real.exp ℓ ≤ 1+mist := by
  let h := Real.log (1+mist)
  exact ⟨min L h,⟨lt_min n (Real.log_pos (by linarith [mist_pos])), min_le_left ..⟩,
    (Real.exp_le_exp.mpr (min_le_right L h)).trans_eq
      (Real.exp_log (by linarith [mist_pos]))⟩

lemma pair_cabin (c : Cabin σ ℓ R p 0) :
    ∃ h > 0, Cabin σ ℓ R p h ∧ Cabin σ ℓ R p (0.9999*h) := by
  have t : Tendsto (fun x : ℝ => 0.9999*x) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id (α:=ℝ) (x:=𝓝 0)).const_mul (0.9999 : ℝ)
  have ev := c.openDoor.and (t.eventually c.openDoor)
  have gt : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x := self_mem_nhdsWithin
  exact (gt.and (ev.filter_mono nhdsWithin_le_nhds)).exists

lemma shift_pair (mesh : b.mesh = 1) (lo : I.band.lower = w) (span : I.band.len = ℓ)
    (c : Cabin σ ℓ R p (0.9999*I.age))
    {ρ} (n : 0 ≤ ρ) (d : ρ ≤ (I.age-0.9999*I.age)*w)
    (r : Nat.Primes) :
    ∃ K, JointPort r ρ b p I K w R := by
  let K : Box L := ⟨I.band.shift (logPrime r),_,mul_pos (by norm_num : (0:ℝ)<0.9999) I.pos⟩
  have one : 1 ≤ (r.val : ℝ) := by exact_mod_cast r.prop.one_lt.le
  have k : K.band.lower = r.val*w := by
    rw [←lo,FBand.lower,FBand.lower]
    change Real.exp (I.band.lo+Real.log r.val) = _
    rw [Real.exp_add, Real.exp_log (by linarith),mul_comm]
  have l : K.band.len = ℓ := (FBand.shift_len ..).trans span
  refine ⟨K,c.wharf mesh k l,?_,?_⟩
  · rw [Shirt.mass,Shirt.mass,Box.mass,Box.mass,l,span]
    change _ ≤ 0.9999*I.age*ℓ/σ.g
    exact le_of_eq (by ring)
  · constructor
    · rw [Int.cast_one,one_mul]
    · change 0.9999*I.age < _
      linarith [I.pos]
    · exact neg_nonpos.mpr (mul_nonneg n (logPrime_pos r).le)
    · rw [crossDepth,lo,k,min_eq_left (le_mul_of_one_le_left (lo ▸ I.band.lower_pos.le) one),
        zero_sub,neg_neg,mul_right_comm]
      exact mul_le_mul_of_nonneg_right d (logPrime_pos r).le

lemma pair (mesh : b.mesh = 1) (l : ℓ ∈ Set.Ioc 0 L)
    (c : Cabin σ ℓ R p 0) (wp : 0 < w) :
    ∃ I, Wharf b p I w R ∧ ∃ ρ, 0 < ρ ∧ ρ < 0.0001 ∧
      ∀ r, ∃ K, JointPort r ρ b p I K w R := by
  obtain ⟨h,p₁,c₁,c₂⟩ := pair_cabin c
  let I : Box L :=
    ⟨⟨Real.log w, Real.log w+ℓ, lt_add_of_pos_right _ l.1,
      (add_sub_cancel_left ..).trans_le l.2⟩,h,p₁⟩
  have lo : I.band.lower = w := Real.exp_log wp
  have span : I.band.len = ℓ := add_sub_cancel_left ..
  obtain ⟨ρ,n,d⟩ := exists_between (show 0 < min 0.0001 ((h-0.9999*h)*w) from
    lt_min (by norm_num) (mul_pos (by linarith) wp))
  exact ⟨I,Cabin.wharf c₁ mesh lo span,ρ,n,lt_of_lt_of_le d (min_le_left ..),
    shift_pair mesh lo span c₂ n.le (d.le.trans (min_le_right ..))⟩

variable [B.Valid] [Venue B] [GroupingKit B.R]
  [Fintype G] [Nonempty G]
  [SectorTwist] [TwistAPI] [PNT.DiscBound]
  [ETape.StructureAPI] [ETape.DepthAPI] [ETape.RankAPI]

theorem cruise {D}
    (law : ∀ w, 0 ≤ w → (H w).Law) (loc : ∀ w, HB.Local B (H w))
    (g : BrLaw (B:=B) H D)
    (d : σ.Valid) (pulse : Pulse σ.split σ.g) :
    ReturnII H D σ.ray σ.split := by
  obtain ⟨ℓ,l,e⟩ := short_len (Y.valid 1).pos
  have gp : 0 < σ.g := Nat.cast_pos.mpr Nat.card_pos
  unfold ReturnII
  filter_upwards [all_zero σ e] with R big p hp c n pos
  obtain ⟨q,hq,ne⟩ := ((pulse.often gp).and_eventually (eventually_cofinite_ne p)).exists
  let index : Unit ↪ ℕ := ⟨fun _ => 0,fun {_ _} _ => Subsingleton.elim ..⟩
  obtain ⟨b,good,-,fit,mesh⟩ := Bobbin.get d index (fun _ => (c : ℝ)) zero_lt_one
  obtain ⟨z⟩ := make d pulse hp hq ne.symm good
  obtain ⟨I,f,ρ,lo,hi,j⟩ := pair mesh l (big p) (Nat.cast_pos.mpr pos)
  refine ⟨ρ,lo,hi.trans_le (by norm_num),?_⟩
  exact z.return_pair pos f lo hi j fit
    (fun {_} o => ⟨o,law _ (zero_le_one.trans o),loc _⟩) g

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Bobbin.Pod
