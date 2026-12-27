module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Weak
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.ECG.Ready
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.FrameBuild.FrameBuild
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Shift
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Switch.Fork
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Start.Run
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Quasi.Criterion
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Start.API
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.EulerOps
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CubicShort

/-!
# Weak modularity by one or two launches

Starting from a short symbol, extract modular forms with integral
Hecke eigensystems. In the two-launch route we use such a form, after
twisting, to produce a seed. For the final curve the output gives the
desired weak modularity after untwisting.

The two-launch route is via 3/5-switch and needs control at the
designated primes: the switch curve (first launch) has degree-one
Euler factors at the primes we need for alignment in the second
launch; these are designated, and we get corresponding U eigenvalues.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.ECG

open Auto Common Filter
open Nat (Primes)

variable {E : EC ℚ} {p q : Primes} {X : Start p} {ρ : GRep Gℚ ℤ_[p]}

private lemma outside {P : Primes → Prop} (h : ∀ᶠ q in cofinite, P q) :
    ∃ S : Finset Primes, ∀ q, q ∉ S ↔ P q :=
  ⟨(eventually_cofinite.mp h).toFinset,fun q => by simp⟩

private lemma avoiding (S : Finset Primes) : ∀ᶠ q in cofinite, q ∉ S := by simp

variable {U : Finset Primes}

open Bridge

private lemma nilpotent {n} {x : X.H} (h : B.Shallow p (ballAct p) n x)
    (g : (LocalLevel.ball p 2).sub) :
    ((shift (hereK p g) - 1)^n) x.raw = 0 := by
  induction n generalizing x with
  | zero => simp [B.shallow_zero.mp h]
  | succ n ih =>
    rw [pow_succ,end_mul_apply]
    exact ih (h.delta g)

/-- A frequent nonvanishing condition required in the quasi criterion. -/
private lemma frequent_ne {a : ℕ → ℤ}
    (h : ∀ᶠ q : Primes in cofinite, (a q : ℤ_[p]) = ρ.tr (Frob q)) :
    ∃ᶠ q : Primes in cofinite, a q ≠ 0 := by
  have fr : ∃ᶠ q in cofinite, ∃ u, ρ.tr (u * Frob q * u⁻¹) ≠ 0 :=
    frequent_frob (g := 1) (ρ.continuous_tr.continuousAt.eventually_ne (by simp))
  refine (fr.and_eventually h).mono ?_
  rintro q ⟨⟨u,hu⟩,hq⟩ h0
  exact hu (by rw [ρ.tr_conj, ← hq,h0, Int.cast_zero])

private lemma extract (hs : X.Short ρ U) (hu : ∀ q ∈ U, 5 < q.val)
    (t : Primes → ℤ) (ht : ∀ᶠ q in cofinite,
      Blend.Pair q (t q) q.val ∧ (t q : ℤ_[p]) = ρ.tr (Frob q)) :
    Exhibits t U := by
  obtain ⟨K,C,σ,hσ,hshort⟩ := hs
  obtain ⟨S,hS⟩ := outside
    (P := fun q => q ∈ U ∨ 5 < q.val ∧ K q = ⊤ ∧
      Blend.Pair q (t q) q.val ∧ (t q : ℤ_[p]) = ρ.tr (Frob q))
    (((eventually_large_prime 5).and (K.full.and ht)).mono fun _ => Or.inr)
  have hsu (q) (hq : q ∈ U) : q ∉ S := (hS q).mpr (.inl hq)
  have hs (q : Primes) (hq : q.val ≤ 5) : q ∈ S := by
    by_contra he
    exact hq.not_gt (((hS q).mp he).elim (hu q) And.left)
  have hp := hs p (by rcases X.small with hp|hp <;> simp [hp])

  -- Local parameters for the criterion: S deleted, U prescribed signs.
  let w (q) : ℤ := if q ∈ S then 0 else if q ∈ U then σ q else t q
  let d (q : Primes) : ℤ := if q ∈ S ∨ q ∈ U then 0 else q.val
  have sig (q) : σ q ^ 2 = 1 := sq_eq_one_iff.mpr (hσ q)
  have pa (q) : Blend.Pair q (w q) (d q) := by
    by_cases hq : q ∈ S
    · simpa [w,d,hq] using Blend.pair_zero q
    by_cases hq' : q ∈ U
    · simpa [w,d,hq,hq'] using Blend.Pair.sq_one q (sig q)
    · simpa [w,d,hq,hq'] using (((hS q).mp hq).resolve_left hq').2.2.1
  obtain ⟨a,ha⟩ := Blend.exists_law pa
  have tr (q) (hq : q ∉ S) (hq' : q ∉ U) :
      (a q : ℤ_[p]) = ρ.tr (Frob q) := by
    rw [ha.prime]
    simpa [w,hq,hq'] using (((hS q).mp hq).resolve_left hq').2.2.2
  refine ⟨w,d,a,ha,?modular,?_,?_⟩
  rotate_left
  · filter_upwards [avoiding S,avoiding U] with q hq hq'
    simp [w,d,hq,hq']
  · intro q hq
    have hn : σ q ≠ 0 := by rcases hσ q with h|h <;> simp [h]
    simp [w,d,hq,hsu q hq,hn]
  have eig : Quasi.Eigen S U a := {
    two := hs _ (by decide)
    disjoint := Finset.disjoint_left.mpr fun q hs hu => hsu q hu hs
    one := ha.one
    delete q h n := by simp [ha.recu q n,w,d,h]
    designated q h n := by simp [ha.recu q n,ha.prime q,d,h]
    spherical q h h' n := by simp [ha.recu q n,ha.prime q,d,h,h']
    growth := ha.growth pa
    frequent := frequent_ne (ρ := ρ) (((avoiding S).and (avoiding U)).mono fun q h =>
      tr q h.1 h.2)
  }
  refine Quasi.criterion p X.odd (K.update p (LocalLevel.ball p 2)) _ _ hp _ eig C ?_
  intro r
  obtain ⟨x,ho,hk,hb,he,hup⟩ := hshort (r+1) (Nat.succ_pos _)
  refine ⟨x.raw,?_,?_,x.central_raw,?_,?_,?_,?_⟩
  · rw [← map_nsmul,Ne,map_eq_zero_iff _ H.raw_injective,← addOrderOf_dvd_iff_nsmul_eq_zero,
      ho]
    exact Nat.not_dvd_of_pos_of_lt (pow_pos p.prop.pos _) (pow_lt_pow_right₀ p.prop.one_lt
      (Nat.lt_succ_self _))
  · rw [← ho, ← map_nsmul, addOrderOf_nsmul_eq_zero, map_zero]
  · intro q _ hq
    rw [Level.update_ne _ _ hq,H.fixedAt_raw]
    exact hk q hq
  · intro q hq
    rw [ha.prime,H.fixedAt_raw,← H.raw_up, (hup q hq).2,map_zsmul]
    exact ⟨(hup q hq).1,by simp [w,hq,hsu q hq]⟩
  · intro q hq hq'
    have hqp : q ≠ p := by rintro rfl; exact hq hp
    have hx := hk q hqp
    rw [(((hS q).mp hq).resolve_left hq').2.1] at hx
    rw [H.fixedAt_raw, ← H.raw_hecke, ← X.t_frob hqp hx, he,
      ← tr q hq hq', Int.cast_smul_eq_zsmul, map_zsmul]
    exact ⟨hx,rfl⟩
  · rw [Level.update_self]
    exact fun g hg => nilpotent hb ⟨g,hg⟩

/-! ## Enter and exit the modular world -/

private def twist (E : EC ℚ) (D : Quad) (q : Primes) : ℤ :=
  (D.gal (Frob q)).val * E.ap q

private lemma match_ap (hd : E.degree q = 2) : MatchFactor E q (E.ap q) :=
  E.euler_of_two hd

private lemma twist_pair (hf : Framed E p ρ) (D : Quad) :
    ∀ᶠ q in cofinite, Blend.Pair q (twist E D q) q.val ∧
      (twist E D q : ℤ_[p]) = (ρ.bend D).tr (Frob q) := by
  filter_upwards [E.degree_eventually,eventually_cofinite_ne p] with q hd hp
  refine ⟨(match_ap hd).pair.sign _,?_⟩
  rw [twist,GRep.bend_tr,hf.tr_of_two hp hd,Int.cast_mul]

variable {D : Quad}

private lemma twist_iff (hd : ∀ q ∈ U, q ∉ D.S) :
    Exhibits (twist E D) U ↔ Exhibits E.ap U := by
  obtain ⟨m,hm,hp,_⟩ := D.periodic
  have hn (q) (hq : q ∈ U) : D.a q ≠ 0 := by
    rw [D.a_Frob _ (hd q hq)]
    exact Units.ne_zero _
  constructor <;> intro h <;> apply h.twist D.a hm hp _ hn <;>
    filter_upwards [avoiding D.S] with q hq <;>
    rw [D.a_Frob _ hq, twist] <;>
    rcases Int.units_eq_one_or (D.gal (Frob q)) with h | h <;> simp [h]

private lemma exit (hf : Framed E p ρ) (hs : X.Short (ρ.bend D) U)
    (hu : ∀ q ∈ U, 5 < q.val) (hd : ∀ q ∈ U, q ∉ D.S) :
    Exhibits E.ap U :=
  (twist_iff hd).mp (extract hs hu _ (twist_pair hf D))

private lemma enter (hf : Framed E p ρ) (hr : X.Restore (ρ.bend D))
    (he : Exhibits E.ap U) (hd : ∀ q ∈ U, q ∉ D.S) :
    ∃ K : Level, (∀ q ∈ U, iw q ≤ K q) ∧ X.Visible K (ρ.bend D) := by
  obtain ⟨w,d,a,ha,⟨N,hN,_,hm,hq⟩,ht,hu⟩ := (twist_iff hd).mpr he
  have : NeZero N := ⟨hN.ne'⟩
  refine X.weight_two hr U hm hq ha.one ?_ ?_
  · filter_upwards [ht,twist_pair hf D] with q hw ht
    rw [ha.prime,hw.1]
    refine ⟨ht.2,fun n => ?_⟩
    rw [ha.recu,hw.1,hw.2]
    split_ifs <;> simp
  · intro q hq
    rw [ha.prime]
    exact ⟨(hu q hq).1, fun n => by simp [ha.recu q n, (hu q hq).2]⟩

private lemma conclude (h : Exhibits E.ap ∅) : Weak E :=
  h.weak (E.degree_eventually.mono fun _ => match_ap)

/-! ## Launch at three -/

private lemma mult (hf : Framed E p ρ) (hp : q ≠ p) :
    E.degree q = 1 ↔ ρ.Multiplicative q := by
  rw [GRep.Multiplicative, ← hf.degree_two hp, ← hf.degree_pos hp]
  have := E.degree_le q
  omega

private lemma normalize (hf : Framed E p ρ) (hr : X.Restore ρ) :
    ∃ D : Quad, (X.bend D).Mild ∧
      ∀ q : Primes, ρ.Multiplicative q → q ∉ D.S := by
  obtain ⟨S,hS⟩ := outside E.degree_eventually
  obtain ⟨D,hm,hD,_⟩ := X.bend_mild S fun q hp hq =>
    hr.unram ((hf.degree_two hp).mp ((hS q).mp hq))
  exact ⟨D,hm,fun q h i => ((hD q).mp i).2 (hr.mild_mult h)⟩

private lemma three (hp : p.val = 3) (hb : Big E p)
    (hu : ∀ q ∈ U, 5 < q.val) (hdeg : ∀ q ∈ U, E.degree q = 1) :
    Exhibits E.ap U := by
  obtain ⟨X,hx⟩ := hb
  obtain ⟨ρ,hf,hr⟩ := FrameBuild.realize_restore hx
  obtain ⟨D,hm,hd⟩ := normalize hf hr
  have ml (q) (hq : q ∈ U) : ρ.Multiplicative q :=
    (mult hf (by rintro rfl; have := hu _ hq; omega)).mp (hdeg _ hq)
  have hu' := fun q hq => hd q (ml q hq)
  exact exit hf (Start.run_three hp (launch hf hr hm) U hu
    (fun q hq => (ml q hq).bend D (hu' _ hq))) hu hu'

/-! ## Launch at five -/

open Switch

private abbrev p3 : Primes := ⟨3,by decide⟩
private abbrev p5 : Primes := ⟨5,by decide⟩

private lemma five (B : Brief ℚ) (hb : Big B.ec p5) : Weak B.ec := by
  obtain ⟨X,hx⟩ := hb
  obtain ⟨ρ,hf,hr⟩ := FrameBuild.realize_restore hx
  obtain ⟨D,hm,_⟩ := normalize hf hr
  have target := launch hf hr hm

  -- Switch locally close at S.
  obtain ⟨S,hS⟩ := outside ((eventually_large_prime 5).and ((avoiding D.S).and target.finite))
  choose ε hε hclose using align hf D (X.bend D)
  obtain ⟨B',hc,hb',hnear⟩ := rotate B S ε fun q _ => hε q
  obtain ⟨η,hf',hr'⟩ := FrameBuild.realize_restore (hx.congruent hc)
  have seed := launch hf' hr' hm

  -- Designate places with new ramification.
  obtain ⟨U,hU⟩ := outside (P := fun q => q ∈ S ∨ (η.bend D).UnramAt q)
    (seed.finite.mono fun _ => Or.inr)
  have mem (q) : q ∈ U ↔ q ∉ S ∧ ¬ (η.bend D).UnramAt q := by
    simpa [not_or] using (hU q).not
  have hu (q) (hq : q ∈ U) := (hS q).mp ((mem q).mp hq).1
  have big (q) (hq : q ∈ U) : 5 < q.val := (hu _ hq).1
  have deg (q) (hq : q ∈ U) : B'.ec.degree q = 1 := by
    obtain ⟨h,hd,hρ⟩ := hu q hq
    have hp : q ≠ p5 := fun he => (show q.val ≠ p5.val from h.ne') (congrArg _ he)
    have hη := ((mem q).mp hq).2
    rw [GRep.bend_unram_iff _ _ hd] at hρ hη
    exact (mult hf' hp).mpr (hr'.mult hp (hr.unram hρ) hη)
  have aligned : (X.bend D).Aligned (ρ.bend D) (η.bend D) U := by
    intro q hp hu
    by_cases hs : q ∈ S
    · obtain ⟨ha,hb⟩ := hnear q hs
      exact .inl (hclose q B' ha hb η hf' seed.restore hp hu)
    have h := ((hS q).mp hs).2.2
    by_cases h' : (η.bend D).UnramAt q
    · exact .inl ⟨iff_of_true h h',fun hn => (hn h).elim⟩
    · exact .inr ⟨h,h',(mem q).mpr ⟨hs,h'⟩⟩

  -- Two launches. Designated U eigenvalues in the first give the required
  -- visibility level (seed) in the second.
  have he := three (p := p3) rfl hb' big deg
  have short := Start.run_five rfl target seed U big aligned
    (enter hf' seed.restore he fun q hq => (hu q hq).2.1)
  exact conclude (exit hf short (by simp) (by simp))

/-! ## Conclusion -/

private lemma brief (B : Brief ℚ) : Weak B.ec := by
  obtain h|h|h := either B
  · exact conclude (three (p := p3) rfl h (by simp) (by simp))
  · exact five B h
  · exact h

private lemma transfer {E' : EC ℚ} (e : E.toGS.Isogenous E'.toGS)
    (h : Weak E') : Weak E := by
  obtain ⟨S,a,h,hm⟩ := h
  refine ⟨S,a,⟨h.zero,h.one,h.delete,h.hecke,?_⟩,hm⟩
  intro q hq
  rw [MatchFactor,e.euler_eq]
  exact h.factor _ hq

public theorem arrive (E : EC ℚ) : Weak E := by
  obtain ⟨W,_,_,⟨e⟩⟩ := E.exists_short
  have h := brief (Brief.ofShort W)
  rw [Brief.ec_ofShort] at h
  exact transfer (.of_iso e) h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.ECG
