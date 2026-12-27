module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Seed.Signal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Start.Visible
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.LocalRep
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Seed.Source
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto.Adelic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto.Locate
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto.HeckeAPI

/-!
# From signals to visibility

A congruence only in the q-expansion at infinity suffices. No integrality
of periods (or saturation of a holomorphic subspace) needed.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Seed

open Auto Filter UpperHalfPlane CongruenceSubgroup Topology B

variable {p : Nat.Primes} {X : Start p} {ρ : GRep Gℚ ℤ_[p]} {n N : ℕ} {K : Level} {ι : Type}

/-- A subquotient with the desired system of eigenvalues,
in a power (finite in application) of the raw torsion symbol module. -/
structure Span (ρ : GRep Gℚ ℤ_[p]) (n : ℕ) (K : Level) (ι : Type) where
  R : (ι → Raw (PMod p)) → Coeff p n → Prop
  hit : ∃ y, R y 1
  detect {c} : R 0 c → c = 0
  fix {y c} : R y c → ∀ i, Fixed K (y i)
  central {y c} : R y c → ∀ i, Central (y i)
  add {y z c d} : R y c → R z d → R (y+z) (c+d)
  smul {y c} : R y c → ∀ a : ℤ_[p], R (a • y) (red p n a * c)
  good : ∀ᶠ q in cofinite, ∀ y c, R y c →
    R (fun i => hecke q (y i)) (red p n (ρ.tr (Frob q)) * c)

open IsCuspForm


lemma span [NeZero N] (h : Signal p n N ρ) :
    Nonempty (Span ρ n (Level.kZero N) (Side N)) := by
  let K := Level.kZero N
  obtain ⟨f,a,hf,hr,ha,he⟩ := h
  let := Fintype.ofFinite (Side N)
  obtain ⟨b,hb⟩ := q_in_edges N 1
  obtain ⟨φ,hφ,eφ⟩ := exists_test p n

  let ψ (i : Side N) : Holo →+ Raw (PMod p) :=
    (Raw.map (.mk' (fun z => φ (b i * z)) (by simp [mul_add]))).comp
      Holo.symbol.toAddMonoidHom
  have equiv i (g : G) x : ψ i (g • x) = g • ψ i x :=
    Raw.ext fun _ _ _ => rfl

  let R (y : Side N → Raw (PMod p)) (c : Coeff p n) :=
    ∃ x : Holo, Fixed K x ∧ Res p n (x 1) (c • a) ∧ ∀ i, y i = ψ i x

  refine ⟨⟨R,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · obtain ⟨x,hx,ex⟩ := Holo.of_cusp hf
    exact ⟨fun i => ψ i x, x, hx, by rw [ex, one_smul]; exact hr, fun _ => rfl⟩
  · rintro c ⟨x,hx,⟨w,hw,ew⟩,ex⟩
    have u := hb ((Holo.cusp hx).mono (gamma_le_gamma0 N)) hw
    apply PMod.ι_injective (p:=p) n
    rw [map_zero, show c = red p n (w 1) by simp [ew,ha], ← hφ]
    rw [Function.comp_apply] at u
    rw [u,map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_

    change ψ i x 1 i.start i.finish = _
    rw [← ex]
    rfl
  · rintro y c ⟨x,hx,-,ex⟩ i g hg
    rw [ex, ← equiv,hx g hg]
  · rintro y c ⟨x,hx,-,ex⟩ i g hg
    rw [ex, ← equiv,Holo.central hx g hg]
  · rintro y z c d ⟨x,hx,rx,ex⟩ ⟨t,ht,rt,et⟩
    exact ⟨x+t,hx.add ht,add_smul c d a ▸ rx.add rt,fun _ => by simp [ex,et]⟩
  · rintro y c ⟨x,hx,rx,ex⟩ d
    refine ⟨_,hx.smul (arch p d),by rw [mul_smul]; exact rx.smul d,fun i => ?_⟩
    rw [Pi.smul_apply,ex]
    apply Raw.ext
    intro g s t
    simp [ψ]
    rw [mul_left_comm,eφ]
  · filter_upwards [he,K.full] with q eq hq
    rintro y c ⟨x,hx,rx,ex⟩
    refine ⟨_,hx.hecke hq,?_,fun i => by simp [ex,hecke_apply,up_apply,equiv]⟩
    rw [Holo.hecke_eval hx,mul_comm _ c,mul_smul,← eq,← map_smul]
    exact rx.hecke q


namespace Span

variable (S : Span ρ n K ι)

lemma neg {y c} (h : S.R y c) : S.R (-y) (-c) := by simpa using S.smul h (-1)

lemma sub {y z c d} (h : S.R y c) (h' : S.R z d) : S.R (y-z) (c-d) := by
  simpa [sub_eq_add_neg] using S.add h (S.neg h')

variable [Finite ι]

lemma trace (g : Gℚ) {x : ι → X.H} {c} (h : S.R (fun i => (x i).raw) c) :
    S.R (fun i => (X.t g (x i)).raw) (red p n (ρ.tr g) * c) := by
  have ht : ∀ᶠ u in 𝓝 g, ∀ i, X.t u (x i) = X.t g (x i) :=
    eventually_all.mpr fun i => (X.t_lc (x i)).eventually_eq g
  have hc : ∀ᶠ u in 𝓝 g, red p n (ρ.tr u) = red p n (ρ.tr g) := by
    have : 0 < (p.val : ℝ) := by exact_mod_cast p.prop.pos
    filter_upwards [(ρ.continuous_tr.tendsto g).eventually
      (Metric.closedBall_mem_nhds _ (zpow_pos this (-(n:ℤ))))] with u hu
    rw [dist_eq_norm,PadicInt.norm_le_pow_iff_mem_span_pow] at hu
    rwa [← sub_eq_zero, ← map_sub, red, ← RingHom.mem_ker, PadicInt.ker_toZModPow]

  obtain ⟨q,⟨⟨⟨u,hu,e⟩,hG⟩,hq⟩,hK⟩ :=
    ((((frequent_frob (ht.and hc)).and_eventually S.good).and_eventually
      (eventually_cofinite_ne p)).and_eventually K.full).exists
  rw [ρ.tr_conj] at e
  have eq i : (X.t g (x i)).raw = hecke q (x i).raw := by
    rw [← hu,X.t_conj,X.t_frob hq,H.raw_hecke]
    rw [← hK]
    exact (H.fixed_raw.mp (S.fix h i)).fixedAt rfl

  simp only [eq, ← e]
  exact hG _ _ h

lemma poly (P : Expr p Gℚ) {x : ι → X.H} {c} (h : S.R (fun i => (x i).raw) c) :
    S.R (fun i => (P.op X.t (x i)).raw) (red p n (P.eval ρ.tr) * c) := by
  induction P generalizing x c with
  | C a =>
    simp only [Expr.op_C_apply,map_smul]
    exact S.smul h a
  | X g => exact S.trace g h
  | add A B i j =>
    simp only [Expr.add_def,Expr.op_add,Expr.eval_add,map_add,end_add_apply,add_mul]
    exact S.add (i h) (j h)
  | mul A B i j =>
    rw [Expr.mul_def,Expr.eval_mul,map_mul,mul_assoc]
    exact i (j h)


lemma localized (hρ : X.Restore ρ) :
    ∃ x : ι → X.H, S.R (fun i => (x i).raw) 1 := by
  obtain ⟨y,hy⟩ := S.hit
  choose x ex using fun i => Raw.exists_H X.packet (S.central hy i)
  refine ⟨x,?_⟩
  simp only [ex]

  let a q := red p n (ρ.tr (Frob q))
  apply Raw.rel_loc (T:=fun q => AddMonoidHom.mulLeft (a q)) S.sub S.good hy
  apply located_scalar X.packet a
  filter_upwards with q
  let d : ℤ_[p] := ρ.tr (Frob q) - (X.packet q : ℤ_[p])
  have hd : (p.val : ℤ_[p]) ∣ d := by
    rw [← PadicInt.norm_lt_one_iff_dvd, ← red_eq_zero]
    simp [d, ← ρ.extend_tr (ZMod p),hρ.red]
  refine ⟨n, ?_⟩
  rw [show a q - _ = red p n d by simp [d,a], ← map_pow,
    red, ← RingHom.mem_ker,PadicInt.ker_toZModPow,Ideal.mem_span_singleton]
  exact pow_dvd_pow_of_dvd hd _


include S in
lemma witness (hρ : X.Restore ρ) (P : Expr p Gℚ) (h : red p n (P.eval ρ.tr) ≠ 0) :
    ∃ x : X.H, Fixed K x ∧ P.op X.t x ≠ 0 := by
  obtain ⟨x,hx⟩ := S.localized hρ
  by_contra! hn
  have t := S.poly P hx
  have e i := hn _ (H.fixed_raw.mp (S.fix hx i))
  simp only [e,map_zero,mul_one] at t
  exact h (S.detect t)

end Span

lemma visible (hρ : X.Restore ρ)
    (h : ∀ n : ℕ, ∃ N, N ≠ 0 ∧ Signal p n N ρ ∧ ∀ q ≠ p, K q = Level.kZero N q) :
    X.Visible K ρ := by
  intro P hp
  rw [Ne, ← PadicInt.ext_of_toZModPow] at hp
  obtain ⟨n,hn⟩ := not_forall.mp hp
  rw [map_zero] at hn
  obtain ⟨M,hM,hs,hK⟩ := h n
  have : NeZero M := ⟨hM⟩
  obtain ⟨S⟩ := span hs
  obtain ⟨x,hx,ne⟩ := S.witness hρ P hn
  exact ⟨x,fun q hq => hx.fixedAt (hK q hq).symm,ne⟩


public theorem weight_two (X : Start p) {ρ : GRep Gℚ ℤ_[p]} (h : X.Restore ρ)
    (D : Finset Nat.Primes) {N : ℕ} [NeZero N] {f : ℍ → ℂ} {a : ℕ → ℤ}
    (hf : IsCuspForm (Gamma0 N) 2 f)
    (ha : QSeries 1 f (fun n => (a n : ℂ)))
    (a1 : a 1 = 1)
    (hat : ∀ᶠ q : Nat.Primes in cofinite,
      (a q : ℤ_[p]) = ρ.tr (Frob q) ∧
      ∀ n, a (q*n) + (q.val : ℤ) * (if q.val ∣ n then a (n/q) else 0) = a q * a n)
    (hau : ∀ q ∈ D, a q ≠ 0 ∧ ∀ n, a (q*n) = a q * a n) :
    ∃ K : Level, (∀ q ∈ D, iw q ≤ K q) ∧ X.Visible K ρ := by
  obtain ⟨M,hd,hf',hl⟩ := Hecke.lower hf.invariant
  have hM := ne_zero_of_dvd_ne_zero (NeZero.ne N) hd
  refine ⟨Level.kZero M,fun q hq => ?_,visible h (fun r => ⟨M,hM,?_,fun _ _ => rfl⟩)⟩
  · obtain ⟨hq',e⟩ := hau q hq
    have hu : Hecke.U q f = (a q : ℂ) • f := (ha.heckeU q).ext (by
      simpa [e] using! ha.smul (a q : ℂ))
    have hnd := hl q ⟨_, by exact_mod_cast hq', hu⟩
    apply LocalLevel.borel_anti
    exact Nat.le_of_lt_succ (not_le.mp (mt (q.prop.pow_dvd_iff_le_factorization hM).mpr hnd))
  · refine ⟨f,_,⟨⟨hf.controlled,hf'⟩,hf.vanishing⟩,Res.of_int ha,by simp [a1],?_⟩
    filter_upwards [hat] with q hq
    rw [← hq.1,map_intCast]
    funext n
    simpa [T,apply_ite] using congrArg (Int.cast : ℤ → Coeff p r) (hq.2 n)


open LocalLevel

lemma ball_conj {q : Nat.Primes} {g : GL2 ℚ_[q]} (hg : g ∈ (ball q 1).image) :
    (neighborLocal q (some 0))⁻¹ * g * neighborLocal q (some 0) ∈
      (borel q 2).image := by
  obtain ⟨e,he⟩ := neighborLocal_borel_perm le_rfl (image_mono (ball_le_borel _) hg)
  obtain ⟨k,hk,rfl⟩ := hg
  have h := (neighborLocal_act_cusp k (some 0) (some (e 0))).mp (le_image (he 0))
  rw [(mem_ball_one k).mp hk, one_smul] at h
  have e0 : e 0 = 0 := Option.some.inj h.symm
  simpa only [e0,mul_assoc] using he 0

lemma modify {L : Level} (hv : X.Visible K ρ)
    (g : G) (hg : ∀ q, ∀ a ∈ (L q).image, (g q)⁻¹ * a * g q ∈ (K q).image) :
    X.Visible L ρ := by
  intro P hp
  obtain ⟨x,hx,hne⟩ := hv P hp
  refine ⟨g • x, fun q hq => (hx q hq).conjugate (hg q),?_⟩
  rw [X.op_translate]
  intro hz; apply hne
  rw [← inv_smul_smul g (P.op X.t x),hz,smul_zero]


lemma improve (hv : X.Visible (Level.kZero N) ρ) :
    ∃ L : Level, (∀ q : Nat.Primes, N.factorization q = 0 → L q = ⊤) ∧
      (∀ q : Nat.Primes, N.factorization q ≤ 2 → ball q 1 ≤ L q) ∧
      X.Visible L ρ := by
  let L : Level :=
    ⟨fun q => if N.factorization q = 2 then ball q 1 else borel q (N.factorization q), by
      filter_upwards [Level.eventually_factorization_zero N] with q h
      simp [h]⟩
  let g : G :=
    ⟨fun q => if N.factorization q = 2 then neighborLocal q (some 0) else 1,
      (Level.eventually_factorization_zero N).mono fun q h => by simp [h]⟩
  refine ⟨L, fun q h => by simp [L,h],fun q h => ?_, modify hv g ?_⟩
  · dsimp [L]
    split
    · exact le_rfl
    · exact (ball_le_borel 1).trans (borel_anti (by omega))
  · intro q a
    simp only [L, Level.kZero_apply, G.tuple, g]
    split
    · next h => rw [h]; exact fun ha => ball_conj ha
    · simp


lemma raised {X : Start three} [NeZero N] {f a} (h : WeightOne X N f a) :
    X.Visible (Level.kZero N) (twist X) := by
  refine visible (restore X) (fun r => ⟨_, NeZero.ne _, h.raise r,fun q hq => ?_⟩)
  rw [show (3:ℕ) = three.val from rfl,Level.kZero_apply, Level.kZero_apply]
  have hne : q.val ≠ three.val := fun e => hq (Subtype.ext e)
  simp [Nat.factorization_mul (NeZero.ne _) (NeZero.ne _),Nat.factorization_pow,
    three.prop.factorization, Finsupp.single_eq_of_ne hne]

public theorem octa (X : Start p) (h : p.val = 3) :
    ∃ ρ, X.Restore ρ ∧
      (∀ q ≠ p, ∀ i ∈ Iq q, X.r.loc q i = 1 → ρ.loc q i = 1) ∧
      ∃ K : Level,
        (∀ q ≠ p, X.r.UnramAt q → K q = ⊤) ∧
        (∀ q ≠ p, (X.r.loc q).Tame → LocalLevel.ball q 1 ≤ K q) ∧
        X.Visible K ρ := by
  have : p = three := Subtype.ext h
  subst p
  refine ⟨_,restore X, fun _ hq _ hi => twist_Iq X hq hi, ?_⟩
  obtain ⟨M,hM,hU,hT,f,a,hw⟩ := source X
  have : NeZero M := ⟨hM⟩
  obtain ⟨L,u,t,v⟩ := improve (raised hw)
  exact ⟨L,fun q hq e => u q (hU q hq e),fun q hq e => t q (hT q hq e),v⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Seed
