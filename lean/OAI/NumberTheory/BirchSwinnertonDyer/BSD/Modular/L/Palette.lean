module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Launch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.L.Spark
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Wild
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Gal

/-!
# The slots with tones, and choosing their colors
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.L

open Nat (Primes)
open Filter
open scoped Classical

variable {p : Primes} (X : Start p) (q : Primes)

/-- A tone slot. -/
structure Port : Prop where
  ne : q ≠ p
  abel : (X.r.loc q).AbelianInertia
  ram : ¬ X.r.UnramAt q

/-- Tame tone slot. -/
structure Clear : Prop extends Port X q where
  tame : (X.r.loc q).Tame

/-- Wild tone slot. -/
structure Gale : Prop extends Port X q where
  wild : ¬ (X.r.loc q).Tame

lemma eventually_unram : ∀ᶠ q in cofinite, X.r.UnramAt q := by
  have h := FPlace.eventually_inertia_subset (X.r.continuous.continuousAt
    ((isOpen_discrete ({X.r 1} : Set _)).mem_nhds (Set.mem_singleton _)))
  rw [map_one] at h
  exact h.mono fun _ hu => (GRep.unramAt_iff ..).mpr (fun _ hg => hu hg)

lemma ports_finite : {q | Port X q}.Finite :=
  Set.Finite.subset (eventually_unram X) (fun _ h => h.ram)

def ports := (ports_finite X).toFinset
def bays := (ports X).filter (fun q => (X.r.loc q).Tame)

variable {q X}

lemma in_port : q ∈ ports X ↔ Port X q := (ports_finite X).mem_toFinset
lemma in_bay : q ∈ bays X ↔ Clear X q := by
  rw [bays,Finset.mem_filter,in_port]
  exact ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.toPort,h.tame⟩⟩

lemma Port.cases (hq : Port X q) : Clear X q ∨ Gale X q :=
  (em _).imp (Clear.mk hq) (Gale.mk hq)
lemma Clear.mem (hq : Clear X q) : q ∈ bays X := in_bay.mpr hq
lemma Port.mem (hq : Port X q) : q ∈ ports X := in_port.mpr hq

variable (X q)

lemma chooseTau :
    ∃ τ, IsTameGen τ ∧ (X.Mild → Gale X q → (X.r.loc q).tr τ ^ 2 ≠ 4) := by
  by_cases hc : X.Mild ∧ Gale X q
  · obtain ⟨τ,hτ,e⟩ := (hc.1 q hc.2.ne).wild_gen hc.2.ne
      (X.cyclo.loc _) hc.2.wild hc.2.abel
    exact ⟨τ,hτ,fun _ _ => e⟩
  · obtain ⟨τ,hτ⟩ := exists_isTameGen q
    exact ⟨τ,hτ,fun hm hq => (hc ⟨hm,hq⟩).elim⟩

def tau : Gq q := (chooseTau X q).choose

lemma gen : IsTameGen (tau X q) := (chooseTau X q).choose_spec.1

variable {R : Type} [CommRing R] [TopologicalSpace R]

def hue (ρ : GRep Gℚ R) : R := (ρ.loc q).tr (tau X q)

variable {q X}

lemma hue_red {η : GRep Gℚ ℤ_[p]} (h : X.Restore η) (q : Primes) :
    algebraMap ℤ_[p] (ZMod p) (hue X q η) = hue X q X.r := (h.loc q).red_tr _

lemma Clear.mild (hq : Clear X q) (hm : X.Mild) : hue X q X.r ≠ -2 :=
  (hm q hq.ne).tr_ne hq.ne (X.cyclo.loc _) hq.tame (gen ..)

lemma Clear.up_mild (hq : Clear X q) (hm : X.Mild)
    {ρ : GRep Gℚ (Cp p)} (h : X.Lift ρ) : hue X q ρ ≠ -2 := by
  intro he
  have red : Reduces (hue X q ρ) (hue X q X.r) := (h.loc q).red_tr _
  rw [he] at red
  exact hq.mild hm (red.unique (by simpa using Reduces.intCast (p:=p) (-2)))

lemma Clear.power (hq : Clear X q)
    {ρ : GRep Gℚ (Cp p)} (h : X.Lift ρ)
    {z : (Cp p)ˣ} (hz : voice z = hue X q ρ) :
    z^(q.val-1)=1 ∨ z^(q.val+1)=1 := by
  have e : voice (z^q.val) = voice z := by
    have a := (h.loc q).echo hq.ne hq.abel
      (d := 1) (fun w hw => by rw [pow_one,hq.tame w hw]) (gen X q).mem
    rw [mul_one,Nat.cast_one,Polynomial.Chebyshev.C_one,Polynomial.eval_X] at a
    rw [voice_pow,hz]
    exact a
  rcases voice_eq.mp e with h|h
  · left; rw [pow_sub _ q.2.one_lt.le,h,pow_one,mul_inv_cancel]
  · right; rw [pow_succ,h,inv_mul_cancel]

lemma Gale.reg (hq : Gale X q) (hm : X.Mild) : hue X q X.r ^ 2 ≠ 4 :=
  (chooseTau X q).choose_spec.2 hm hq

lemma Port.nonscalar (hq : Port X q) (hm : X.Mild) :
    ¬ (X.r.loc q (tau X q)).IsScalar := by
  rcases hq.cases with hq|hq
  · exact (hm q hq.ne).not_scalar hq.ne (X.cyclo.loc _) hq.tame hq.ram (gen X q)
  · exact fun e => hq.reg hm
      (e.trace_sq ((X.cyclo.loc q).Iq hq.ne (gen ..).mem))

variable {ρ η : GRep Gℚ ℤ_[p]}

lemma Clear.seed (hq : Clear X q) (hm : X.Mild) (h : X.Restore η)
    (hf : IsOfFinOrder (η.loc q (tau X q))) : hue X q η ≠ 2 := by
  rintro he
  obtain ⟨n,hn,e⟩ := isOfFinOrder_iff_pow_eq_one.mp hf
  have he := Mat.unip_eq ((h.cyclo.loc q).Iq hq.ne (gen ..).mem) he
    (Nat.cast_ne_zero.mpr hn.ne') e
  exact hq.nonscalar hm ⟨1,by
    rw [← (h.loc q).red,GRep.extend_apply,he,one_smul]; exact map_one (algebraMap _ _).mapMatrix⟩

lemma Clear.switch (hq : Clear X q) (hm : X.Mild) (h : X.Restore ρ) (h' : X.Restore η)
    (seed : hue X q η ≠ 2) : hue X q ρ = hue X q η ∨ hue X q ρ = 2 := by
  by_cases e : hue X q X.r ^ 2 = 4
  · have ht := (Mat.trace_pm e).resolve_right (hq.mild hm)
    have a := (h.loc q).tr_repeat X.two_lt hq.ne hq.abel (gen ..).mem ht
    have b := (h'.loc q).tr_repeat X.two_lt hq.ne hq.abel (gen ..).mem ht
    exact a.elim Or.inr (fun g => .inl (g.2.trans (b.resolve_left seed).2.symm))
  · exact .inl ((h.loc q).tr_unique X.two_lt hq.ne hq.abel (gen ..).mem (h'.loc q) (.inr e))

lemma Port.five (hq : Port X q) (hp : p.val ≠ 3) (h : X.Restore ρ) (h' : X.Restore η) :
    hue X q ρ = hue X q η :=
  (h.loc q).tr_unique X.two_lt hq.ne hq.abel (gen ..).mem (h'.loc q) (.inl hp)

def palette (X : Start p) (ρ : GRep Gℚ ℤ_[p]) : Goal p :=
  fun η => ∀ q, Port X q → hue X q η = algebraMap ℤ_[p] (Cp p) (hue X q ρ)

lemma detect_palette (X : Start p) (ρ : GRep Gℚ ℤ_[p]) : Detect X (palette X ρ) := by
  unfold palette
  simp_rw [← in_port]
  exact Detect.finset _ (fun q hq =>
    detect_tone (in_port.mp hq).ne (in_port.mp hq).abel (gen ..).mem _)

open B

lemma seed_palette (h : X.Restore ρ) :
    ∃ F, Selects X F (palette X ρ) ∧ F.eval ρ.tr ≠ 0 := by
  obtain ⟨F,e⟩ := detect_palette X ρ
  refine ⟨F,fun η l => (e η l).mp,fun he => ?_⟩
  have ha : palette X ρ (ρ.extend (Cp p)) := fun q _ => (ρ.loc q).extend_tr ..
  apply (e _ h.lift).mpr ha
  rw [← Expr.map_eval ρ.tr F (Algebra.ofId _ _) _ (fun g => (ρ.extend_tr ..).symm),he,map_zero]

section
variable (hp : p.val = 3) (hm : X.Mild)
include hp

lemma Gale.two (hq : Gale X q) : q.val = 2 :=
  wild_two hp hq.ne (X.cyclo.loc _) hq.wild

include hm

lemma Gale.zero (hq : Gale X q) (h : X.Restore ρ) : hue X q ρ = 0 :=
  (h.loc q).wild hp hq.ne (X.cyclo.loc _) hq.wild hq.abel (gen ..).mem (hq.reg hm)

lemma Gale.alt (hq : Gale X q) {η : GRep Gℚ (Cp p)} (h : X.Lift η) :
    hue X q η = 0 ∨ hue X q η ^ 2 = 3 :=
  (h.loc q).wild hp hq.ne (X.cyclo.loc _) hq.wild hq.abel (gen ..).mem (hq.reg hm)

/-- Operator testing the wild hue (or zero if none). -/
lemma gale_expr :
    ∃ F : Expr p Gℚ, ∀ η, X.Lift η →
      (F.eval η.tr = 0 ∨ F.eval η.tr ^ 2 = 3) ∧
      (∀ ρ, X.Restore ρ → (palette X ρ η ↔ F.eval η.tr = 0 ∧
        ∀ q, Clear X q → hue X q η = algebraMap ℤ_[p] (Cp p) (hue X q ρ))) := by
  by_cases h : ∃ q, Gale X q
  · obtain ⟨q,hq⟩ := h
    refine ⟨Expr.X (loc q (tau X q)),fun η l => ⟨hq.alt hp hm l,fun ρ h => ⟨?_,?_⟩⟩⟩
    · exact fun e => ⟨(e q hq.toPort).trans (by rw [hq.zero hp hm h,map_zero]),
        fun _ h => e _ h.toPort⟩
    · rintro ⟨a,b⟩ q' hq'
      rcases hq'.cases with hq'|hq'
      · exact b _ hq'
      · rw [hq'.zero hp hm h,map_zero,show q'=q from Subtype.ext
          ((hq'.two hp).trans (hq.two hp).symm)]
        exact a
  · refine ⟨0,fun η _ => ⟨.inl (Expr.eval_zero _), fun _ _ => ⟨fun e =>
      ⟨Expr.eval_zero _,fun _ h => e _ h.toPort⟩,
      fun e q hq => e.2 q (hq.cases.resolve_right (fun g => h ⟨q,g⟩))⟩⟩⟩

end

/-! ## Home modes and raised slots -/

def polarity (ρ : GRep Gℚ ℤ_[p]) (q : Primes) : ℤ :=
  if ρ.tr (Frob q) = q.val+1 then 1 else -1

structure Hill (X : Start p) (ρ : GRep Gℚ ℤ_[p]) (q : Primes) : Prop where
  ne : q ≠ p
  plain : X.r.UnramAt q
  ram : ¬ ρ.UnramAt q

def home (X : Start p) (ρ : GRep Gℚ ℤ_[p]) (q : Primes) : Mode p q :=
  if X.r.UnramAt q then
    if ρ.UnramAt q then .ur
    else .st (tau X q) (polarity ρ q)
  else if Port X q then .tone (tau X q) (hue X q ρ)
  else .free

lemma polarity_sq (ρ : GRep Gℚ ℤ_[p]) (q : Primes) : polarity ρ q ^ 2 = 1 := by
  unfold polarity; split <;> decide

lemma Hill.mode (hq : Hill X ρ q) :
    home X ρ q = .st (tau X q) (polarity ρ q) := by rw [home,_root_.ite_eq_left hq.plain,_root_.ite_eq_right hq.ram]

lemma Hill.st (hq : Hill X ρ q) (h : X.Restore ρ) :
    (ρ.loc q).St (tau X q) (polarity ρ q) := by
  obtain ⟨σ,hs,t⟩ := (h.loc q).exists_st X.two_lt hq.ne hq.plain (gen X q) hq.ram
  suffices polarity ρ q = σ from this.symm ▸ t
  rw [polarity,show ρ.tr (Frob q) = _ from t.trace]
  rcases sq_eq_one_iff.mp hs with rfl|rfl <;> norm_cast
  all_goals split <;> omega

lemma hills_finite (h : X.Launch ρ) : {q | Hill X ρ q}.Finite :=
  Set.Finite.subset h.finite (fun _ h => h.ram)

lemma home_ur (hne : q ≠ p) (hu : X.r.UnramAt q) (ha : ¬ Hill X ρ q) :
    home X ρ q = .ur := by
  rw [home,_root_.ite_eq_left hu,_root_.ite_eq_left (not_not.mp (fun hr => ha ⟨hne,hu,hr⟩))]

lemma home_cert (h : X.Launch ρ) (hne : q ≠ p) :
    (home X ρ q).Valid (X.r.loc q) ∧ (home X ρ q).Allows (ρ.loc q) ∧
    Spark X (near (ρ.loc q)) (fitsGoal (home X ρ q)) := by
  unfold home
  split
  next hu =>
    split
    next hr => exact ⟨hu,hr,spark_ur hne hu hr (h.pure q hne hr)⟩
    next hr =>
      have t := Hill.st ⟨hne,hu,hr⟩ h.restore
      exact ⟨⟨hu,gen ..,polarity_sq ..⟩,t,spark_st hne hu (gen ..) (polarity_sq ..) t hr⟩
  next hu =>
    split
    next hq => exact ⟨⟨gen ..,hq.nonscalar h.mild⟩,rfl,spark_tone hne hq.abel (gen ..).mem _⟩
    next hq => exact ⟨(fun a => hq ⟨hne,a,hu⟩), trivial, Spark.basic (fun _ _ => trivial)⟩

lemma palette_home (hr : ¬ X.r.UnramAt q) {η : GRep Gℚ (Cp p)}
    (h : palette X ρ η) :
    (home X ρ q).Allows (η.loc q) := by
  rw [home,_root_.ite_eq_right hr]
  split
  next hq => exact h _ hq
  next => trivial

lemma home_transfer (hp : p.val ≠ 3) (h : X.Restore ρ) (h' : X.Restore η)
    (hne : q ≠ p) {D : Finset Primes} (ha : X.Aligned ρ η D) :
    home X η q = home X ρ q ∨
      (q ∈ D ∧ Hill X η q ∧ home X ρ q = .ur) := by
  by_cases hu : X.r.UnramAt q
  · rcases ha q hne hu with ⟨e,e'⟩|⟨hr,hη,hq⟩
    · left
      rw [home,home,_root_.ite_eq_left hu,_root_.ite_eq_left hu]
      simp only [← e]
      split
      · rfl
      next hr => rw [polarity,polarity,e' hr]
    · exact .inr ⟨hq,⟨hne,hu,hη⟩,by rw [home,_root_.ite_eq_left hu,_root_.ite_eq_left hr]⟩
  · left
    rw [home,home,_root_.ite_eq_right hu,_root_.ite_eq_right hu]
    split
    next hq => rw [hq.five hp h h']
    next => rfl

lemma mult_cases (h : X.Restore ρ) (hne : q ≠ p) (hm : ρ.Multiplicative q) :
    Hill X ρ q ∨ (Clear X q ∧ hue X q ρ = 2) := by
  by_cases hu : X.r.UnramAt q
  · exact .inl ⟨hne,hu,hm.1⟩
  · have t := h.tame_mult hne hm
    exact .inr ⟨⟨⟨hne,t.abelian,hu⟩,t⟩,hm.2 _ (gen ..).mem⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.L
