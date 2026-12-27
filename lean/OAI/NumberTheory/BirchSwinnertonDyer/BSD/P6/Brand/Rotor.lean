module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Brand.Gal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalGalois
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Conj
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Conj
import OAI.NumberTheory.BirchSwinnertonDyer.Frobenius
import OAI.NumberTheory.BirchSwinnertonDyer.Inertia
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Tame

/-!
# Ramification and normalized tame generators

The generator is only required to generate after passing to
finite p-primary images (for p away from q). This lets us
normalize by the chosen auxiliary quotient whenever it is
nontrivial.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Brand

open Common

section
variable (p q : Nat.Primes) (m : Finset Nat.Primes)

@[simp] lemma tip_conj : tip p q qbarConj = 1 := by
  simp [tip_apply]

@[simp] lemma tips_conj : tips p m qbarConj = 1 := by
  funext q
  exact tip_conj p q.val

lemma cyc_full (x) :
    ∃ g ∈ (ratPlace p).inertia, cyc ℚ p g = x := by
  have : ∃ g ∈ localInertia (ratPlace p).Completion,
      cyc (ratPlace p).Completion p g = x :=
    cyc_surjective_localInertia p x
  obtain ⟨g,h,e⟩ := this
  exact ⟨(ratPlace p).loc g,⟨g,h,rfl⟩,(cyc_loc (ratPlace p) p g).trans e⟩

lemma tip_full (x) :
    ∃ g ∈ (ratPlace q).inertia, tip p q g = x := by
  obtain ⟨y,rfl⟩ := discLog_surjective p q x
  have e : (ratPlace q).inertia.map (cycMod ℚ q.val) = ⊤ := by
    suffices H : ∀ n : ℕ, ∀ [NeZero n], n = (ratPlace q).p.val^1 →
        (ratPlace q).inertia.map (cycMod ℚ n) = ⊤ from H q.val (pow_one _).symm
    rintro n i rfl
    exact inertia_cycMod_prime_pow _ 1
  have : y ∈ (ratPlace q).inertia.map (cycMod ℚ q.val) := by rw [e]; trivial
  obtain ⟨g,hg,rfl⟩ := this
  exact ⟨g,hg,rfl⟩

private lemma apart (h : q ≠ p) : ¬ q.val ∣ p.val := fun e =>
  h (Subtype.ext ((Nat.prime_dvd_prime_iff_eq q.prop p.prop).mp e))

lemma cyc_frob (h : q ≠ p) :
    (cyc ℚ p (ratPlace q).arithFrob).val = q.val :=
  cyc_arithFrob (ratPlace q) h

lemma tip_unram {r} (h : r ≠ q) {g} (hg : g ∈ (ratPlace r).inertia) :
    tip p q g = 1 := by
  rw [tip_apply,cycMod_inertia _ (apart q r h) hg,map_one]

lemma tip_frob {r} (h : r ≠ q) (x : (ZMod q.val)ˣ) (hx : x.val = r.val) :
    tip p q (ratPlace r).arithFrob = discLog p q x :=
  congrArg _ (Units.ext ((cycMod_arithFrob (ratPlace r) (apart q r h)).trans hx.symm))

lemma tips_inertia {g} (hg : g ∈ (ratPlace q).inertia) :
    tips p m g = leaf p m q ^ (tip p q g).toAdd.val := by
  funext r
  by_cases h : q = r.val
  · subst q; simp [tips_apply,leaf,cog_pow]
  · simp [tips_apply,leaf,Ne.symm h,tip_unram p r.val h hg]

lemma tips_p {g} (hg : g ∈ (ratPlace p).inertia) :
    tips p m g = 1 := by
  rw [tips_inertia p p m hg,show tip p p g = 1 from Subsingleton.elim _ _]
  simp

end

section
variable {p : Nat.Primes} (τ : Branch p) (m : Finset Nat.Primes) {q : Nat.Primes}

@[simp] lemma gal_conj : (gal τ qbarConj).val = sign τ := by
  simp [gal_apply]

@[simp] lemma galAux_conj : (galAux τ m qbarConj).val = sign τ := by
  simp [val_galAux]

lemma gal_unram (h : q ≠ p) {g} (hg : g ∈ (ratPlace q).inertia) :
    gal τ g = 1 := by
  rw [gal_apply,cyc_inertia _ h hg,map_one]

lemma galAux_inertia (h : q ≠ p) {g} (hg : g ∈ (ratPlace q).inertia) :
    galAux τ m g = gen p m q ^ (tip p q g).toAdd.val := by
  apply Units.ext
  simp [val_galAux,gen,gal_unram τ h hg,tips_inertia p q m hg]

lemma galAux_unram (h : q ≠ p) (hq : q ∉ m) {g} (hg : g ∈ (ratPlace q).inertia) :
    galAux τ m g = 1 := by
  rw [galAux_inertia τ m h hg,gen_off p m hq,one_pow]

lemma galAux_p {g} (hg : g ∈ (ratPlace p).inertia) :
    (galAux τ m g).val = scalar p m (gal τ g).val := by
  simp [val_galAux,tips_p p m hg]

end

private def seed (q : Nat.Primes) : GalAbs ℚ :=
  (ratPlace q).loc (exists_tame_generator _ le_rfl (isClosed_localInertia _)).choose

private lemma seed_mem (q) : seed q ∈ (ratPlace q).inertia :=
  ⟨_,(exists_tame_generator _ le_rfl (isClosed_localInertia _)).choose_spec.1,rfl⟩

variable (p q : Nat.Primes)

section
variable (h : q ≠ p) {H : Type*} [Group H] (φ : GalAbs ℚ →* H)
  (lc : IsLocallyConstant φ)
  (hp : ∀ g ∈ (ratPlace q).inertia, ∃ n : ℕ, φ g ^ (p.val ^ n) = 1)
include h lc hp

private lemma wild {σ} (hw : σ ∈ localWild (ratPlace q).Completion) :
    φ ((ratPlace q).loc σ) = 1 := by
  let v := ratPlace q
  let : CharP (LocalRes v.Completion) q.val := v.charP_localRes
  have hr : (p.val : LocalRes v.Completion) ≠ 0 :=
    mt (CharP.cast_eq_zero_iff _ q.val _).mp (apart p q h)
  obtain ⟨n,hn⟩ := hp (v.loc σ) ⟨σ,localWild_le_inertia _ hw,rfl⟩
  have hnbr : (φ ∘ v.loc) ⁻¹' {1} ∈ nhds 1 :=
    (lc.comp_continuous v.loc.continuous _).mem_nhds (by simp)
  obtain ⟨m,hm,hmem⟩ := exists_pow_wild (ℓ:=p) hr hw hnbr
  have he : φ (v.loc σ) ^ m = 1 := by simpa using hmem
  have g : (p.val ^ n).gcd m = 1 :=
    (Padic.norm_natCast_eq_one_iff.mp hm).pow_left n
  simpa only [g,pow_one] using pow_gcd_eq_one.mpr ⟨hn,he⟩

private lemma seed_pow {g} (hg : g ∈ (ratPlace q).inertia) :
    ∃ n : ℕ, φ (seed q) ^ n = φ g := by
  let v := ratPlace q
  let Z := Subgroup.zpowers (φ (seed q))
  let S := Z.comap (φ.comp v.loc.toMonoidHom)
  have H : localInertia v.Completion ≤ S := by
    apply (exists_tame_generator _ le_rfl (isClosed_localInertia _)).choose_spec.2
    · exact ⟨lc.comp_continuous v.loc.continuous (Z : Set H)ᶜ⟩
    · exact Subgroup.mem_zpowers _
    · intro σ hσ
      change φ (v.loc σ) ∈ Z
      rw [wild p q h φ lc hp hσ.2]
      exact Z.one_mem
  obtain ⟨n,hn⟩ := hp _ (seed_mem q)
  have o : IsOfFinOrder (φ (seed q)) := isOfFinOrder_iff_pow_eq_one.mpr
    ⟨_,pow_pos p.prop.pos n,hn⟩
  obtain ⟨σ,hσ,rfl⟩ := hg
  exact o.mem_powers_iff_mem_zpowers.mpr (H hσ)

/-- Frobenius relation in finite p-primary inertia images. -/
lemma rotor_frob {f}
    (hf : (ratPlace q).arithFrob⁻¹ * f ∈ (ratPlace q).inertia)
    {g} (hg : g ∈ (ratPlace q).inertia) :
    φ (f * g) = φ (g ^ q.val * f) := by
  let v := ratPlace q
  have base : φ (v.arithFrob * g) = φ (g ^ q.val * v.arithFrob) := by
    obtain ⟨σ,hσ,rfl⟩ := hg
    have w := frob_mul_mod_wild hσ
    rw [v.card_localRes] at w
    have e := wild p q h φ lc hp w
    simp only [map_mul,map_inv,map_pow] at e ⊢

    exact mul_inv_eq_iff_eq_mul.mp (inv_mul_eq_one.mp e).symm
  let i := v.arithFrob⁻¹ * f
  have k : φ (i*g) = φ (g*i) := by
    obtain ⟨a,ea⟩ := seed_pow p q h φ lc hp (g:=i) hf
    obtain ⟨b,eb⟩ := seed_pow p q h φ lc hp hg
    rw [map_mul,map_mul φ g,← ea,← eb,← pow_add,← pow_add,add_comm]
  rw [show f = v.arithFrob * i by simp [i], mul_assoc, map_mul,k,← map_mul,
    ← mul_assoc,map_mul,base,← map_mul,mul_assoc]
end

private lemma calibration :
    ∃ n : ℕ, p.val.Coprime n ∧ tip p q (seed q ^ n) = cog p q := by
  by_cases h : q = p
  · subst q
    exact ⟨1,Nat.coprime_one_right _,Subsingleton.elim _ _⟩
  obtain ⟨g,hg,e⟩ := tip_full p q (cog p q)
  obtain ⟨n,hn⟩ := seed_pow p q h (tip p q)
    (fun S => (isOpen_discrete S).preimage (continuous_tip p q))
    (fun g _ => ⟨_,disc_pow p q _⟩) hg
  rw [e] at hn
  have kill (x) : x ^ (p.val ^ power p q) = (1 : Disc p q) :=
    disc_pow p q _
  cases hl : power p q with
  | zero =>
    have H (x) : x = (1 : Disc p q) := by simpa [hl] using kill x
    exact ⟨1,Nat.coprime_one_right _,(H _).trans (H _).symm⟩
  | succ l =>
    refine ⟨n,p.prop.coprime_iff_not_dvd.mpr ?_, by rw [map_pow,hn]⟩
    rintro ⟨d,rfl⟩
    have k : cog p q ^ (p.val^l) = 1 := by
      rw [← hn,mul_comm p.val d,pow_mul,← pow_mul (_^d),← pow_succ']
      simpa only [hl] using kill ((tip p q (seed q))^d)
    have k' := orderOf_dvd_of_pow_eq_one k
    rw [cog_order,gain,hl, Nat.pow_dvd_pow_iff_le_right p.prop.one_lt] at k'
    exact Nat.not_succ_le_self l k'

def rotor : GalAbs ℚ :=
  seed q ^ (calibration p q).choose

lemma rotor_mem : rotor p q ∈ (ratPlace q).inertia :=
  Subgroup.pow_mem _ (seed_mem q) _

@[simp] lemma tip_rotor : tip p q (rotor p q) = cog p q :=
  (calibration p q).choose_spec.2

lemma rotor_pow (h : q ≠ p) {H : Type*} [Group H] (φ : GalAbs ℚ →* H)
    (lc : IsLocallyConstant φ)
    (hp : ∀ g ∈ (ratPlace q).inertia, ∃ n : ℕ, φ g ^ (p.val ^ n) = 1)
    {g} (hg : g ∈ (ratPlace q).inertia) :
    ∃ n : ℕ, φ g = φ (rotor p q) ^ n := by
  obtain ⟨a,ea⟩ := seed_pow p q h φ lc hp hg
  obtain ⟨i,e⟩ := hp _ (seed_mem q)
  let k := (calibration p q).choose
  have c : k.Coprime (p.val^i) := ((calibration p q).choose_spec.1.pow_left _).symm
  let u := ZMod.unitOfCoprime k c
  let b := (u⁻¹.val * (a : ZMod (p.val^i))).val
  have z : (a : ZMod (p.val^i)) = (k*b : ℕ) := by
    rw [Nat.cast_mul, show (k : ZMod (p.val^i)) = u.val from rfl]
    simp [b,← mul_assoc]
  refine ⟨b, ?_⟩
  rw [rotor,map_pow,← pow_mul,← ea]

  exact pow_eq_pow_iff_modEq.mpr
    (((ZMod.natCast_eq_natCast_iff ..).mp z).of_dvd (orderOf_dvd_of_pow_eq_one e))

@[simp] lemma tips_rotor (m) :
    tips p m (rotor p q) = leaf p m q := by
  funext r
  by_cases h : q = r.val
  · subst q; simp [tips_apply,leaf]
  · simp [tips_apply,leaf,Ne.symm h,tip_unram p r.val h (rotor_mem p q)]

lemma galAux_rotor (h : q ≠ p) (τ : Branch p) (m : Finset Nat.Primes) :
    galAux τ m (rotor p q) = gen p m q := by
  apply Units.ext
  simp [val_galAux,gal_unram τ h (rotor_mem p q),gen]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Brand
