module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Contact.Arc
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Contact.Conductor


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Contact

open BSD.Common Cubic _root_.CategoryTheory CategoryTheory AlgebraicGeometry

variable {V : WeierstrassCurve ℤ} {S T K : Type}
variable [CommRing S] [CommRing T] [Field K]
variable {E : EC ℚ} {P : Biext E.toGS E.toGS}
variable {n : ℕ}

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Contact.Flag

variable [NeZero n] {p q : Nat.Primes} {v : Place ℚ}
variable (B : Book V E P) (W : Wheel E.toAV n)

variable {b : ℕ}

lemma coin_symbol_pos (hb : 0 < b) : W.symbol infinity (atPlace _ (coin hb)) = 0 :=
  symbol_pos W _ (by rw [coin_value]; exact_mod_cast hb)

lemma soluble_of_divisions (y : Mark V) (real : B.SolubleAt W y infinity)
    (ram : ∀ p, ¬ W.Unram p → ∃ x, n • x = y.pt (O p)) :
    B.Soluble W y := by
  intro v
  cases v with
  | infinite i => cases i; exact real
  | finite p =>
    by_cases h : W.Unram p
    · exact B.soluble_unram W h
    · exact B.soluble_div W (finite p) (inc p) (ram p h)

open Function

lemma sum_artin (m : ℕ) (a : ℚˣ) (f : Place ℚ → QModZ)
    (h : ∀ v, f v = W.symbol v (atPlace _ a) - m • digit W.weight b v) :
    ∑ᶠ v, f v = -(m • artin W.weight b) := by
  have d : HasFiniteSupport (fun v => m • digit W.weight b v) :=
    (digit_support W.weight b).subset fun v hv e => hv (by simp [e])
  rw [finsum_congr h,finsum_sub_distrib (W.symbol_support _) d, W.symbol_sum, zero_sub,
      artin,smul_finsum' _ (digit_support ..)]

namespace Pattern

variable (r : Pattern)

structure Tuned : Prop where
  degree : IsPrimePow n
  level : r.D = modulus W.weight n

namespace Tuned

variable {W r} (t : r.Tuned W)
include t

lemma high (h : ¬ W.Unram p) :
    p.val ^ depth p n (conductor W.weight p) ∣ r.D := by
  rw [t.level]
  exact depth_dvd W p h

lemma supports : p.val ∣ r.D ↔ ¬ W.Unram p := by rw [t.level,dvd_modulus]

lemma cop (h : ¬ W.Unram p) : ¬ p.val ∣ r.b :=
  p.prop.coprime_iff_not_dvd.mp (r.cop.of_dvd_right (t.supports.mpr h)).symm

section

variable (L : Book r.first E P)
variable {m : ℕ} (hn : n = 2*m+1)
include hn

lemma soluble_one : L.Soluble W r.one := by
  refine soluble_of_divisions L W _ (L.soluble_split W (split W ⟨m,hn⟩)) ?_
  intro p h
  obtain ⟨x,e,_⟩ := r.one_lift m n hn (thick W p t.degree h) (t.high h)
  exact ⟨x,e⟩

lemma one_ram (h : ¬ W.Unram p) :
    L.fee W r.one r.one (finite p) =
      W.symbol (finite p) (atPlace _ (coin r.bpos ^ m)) := by
  obtain ⟨s,d,e⟩ := r.diagonal_first L m hn (thick W p t.degree h)
    (not_two W p ⟨m,hn⟩ h) (t.high h)
  obtain ⟨u,hu⟩ := integral_unit p (t.cop h)
  have eb : incU p u = atPlace (finite p) (coin r.bpos) :=
    Units.ext (by rw [coin_value]; change inc p u = _; rw [hu,map_natCast])
  have hy := t.soluble_one L hn
  rw [L.fee_diag W hy hy _ d, map_pow, ← eb, ← map_pow (incU p) u m]
  exact agree W p s (u^m) (by rw [e,Units.val_pow_eq_pow_val,hu,map_pow,map_natCast])

lemma one_formula (v : Place ℚ) :
    L.fee W r.one r.one v =
      W.symbol v (atPlace _ (coin r.bpos ^ m)) - m • digit W.weight r.b v := by
  have hy := t.soluble_one L hn
  cases v with
  | infinite i =>
    cases i
    have s := split W ⟨m,hn⟩
    rw [L.fee_split W hy hy s, W.symbol_split _ s,digit,smul_zero,sub_zero]
  | finite p =>
    by_cases h : W.Unram p
    · rw [L.fee_unram W hy hy h (r.one.chart_self _),map_pow,W.symbol_pow,
          read_digit W p h,sub_self]
    · rw [t.one_ram L hn h,digit_zero _ p (t.cop h),smul_zero,sub_zero]

theorem odd :
    L.Soluble W r.one ∧
      W.contact P (L.pt r.one) (L.pt r.one) = -(m • artin W.weight r.b) := by
  have s := t.soluble_one L hn
  exact ⟨s,(L.fee_sum W s s).symm.trans (sum_artin W m _ _ (t.one_formula L hn))⟩

end

section

variable (L : Book r.second E P) (hn : Even n)
include hn

lemma three : n.Coprime 3 := by
  obtain ⟨k,e⟩ := prime_power t.degree Nat.prime_two (even_iff_two_dvd.mp hn)
  rw [e]
  exact Nat.Coprime.pow_left k (by decide)

lemma divisions (h : ¬ W.Unram p) :
    (∃ x, n • x = r.start.pt (O p)) ∧ (∃ x, n • x = r.middle.pt (O p)) :=
  r.divide_pair (thick W p t.degree h) (t.high h) (t.three hn)

lemma soluble_two : L.Soluble W r.start ∧ L.Soluble W r.middle := by
  obtain ⟨y,z,-⟩ := r.real_pair L hn (t.three hn)
  exact ⟨soluble_of_divisions L W _ (L.soluble_div W infinity (.id ℝ) y)
      (fun _ h => (t.divisions hn h).1),
    soluble_of_divisions L W _ (L.soluble_div W infinity (.id ℝ) z)
      (fun _ h => (t.divisions hn h).2)⟩

lemma two_real :
    L.fee W r.start r.middle infinity = L.fee W r.start r.start infinity := by
  obtain ⟨y,z⟩ := t.soluble_two L hn
  obtain ⟨-,-,s,w,hs,hw,h⟩ := r.real_pair L hn (t.three hn)
  rw [L.fee_diag W y y infinity hs,L.fee_diag W y z infinity hw,eq_comm,
      ← sub_eq_zero,← W.symbol_div]
  exact symbol_pos W (s/w) (by simpa)

lemma two_ram (h : ¬ W.Unram p) :
    L.fee W r.start r.middle (finite p) - L.fee W r.start r.start (finite p) =
      W.symbol (finite p) (atPlace _ (coin r.bpos / coin r.pos)) := by
  obtain ⟨y,z⟩ := t.soluble_two L hn
  let c := conductor W.weight p
  have hc := (thick W p t.degree h).pos
  have := level_local p hc
  have := cut_local p hc
  have m := r.met (ink p c) (vanishes p ((pow_dvd_pow _ (Nat.le_add_right ..)).trans (t.high h)))
  let a : ℚˣ →* ℚ_[p]ˣ := atPlace (finite p)
  have e : inc p (Contact.t (r.middle.pt (O p) - r.start.pt (O p))) =
      (a (coin r.pos) / a (coin r.bpos)).val := by
    erw [(Book.collision_near (a := algebraMap ℤ (O p)) (cut p c) rfl m).map_t (inc p) rfl,
        map_sub,Mark.map,Mark.map,(r.touch _).2,Units.val_div_eq_div_val,coin_value,coin_value]
  rw [L.fee_collision W y z p r.apart_rat (t.divisions hn h).1 (cut p c) _ m
        (agree W p) _ e, map_div,W.symbol_div,W.symbol_div,neg_sub]
  rfl

lemma two_formula (v : Place ℚ) :
    L.fee W r.start r.middle v - L.fee W r.start r.start v =
      W.symbol v (atPlace _ (coin r.bpos / coin r.pos)) - digit W.weight r.b v := by
  obtain ⟨y,z⟩ := t.soluble_two L hn
  cases v with
  | infinite i =>
    cases i
    rw [t.two_real L hn, sub_self, map_div,W.symbol_div,coin_symbol_pos,coin_symbol_pos,
        digit,sub_zero,sub_zero]
  | finite p =>
    by_cases h : W.Unram p
    · have d := mt (t.supports (p := p)).mp (not_not.mpr h)
      rw [L.fee_unram W y z h (r.disjoint d),L.fee_unram W y y h (r.start.chart_self _),
        map_div,W.symbol_div,read_digit W p h,read_digit W p h,
        digit_zero _ p d,sub_zero,sub_zero,sub_self]
    · rw [t.two_ram L hn h,digit_zero _ p (t.cop h),sub_zero]

theorem even :
    L.Soluble W r.start ∧ L.Soluble W r.middle ∧
      W.contact P (L.pt r.start) (L.pt r.middle - L.pt r.start) = -artin W.weight r.b := by
  obtain ⟨y,z⟩ := t.soluble_two L hn
  refine ⟨y,z,?_⟩
  rw [← L.mixed_sum W y z, ← one_smul ℕ (artin ..)]
  refine sum_artin W 1 (coin r.bpos / coin r.pos) _ (fun v => ?_)
  rw [t.two_formula L hn,one_smul]

end
end Tuned
end Pattern

lemma open_book (V : WeierstrassCurve ℤ) [(V.map (algebraMap ℤ ℚ)).IsElliptic] :
    ∃ E P, Nonempty (Book V E P) := by
  let E := ec (V.map (algebraMap ℤ ℚ))
  obtain ⟨P,s⟩ := E.exists_seal
  obtain ⟨B,_⟩ := exists_book (V := V) s (upgrade (V.map (algebraMap ℤ ℚ)))
  exact ⟨_,_,⟨B⟩⟩

section

variable (hn : IsPrimePow n) (χ : GalAbs ℚ → ZMod n) (surj : Surjective χ)
variable (F : (A : AV ℚ) → Wheel A n) (coherent : ∀ A, (F A).χm = χ)

include hn surj coherent

lemma tuning (x : QModZ) (hx : n • x = 0) :
    ∃ r : Pattern, ∀ E : EC ℚ,
      r.Tuned (F E.toAV) ∧ artin (F E.toAV).weight r.b = x := by
  let U := F (AV.trivial ℚ)
  have su : Surjective U.χm := (coherent _).symm ▸ surj
  let D := modulus U.weight n
  obtain ⟨b,h,o,c,e⟩ := prescribe_artin U su hn hx (2*D^3)
  let r : Pattern := ⟨D,b,modulus_pos _,o,c,h.trans_le (Nat.le_self_pow (by decide) _)⟩
  refine ⟨r, fun E => ?_⟩
  have g : (F E.toAV).weight = U.weight :=
    Br.Char.ext fun σ => by rw [Wheel.weight_val,Wheel.weight_val, coherent, coherent]
  exact ⟨⟨hn, by rw [g]⟩,g.symm ▸ e⟩

/-- Prescribe any n-torsion contact pairing for a prime power n
and any cyclic quotient (given as a coherent family of wheels).
For odd n the two inputs can be equal. -/
theorem prescribe (x : QModZ) (hx : n • x = 0) :
    ∃ (E : EC ℚ) (P : Biext E.toGS E.toGS) (y z : E.pts ℚ), EC.Seal E P ∧
      (F E.toAV).absolute.IsLocal y ∧ (F E.toAV).absolute.IsLocal z ∧
      (F E.toAV).contact P y z = x ∧ (Odd n → z = y) := by
  rcases Nat.even_or_odd n with h | ⟨m,h⟩
  · obtain ⟨r,g⟩ := tuning hn χ surj F coherent (-x) (by rw [smul_neg,hx,neg_zero])
    obtain ⟨E,P,⟨L⟩⟩ := open_book r.second
    obtain ⟨y,z,e⟩ := (g E).1.even L h
    rw [(g E).2,neg_neg] at e
    exact ⟨_,_,_,_,L.sealed,y,z.sub y,e,fun ho => (Nat.not_even_iff_odd.mpr ho h).elim⟩
  · obtain ⟨r,g⟩ := tuning hn χ surj F coherent (2 • x) (by rw [smul_comm,hx,smul_zero])
    obtain ⟨E,P,⟨L⟩⟩ := open_book r.first
    obtain ⟨y,e⟩ := (g E).1.odd L h
    refine ⟨_,_,_,_,L.sealed,y,y,?_,fun _ => rfl⟩
    rw [e,(g E).2,neg_eq_iff_add_eq_zero, ← mul_smul,mul_comm, ← succ_nsmul, ← h,hx]

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Contact
