module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.AInf.Theta
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Disk.Zigzag.Koszul
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Disk.Zigzag.Ghost


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Common BSD.Common.Hodge

namespace BSD.P4.Disk.Zigzag

structure Tube (p : Nat.Primes) where
  R : Type
  [comm : CommRing R]
  d : W p R
  regular : IsRegular (p : R)
  reg_gh : ∀ n, IsRegular (gh n d)
  complete : IsAdicComplete (both (p : R) (gh 0 d)) R

attribute [instance] Tube.comm

variable {p : Nat.Primes}

@[ext] structure Hom (X Y : Tube p) where
  r : X.R →+* Y.R
  assoc : Associated (WittVector.map r X.d) Y.d

variable {X Y Z V : Tube p}

namespace Hom

def id (X : Tube p) : Hom X X :=
  ⟨RingHom.id _, by rw [WittVector.map_id]; exact Associated.refl _⟩

def comp (g : Hom Y Z) (f : Hom X Y) : Hom X Z :=
  ⟨g.r.comp f.r, (f.assoc.map (WittVector.map g.r)).trans g.assoc⟩

lemma rid : (id X).r = RingHom.id _ := rfl

lemma rcomp (g : Hom Y Z) (f : Hom X Y) : (g.comp f).r = g.r.comp f.r := rfl

lemma id_comp (f : Hom X Y) : (id Y).comp f = f := rfl
lemma comp_id (f : Hom X Y) : f.comp (id X) = f := rfl
lemma comp_assoc (h : Hom Z V) (g : Hom Y Z) (f : Hom X Y) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl

lemma assoc_gh (f : Hom X Y) (n : ℕ) :
    Associated (f.r (gh n X.d)) (gh n Y.d) := by
  rw [← gh_map]
  exact f.assoc.map _

end Hom

def ideal {R : Type} [CommRing R] (d : W p R) : Ideal R := both p (gh 0 d)

abbrev Tube.I (X : Tube p) : Ideal X.R := ideal X.d
instance : IsAdicComplete X.I X.R := X.complete

variable {R S : Type} [CommRing R] [CommRing S]

lemma both_le {a b : R} {I : Ideal R} (ha : a ∈ I) (hb : b ∈ I) : both a b ≤ I :=
  Ideal.span_le.mpr (by rintro x (rfl|rfl); exacts [ha, hb])

lemma both_eq {a b c : R} (h : Associated b c) : both a b = both a c :=
  le_antisymm
    (both_le (left_mem _ _) (Ideal.mem_of_dvd _ h.symm.dvd (right_mem _ _)))
    (both_le (left_mem _ _) (Ideal.mem_of_dvd _ h.dvd (right_mem _ _)))

lemma map_ideal (f : R →+* S) (d : W p R) : (ideal d).map f = ideal (WittVector.map f d) := by
  rw [ideal, map_both, ideal, map_natCast, gh_map]

lemma Hom.map_I (f : Hom X Y) : X.I.map f.r = Y.I := by
  dsimp [Tube.I, ideal]
  rw [map_both, map_natCast, both_eq (f.assoc_gh 0)]

lemma Tube.reg_d (X : Tube p) : IsRegular X.d := reg_ghost X.regular X.reg_gh

instance : IsAdicComplete (Ideal.span {(p : X.R)}) X.R :=
  complete_elem X.I (Ideal.le_radical (left_mem _ _))

/-- Flat in our sense. -/
abbrev Tube.Flat (X : Tube p) : Prop := Pair (p : X.R) (gh 0 X.d)

lemma pair_same {a b : R} (ha : Pair (p : R) a) (h : (p : R) ∣ b-a) : Pair (p : R) b :=
  ⟨ha.regular, fun c hc => ha.mod _ (by
    rw [← sub_sub_cancel b a, sub_mul]
    exact dvd_sub hc (dvd_mul_of_dvd_left h _))⟩

abbrev flatTube (d : W p R) (hc : IsAdicComplete (ideal d) R)
    (h : Pair (p : R) (gh 0 d)) : Tube p where
  R := R
  d := d
  regular := h.regular
  reg_gh n := by
    have : IsAdicComplete (Ideal.span {(p : R)}) R :=
      complete_elem (ideal d) (Ideal.le_radical (left_mem _ _))
    exact (pair_same (h.pow_right _) (gh_mod d n)).regular_right
  complete := hc

/-- Under the base crystalline point. -/
abbrev Tube.Cold (X : Tube p) : Prop := Associated X.d p

lemma Hom.cold (f : Hom X Y) (h : X.Cold) : Y.Cold := by
  exact f.assoc.symm.trans (by simpa using h.map (WittVector.map f.r))

abbrev coldHom (hx : X.Cold) (hy : Y.Cold) (f : X.R →+* Y.R) : Hom X Y :=
  ⟨f, Associated.trans (by simpa using hx.map (WittVector.map f)) hy.symm⟩

abbrev coldTube (hp : IsRegular (p : R)) [hc : IsAdicComplete (Ideal.span {(p : R)}) R] :
    Tube p where
  R := R
  d := p
  regular := hp
  reg_gh n := by simpa only [map_natCast] using hp
  complete := by simpa [both]

/-- Witt lift of the leg at frequency p. -/
def eqn (p : Nat.Primes) : W p (AInf p) := te p (AInf.z p ^ p.val) - p

lemma gh_eqn₀ : gh 0 (eqn p) = AInf.z p ^ p.val - p := by
  rw [eqn, map_sub, gh_te, pow_zero, pow_one, map_natCast]

lemma assoc₀ : Associated (gh 0 (eqn p)) (AInf.xi p 1) := by
  have := (AInf.associated_xi_zero p).symm.map AInf.phi
  rw [map_sub, AInf.phi_z, map_natCast, AInf.phi_xi] at this
  rw [gh_eqn₀]
  exact this

lemma eqn_complete : IsAdicComplete (ideal (eqn p)) (AInf p) := by
  have eq : ideal (eqn p) =
      (both (p : AInf p) (AInf.z p)).map AInf.phi.toRingHom := by
    rw [ideal, gh_eqn₀, map_both, map_natCast,
      show AInf.phi.toRingHom (AInf.z p) = _ from AInf.phi_z p]
    refine le_antisymm
      (both_le (left_mem _ _) (Ideal.sub_mem _ (right_mem _ _) (left_mem _ _)))
      (both_le (left_mem _ _) ?_)
    simpa using Ideal.add_mem _ (right_mem (p : AInf p) (AInf.z p ^ p.val - p))
      (left_mem _ _)
  rw [eq]
  apply (IsAdicComplete.congr_ringEquiv _ AInf.phi).mpr
  infer_instance

lemma eqn_pair : Pair (p : AInf p) (gh 0 (eqn p)) := by
  apply AInf.pair
  exact (assoc₀.map AInf.red).ne_zero_iff.mpr (AInf.red_xi_ne_zero p _)

/-- Our prism at A_inf. -/
abbrev Start (p : Nat.Primes) := flatTube (eqn p) eqn_complete eqn_pair

abbrev Mark (X : Tube p) := Hom (Start p) X

lemma mk_assoc_ghost (n : ℕ) :
    Associated (gh n (eqn p)) (AInf.xi p (n+1)) := by
  induction n with
  | zero => simpa using assoc₀ (p := p)
  | succ n ih =>
    have := ih.map AInf.phi
    rw [eqn, map_sub, gh_te, map_natCast, map_sub, map_pow, map_pow, AInf.phi_z,
      map_natCast, AInf.phi_xi] at this
    rw [eqn, map_sub, gh_te, map_natCast, pow_succ' p.val, pow_mul, Nat.cast_succ]
    exact this

lemma mark_xi (x : Mark X) (n : ℕ) : Associated (x.r (AInf.xi p (n+1))) (gh n X.d) :=
  ((mk_assoc_ghost n).symm.map x.r).trans (x.assoc_gh n)

lemma mark_assoc (x y : Mark X) {i : ℤ} (hi : 1 ≤ i) :
    Associated (x.r (AInf.xi p i)) (y.r (AInf.xi p i)) := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = n+1 := ⟨(i-1).toNat, by omega⟩
  exact (mark_xi _ _).trans (mark_xi _ _).symm

lemma mark_gh (x : Mark X) :
    Associated (x.r (AInf.z p)^p.val - p) (gh 0 X.d) := by
  have h : Associated (x.r (gh 0 (eqn p))) (gh 0 X.d) := x.assoc_gh _
  rwa [gh_eqn₀, map_sub, map_pow, map_natCast] at h

lemma mark_mem (x : Mark X) : x.r (AInf.z p)^p.val ∈ X.I := by
  have h := Ideal.mem_of_dvd X.I (mark_gh x).symm.dvd (right_mem _ _)
  simpa using X.I.add_mem h (left_mem _ _)

lemma mark_complete (x : Mark X) : IsAdicComplete (Ideal.span {x.r (AInf.z p)}) X.R :=
  complete_elem X.I ⟨_, mark_mem x⟩

lemma mark_pair (x : Mark X) (h : X.Flat) : Pair (p : X.R) (x.r (AInf.z p)) := by
  refine ⟨h.regular, fun a ha => h.mod a ?_⟩
  have e : (p : X.R) ∣ x.r (AInf.z p)^p.val * a :=
    ha.trans (mul_dvd_mul_right (dvd_pow_self _ p.2.ne_zero) _)
  exact dvd_trans (by rw [sub_mul]; exact dvd_sub e (dvd_mul_right ..))
    (mul_dvd_mul_right (mark_gh x).dvd _)

/-- Frobenius on A_inf gives a Witt lift. -/
lemma a_lift :
    ∃ f : AInf p →+* W p (AInf p), (∀ t, f (AInf.teich t) = te p (AInf.teich t)) ∧
      f (gh 0 (eqn p)) = eqn p := by
  let F := (AInf.phi (p := p)).toRingHom
  obtain ⟨f, hf⟩ := ghost_lift eqn_pair.regular F (fun a => by
    rw [← AInf.red_eq_zero, map_sub, map_pow]
    exact sub_eq_zero.mpr (AInf.red_phi a))
  have h (t) : f (AInf.teich t) = te p (AInf.teich t) := by
    apply gh_ext eqn_pair.regular
    intro n
    rw [hf, gh_te]
    induction n with
    | zero => rw [pow_zero, pow_zero, pow_one]; rfl
    | succ n ih =>
      rw [pow_succ', show ∀ a, (F * F ^ n) a = F ((F ^ n) a) from fun _ => rfl, ih, map_pow,
        show F (AInf.teich t) = _ from AInf.phi_teich _, TiltInt.phi_apply, map_pow,
        pow_succ', pow_mul]
  exact ⟨f, h, by rw [gh_eqn₀, map_sub, map_pow, map_natCast, eqn, map_pow, AInf.z, h]⟩

/-- Galois action on our prism. -/
def spin (g : Gp p) : Mark (Start p) where
  r := MulSemiringAction.toRingHom _ _ g
  assoc := by
    obtain ⟨f, h, e⟩ := a_lift (p := p)
    let r : AInf p →+* AInf p := MulSemiringAction.toRingHom _ _ g
    have ha := ((assoc₀.map r).trans
      ((AInf.smul_xi_associated p g _).trans assoc₀.symm)).map f
    rw [e, gh_eqn₀, map_sub, map_pow, map_natCast, map_sub, map_pow, map_natCast] at ha
    have et : f (r (AInf.z p)) = te p (r (AInf.z p)) := by
      change f (g • (AInf.teich _)) = te p (g • (AInf.teich _))
      rw [← AInf.teich_smul, h]
    rw [et, ← map_pow, ← map_pow] at ha
    change Associated (WittVector.map r (eqn p)) (eqn p)
    rw [eqn, map_sub, map_natCast, te, WittVector.map_teichmuller]
    exact ha

end BSD.P4.Disk.Zigzag

end OAI.NumberTheory.BirchSwinnertonDyer
