module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Wheel.LocalDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Fiber.Local.Unramified
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GalDescent

/-!
# Trace surjectivity in the unramified case
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8

open Common CategoryTheory

namespace Wheel

open GS.NatHom
local notation "Ω" => AlgebraicClosure ℚ

variable {E : AV ℚ} {n m : ℕ} [NeZero n] [NeZero m] (W : Wheel E n)

namespace Local

open Quintic.Fiber.Local
open scoped Classical LocalIntAlgebra LocalNorm

/-- Produce cyclic packets of fixed total. -/
lemma fan {B : Type} [AddCommGroup B] (a : ZMod n) (φ : AddMonoid.End B)
    (h : φ ^ n = 1) (x : B) :
    ∃ u : ZMod n → B, ∑ i, u i = d n φ false x ∧ ∀ i, φ (u i) = u (i + a) := by
  let piece (i : ZMod n) (j : ℕ) := if j • a = i then (φ ^ j) x else 0
  refine ⟨fun i => ∑ j ∈ Finset.range n, piece i j, ?_, ?_⟩
  · rw [tr_apply, Finset.sum_comm]; simp [piece]
  intro i
  have e (j) : φ (piece i j) = piece (i+a) (j+1) := by
    simp only [piece, pow_succ', succ_nsmul, add_left_inj]
    split
    · rfl
    · rw [map_zero]
  have e' : piece (i+a) n = piece (i+a) 0 := by unfold piece; rw [h]; simp [nsmul_eq_mul]
  dsimp only
  simp_rw [map_sum,e]
  exact add_right_cancel ((Finset.sum_range_succ' ..).symm.trans
    ((Finset.sum_range_succ ..).trans (by rw [e'])))

private lemma diffNak {n : ℕ} {B : Type} [AddCommGroup B]
    (hn : IsPrimePow n ∨ n = 1) (D : AddMonoid.End B) (hD : (D + 1) ^ n = 1)
    (H : AddSubgroup B) (hH : ∀ x, n • x ∈ H)
    (hs : ∀ x ∈ H, D x ∈ H) (hg : ∀ x, ∃ y, x - D y ∈ H) :
    ∀ x, x ∈ H := by
  rcases hn with h|rfl
  swap; · simpa using hH
  obtain ⟨p,k,hp,_,rfl⟩ := (isPrimePow_nat_iff n).mp h
  obtain ⟨r,e⟩ := (Commute.one_right D).exists_add_pow_prime_pow_eq hp k
  rw [one_pow,mul_one,mul_assoc,hD,add_right_comm,eq_comm,add_eq_right] at e
  have high (x) : (D ^ (p^k * k)) x ∈ H := by
    rw [pow_mul, eq_neg_of_add_eq_zero_left e, ← mul_neg,
      (Nat.cast_commute ..).mul_pow, ← Nat.cast_pow,
      mul_ev, AddMonoid.End.natCast_apply]
    exact hH _
  have gen (a : ℕ) (x) : ∃ y, x - (D ^ a) y ∈ H := by
    induction a generalizing x with
    | zero => exact ⟨x, by simp⟩
    | succ a ih =>
      obtain ⟨y,hy⟩ := hg x
      obtain ⟨z,hz⟩ := ih y
      have := H.add_mem hy (hs _ hz)
      rw [map_sub,sub_add_sub_cancel,← mul_ev,← pow_succ'] at this
      exact ⟨z,this⟩
  intro x
  obtain ⟨y,hy⟩ := gen (p^k * k) x
  simpa only [sub_add_cancel] using H.add_mem hy (high y)

/-- An integral ring on which the cyclic trace resolution works. -/
structure Nest (K : Type) [NontriviallyNormedField K] [LocalFld K] (n : ℕ+) where
  S : Type
  [ring : CommRing S]
  [localRing : IsLocalRing S]
  [alg : Algebra (LocalInt K) S]
  inc : S →+* AlgebraicClosure K
  inc_comm : inc.comp (algebraMap (LocalInt K) S) =
    (algebraMap K _).comp (algebraMap (LocalInt K) K)
  norm_le_one (x) : ‖inc x‖ ≤ 1
  move : S →ₐ[LocalInt K] S
  period : move.toRingHom ^ (n : ℕ) = 1
  inc_frob : (localFrob K).toAlgHom.toRingHom.comp inc = inc.comp move.toRingHom
  inc_zero (g) : residueStep n g = 0 → g.toAlgHom.toRingHom.comp inc = inc
  resolves (G : GS (LocalInt K)) [G.IsSmooth] [G.FiniteType] :
    n.val.Coprime ((G.bc (IsLocalRing.residue _)).neutralι.onPts (LocalRes K)).range.index →
    Resolves n (G.mapPts move)

namespace Nest

attribute [instance] ring localRing alg

variable {K : Type} [NontriviallyNormedField K] [LocalFld K]

lemma nonempty (K : Type) [NontriviallyNormedField K] [LocalFld K] (k : ℕ+) : Nonempty (Nest K k) := by
  obtain ⟨σ,hσ⟩ := ex_τ_int (K := K) k
  let U := LocalFld.ur K k
  exact ⟨{
    S := LocalInt U
    inc := (algebraMap U (AlgebraicClosure K)).comp (algebraMap (LocalInt U) U)
    inc_comm := rfl
    norm_le_one x := x.property
    move := σ
    period := τ_int_period k σ hσ
    inc_frob := RingHom.ext fun x =>
      (τ_ext k _).symm.trans (congrArg Subtype.val (hσ x).symm)
    inc_zero g hg := RingHom.ext fun x => ((fix_step k _).mp hg) x.val
    resolves G _ _ h := resolves_integral k G h σ hσ
  }⟩

variable {k : ℕ+} (N : Nest K k)
local notation "K'" => AlgebraicClosure K
local notation "R" => LocalInt K

def ev {C : GS K} (G : GroupModel R C) : G.scheme.pts N.S →+ C.pts K' :=
  (G.generic.app _).comp (G.scheme.map N.inc N.inc_comm)

lemma ev_base {C : GS K} (G : GroupModel R C) (x : G.scheme.pts R) :
    N.ev G (G.scheme.map (algebraMap R N.S) rfl x) = C.map (algebraMap K K') rfl (G.points x) := by
  let g := algebraMap R K
  let t := G.scheme.map g rfl x
  refine Eq.trans ?_ (G.generic.naturality (algebraMap K K') (f := RingHom.id K) rfl t)
  refine congrArg (G.generic.app _) ((G.scheme.map_map (algebraMap R N.S) rfl N.inc N.inc_comm x).trans ?_)
  refine Eq.trans ?_ (G.scheme.map_map g rfl (algebraMap K K') rfl x).symm
  exact G.scheme.map_congr N.inc_comm x

lemma ev_semilinear {C : GS K} (G : GroupModel R C) (σ : N.S →ₐ[R] N.S) (g : GalAbs K)
    (h : g.toAlgHom.toRingHom.comp N.inc = N.inc.comp σ.toRingHom)
    (x : G.scheme.pts N.S) : g • N.ev G x = N.ev G (G.scheme.mapPts σ x) := by
  symm
  refine Eq.trans ?_ (G.generic.naturality _ g.toAlgHom.comp_algebraMap _)
  refine congrArg (G.generic.app _) ((G.scheme.map_map _ σ.comp_algebraMap N.inc N.inc_comm x).trans ?_)
  refine Eq.trans ?_ (G.scheme.map_map N.inc N.inc_comm _ _ x).symm
  exact G.scheme.map_congr h.symm x

lemma trace_lift {C : AV K} (G : GroupModel R C.toGS)
    (hs : G.scheme.IsSmooth) (hf : G.scheme.FiniteType)
    (ht : (G.scheme.bc (IsLocalRing.residue R)).GeomConnected ∨
      (G.IsNeron ∧ k.val.Coprime C.localTamagawa))
    (x : G.scheme.pts R) :
    ∃ y, d k (G.scheme.mapPts N.move) false y = G.scheme.map (algebraMap R N.S) rfl x := by
  have hr : Resolves k (G.scheme.mapPts N.move) := by
    rcases ht with h|⟨h,h'⟩
    · apply N.resolves
      rw [AddMonoidHom.range_eq_top.mpr _, AddSubgroup.index_top]
      · exact Nat.coprime_one_right _
      · exact (GS.isoPt (asIso ((G.scheme.bc _).neutralι)) _).surjective
    · let e := C.localNeron_spec.mapIso h (Iso.refl _)
      exact (N.resolves C.localNeron.scheme h').of_iso (e.hom.onPts N.S)
        (e.hom.naturality _ N.move.comp_algebraMap) (GS.isoPt e _).bijective
  exact hr.trace _ ((G.scheme.map_map _ rfl _ N.move.comp_algebraMap x).trans
    (G.scheme.map_congr N.move.comp_algebraMap x))

end Nest

variable {p : Nat.Primes}

local notation "K" => ℚ_[p]
local notation "R" => LocalInt K
local notation "N" => (Subtype.mk n (NeZero.pos n) : ℕ+)
local notation "Ω'" => AlgebraicClosure K
local notation "e" => algebraMap K Ω'
abbrev ratProlong (p : Nat.Primes) : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure ℚ_[p] :=
  Place.prolong (.finite (ratPlace p))
local notation "j" => ratProlong p
local notation "Ep" => AV.bc E (algebraMap ℚ K)
local notation "B" => AV.toGS Ep
local notation "frb" => localFrob K

lemma unram_zero (hu : W.Unram p) (σ : GalAbs K) (h : residueStep N σ = 0) :
    W.χj j σ = 0 := by
  obtain ⟨g,i,hi,rfl⟩ := factor_step_zero N σ h
  change (W.χ _).toAdd = _
  have hi' : W.χ (GalAbs.restrict j i) = 1 := hu _ ⟨i,hi,rfl⟩
  rw [map_mul,map_mul,hi',mul_one,map_pow,map_pow]
  change n • (W.χ _).toAdd = _
  rw [nsmul_eq_mul]
  rw [ZMod.natCast_self, zero_mul]

lemma propagate (hu : W.Unram p) {D : Type} (a : GalAbs K → D → D)
    (hm : ∀ σ g x, a (σ * g) x = a σ (a g x))
    (v : ZMod n → D)
    (hz : ∀ σ, residueStep N σ = 0 → ∀ i, a σ (v i) = v i)
    (hf : ∀ i, a frb (v i) = v (i + W.χj j frb)) :
    ∀ σ i, a σ (v i) = v (i + W.χj j σ) := by
  let P σ := ∀ i, a σ (v i) = v (i + W.χj j σ)
  have mul {σ g} (hs : P σ) (hg : P g) : P (σ*g) := by
    intro i
    rw [hm,hg,hs,add_right_comm,add_assoc]
    simp only [χj, χm, map_mul]
    rfl
  have ker σ (h : residueStep N σ = 0) : P σ := by
    intro i
    rw [hz σ h, unram_zero W hu σ h, add_zero]
  have pow (k : ℕ) : P (frb^k) := by
    induction k with
    | zero => exact ker _ (by rw [step_pow,Nat.cast_zero])
    | succ k hk => rw [pow_succ]; exact mul hk hf
  intro σ
  let k := (residueStep N σ).val
  have he := mul (ker (σ * (frb^k)⁻¹)
    (by rw [step_mul,step_inv,step_pow,ZMod.natCast_zmod_val,add_neg_cancel])) (pow k)
  rw [inv_mul_cancel_right] at he
  exact he

lemma aug_of_packet (hu : W.Unram p) (T : Nest K N)
    (G : GroupModel R B)
    (y : G.scheme.pts R) (u : ZMod n → G.scheme.pts T.S)
    (ht : ∑ i, u i = G.scheme.map (algebraMap R T.S) rfl y)
    (hf : ∀ i, G.scheme.mapPts T.move (u i) = u (i + W.χj j frb)) :
    ∃ x, W.aug.onPts K x = G.points y ∧ ∀ i, W.tuple j i x = T.ev G (u i) := by
  have hg := propagate W hu (fun g y => g • y) mul_smul (fun i => T.ev G (u i))
    (fun σ h i => (T.ev_semilinear G (.id _ _) σ (T.inc_zero σ h) (u i)).trans
      (congrArg (T.ev G) (G.scheme.map_id (u i))))
    (fun i => (T.ev_semilinear G T.move frb T.inc_frob (u i)).trans (congrArg _ (hf i)))
  obtain ⟨x,hx⟩ := W.exists_tuple j _ hg
  refine ⟨x,E.extend_injective K Ω' ?_,hx⟩
  apply (W.sum_tuple j x).symm.trans
  simp_rw [hx]
  exact (map_sum (T.ev G) u _).symm.trans ((congrArg _ ht).trans (T.ev_base G y))

lemma aug_unram (hu : W.Unram p) (G : GroupModel R B) (hg : W.GoodFor p G)
    (y : G.scheme.pts R) : ∃ x, W.aug.onPts K x = G.points y := by
  obtain ⟨T⟩ := Nest.nonempty K N
  obtain ⟨y',hy⟩ := T.trace_lift G hg.smooth hg.ft hg.tam y
  obtain ⟨u,ht,hf⟩ := fan (W.χj j frb) (G.scheme.mapPts T.move)
    (action_period _ _ _ T.period) y'
  obtain ⟨x,hx,_⟩ := aug_of_packet W hu T G y u (ht.trans hy) hf
  exact ⟨x,hx⟩

lemma aug_unram_of_coprime (hu : W.Unram p)
    (hc : n.Coprime (E.tamagawa (ratPlace p))) :
    Function.Surjective (W.aug.onPts K) := by
  let G := (Ep).localNeron
  have hg : G.IsNeron := (Ep).localNeron_spec
  intro y
  obtain ⟨y,rfl⟩ := hg.bijective_points.2 y
  exact aug_unram W hu G ⟨inferInstance,inferInstance,.inr ⟨hg,hc⟩⟩ y

end Local

namespace Local

open Quintic.Fiber.Local

/-! ### Hilbert 90 -/

section

variable {K : Type} [NontriviallyNormedField K] [LocalFld K]
local notation "K'" => AlgebraicClosure K
local notation "φ" => localFrob K

/-- Solve a cocycle factoring through residue degree. -/
private lemma cocycle_eq {A : AV K} {k : ℕ+} (hc : k.val.Coprime A.localTamagawa)
    (c : GalAbs K → A.pts K')
    (hm : ∀ g h, c (g*h) = c g + g • c h)
    (hz : ∀ g, residueStep k g = 0 → c g = 0) :
    ∃ y, ∀ g, g • y - y = c g := by
  have fact g h (e : residueStep k g = residueStep k h) : c g = c h := by
    nth_rw 1 [← mul_inv_cancel_left h g]
    rw [hm,hz (h⁻¹*g) (by rw [step_mul,step_inv,e,neg_add_cancel]), smul_zero, add_zero]
  have here : Here K k (c φ) := by
    intro g hg
    have t := fact (g*φ) φ (by rw [step_mul,hg,zero_add])
    rwa [hm,hz g hg,zero_add] at t
  let f : AddMonoid.End _ := A.mapPts (φ).toAlgHom
  have fp i x : (f^i) x = φ ^ i • x := by
    induction i with
    | zero => rw [pow_zero,pow_zero,one_smul]; rfl
    | succ i ih => rw [pow_succ',pow_succ',mul_ev,ih,mul_smul]; rfl
  have cp i : d i f false (c φ) = c (φ ^ i) := by
    simp only [tr_apply]
    induction i with
    | zero => rw [hz (φ ^ 0) (by rw [step_pow,Nat.cast_zero]), Finset.sum_range_zero]
    | succ i ih => rw [pow_succ,hm,Finset.sum_range_succ,ih,fp]
  obtain ⟨y,hy,hφ⟩ := solves_d_coprime k A hc true _ here
    ((cp k).trans (hz _ (by rw [step_pow,ZMod.natCast_self])))
  change φ • y - y = c φ at hφ
  refine ⟨y,fun g => ?_⟩
  let i := (residueStep k g).val
  have e : residueStep k g = residueStep k (φ ^ i) := by rw [step_pow,ZMod.natCast_zmod_val]
  rw [hy.eq _ _ e, fact _ _ e]
  suffices ∀ t : ℕ, (φ ^ t) • y - y = c (φ ^ t) from this i
  intro t
  induction t with
  | zero => rw [hz _ (by rw [step_pow,Nat.cast_zero]),pow_zero,one_smul,sub_self]
  | succ t ih => rw [pow_succ,hm,mul_smul,← ih,← hφ,smul_sub]; abel

-- Match the algebra tower in `Wheel.exists_tuple`, avoiding a diamond.
local instance (priority := high) : Algebra ℚ K' := AlgebraicClosure.instAlgebra K

lemma diff_unram {k : ℕ+} (j : Ω →ₐ[ℚ] K')
    (hu : ∀ g, residueStep k g = 0 → W.χj j g = 0)
    (hc : k.val.Coprime (E.bc (algebraMap ℚ K)).localTamagawa)
    (x : W.X.pts K) (hx : W.aug.onPts K x = 0) :
    ∃ y, W.s.onPts K y - y = x := by
  have ds y : W.s.onPts K' (W.diag.onPts K' y) = W.diag.onPts K' y :=
    congrArg (fun u => u.onPts K' y) W.diag_s
  have : ∃ y, W.s.onPts K' y - y = W.X.extend K K' x ∧ W.coord j 0 y = 0 := by
    have hx' : W.aug.onPts K' (W.X.extend K K' x) = 0 := by
      rw [GS.extend, onPts_mapPts, hx, map_zero]
    obtain ⟨y,hy⟩ := W.absolute.exists_diff j _ hx'
    rw [pow_one] at hy
    refine ⟨y - W.diag.onPts K' (W.coord j 0 y), ?_, ?_⟩
    · rw [map_sub, ds, sub_sub_sub_cancel_right, hy]
    · rw [map_sub, coord_diag, sub_self]
  obtain ⟨y,hy,h0⟩ := this
  have : ∀ g : GalAbs K, ∃ z, W.diag.onPts K' z = g.restrictScalars ℚ • y - y := by
    intro g
    apply W.absolute.exists_Δ j
    rw [pow_one, map_sub, onPts_smul, sub_eq_iff_eq_add.mp hy, smul_add, rat_fixed]
    abel
  choose c hcy using this
  obtain ⟨z,hz⟩ := cocycle_eq hc c (by
    intro g h
    change c (g*h) = c g + g.restrictScalars ℚ • c h
    have hi : Function.Injective (W.diag.onPts K') := W.absolute.Δ_injective j
    apply hi
    rw [hcy,map_add,onPts_smul,hcy,hcy,smul_sub,← mul_smul]
    rw [add_comm,sub_add_sub_cancel]
    rfl) (by
    intro g hg
    rw [← W.coord_diag j 0 (c g), hcy, map_sub]
    have := W.coord_res j g 0 y
    rw [hu g hg,add_zero,h0,smul_zero] at this
    rw [this,h0,sub_self])
  change E.pts K' at z
  obtain ⟨u,he⟩ := rat_desc _ (y - W.diag.onPts K' z) (by
    intro g
    have hg : g.restrictScalars ℚ • z - z = c g := hz g
    rw [smul_sub, sub_eq_sub_iff_sub_eq_sub, ← hcy, ← onPts_smul, ← map_sub, hg])
  refine ⟨u, W.X.extend_injective K K' ?_⟩
  rw [map_sub]
  unfold GS.extend at hy he ⊢
  rw [← onPts_mapPts, he, map_sub, ds, sub_sub_sub_cancel_right, hy]

end

private lemma tr_surj {K : Type} [Field K] [Algebra ℚ K]
    {W : Wheel E n} {V : Wheel E m} (L : W.Step V) (hn : IsPrimePow n ∨ n = 1)
    (hW : Function.Surjective (W.aug.onPts K))
    (hV : ∀ x, V.aug.onPts K x = 0 → ∃ y, V.s.onPts K y - y = x) :
    Function.Surjective (L.tr.onPts K) := by
  let S : AddMonoid.End _ := V.s.onPts K
  refine diffNak hn (S-1) ?_ (L.tr.onPts K).range ?_ ?_ ?_
  · have p a : (S^a : AddMonoid.End _) = (V.s ^ a).onPts K := by
      induction a with
      | zero => rw [pow_zero,pow_zero]; rfl
      | succ a ih => rw [pow_succ,pow_succ,ih]; rfl
    rw [sub_add_cancel,p]
    conv_lhs => rw [← Nat.mul_div_cancel' L.dvd, pow_mul,V.s_pow,one_pow]
    rfl
  · intro x
    have : L.tr.onPts K (L.Δ.onPts K x) = (n / m) • x :=
      congrArg (fun u => u.onPts K x) L.Δ_tr
    exact ⟨m • L.Δ.onPts K x, by rw [map_nsmul,this,← mul_smul,Nat.mul_div_cancel' L.dvd]⟩
  · rintro _ ⟨x,rfl⟩
    refine ⟨W.s.onPts K x - x, ?_⟩
    rw [map_sub]
    exact congrArg (· - _) (congrArg (fun u => u.onPts K x) L.s_tr)
  · intro x
    obtain ⟨y,hy⟩ := hW (V.aug.onPts K x)
    have he : V.aug.onPts K (L.tr.onPts K y) = V.aug.onPts K x :=
      (congrArg (fun u => u.onPts K y) L.tr_aug).trans hy
    obtain ⟨z,hz⟩ := hV (x - L.tr.onPts K y) (by rw [map_sub,he,sub_self])
    exact ⟨z,y,(congrArg (x - ·) hz |>.trans (sub_sub_cancel ..)).symm⟩

lemma tr_unram {p : Nat.Primes}
    {W : Wheel E n} {V : Wheel E m} (L : W.Step V) (hu : W.Unram p)
    (hc : n.Coprime (E.tamagawa (ratPlace p))) (hn : IsPrimePow n ∨ n = 1) :
    Function.Surjective (L.tr.onPts ℚ_[p]) := by
  refine tr_surj L hn (aug_unram_of_coprime W hu hc)
    (diff_unram V (k := ⟨n,NeZero.pos n⟩) (ratProlong p) (fun g hg => ?_) hc)
  rw [χj, ← L.lower]
  exact (congrArg _ (unram_zero W hu g hg)).trans (map_zero _)

end Local
end Wheel
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8
