module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.LeadingCoefficient.Bases
public import OAI.AlgebraicGeometry.FunctionFieldBSD.LeadingCoefficient.Probe
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportDuality.Circ
import OAI.AlgebraicGeometry.FunctionFieldBSD.LeadingCoefficient.DetSquare
import OAI.AlgebraicGeometry.FunctionFieldBSD.LeadingCoefficient.Layer

/-!
# Common calculation at all primes, single finite level

The bridge from Selmer complexes and analytic determinants to the
BSD identity is encapsulated in `level`. This file has no complexes.
Everything happens at one highly divisible test point.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Index

open Function AddCommGroup
open Module (Basis)

variable {X Y Q S B T A E G : Type*} [AddCommGroup X] [AddCommGroup Y]
    [AddCommGroup Q] [AddCommGroup S] [AddCommGroup B] [AddCommGroup T]
    [AddCommGroup A] [AddCommGroup E] [AddCommGroup G]
    {ℓ m r c t : ℕ}

private abbrev Box (ℓ m r : ℕ) := Fin r → ZMod (ℓ^m)


private lemma integral {n : ℕ} [NeZero n] (a : ℚ) (x : ZMod n)
    (he : Circ.frac n x = ↑(a/n)) : ∃ z : ℤ, (z:ℚ) = a ∧ (z:ZMod n) = x := by
  have t : (a : Circ) = 0 := by
    have h := Circ.frac_kill n x
    rwa [he, ← AddCircle.coe_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne _))] at h
  obtain ⟨z,rfl⟩ := (AddCircle.coe_eq_zero_iff _).mp t
  rw [zsmul_eq_mul,mul_one] at *
  exact ⟨z,rfl,Circ.frac_injective _ ((Circ.frac_intCast _ _).trans he.symm)⟩

/-- Height comparison computes the small kernel on Kummer coordinates. -/
private lemma height_len [Fact ℓ.Prime] (h : X →+ Y →+ ℚ)
    (x : Fin r → X) (y : Fin r → Y) (nz : rawDet h x y ≠ 0)
    (small : padicValRat ℓ (rawDet h x y) ≤ m)
    (M : Box ℓ m r →+ Box ℓ m r)
    (trace : ∀ i j, Circ.frac (ℓ^m) (M (Pi.single i 1) j) =
      ↑(h (x i) (y j) / ((ℓ^m:ℕ):ℚ))) :
    len ℓ M.ker = padicValRat ℓ (rawDet h x y) := by
  choose z hz hz' using fun i j => integral _ _ (trace i j)
  let A : Matrix (Fin r) (Fin r) ℤ_[ℓ] := Matrix.of fun j i => z i j
  have det : (A.det : ℚ_[ℓ]) = (rawDet h x y : ℚ_[ℓ]) := by
    change PadicInt.Coe.ringHom A.det = (Rat.castHom ℚ_[ℓ]) (Matrix.of (fun i j => h (x i) (y j))).det
    rw [← Matrix.det_transpose A,RingHom.map_det,RingHom.map_det]
    congr 1
    ext i j
    change ((((z i j : ℤ) : ℤ_[ℓ])) : ℚ_[ℓ]) = _
    rw [PadicInt.coe_intCast, ← Rat.cast_intCast,hz]
    rfl
  have val : (A.det.valuation : ℤ) = padicValRat ℓ (rawDet h x y) := by
    rw [← PadicInt.valuation_coe,det,Padic.valuation_ratCast]
  have cost : InvCost A m := invCost_of_det
    (fun zero => by rw [zero, PadicInt.coe_zero] at det; exact nz (Rat.cast_eq_zero.mp det.symm))
    (Int.ofNat_le.mp (val.trans_le small))
  have mat : M = redMat m A := by
    suffices M.toZModLinearMap (ℓ^m) = (redMat m A).toZModLinearMap (ℓ^m) from
      congrArg LinearMap.toAddMonoidHom this
    apply (Pi.basisFun (ZMod (ℓ^m)) (Fin r)).ext
    intro i
    rw [Pi.basisFun_apply]
    change M _ = (A.map (PadicInt.toZModPow m)).mulVec (Pi.single i 1)
    rw [Matrix.mulVec_single_one]
    funext j
    exact (hz' i j).symm.trans (map_intCast (PadicInt.toZModPow (p:=ℓ) m) (z i j)).symm
  rw [mat,len_red_ker cost,val]


private lemma coords (b : Basis (Fin r) ℤ B) (κ : B →+ A)
    (ex : Exact ((ℓ^m) • AddMonoidHom.id B) κ) :
    ∃ k : Box ℓ m r →+ A, Injective k ∧ k.range = κ.range ∧
      ∀ i, k (Pi.single i 1) = κ (b i) := by
  let c : B →+ Box ℓ m r :=
    AddMonoidHom.pi fun i =>
      (Int.castRingHom (ZMod (ℓ^m))).toAddMonoidHom.comp
        ((Pi.evalAddMonoidHom _ i).comp b.equivFun.toLinearMap.toAddMonoidHom)
  have hs : Surjective c := by
    intro v
    choose z hz using fun i => ZMod.intCast_surjective (v i)
    obtain ⟨x,hx⟩ := b.equivFun.surjective z
    exact ⟨x,funext fun i => show (b.equivFun x i : ZMod (ℓ^m)) = _ from by rw [hx,hz]⟩
  obtain ⟨k,hk⟩ := lift_hom c hs κ (by
    intro x hx
    have h i := ZMod.intCast_zmod_eq_zero_iff_dvd (b.equivFun x i) (ℓ^m)
      |>.mp (congrFun (show c x = 0 from hx) i)
    choose z hz using h
    obtain ⟨y,hy⟩ := b.equivFun.surjective z
    exact (ex x).mpr ⟨y,b.equivFun.injective (show b.equivFun (ℓ^m • y) = _ from by
      rw [map_nsmul,hy]; funext i; simpa [nsmul_eq_mul] using (hz i).symm)⟩)
  refine ⟨k,(injective_iff_map_eq_zero _).mpr ?_,?_,?_⟩
  · intro x
    obtain ⟨y,rfl⟩ := hs x
    rw [hk,ex]
    rintro ⟨z,rfl⟩
    change c (ℓ^m • z) = 0
    rw [map_nsmul, ZModModule.char_nsmul_eq_zero]
  · ext a
    constructor
    · rintro ⟨x,rfl⟩
      obtain ⟨y,rfl⟩ := hs x
      exact ⟨y,(hk y).symm⟩
    · rintro ⟨x,rfl⟩
      exact ⟨_,hk x⟩
  · intro i
    rw [← hk]
    congr 1
    ext j
    change _ = (b.equivFun (b i) j : ZMod (ℓ^m))
    simp [Pi.single_apply, eq_comm]


private lemma small_eval [Fact ℓ.Prime] [Finite E] {d : ℕ}
    (ev : E →+ Box ℓ m r) (surj : Surjective ev)
    (kill : ∀ z : E, ℓ^m • z = 0)
    (lenE : len ℓ E ≤ len ℓ (Box ℓ m r) + len ℓ (layer ℓ m T) + t)
    (j : T →+ E) (ex : Exact ((ℓ^m) • AddMonoidHom.id T) j)
    (evj : ∀ x, ev (j x) = 0)
    (stab : ∀ x ∈ primaryComponent T ℓ, ℓ^d • x = 0) (le : d ≤ m)
    (z : E) (hz : ev z = 0) : ℓ^(d+t) • z = 0 := by
  let j' : layer ℓ m T →+ ev.ker :=
    (j.codRestrict _ evj).comp (layer ℓ m T).subtype
  have inj : Injective j' := by
    refine (injective_iff_map_eq_zero _).mpr ?_
    rintro ⟨x,hx⟩ hx'
    obtain ⟨y,rfl⟩ := (ex x).mp (congrArg (fun z : ev.ker => z.val) hx')
    exact Subtype.ext (kill_mono le (stab y (primary_of_pow (layer_le_primary hx))))
  have small : len ℓ (ev.ker ⧸ j'.range) ≤ t := by
    rw [len_ker_add_range ℓ ev, len_subgroup ℓ j'.range] at lenE
    have e : len ℓ j'.range = _ := len_range_inj ℓ inj
    have h : len ℓ ev.range = _ := len_range_surj ℓ surj
    omega
  let w : ev.ker := ⟨z,hz⟩
  have e : ℓ^t • w ∈ j'.range := by
    rw [← QuotientAddGroup.eq_zero_iff]
    change (QuotientAddGroup.mk' j'.range) _ = 0
    rw [map_nsmul]
    exact kill_len small (primary_map _ ⟨m,Subtype.ext (kill z)⟩)
  obtain ⟨⟨x,hx⟩,e⟩ := e
  rw [pow_add,mul_smul, ← show j x = ℓ^t • z from congrArg Subtype.val e,
    ← map_nsmul, stab _ (layer_le_primary hx), map_zero]


/--
Single-level leading value calculation.

* `X`, `Y`: Mordell-Weil on the two sides, height pairing `h`.
* `B`: deep Mordell-Weil; `Q`: local quotient; `T`: deep Selmer;
  `S`: Sha.
* `A`, `E`: central cohomology in degrees 1 and 2.
  The bound `lenE` comes from Euler and top (degree 3) duality.
* `G`: cohomology at a higher precision, `β` twisted Bockstein.
* `trigger`: we need either a known bound on Sha, or an upper bound
  on `len G` (in the rank=order case).
* `t`: budget for small errors, with `12t<m`, e.g. ⌊m/20⌋.
  This exact statement handles deep conditions varying with m; no passage
  to stabilized Selmer complexes.
-/
theorem level [Fact ℓ.Prime]
    [Finite Q] [Module.IsTorsionFree ℤ B]
    [Finite A] [Finite E] [Finite G]
    (h : X →+ Y →+ ℚ) (x : Fin r → X) (y : Fin r → Y)
    (hx : BasisMod x) (hd : rawDet h x y ≠ 0)
    (i : B →+ X) (loc : X →+ Q) (bd : Q →+ T) (down : T →+ S)
    (hi : Injective i) (ex : Exact i loc) (eq : Exact loc bd)
    (ed : Exact bd down) (sur : Surjective down)
    (hq : ∀ z ∈ primaryComponent Q ℓ, ℓ^c • z = 0)
    (κ : B →+ A) (π : A →+ T) (j : T →+ E)
    (eκ : Exact ((ℓ^m) • AddMonoidHom.id B) κ)
    (ek : Exact κ π)
    (ep : Exact π ((ℓ^m) • AddMonoidHom.id T))
    (ej : Exact ((ℓ^m) • AddMonoidHom.id T) j)
    (ev : E →+ (Fin r → ZMod (ℓ^m)))
    (evsur : Surjective ev) (evj : ∀ z, ev (j z) = 0)
    (kill : ∀ z : E, ℓ^m • z = 0)
    (lenE : len ℓ E ≤ len ℓ A + t)
    (ι : A →+ G) (β : A →+ E) (probe : Probes ℓ m ι β)
    (trace : ∀ p u, Circ.frac (ℓ^m) (ev (β (κ p)) u) =
      ↑(h (i p) (y u) / ((ℓ^m : ℕ) : ℚ)))
    (hc : c ≤ t) (ht : 12*t < m)
    (small : padicValRat ℓ (rawDet h x y) + c * r ≤ t)
    (trigger :
      (Finite (primaryComponent S ℓ) ∧ len ℓ (primaryComponent S ℓ) ≤ t) ∨
      (len ℓ G - len ℓ Q - m * r) + len ℓ (tor X) + c * r ≤ t) :
    Finite (primaryComponent S ℓ) ∧
    len ℓ G - len ℓ Q - m * r =
      len ℓ (primaryComponent S ℓ) - len ℓ (tor X) + padicValRat ℓ (rawDet h x y) := by
  obtain ⟨bound,b,nz,det⟩ := deep_basis h x y hx hd i loc hi ex hq
  obtain ⟨k,kinj,kr,kb⟩ := coords b κ eκ
  have range : layer ℓ m T = π.range := SetLike.ext ep
  have : Finite (layer ℓ m T) := range.symm ▸ Finite.of_surjective _ π.rangeRestrict_surjective
  have length : len ℓ A = len ℓ (Box ℓ m r) + len ℓ (layer ℓ m T) := by
    have e : len ℓ k.range = _ := len_range_inj ℓ kinj
    rw [len_exact ℓ ek,range, ← e, kr]
    rfl
  have box : len ℓ (Box ℓ m r) = (m : ℤ)*r := by simp [len,Box,mul_comm]
  have low := len_le_inj ℓ probe.inj
  have ct : c+t < m := by omega
  obtain ⟨fin,book,stab⟩ := stabilize loc bd down eq ed sur hq ct (by
    exact trigger.imp_right (fun _ => by omega))
  let M := ev.comp (β.comp k)
  have hm := height_len (ℓ:=ℓ) (m:=m) h (i ∘ b) y nz (by omega) M (by
    intro j u
    change Circ.frac _ (ev (β (k _)) u) = _
    rw [kb]
    exact trace _ _)
  have kbig a : ℓ^(c+t+t) • a ∈ k.range := by
    rw [kr]
    refine (ek _).mp ?_
    rw [map_nsmul]
    exact kill_mono (Nat.le_add_right _ _) (stab _ (layer_le_primary (n:=m) ((ep _).mpr ⟨a,rfl⟩)))
  have g := probe.length k ev kinj evsur kill (t:=c+t+t) (by omega) kbig
    (small_eval ev evsur kill (by omega) j ej evj stab ct.le)
    M (fun _ => rfl) (le_trans hm.le (by omega))
  have g' := g.trans (congrArg (len ℓ A + ·) hm)
  exact ⟨fin, by omega⟩

end OAI.AlgebraicGeometry.FunctionFieldBSD.Index
