module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Crystal.AC
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Crystal.Frame.Height
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FiniteHeightDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Frobenius
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Crystal.Test.Log
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.ST

/-!
# Crystalline periods by evaluation of Dieudonné functions
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Crystal

open Hodge IsLocalRing
open scoped BSD.LocalIntAlgebra

variable {p : Nat.Primes} {K : Base p} (s : Setup K)

namespace Setup

variable {G H : GS (LocalInt K)}

abbrev special (K : Base p) (G : GS (LocalInt K)) := G.bc (residue _)
abbrev M (G : GS (LocalInt K)) := s.F.M (special K G)

def pt (n : ℕ) : G.intTate K →+ Pt (special K G) s.i where
  toFun x := ⟨G.map s.red s.sq (x n), n,
    (map_nsmul (G.map s.red s.sq) _ (x n)).symm.trans (by rw [Tate.pow_smul]; exact map_zero _)⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_zero' := Subtype.ext (map_zero _)


private lemma exists_pair (d : s.M G) (x : G.intTate K) :
    ∃ a : ACris p, ∀ n, Val.cls p n a = d.app s.i (s.pt n x) := by
  have hz : s.pt 0 x = 0 := by
    apply Subtype.ext
    exact (congrArg (G.map s.red s.sq) x.zero').trans (map_zero _)
  apply Val.exists_limit _ _ (by rw [hz,map_zero])
  intro n
  erw [← map_nsmul (d.app s.i)]
  apply congrArg
  exact Subtype.ext ((map_nsmul (G.map s.red s.sq) _ _).symm.trans
    (congrArg _ (x.step' n)))

@[no_expose] def pair (d : s.M G) (x : G.intTate K) := (s.exists_pair d x).choose

lemma cls_pair (d : s.M G) (x : G.intTate K) (n) :
    Val.cls p n (s.pair d x) = d.app s.i (s.pt n x) :=
  (s.exists_pair d x).choose_spec n

lemma add_left (d e : s.M G) (x : G.intTate K) :
    s.pair (d+e) x = s.pair d x + s.pair e x := Val.ext_cls p (by simp [cls_pair])

lemma add_right (d : s.M G) (x y : G.intTate K) :
    s.pair d (x+y) = s.pair d x + s.pair d y := Val.ext_cls p (by simp [cls_pair])

lemma smul_left (a : s.F.W) (d : s.M G) (x : G.intTate K) :
    s.pair (a • d) x = s.i.r a * s.pair d x := Val.ext_cls p (by simp [cls_pair,Val.cls_mul]; intro; rfl)

lemma smul_right (a : ℤ_[p]) (d : s.M G) (x : G.intTate K) :
    s.pair d (a • x) = a • s.pair d x := by
  let f : G.intTate K →+ ACris p :=
    AddMonoidHom.mk' _ (s.add_right d)
  change f (a • x) = a • f x
  apply ext_complete p
  intro n
  obtain ⟨b,h⟩ := appr_dvd a n
  rw [← Nat.cast_pow] at h
  rw [sub_eq_iff_eq_add.mp h,add_smul,mul_smul,map_add,add_smul,mul_smul]
  repeat rw [Nat.cast_smul_eq_nsmul]
  rw [map_nsmul,map_nsmul,add_sub_add_right_eq_sub, ← smul_sub,nsmul_eq_mul,Nat.cast_pow]
  exact dvd_mul_right ..

lemma phi (n : ℕ) (hn : p.val^n=Nat.card (LocalRes K))
    (d : s.M G) (x : G.intTate K) :
    ACris.phi^[n] (s.pair d x) =
      s.pair (s.F.pull (special K G).frob d) x := by
  rw [← AC.φ_r]
  apply Val.ext_cls p; intro
  erw [← Val.map_cls p (AC.φ p n).r, cls_pair, cls_pair,
    ← d.naturality _ (s.fixPhi n hn)]
  change d.app _ _ = d.app _ _
  apply congrArg
  refine Subtype.ext ((special K G).map_congr (hj:=qfrob_comp _) ?_ _)
  ext1; rw [AC.φ_s,hn,qfrob_apply]

lemma gal (g : GalAbs K) (d : s.M G) (x : G.intTate K) :
    K.iota g • s.pair d x = s.pair d (G.intTateAction K g x) := by
  rw [← AC.gal_r]
  apply Val.ext_cls p; intro n
  erw [← Val.map_cls p (AC.gal (K.iota g)).r, cls_pair, cls_pair,
    ← d.naturality _ (s.fixGal g)]
  apply congrArg
  apply Subtype.ext
  change G.map _ _ (G.map _ _ (x n)) = G.map _ _ (G.map (K.actCpInt g).toRingHom _ (x n))
  rw [G.map_map,G.map_map]
  apply G.map_congr
  exact RingHom.ext (fun z => (s.smul _ z).symm)

open CategoryTheory

lemma natural [G.IsSmooth] [G.FiniteType] [G.Separated]
    [H.IsSmooth] [H.FiniteType] [H.Separated]
    (u : G ⟶ H) (d : s.M H) (x : G.intTate K) :
    s.pair (s.F.pull (u.bc (residue _)) d) x = s.pair d (u.intTateMap K x) := by
  apply Val.ext_cls p; intro n
  rw [cls_pair,cls_pair]
  change d.app _ _ = _
  apply congrArg
  exact Subtype.ext (u.naturality _ s.sq (x n))

section characters

variable {l : G.TateChar K} (c : G.CharPacket K l)
variable {X : Test p}

private def eval (a : (AC p).Hom X) :
    Pt ((special K G).bc s.i.s) a →+ Additive X.Sˣ :=
  c.app (a.s.comp s.red) (congrArg (a.s.comp ·) s.sq) ⟨1,(pow_one _).trans X.p_zero⟩

private def val (a : (AC p).Hom X) :
    Pt ((special K G).bc s.i.s) a →+ Test.MP X :=
  (s.eval c a).codRestrict _ (fun x =>
    let ⟨n,h⟩ := x.property
    ⟨n,by rw [← map_nsmul, show _ • x = 0 from Subtype.ext h,map_zero]⟩)

private def chi : D (AC p) ((special K G).bc s.i.s) where
  app a := (Test.log _).comp (s.val c a)
  natural _ j x := Test.log_map j
    (congrArg (fun z => z.toMul.val) (c.naturality _ _ _ _ j.s rfl rfl x).symm)

private lemma chi_val (x : G.intTate K) (n) :
    Test.mc (s.val c (AC p).id (s.pt n x)) = s.red (l x n).toMul.val :=
  congrArg (fun z => z.toMul.val) (c.pairing s.red s.sq ⟨1, (pow_one _).trans (AC p).p_zero⟩ x n)

end characters

private lemma eval_log (a : ℤ_[p]) (n)
    (y : Test.MP (AC p)) (hy : Test.mc y = s.red (zetaTate p a n).toMul.val) :
    Test.log _ y = Val.cls p n (p^s.e * (a • ACris.t p) : ACris p) := by
  obtain ⟨z,hz⟩ : ∃ z, z^(p.val^n)=epsPow p a := by
    clear hy
    induction n with
    | zero => exact ⟨_,by rw [pow_zero,pow_one]⟩
    | succ n ih =>
      obtain ⟨z,h⟩ := ih
      obtain ⟨w,rfl⟩ := TiltInt.phi.surjective z
      exact ⟨w,by rw [pow_succ',pow_mul, ← TiltInt.phi_apply,h]⟩
  let u := algebraMap _ (ACris p) (AInf.teich z)
  have pow : u^(p.val^n) = algebraMap _ (ACris p) (AInf.uPow p a) := by
    rw [show u=_ from rfl,← map_pow,← map_pow,hz]; rfl
  have th : ACris.θ u = (zetaTate p a n).toMul.val := by
    rw [show u=_ from rfl,ACris.θ_ainf,AInf.θ_teich]
    apply Subtype.ext
    rw [coe_zetaTate, ← epsPow_coord, ← hz]
    change Tilt.sharp z.val = Tilt.coord n (z.val ^ _)
    rw [map_pow,Tilt.coord_pow]
  rw [← th,s.theta] at hy
  obtain ⟨m,hm,h⟩ := ((Filter.eventually_ge_atTop (2*n+1)).and (Test.log_spec hy.symm)).exists
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show n≤m by omega)
  erw [← h, ← Val.cls_step p n k,Val.cls_eq, ← pow_mul, ← pow_add,
    show s.e+(n+k) = n+(k+s.e) by omega,pow_add p.val,pow_mul,pow,
    ← mul_assoc, ← pow_add, ← ACris.log_uPow]
  exact (pow_dvd_pow _ (show n+k ≤ 2*(k+s.e)-1 by omega)).trans
    ((ACris.nearOne_uPow p a).dvd_error (ACris.regular_p p) _)

/-- The characters supply a period decomposition: integral inverse up to p^e times t. -/
theorem decompose (h : (special K G).FiniteHeight) (r : G.IntTateResults K)
    (l : G.intTate K →ₗ[ℤ_[p]] ℤ_[p])
    {ι : Type*} [Fintype ι] (b : Module.Basis ι s.F.W (s.M G)) :
    ∃ z : ι → ACris p, ∀ x, ∑ i, z i * s.pair (b i) x =
      p^s.e * (l x • ACris.t p) := by
  have := charP_localRes K p
  let c := r.pairing.some.packet ((zetaTate p).toLinearMap ∘ₗ l)
  have : Complete p (AC p).R := inferInstanceAs (Complete p (ACris p))
  obtain ⟨z,hz⟩ := s.F.span h b s.i (s.chi c)
  refine ⟨z,fun x => Val.ext_cls p (fun n => ?_)⟩
  rw [← s.eval_log (l x) n _ (s.chi_val c x n)]
  change _ = (s.chi c).app (AC p).id (s.pt n x)
  rw [← hz,D.sum_app,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Val.cls_mul,cls_pair]; rfl

end Setup
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Crystal
