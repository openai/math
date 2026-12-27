module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.North.Till.Keys
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Music.Beat
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Finite

/-!
# Traced cup as a chain pairing

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.North

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open Common Common.Hodge Module
open Function (Injective Surjective Bijective)

variable {p : Nat.Primes}

namespace Till


namespace Bell
variable {R : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
  (k : Bell p R) {M N : CRep R (Gp p)} (P : CRep.Pair M N k.T)
  {I J : Tracks} (A : Candle I M.liveTrio) (B : Candle J N.liveTrio)

def low : M.Cochain 0 →ₗ[R] N.Cochain 2 →ₗ[R] k.T.Cochain 2 :=
  LinearMap.mk₂ R
    (fun x y => ⟨fun g => P.map (M.to0.symm x) (y g),
      P.continuous_map (by fun_prop) (by fun_prop)⟩)
    (by intros; ext; simp) (by intros; ext; simp) (by intros; ext; simp) (by intros; ext; simp)

lemma low_apply (x y g) : k.low P x y g =
    P.map (M.to0.symm x) (y g) := rfl

def mid : M.Cochain 1 →ₗ[R] N.Cochain 1 →ₗ[R] k.T.Cochain 2 :=
  LinearMap.mk₂ R
    (fun x y => ⟨fun g => P.map (x (fun _ => g 0)) (N.ρ (g 0) (y (fun _ => g 1))),
      P.continuous_map (by fun_prop) (by fun_prop)⟩)
    (by intros; ext; simp) (by intros; ext; simp) (by intros; ext; simp) (by intros; ext; simp)

lemma mid_apply (x y g) : k.mid P x y g =
    P.map (x (fun _ => g 0)) (N.ρ (g 0) (y (fun _ => g 1))) := rfl

def high : M.Cochain 2 →ₗ[R] N.Cochain 0 →ₗ[R] k.T.Cochain 2 :=
  LinearMap.mk₂ R
    (fun x y => ⟨fun g => P.map (x g) (N.ρ (g 0 * g 1) (N.to0.symm y)),
      P.continuous_map (by fun_prop) (by fun_prop)⟩)
    (by intros; ext; simp) (by intros; ext; simp) (by intros; ext; simp) (by intros; ext; simp)

lemma high_apply (x y g) : k.high P x y g =
    P.map (x g) (N.ρ (g 0 * g 1) (N.to0.symm y)) := rfl

lemma low_d (x y) :
    k.t (k.mid P (M.d 0 x) y) + k.t (k.low P x (N.d 1 y)) = 0 := by
  let z : k.T.Cochain 1 := ⟨fun g => P.map (M.to0.symm x) (y g),
    P.continuous_map continuous_const y.continuous⟩
  rw [← k.good z, ← map_add]
  erw [k.T.live_d 1 z]
  apply congrArg
  refine ContinuousMap.ext fun g => ?_
  show k.mid P (M.d 0 x) y g + k.low P x (N.d 1 y) g = k.T.d 1 z g
  simp [mid_apply, low_apply, CRep.d_zero,CRep.d_one,z,
    show M.to0.symm x = x Fin.elim0 from rfl,P.comm]
  abel

lemma high_d (x y) :
    k.t (k.high P (M.d 1 x) y) = k.t (k.mid P x (N.d 0 y)) := by
  let z : k.T.Cochain 1 := ⟨fun g => P.map (x g) (N.ρ (g 0) (N.to0.symm y)),
    P.continuous_map x.continuous (by fun_prop)⟩
  rw [← sub_eq_zero, ← k.good z, ← map_sub]
  erw [k.T.live_d 1 z]
  apply congrArg
  refine ContinuousMap.ext fun g => ?_
  show k.high P (M.d 1 x) y g - k.mid P x (N.d 0 y) g = k.T.d 1 z g
  simp [mid_apply, high_apply, CRep.d_zero,CRep.d_one,z,
    show N.to0.symm y = y Fin.elim0 from rfl,P.comm]
  abel

def image2 : A.M.C.X2 →ₗ[R] M.Cochain 2 :=
  (LinearMap.ker (M.d 2)).subtype.comp A.f.f2

def beat : Music.Beat A.M B.M where
  low := ((k.low P).compr₂ k.t).compl₁₂ A.f.f0 (image2 B)
  mid := ((k.mid P).compr₂ k.t).compl₁₂ A.f.f1 B.f.f1
  high := ((k.high P).compr₂ k.t).compl₁₂ (image2 A) B.f.f0
  low_diff x y := by
    show k.t (k.mid P (A.f.f1 _) (B.f.f1 _)) +
          k.t (k.low P (A.f.f0 _) (B.f.f2 _).val) = 0
    rw [← A.f.comm0, ← B.f.comm1]
    exact k.low_d ..
  high_diff x y := by
    show k.t (k.high P (A.f.f2 _).val (B.f.f0 _)) =
          k.t (k.mid P (A.f.f1 _) (B.f.f1 _))
    rw [← A.f.comm1, ← B.f.comm0]
    exact k.high_d ..

lemma beat_low (x y) :
    (k.beat P A B).low x y = k.t (k.low P (A.f.f0 x) (B.f.f2 y)) := rfl

lemma beat_mid (x y) :
    (k.beat P A B).mid x y = k.t (k.mid P (A.f.f1 x) (B.f.f1 y)) := rfl

lemma beat_high (x y) :
    (k.beat P A B).high x y = k.t (k.high P (A.f.f2 x) (B.f.f0 y)) := rfl

def cup0 : A.M.C.H0 ≃ₗ[R] M.invariants := A.pass.h0.trans M.liveH0
def cup1 : A.M.C.H1 ≃ₗ[R] M.H1 := A.pass.h1.trans M.liveH1
def cup2 : A.M.C.H2 ≃ₗ[R] (M.H 2) := A.pass.h2.trans M.liveH2

omit [TopologicalSpace R] [IsTopologicalRing R] in
lemma cup2_q (x) :
    cup2 A (A.M.C.q2 x) = M.cochains.cls 2 (A.f.f2 x) (M.liveTrio_X2 _) := by
  change M.liveH2 (A.f.h2 (A.M.C.q2 x)) = _
  rw [A.f.h2_q2, M.liveH2_q]

lemma beat_h1 (x y) :
    (k.beat P A B).h1 x y =
      k.trace (P.cup (cup1 A x) (cup1 B y)) := by
  obtain ⟨x,rfl⟩ := A.M.C.q1_surjective x
  obtain ⟨y,rfl⟩ := B.M.C.q1_surjective y
  change _ = k.trace (P.cup (M.liveH1 (A.f.h1 (A.M.C.q1 x))) (N.liveH1 (B.f.h1 (B.M.C.q1 y))))
  rw [Music.Beat.h1_repr, beat_mid, A.f.h1_q1, B.f.h1_q1, M.liveH1_q, N.liveH1_q, P.cup_mk, k.reads]
  rfl

variable {S : Type} [CommRing S] [TopologicalSpace S] [IsTopologicalRing S] [T2Space S]
  {M' N' : CRep S (Gp p)} {A' : Candle I M'.liveTrio} {B' : Candle J N'.liveTrio}

lemma beat_specializes (l : Bell p S) (Q : CRep.Pair M' N' l.T)
    {σ : R →+* S} (c : Continuous σ)
    {f : CRep.SHom σ M M'} {g : CRep.SHom σ N N'}
    (h : ∀ x y, σ (P.map x y) = Q.map (f x) (g y))
    (i : A.Map A' f.live) (j : B.Map B' g.live) :
    (k.beat P A B).Specializes (l.beat Q A' B') i.sp j.sp where
  low x y := by
    have a : f.live.f0 (A.f.f0 x) = A'.f.f0 (i.sp.m.f0 x) :=
      congrArg (fun u => u.f0 x) i.comm
    have b : g.live.f2 (B.f.f2 y) = B'.f.f2 (j.sp.m.f2 y) :=
      congrArg (fun u => u.f2 y) j.comm
    rw [beat_low,beat_low, ← a, ← b]
    refine (k.cal.map l.cal c _ _ (fun t => ?_)).symm
    erw [low_apply, low_apply, h]
    rfl
  mid x y := by
    have a : f.live.f1 (A.f.f1 x) = A'.f.f1 (i.sp.m.f1 x) :=
      congrArg (fun u => u.f1 x) i.comm
    have b : g.live.f1 (B.f.f1 y) = B'.f.f1 (j.sp.m.f1 y) :=
      congrArg (fun u => u.f1 y) j.comm
    rw [beat_mid,beat_mid, ← a, ← b]
    refine (k.cal.map l.cal c _ _ (fun t => ?_)).symm
    erw [mid_apply, mid_apply, h, g.comm]
    rfl
  high x y := by
    have a : f.live.f2 (A.f.f2 x) = A'.f.f2 (i.sp.m.f2 x) :=
      congrArg (fun u => u.f2 x) i.comm
    have b : g.live.f0 (B.f.f0 y) = B'.f.f0 (j.sp.m.f0 y) :=
      congrArg (fun u => u.f0 y) j.comm
    rw [beat_high,beat_high, ← a, ← b]
    refine (k.cal.map l.cal c _ _ (fun t => ?_)).symm
    erw [high_apply, high_apply, h, g.comm]
    rfl

/-- Edge pairing on cohomology (0,2). -/
def surf : A.M.C.H0 →ₗ[R] B.M.C.H2 →ₗ[R] R :=
  let q := ((k.beat P A B).low.comp (LinearMap.ker A.M.C.d0).subtype).flip
  (B.M.C.lift2 q (fun y => LinearMap.ext fun x => by
    have e := (k.beat P A B).low_diff x y
    rw [show A.M.C.d0 x = 0 from x.prop,map_zero,LinearMap.zero_apply,zero_add] at e
    exact e)).flip

lemma surf_q (x y) :
    k.surf P A B x (B.M.C.q2 y) = (k.beat P A B).low x y := rfl

open _root_.CategoryTheory CategoryTheory

def probe (x : A.M.C.H0) : N ⟶ k.T where
  hom := P.map (cup0 A x)
  cont := P.continuous_map continuous_const continuous_id
  comm g y := by rw [← P.comm, (cup0 A x).prop g]

lemma surf_eq (x y) :
    k.surf P A B x y = k.trace ((k.probe P A x).H 2 (cup2 B y)) := by
  obtain ⟨y,rfl⟩ := B.M.C.q2_surjective y
  rw [surf_q,cup2_q,CRep.Hom.H,CochainComplex.homologyMap_cls,k.reads]
  rfl

lemma high_surf (x) (y : B.M.C.H0) :
    (k.beat P A B).high x y = k.surf P.flip B A y (A.M.C.q2 x) := by
  rw [surf_q,beat_high,beat_low]
  congr 1
  refine ContinuousMap.ext fun t => ?_
  show P.map _ (N.ρ _ (cup0 B y)) = P.map _ (cup0 B y)
  rw [(cup0 B y).prop _]

end Bell

namespace Bell

variable (k : Bell p (ZMod p))

private lemma mod_cyc : k.T.IsCycl (p.val ^ 1) where
  cyclic := show CyclicOf _ (ZMod p) from
    ⟨NeZero.ne _,inferInstance,(Nat.card_zmod _).trans (pow_one _).symm⟩
  rho g x := by
    let y := (cyc ℚ_[p] p g).val
    let a := (cycMod ℚ_[p] (p.val ^ 1) g).val.val
    change k.χ g * x = a • (x : ZMod p)
    have h : y - a ∈ RingHom.ker (PadicInt.toZModPow 1) := by
      simp [a,y,cyc_toZModPow]
    rw [PadicInt.ker_toZModPow,Ideal.mem_span_singleton,pow_one] at h
    obtain ⟨u,e⟩ := h
    dsimp only [y] at e
    rw [k.eq, sub_eq_iff_eq_add.mp e]
    simp

lemma full : Bijective k.trace := by
  have := k.T.finite_H_local 2
  rw [Nat.bijective_iff_surjective_and_card, Nat.card_zmod,
      k.mod_cyc.cyclic_H_two.card, pow_one]
  exact ⟨k.onto,rfl⟩

variable {M N : CRep (ZMod p) (Gp p)} [Finite M] [DiscreteTopology M]
    [Finite N] [DiscreteTopology N]
  (P : CRep.Pair M N k.T)
  {I J : Tracks} (A : Candle I M.liveTrio) (B : Candle J N.liveTrio)

lemma shore (d : P.map.Nondegenerate) : (k.surf P A B).Nondegenerate := by
  have := N.finite_H_local 2
  have := Finite.of_equiv _ (cup2 B).symm.toEquiv
  refine CyclicOf.nondegenerate
    (Y := ZMod p) k.mod_cyc.cyclic (fun x hx => ?_) ?_
  · apply (cup0 A).injective
    rw [map_zero]
    apply Subtype.ext
    refine d.1 _ fun y => ?_
    let f := k.probe P A x
    change f.hom y = 0
    by_contra c
    have h : Surjective f.hom := by
      intro z
      refine ⟨((z : ZMod p) / f.hom y) • y, ?_⟩
      rw [map_smul]
      exact div_mul_cancel₀ _ c
    obtain ⟨w,hw⟩ := k.onto 1
    obtain ⟨u,rfl⟩ := CRep.surjective_H_local_two f h w
    obtain ⟨u,rfl⟩ := (cup2 B).surjective u
    exact one_ne_zero (hw.symm.trans (by rw [← surf_eq,hx]))
  · rw [Nat.card_congr (cup0 A).toEquiv, Nat.card_congr (cup2 B).toEquiv,
        P.card_two k.mod_cyc d, Nat.card_congr M.h0Equiv.toEquiv]

lemma perfect (d : P.map.Nondegenerate) : (k.beat P A B).Perfect where
  low_left x c hx := by
    refine congrArg Subtype.val ((k.shore P A B d).1 ⟨x,c⟩ fun y => ?_)
    obtain ⟨y,rfl⟩ := B.M.C.q2_surjective y
    exact hx y
  low_right y hy :=
    B.M.C.q2_eq_zero.mp ((k.shore P A B d).2 _ (fun x => hy x x.prop))
  high_right y c hy := by
    refine congrArg Subtype.val ((k.shore P.flip B A ⟨d.2,d.1⟩).1 ⟨y,c⟩ fun x => ?_)
    obtain ⟨x,rfl⟩ := A.M.C.q2_surjective x
    rw [← high_surf]
    exact hy x
  mid_left x c hx := by
    apply (A.M.C.q1_eq_zero (x := ⟨x,c⟩)).mp
    apply (cup1 A).injective
    rw [map_zero]
    refine (P.nondegenerate_cup k.mod_cyc d).1 _ fun y => ?_
    obtain ⟨y,rfl⟩ := (cup1 B).surjective y
    obtain ⟨y,rfl⟩ := B.M.C.q1_surjective y
    apply k.full.1
    rw [map_zero,← beat_h1,Music.Beat.h1_repr]
    exact hx y y.prop

end Bell

end Till
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.North
