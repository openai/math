module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Grid
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Propagation
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.SemiAV
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FiniteFiber
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ProductTopology

/-!
Analytic lifts from the division labels.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Division
open BSD.Common CategoryTheory Set Filter Topology BSD.P2


open scoped BSD.Common.Analytic
open Propagation Module

variable {T : Tower} {G : GS ℚ} {ι : Type} [Fintype ι]
  {S U V : DivTable T} {D : Division T G} {b : Module.Basis ι ℤ G.betti}
  {σ : AlgebraicClosure ℚ →ₐ[ℚ] ℂ} {n : ℕ+}


local notation "Ω" => AlgebraicClosure ℚ

abbrev Base (G : GS ℚ) := G.bc (algebraMap ℚ Ω)

def multi (G : GS ℚ) (n : ℕ+) : (Base G).space ⟶ (Base G).space where
  app a y := (n : ℕ) • (show (Base G).pt a from y)
  naturality i h y := (map_nsmul ((Base G).map i h) _ (show (Base G).pt _ from y)).symm

def back (G : GS ℚ) (σ : Ω →ₐ[ℚ] ℂ) : G.pts ℂ →+ (Base G).pt σ.toRingHom :=
  G.map (.id ℂ) (Subsingleton.elim ..)

lemma back_cont : Continuous (back G σ) := by
  have h {a b : ℚ →+* ℂ} (e : a = b) : Continuous (G.space.transport e) := by
    subst b; rw [show ⇑(G.space.transport (rfl : a = a)) = id from funext (Sch.transport_rfl _)]; exact continuous_id
  exact h (Subsingleton.elim ..)

lemma back_inj : Function.Injective (back G σ) := G.map_injective _ _

lemma mapped (y) :
    back G σ (G.mapPts σ y) = (Base G).map (f:=.id Ω) σ.toRingHom rfl y :=
  G.map_map σ.toRingHom (Subsingleton.elim ..) _ _ y

def here (U : DivTable T) (σ : Emb) (a : U.I) := T.O.map σ rfl (U.pt a)

def aim (D : Division T G) (σ : Emb) : T.O.pt σ → G.pts ℂ := Propagation.target (Y:=G.space) D.f σ

lemma back_aim (D : Division T G) (x) :
    back G σ (D.aim σ.toRingHom x) = D.f.app σ.toRingHom x := by
  rw [aim,target_eq]; exact (G.space.transport _).left_inv _

lemma aimed (D : Division T G) (a : U.I) :
    D.aim σ.toRingHom (here U σ.toRingHom a) = G.mapPts σ (D.target a) :=
  target_map (Y:=G.space) D.f σ.toRingHom _

lemma back_div {x} {y : G.pts ℂ}
    (h : (n:ℕ) • y = D.aim σ.toRingHom x) :
    (n:ℕ) • back G σ y = D.f.app σ.toRingHom x := by rw [← map_nsmul,h,back_aim]

variable [G.IsSemiAV]

lemma find_point (a : U.I) {y : G.pts ℂ}
    (h : (n:ℕ) • y = D.aim σ.toRingHom (here U σ.toRingHom a)) :
    ∃ j : U.Index n, j.base = a ∧ G.mapPts σ (D.divPoint j) = y := by
  let t : (Base G).pt (.id Ω) := D.target a
  let f := multi G n
  have hf : (f.app (.id Ω) ⁻¹' {t}).Finite := by
    refine (finite_range (fun j : U.Index n => D.divPoint j)).subset ?_
    intro z hz
    let j : U.Index n := ⟨a,D.lift n (U.pt a) z hz,D.proj ..⟩
    exact ⟨j,(D.divPoint_eq j z hz).mpr rfl⟩
  obtain ⟨z,hz,e⟩ := Sch.descends_finite_fiber f t hf σ.toRingHom (back G σ y)
    ((back_div h).trans (D.f.naturality σ.toRingHom rfl (U.pt a)))
  let j : U.Index n := ⟨a,D.lift n (U.pt a) z hz,D.proj ..⟩
  refine ⟨j,rfl,back_inj (σ:=σ) ?_⟩
  rw [(D.divPoint_eq j z hz).mpr rfl,mapped]
  exact e

private def fn (D : Division T G) (n : ℕ+) :
    Sch.fiberProd (multi G n) D.f ⟶ (T.X n).toSch where
  app _ z := D.lift n z.val.2 z.val.1 z.prop
  naturality i h _ := D.natural n i h _ _ _ _

lemma avatar {C : Scene T} (A : C.Access σ.toRingHom) {f : C.D → G.pts ℂ}
    (hf : Continuous f) (he : ∀ y, (n:ℕ) • f y = D.aim σ.toRingHom (A.π y)) :
    ∃ g : C.D → (T.X n).pt σ.toRingHom, A.Lift g ∧
      ∀ (U : DivTable T) (a : U.Index n) y, A.π y = here U σ.toRingHom a.base →
        (g y = (T.X n).map σ.toRingHom rfl a.pt ↔ G.mapPts σ (D.divPoint a) = f y) := by
  let q (y) : (Sch.fiberProd (multi G n) D.f).pt σ.toRingHom :=
    ⟨⟨back G σ (f y),A.π y⟩,back_div (he y)⟩
  have hq : Continuous q :=
    (Sch.fiberSquare _ _).continuous_iff.mpr ⟨back_cont.comp hf,A.cont⟩
  let g := (D.fn n).app σ.toRingHom ∘ q
  refine ⟨g,⟨((D.fn n).continuous_app _).comp hq,fun y => D.proj ..⟩,fun U a y hy => ?_⟩
  have imp (b : U.Index n) (hb : b.base = a.base) (h : G.mapPts σ (D.divPoint b) = f y) :
      g y = (T.X n).map σ.toRingHom rfl b.pt := by
    let X := Sch.fiberProd (multi G n) D.f
    let w : X.pt (.id Ω) := ⟨⟨_,_⟩,D.divPoint_spec b⟩
    have e : X.map σ.toRingHom rfl w = q y :=
      Subtype.ext (Prod.ext ((mapped _).symm.trans (congrArg _ h))
        (show here U σ.toRingHom b.base = A.π y by rw [hb,hy]))
    rw [show g y = _ from congrArg ((D.fn n).app _) e.symm,(D.fn n).naturality]
    exact congrArg _ (D.lift_divPoint b)
  refine ⟨fun e => ?_, imp a rfl⟩
  obtain ⟨b,hb,h⟩ := find_point a.base ((he y).trans (congrArg _ hy))
  have he : a = b := DivTable.Index.pt_injective ((T.X n).map_injective _ _ (e.symm.trans (imp b hb h)))
  exact he.symm ▸ h

namespace Grid
variable (A : D.Grid b σ U n)

def slot (a : U.Index n) (i : ι) : Fin n := ⟨A.label a i,A.lt _ _⟩

def key (a : U.Index n) := (a.base,A.slot a)

lemma key_bijective : Function.Bijective A.key := by
  constructor
  · intro x y e
    obtain ⟨e,e'⟩ := Prod.mk.inj e
    have el : A.label x = A.label y := funext fun i => congrArg Fin.val (congrFun e' i)
    have hd : G.mapPts σ (D.divPoint x) = G.mapPts σ (D.divPoint y) := by
      rw [← A.label_spec x, ← A.label_spec y, e, el]
    have hp : D.divPoint x = D.divPoint y := G.map_injective _ _ hd
    exact DivTable.Index.pt_injective (by
      rw [← D.lift_divPoint x, ← D.lift_divPoint y]
      congr 1; rw [e])
  · rintro ⟨a,j⟩
    let z := A.offset a + ∑ i, (j i).val • (b i).val
    have h : (n:ℕ) • phase G n z = D.aim σ.toRingHom (here U σ.toRingHom a) := by
      rw [nsmul_phase, map_add, A.on_base, exp_period_nat, add_zero, aimed]
    obtain ⟨x,rfl,e⟩ := find_point _ h
    have hel := A.label_eq x (fun i => (j i).val) (fun i => (j i).isLt) e.symm
    exact ⟨x,Prod.ext rfl (funext fun i => Fin.ext (congrFun hel i))⟩

open scoped Fin.CommRing

lemma shift (j : Fin n) :
    ∃ e : Equiv.Perm (U.Index n), ∀ a, (e a).base = a.base ∧
      ∀ i, A.slot (e a) i = A.slot a i + j := by
  let k := Equiv.ofBijective _ A.key_bijective
  let s := Equiv.prodCongr (Equiv.refl U.I) (Equiv.addRight (fun _ : ι => j))
  let e := k.trans (s.trans k.symm)
  refine ⟨e,fun a => ?_⟩
  have h : k (e a) = s (k a) := k.apply_symm_apply _
  exact ⟨congrArg Prod.fst h, congrFun (congrArg Prod.snd h)⟩

lemma marginal (i : ι) (f : Fin n → ℝ) :
    (n:ℕ) * ∑ a, f (A.slot a i) * a.mult = (∑ j, f j) * T.deg n := by
  have e (j : Fin n) :
      ∑ a, f (A.slot a i + j) * a.mult = ∑ a, f (A.slot a i) * a.mult := by
    obtain ⟨e,h⟩ := A.shift j
    refine Eq.trans ?_ (Equiv.sum_comp e (fun a => f (A.slot a i) * a.mult))
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [(h a).2 i, DivTable.Index.mult, DivTable.Index.mult,(h a).1]
  have t := Finset.sum_congr (s₁:=Finset.univ) rfl (fun j _ => e j)
  rw [Finset.sum_const, Finset.card_univ,Fintype.card_fin, nsmul_eq_mul, Finset.sum_comm] at t
  rw [← t, ← U.sum_mult_index, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_mul]
  exact congrArg (· * _) (Equiv.sum_comp (Equiv.addLeft (A.slot a i)) f)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Division.Grid
