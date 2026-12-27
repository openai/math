module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Palette.Bits
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PadicLog

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Dim
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Canonical

/-! # Plane intersection -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Palette
open BSDSpec.P8.VII P6.Star.Two Common

local notation "k" => ZMod 2

section LogBasis

/-!
The local logarithms of P and W form a basis over ℚ₂, and indeed the whole
log image is the lattice on that basis. We prove saturation directly: dyadic
integer combinations of logs lift to points (openness/closedness), and a
lift that is a double forces both coefficients even by the square classes.
-/

open Filter Topology

variable {G : Type} [AddCommGroup G] {F : Type} [Field F]
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℚ_[2] V]
  (read : G →+ Sq F) (log : G →+ V)
  (cl : IsClosed (log.range : Set V))


open PadicInt (toZMod)

private lemma rem (a : ℤ_[2]) : (2 : ℤ_[2]) ∣ a - (toZMod a).val := by
  have h := PadicInt.toZMod_spec a
  rwa [PadicInt.maximalIdeal_eq_span_p, Nat.cast_ofNat, Ideal.mem_span_singleton] at h

private lemma coe_two : ((2 : ℤ_[2]) : ℚ_[2]) = 2 := by
  simpa using (PadicInt.coe_natCast (p := 2) 2)

include cl

private lemma lift (x : G) (a : ℤ_[2]) :
    ∃ y, log y = (a : ℚ_[2]) • log x ∧ read y = act (read x) (toZMod a) := by
  obtain ⟨b,e⟩ := rem a
  obtain ⟨z,hz⟩ : (b : ℚ_[2]) • log x ∈ log.range := by
    refine PadicInt.denseRange_natCast.induction_on b ?_ ?_
    · exact cl.preimage (by fun_prop)
    · intro n
      exact ⟨n • x, by simp [Nat.cast_smul_eq_nsmul]⟩
  refine ⟨2 • z + (toZMod a).val • x, ?_, by simp [act_apply]⟩
  rw [map_add,map_nsmul,map_nsmul,hz]
  conv => rhs; rw [sub_eq_iff_eq_add.mp e]
  push_cast
  rw [add_smul,mul_smul,Nat.cast_smul_eq_nsmul]
  rw [coe_two,two_smul,two_smul]

variable [Finite log.ker] (two : ∀ x : G, (2 : ℕ) • x = 0 → x = 0)
include two


variable (p w : G)

private lemma reduce (a b : ℤ_[2]) {x : G}
    (h : log x = (a : ℚ_[2]) • log p + (b : ℚ_[2]) • log w) :
    read x = act (read p) (toZMod a) + act (read w) (toZMod b) := by
  obtain ⟨r,hr,er⟩ := lift read log cl p a
  obtain ⟨s,hs,es⟩ := lift read log cl w b
  have surj : Function.Surjective (nsmulAddMonoidHom (α := log.ker) 2) :=
    Finite.surjective_of_injective ((injective_iff_map_eq_zero _).mpr fun y g =>
      Subtype.ext (two _ (congrArg Subtype.val g)))
  obtain ⟨z,hz⟩ := surj ⟨x - (r + s), by rw [AddMonoidHom.mem_ker,map_sub,map_add,hr,hs,h,sub_self]⟩
  rw [← er, ← es, ← map_add, ← sub_eq_zero, ← map_sub,
    show x - (r+s) = 2 • z.val from congrArg Subtype.val hz.symm,map_nsmul,Sq.two_nsmul]


local notation "T" => ℚ_[2] × ℚ_[2]

private def tandem : (T) →ₗ[ℚ_[2]] V where
  toFun t := t.1 • log p + t.2 • log w
  map_add' _ _ := by simp [add_smul]; abel
  map_smul' _ _ := by simp [smul_add,mul_smul]

omit cl two in
private lemma bit (x : ℚ_[2]) (h : ‖x+x‖ ≤ 1) (e : toZMod (p:=2) ⟨x+x,h⟩ = 0) :
    ‖x‖ ≤ 1 := by
  have g := rem ⟨x+x,h⟩
  rw [e,ZMod.val_zero,Nat.cast_zero,sub_zero] at g
  obtain ⟨z,hz⟩ := g
  have g : x + x = 2 * (z : ℚ_[2]) := by
    conv => rhs; congr; rw [← coe_two]
    exact congrArg Subtype.val hz
  rw [← two_mul, mul_right_inj' (two_ne_zero' _)] at g
  rw [g]; exact z.property

variable (free : ∀ i l, act (read p) i + act (read w) l = 0 → i = 0 ∧ l = 0)
include free

private lemma bound {t : T} {x : G} (h : log x = tandem log p w t) : ‖t‖ ≤ 1 := by
  obtain ⟨n,hn⟩ : ∃ n : ℕ, ‖(2 : ℚ_[2])^n • t‖ ≤ 1 := by
    have f : ‖(2 : ℚ_[2])‖ < 1 := by simpa using (Padic.norm_p_lt_one (p := 2))
    exact (((tendsto_pow_atTop_nhds_zero_of_norm_lt_one f).smul_const t).norm.eventually
      (ge_mem_nhds (by simp))).exists

  induction n generalizing t x with
  | zero => simpa using hn
  | succ n ih =>
    have hx : log (x+x) = tandem log p w (t+t) := by rw [map_add,map_add,h]
    rw [pow_succ,mul_smul,two_smul] at hn
    have hd := ih hx hn
    rw [Prod.norm_def,max_le_iff] at hd ⊢
    have hr := reduce read log cl two p w ⟨_,hd.1⟩ ⟨_,hd.2⟩ hx
    rw [map_add,Sq.add_self] at hr
    obtain ⟨a,b⟩ := free _ _ hr.symm
    exact ⟨bit _ _ a, bit _ _ b⟩

variable [TopologicalSpace G]

private def IntegralBasis (p w : G) : Prop :=
  (∃ f : G →+ ℤ_[2], Continuous f ∧ f p = 1) ∧
  ∀ x : G, ∃ i l, read x = act (read p) i + act (read w) l

private lemma basis [FiniteDimensional ℚ_[2] V] (dim : Module.finrank ℚ_[2] V = 2)
    (cont : Continuous log) : IntegralBasis read p w := by
  have inj : Function.Injective (tandem log p w) := by
    rw [injective_iff_map_eq_zero]
    intro t ht
    by_contra ne
    obtain ⟨a,ha⟩ := NormedField.exists_lt_norm ℚ_[2] (1 / ‖t‖)
    rw [div_lt_iff₀ (norm_pos_iff.mpr ne), ← norm_smul] at ha
    exact ha.not_ge (bound read log cl two p w free (x := 0) (by rw [map_zero,map_smul,ht,smul_zero]))
  let e := LinearEquiv.ofBijective (tandem log p w)
    ⟨inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [dim])).mp inj⟩
  let f := e.symm.toLinearMap.toAddMonoidHom.comp log
  have hf : Continuous f := e.symm.toLinearMap.continuous_of_finiteDimensional.comp cont
  have eq (x) : log x = tandem log p w (f x) := (e.apply_symm_apply _).symm
  have small (x) : ‖(f x).1‖ ≤ 1 ∧ ‖(f x).2‖ ≤ 1 :=
    max_le_iff.mp (bound read log cl two p w free (eq x))
  let g : G →+ ℤ_[2] :=
    { toFun := fun x => ⟨_,(small x).1⟩

      map_zero' := Subtype.ext (congrArg Prod.fst (map_zero f))
      map_add' := fun _ _ => Subtype.ext (congrArg Prod.fst (map_add f _ _)) }
  have fp : f p = (1,0) := inj (by
    rw [← eq]
    change log p = (1 : ℚ_[2]) • log p + (0 : ℚ_[2]) • log w
    rw [one_smul, zero_smul, add_zero])
  refine ⟨⟨g,hf.fst.subtype_mk _, Subtype.ext (congrArg Prod.fst fp)⟩, fun x => ?_⟩
  exact ⟨_,_,reduce read log cl two p w ⟨_,(small x).1⟩ ⟨_,(small x).2⟩ (eq x)⟩

end LogBasis

open scoped Analytic


private lemma basis_J {F : Type} [Field F]
    (read : J.pts ℚ_[2] →+ Sq F) (p w : J.pts ℚ_[2])
    (free : ∀ i l, act (read p) i + act (read w) l = 0 → i = 0 ∧ l = 0) :
    IntegralBasis read p w := by
  let A := J.toGS.bc (algebraMap ℚ ℚ_[2])
  let e : J.pts ℚ_[2] →+ A.bounded :=
    (AddMonoidHom.id _).codRestrict _ (fun _ => by rw [A.bounded_eq_top_of_isAV]; trivial)
  have he : Continuous e := continuous_id.subtype_mk _
  have cl := A.padicLog.range.isClosed_of_isOpen A.isOpenMap_padicLog.isOpen_range
  have dim : Module.finrank ℚ_[2] A.Lie = 2 := by
    rw [A.finrank_lie,J.toGS.dim_bc,J.dim_eq]
  have two (x : A.bounded) (h : 2 • x = 0) : x = 0 :=
    Subtype.ext (no2 _ (congrArg Subtype.val h))
  obtain ⟨⟨f,hf,r⟩,span⟩ := basis (read.comp A.bounded.subtype)
    A.padicLog cl two (e p) (e w) free dim A.continuous_padicLog
  exact ⟨⟨f.comp e,hf.comp he,r⟩,fun x => span (e x)⟩


open NumberField

variable {K : Type} [Field K] [NumberField K] {θ : 𝓞 K} (P : Palette K θ)

private def A (θ : 𝓞 K) : Sq K := sc (-(θ : K))
private def B (θ : 𝓞 K) : Sq K := sc (1+(θ : K))

section
include P

private lemma plane_card : Nat.card (Sq.badge K) = 4 := by
  rw [Sq.card_badge P.odd,NumberField.Units.rank,
    InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,P.sig]
  have h := InfinitePlace.card_add_two_mul_card_eq_rank K
  rw [P.sig,P.degree] at h
  rw [show InfinitePlace.nrComplexPlaces K = 2 by omega]
  decide

private lemma global (free : ∀ i j, act (A θ) i + act (B θ) j = 0 → i = 0 ∧ j = 0)
    {ξ : Sq K} (h : ξ ∈ Sq.badge K) :
    ∃ i j, ξ = act (A θ) i + act (B θ) j := by
  let f : k × k →+ Sq.badge K :=
    ((act (A θ)).coprod (act (B θ))).codRestrict _ (fun _ => by
      rw [AddMonoidHom.coprod_apply, act_apply,act_apply]
      exact add_mem (nsmul_mem (Sq.mem_badge_of_norm_one P.norm_first) _)
        (nsmul_mem (Sq.mem_badge_of_norm_one P.norm_second) _))
  have : Finite (Sq.badge K) := Nat.finite_of_card_ne_zero (by rw [P.plane_card]; decide)
  let : Fintype (Sq.badge K) := Fintype.ofFinite _
  have bij : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card,injective_iff_map_eq_zero]
    constructor
    · rintro ⟨i,j⟩ e

      obtain ⟨rfl,rfl⟩ := free i j (congrArg Subtype.val e)
      rfl
    · rw [Fintype.card_prod,ZMod.card,← Nat.card_eq_fintype_card,P.plane_card]
  obtain ⟨⟨i,j⟩,e⟩ := bij.surjective ⟨ξ,h⟩
  exact ⟨i,j, congrArg Subtype.val e.symm⟩

end

private def seed (L : Type) [Field L] [Algebra ℚ L] : J.pts L :=
  J.α.app _ (Cpt.seed _)

private lemma map_seed {L R : Type} [Field L] [Field R] [Algebra ℚ L] [Algebra ℚ R]
    (i : L →ₐ[ℚ] R) : J.mapPts i (seed L) = seed R := by
  rw [seed, GS.mapPts, Abel.map_app, Cpt.map_seed]; rfl

section

variable {F : Type} [Field F] [CharZero F] [Algebra ℚ F]
  (i : ℚ_[2] →ₐ[ℚ] F) (j : K →ₐ[ℚ] F)

private lemma seed_value :
    P.cartwheel.eval j (seed F) = sc (-j θ) := by
  rw [seed, P.eval_good j _ one_ne_zero]
  simp [Cpt.seed]

private lemma third :
    ∃ w : J.pts ℚ_[2], P.cartwheel.eval j (J.mapPts i w) = sc (-3-j θ) := by
  obtain ⟨y,hy⟩ := square_two (-263) (by decide)
  norm_num at hy
  have ne : y ≠ 0 := by intro h; rw [h] at hy; norm_num at hy
  let z : Cpt ℚ_[2] := ⟨-3,y,by rw [pow_two,← hy]; norm_num [quintic]⟩
  refine ⟨J.α.app _ z,?_⟩
  rw [GS.mapPts, Abel.map_app, P.eval_good]
  · simp [z,map_ofNat]
  exact (map_ne_zero i).mpr ne

end

private lemma seed_sel :
    A θ ∈ P.cartwheel.read '' (Classes.sel J) :=
  ⟨_, Classes.kummer_mem_sel J (seed ℚ), by
    rw [Wheel.read_kummer, GS.extend, map_seed, seed_value]; rfl⟩


private lemma pair (ha : A θ ≠ 0)
    (line : ∀ z ∈ Classes.sel J, ∃ a, P.cartwheel.read z = act (A θ) a) :
    Nat.card (Classes.sel J) = 2 := by
  have eq : P.cartwheel.read '' (Classes.sel J) = {0,A θ} := by
    ext
    constructor
    · rintro ⟨z,h,rfl⟩
      obtain ⟨a,e⟩ := line z h
      rw [e]
      rcases (by decide : ∀ a : k, a = 0 ∨ a = 1) a with rfl|rfl <;> simp [act_apply,show (1 : k).val = 1 by decide]
    · rintro (rfl|e)
      · exact ⟨0,(Classes.sel J).zero_mem,map_zero _⟩
      cases show _ = A θ from e
      exact P.seed_sel
  rw [← SetLike.coe_sort_coe,Nat.card_coe_set_eq,
    ← Set.ncard_image_of_injective _ P.cartwheel.injective_read,eq,
    Set.ncard_pair ha.symm]


lemma conclusion :
    Nat.card (Classes.sel J) = 2 ∧
    ∃ f : J.pts ℚ_[2] →+ ℤ_[2], Continuous f ∧
      f (J.α.app (algebraMap ℚ ℚ_[2]) (Cpt.seed _)) = 1 := by
  obtain ⟨K,_,_,θ,P⟩ := palette
  obtain ⟨_⟩ := Places.nonempty K
  obtain ⟨F,_,_,_,i,j,triple⟩ := P.spectrum
  obtain ⟨w,hw⟩ := P.third i j
  let localRead := (P.cartwheel.eval j).comp (J.mapPts i)
  let a := sc (-j θ)
  let b := sc (1+j θ)
  let c := sc (-3-j θ)
  change Triple a b c at triple
  have wa : localRead (seed _) = a := by
    unfold localRead
    rw [AddMonoidHom.comp_apply,map_seed,seed_value]
  change localRead w = c at hw
  have localBasis : IntegralBasis localRead (seed _) w := by
    apply basis_J
    rw [wa,hw]
    intro x z h
    obtain ⟨u,_,v⟩ := triple x 0 z (by simpa using h)
    exact ⟨u,v⟩
  refine ⟨?_,localBasis.1⟩
  let res := Sq.map j.toRingHom
  have combine (x y) :
      res (act (A θ) x + act (B θ) y) = act a x + act b y := by
    simp [res,A,B,a,b,act_apply]
  have free x y (h : act (A θ) x + act (B θ) y = 0) : x = 0 ∧ y = 0 := by
    obtain ⟨u,v,_⟩ := triple x y 0 (by rw [← combine,h,map_zero,map_zero,add_zero])
    exact ⟨u,v⟩
  apply P.pair
  · intro e
    exact one_ne_zero (free 1 0 (by rw [map_zero,add_zero,act_apply,e,smul_zero])).1
  intro z hz
  obtain ⟨x,y,h⟩ := P.global free (P.read_mem z hz)
  obtain ⟨t,ht⟩ := P.eval_after z hz ⟨2,Nat.prime_two⟩
  have loc : res (P.cartwheel.read z) = localRead t := ht i j
  obtain ⟨u,v,g⟩ := localBasis.2 t
  rw [h,combine,g,wa,hw] at loc
  have zero : act a (x-u) + act b y + act c (-v) = 0 := by
    rw [map_sub,map_neg,sub_add_eq_add_sub,loc]
    abel
  have := (triple _ _ _ zero).2.1
  exact ⟨x,by rw [h,this,map_zero,add_zero]⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Palette
