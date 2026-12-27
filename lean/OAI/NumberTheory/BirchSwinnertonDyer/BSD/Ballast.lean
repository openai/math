module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sloop
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.Reading
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.BlochSelmer
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.Determinant
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TateProduct

/-!
# Split basis and strict stamps

When there are only split marks the cost is simply that
of the (negative) boundary from archimedean degree zero.
Transport this calculation along a projection whose kernel
coefficient is zero.

Applied at rank zero, where the Bloch extension just
gives the abelian variety itself.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Strict
open Common Function _root_.CategoryTheory CategoryTheory Limits _root_.HomologicalComplex HomologicalComplex
open Module hiding Finite Injective

variable {p : Nat.Primes} {ι : Type} [Finite ι]
local notation "R" => ℤ_[p]
namespace Foredeck

variable (s : Foredeck p ι)

/-- Split boundary. -/
abbrev archK : s.X.Bh 0 →ₗ[R] s.Kh 1 :=
  s.bk.comp (Clip.isoZero s.L).symm.toLinearMap

lemma kd_archK (x) : s.kd 1 (s.archK x) = -(s.X.bd 0 x) :=
  (s.kd_bk _).trans
    (congrArg (fun y => -(s.X.bd 0 y)) ((Clip.isoZero s.L).apply_symm_apply x))

structure Ballast (β : ℤ) : Prop where
  two : Finite (s.Kh 2)
  three : Finite (s.Kh 3)
  cost : Cost s.archK (alog p (s.Kh 2) - alog p (s.Kh 3) - β)

variable {s} {β : ℤ} {I : Type} [Finite I]

lemma ballast_iff {z : I → s.Kh 1} (b : Basis I R (s.X.Bh 0))
    (e : ∀ i, s.archK (b i) = z i) :
    s.Ballast β ↔ s.Stamp z β := by
  let d := (Pi.basisFun R I).equiv b (.refl I)
  have h : s.archK.comp d.toLinearMap = nailgun p z := by
    apply (Pi.basisFun R I).ext
    intro i
    rw [pound, LinearMap.comp_apply]
    exact (congrArg s.archK (Basis.equiv_apply ..)).trans (e i)
  exact ⟨fun a => ⟨a.two, a.three, a.cost.transport d (.refl ..) (fun x =>
    DFunLike.congr_fun h.symm x)⟩,
    fun a => ⟨a.two, a.three, a.cost.transport d.symm (.refl ..) (fun x => by
      rw [← h]
      exact congrArg s.archK (d.apply_symm_apply x).symm)⟩⟩

lemma Stamp.ballast {J : Type} [IsEmpty J] {z : I ⊕ J → s.Kh 1}
    (a : s.Stamp z β) (sp : s.Split (z ∘ Sum.inl)) :
    s.Ballast β := by
  obtain ⟨b, hb⟩ := sp
  let d := (b.map (Clip.isoZero s.L)).reindex (Equiv.sumEmpty I J).symm
  refine (ballast_iff d ?_).mpr a
  rintro (i | i)
  · rw [Basis.reindex_apply, Basis.map_apply]
    exact (congrArg s.bk ((Clip.isoZero s.L).symm_apply_apply _)).trans (hb i).symm
  · exact isEmptyElim i

variable {t : Foredeck p ι} {u : s.X ⟶ t.X}

lemma Holds.archK (h : Holds s t u) (x) :
    t.archK (homologyMap u.B 0 x) = homologyMap h.K 1 (s.archK x) := by
  apply t.kd_inj
  have n (y) :
      t.kd 1 (homologyMap h.K 1 y) = (homologyMap u.D 1).hom (s.kd 1 y) :=
    ConcreteCategory.congr_hom (homologyMap_square h.strict.kd 1) y
  rw [n, t.kd_archK, s.kd_archK]
  refine Eq.trans ?_ (map_neg (homologyMap u.D 1).hom _).symm
  exact congrArg Neg.neg (ConcreteCategory.congr_hom
    (CochainComplex.mappingFiber.δ'_natural _ _ _ _ u.arch 0 1 rfl) x)

private abbrev ht {X Y : CochainComplex (PMod p) ℤ} (f : X ⟶ Y) [IsIso f] (i : ℤ) :
    X.homology i ≃ₗ[R] Y.homology i :=
  (asIso (homologyMap f i)).toLinearEquiv

lemma Holds.transfer (h : Holds s t u) [IsIso u.B] [IsIso h.K]
    (b : s.Ballast β) : t.Ballast β := by
  refine ⟨@Finite.of_equiv _ _ b.two ?_, @Finite.of_equiv _ _ b.three ?_, ?_⟩
  · exact (ht h.K 2).toEquiv
  · exact (ht h.K 3).toEquiv
  · rw [← alog_congr p (ht h.K 2).toEquiv, ← alog_congr p (ht h.K 3).toEquiv]
    refine b.cost.transport (ht u.B 0).symm (ht h.K 1).symm (fun x =>
      (ht h.K 1).injective ?_)
    rw [LinearEquiv.apply_symm_apply]
    exact (congrArg t.archK ((ht u.B 0).apply_symm_apply x).symm).trans (h.archK _)


private lemma iso_of_zero {C : Type*} [Category* C] [Abelian C]
    {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z}
    (e : IsSES f g) (h : IsZero X) : IsIso g :=
  letI : Mono g := e.shortExact.exact.mono_g (h.eq_of_src f 0)
  letI : Epi g := e.shortExact.epi_g
  isIso_of_mono_of_epi g

lemma dark_K (h : ∀ j, IsZero ((Plumb.port _ j).obj s.X)) : IsZero s.K := by
  have k : Holds s s (𝟙 _) := by
    constructor
    · intro x hx
      change homologyMap (𝟙 s.X.B) 1 x ∈ s.L
      rwa [homologyMap_id]
    · intro x hx
      have e : Plumb.Hom.P (𝟙 s.X) = 𝟙 _ := (Plumb.port _ .P).map_id _
      rw [e]
      change homologyMap (𝟙 s.X.P) 1 x ∈ s.F
      rwa [homologyMap_id]
  have z (n : ℕ) := (k.scalars n (fun j => (h j).eq_of_src ..)).1
  rw [IsZero.iff_id_eq_zero]
  simpa using (z 1).symm.trans (z 0)

lemma Fit.transfer {z : Foredeck p ι} {v : z.X ⟶ s.X}
    (f : Fit z s t v u) (h : ∀ j, IsZero ((Plumb.port _ j).obj z.X))
    (b : s.Ballast β) : t.Ballast β :=
  letI := iso_of_zero f.arch.seq (h .B)
  letI := iso_of_zero f.ses_K (dark_K h)
  f.right.transfer b

end Foredeck

open Ordinary

variable {V : Coeff} {S : Finset Nat.Primes}
variable (f : V.Flow) (hp : p ∈ S) (h : V.Small S p)
local notation "M" => V.repS h

lemma port_zero [Subsingleton (V.repS h)] (j) :
    IsZero ((Plumb.port _ j).obj (V.sloop h).X) := by
  have := Plumb.gal_port_additive S R (.canon ℚ) j
  change IsZero ((Plumb.gal S R (.canon ℚ) ⋙ Plumb.port _ j).obj M)
  rw [IsZero.iff_id_eq_zero, ← CategoryTheory.Functor.map_id]
  rw [show 𝟙 M = 0 from CRep.hom_ext (fun _ => Subsingleton.elim ..), Functor.map_zero]

local notation "s" => Coeff.sloop V h
local notation "K" => ℚ_[p]

private lemma unfurl_archK (x : (atArch M).invariants)
    (hx : (V.rep p).coboundary x.val qbarConj = 0)
    (σ : GalAbs ℚ) :
    f.unfurl hp h ((s).archK ((atArch M).h0Equiv.symm x)) σ =
      (V.matRep p).zInc ((V.rep p).coboundary x.val σ) := by
  let c := (M).coboundary x.val
  let z : (M).Pr := ⟨c, c.prop, hx⟩
  let k := (s).archK ((atArch M).h0Equiv.symm x)
  have h1 : (M).prEquiv z = (s).kd 1 k := by
    unfold k
    rw [(s).kd_archK]
    exact (M).prEquiv_boundary z x rfl
  change V.prLift h ((M).prEquiv.symm ((s).kd 1 k)) σ = _
  rw [← h1, LinearEquiv.symm_apply_apply]
  rfl

include f hp
lemma Foredeck.Ballast.basis {I : Type} [Finite I] {β : ℤ} (b : (s).Ballast β)
    (t : Basis I R (V.archRep p).invariants)
    (ht : ∀ i, (V.rep p).coboundary (t i).val qbarConj = 0)
    {y : I → GalAbs ℚ → V.ι → K}
    (hy : ∀ i σ, (V.matRep p).zInc ((V.rep p).coboundary (t i).val σ) = y i σ) :
    V.Frost p ∧ ZWeight.Based p (V.boatInc p) y ∧
      β = V.trim p - ZWeight.weight p (V.boatInc p) y := by
  let d : Basis I R ((s).X.Bh 0) := t.map (atArch M).h0Equiv.symm
  let z := (s).archK ∘ d
  refine (f.stamp_iff hp h z y (fun i => ?_) β).mp ((ballast_iff d (fun _ => rfl)).mp b)
  unfold z d
  rw [Function.comp_apply, Basis.map_apply]
  exact funext (fun σ => (unfurl_archK f hp h (t i) (ht i) σ).trans (hy i σ))

end BSD.P4.Strict

namespace BSD.Common.AV.Mute
open P4 Strict _root_.CategoryTheory CategoryTheory ZWeight
open Module hiding Finite Injective

variable {A : AV ℚ} {p : Nat.Primes} {ι : Type} [Finite ι]
variable {S : Finset Nat.Primes}
local notation "K" => ℚ_[p]
local notation "R" => ℤ_[p]
local notation "Sp" => insert p S
local notation "T₀" => GS.splitTorus ℚ (Fin A.rank)

abbrev plus (A : AV ℚ) (p : Nat.Primes) (y : Basis ι ℤ A.cof.plus) :=
  fun i => A.keyPlus p (y i)

abbrev tang (A : AV ℚ) (p : Nat.Primes) (b : Basis ι ℚ A.Lie) :
    Basis ι ℚ_[p] (A.cof.tangent p) :=
  (A.lieBasisOver _ b).map (A.cofLieChart p).symm

private def Unloads (A : AV ℚ) (S : Finset Nat.Primes) (p : Nat.Primes)
    (b : Basis ι ℚ A.Lie) (m : ℤ) : Prop :=
  ∃ (h : A.cof.Small (insert p S) p) (β : ℤ),
    (A.cof.sloop h).Ballast β ∧
    m = β - ∑ q ∈ insert p S, A.cof.buoyFee p S (tang A p b) q

private lemma unloads (rk : A.rank = 0) (gp : p ∉ S → A.GoodAt (ratPlace p))
    {b : Basis ι ℚ A.Lie} (hb : A.IsNeronBasis b)
    {m : ℤ} (i : A.IsSelIndex S p m) : Unloads A S p b m := by
  obtain ⟨f, h, β, st, eq⟩ := i
  have hp := Finset.mem_insert_self p S
  have emp : IsEmpty (Fin A.rank) := by rw [rk]; infer_instance
  refine ⟨A.yawl_A h, β, (A.yawl_central h).transfer ?_
    (st.ballast (A.xi_split hp h)), ?_⟩
  · have : Subsingleton ((T₀).Tp p) :=
      (GS.piTp p (fun _ : Fin A.rank => GS.Gm ℚ)).injective.subsingleton
    have : Subsingleton ((T₀).cof.repS (A.yawl_T h)) :=
      ((T₀).tateCofEquiv p).injective.subsingleton
    exact port_zero (A.yawl_T h)
  · rw [eq]
    congr 1
    apply Finset.sum_congr rfl
    intro q hq
    change A.G.cof.buoyFee p S (A.selBasis p) q =
      A.localFee S (A.lieBasisOver K b) q
    rw [A.localFee_G h gp, GS.localFee_tor _ (A.yawl_T h) hq,
      A.localFee_av (A.yawl_A h) gp A.isNeronBasis_basisAb hq,
      A.localFee_av (A.yawl_A h) gp hb hq]
    simp [torCountFactor, rk]

omit [Finite ι] in
private lemma Unloads.skeletal {b : Basis ι ℚ A.Lie} {m} (u : Unloads A S p b m) :
    A.cof.Skeletal p := by
  obtain ⟨h, β, a, -⟩ := u
  have := a.three
  exact (Coeff.skeletal_iff_three (Finset.mem_insert_self ..) h).mpr
    (Finite.of_equiv _ (A.cof.bay h).kThree.symm.toEquiv)

structure Anchored (A : AV ℚ) (p : Nat.Primes) (y : Basis ι ℤ A.cof.plus) : Prop where
  flow : A.cof.Flow
  frost : A.cof.Frost p
  based : Based p (A.cof.boatInc p) (plus A p y)

local notation "T" => A.cof.rep p
local notation "W" => A.cof.matRep p

private lemma Unloads.anchor {b : Basis ι ℚ A.Lie} {m} (u : Unloads A S p b m)
    (f : A.cof.Flow) (y : Basis ι ℤ A.cof.plus) :
    Anchored A p y ∧
    m = A.cof.thawIx S p (plus A p y) (tang A p b) := by
  obtain ⟨h, β, a, rfl⟩ := u
  let t := A.cof.archBasis p y
  have hy (i) (σ) :
      (W).zInc ((T).coboundary (t i).val σ) = plus A p y i σ := by
    have e : (W).zInc (t i).val = A.cof.inc K (y i).val := by
      rw [Coeff.archBasis_apply]
      funext j
      exact map_intCast (algebraMap R K) ((y i).val j)
    rw [plus, keyPlus, ← e]
    exact DFunLike.congr_fun ((W).zInc.Z1_coboundary _) σ
  have ht (i) : (T).coboundary (t i).val qbarConj = 0 := by
    apply (W).zLattice.injective
    exact (hy ..).trans ((A.keyPlus_strict p _).2.trans (map_zero _).symm)
  obtain ⟨c, d, e⟩ := a.basis f (Finset.mem_insert_self ..) h t ht hy
  exact ⟨⟨f, c, d⟩, by rw [A.cof.thaw_eq_fees, e]⟩

variable {I : Type} [Fintype I] [DecidableEq I]

private lemma pitch_sign {b : Basis I ℚ A.Lie} (hb : A.IsNeronBasis b)
    (y : Basis I ℤ A.cof.plus) (rk : A.rank = 0) :
    ∃ s : ℚ, (s = 1 ∨ s = -1) ∧
      (A.pitch b y).det = s * (|A.perG.det| : ℝ) := by
  have h : A.regulator = 1 := by
    have : IsEmpty (Fin A.rank) := by rw [rk]; infer_instance
    rw [regulator_eq _ A.isMWBasis_mwP A.isMWBasis_mwQ, Matrix.det_isEmpty, abs_one]
  obtain ⟨r, he, hp⟩ := A.det_pitch_neron hb y
  rw [he, abs_det_perG, rk, pow_zero, h, mul_one, mul_one, hp,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr A.sel_arch_ne)]
  rcases le_total 0 r with hr | hr
  · exact ⟨1, .inl rfl, by rw [Rat.cast_one, one_mul, abs_of_nonneg hr]⟩
  · exact ⟨-1, .inr rfl, by rw [abs_of_nonpos hr]; push_cast; ring⟩


variable [Finite A.Sha]

theorem volume (g : ∀ q ∉ S, A.GoodAt (ratPlace q))
    {b : Basis I ℚ A.Lie} (hb : A.IsNeronBasis b)
    (y : Basis I ℤ A.cof.plus) (rk : A.rank = 0) :
    (∀ p, Anchored A p y) ∧
    ∃ α : ℚ, α ≠ 0 ∧
      (A.pitch b y).det * α = A.B * A.euler.DS S 0 ∧
      ∀ p : Nat.Primes, padicValRat p α = A.cof.thawIx S p (plus A p y) (tang A p b) := by
  obtain ⟨sel, -, -, vol⟩ := A.punctured_volume_G g
  have u (p) := unloads rk (g p) hb (sel p)
  have f : A.cof.Flow := {
    fixed := A.cof_noCrisFixed
    h0 := A.cof_h0
    skeletal p := (u p).skeletal }
  obtain ⟨s, hs, e⟩ := pitch_sign hb y rk
  have sn : s ≠ 0 := by rcases hs with rfl | rfl <;> simp
  have fn := (A.selFactor_pos S).ne'
  refine ⟨fun p => ((u p).anchor f y).1, s * A.selFactor S, mul_ne_zero sn fn, ?_, fun p => ?_⟩
  · conv_rhs at vol => rw [rk, pow_zero, mul_one]
    rw [tprod_selIndex, Complex.ofReal_mul, Complex.ofReal_ratCast] at vol
    rw [e, ← vol]
    rcases hs with rfl | rfl <;> simp
  · have : padicValRat p s = 0 := by rcases hs with rfl | rfl <;> simp
    rw [padicValRat.mul sn fn, this, zero_add, ← selIndex_eq]
    exact ((u p).anchor f y).2

end BSD.Common.AV.Mute

end OAI.NumberTheory.BirchSwinnertonDyer
