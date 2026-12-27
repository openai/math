module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Garden.FountSpec
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.GF.Gal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Garden.Access
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.Atlas
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LocalLift
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SmoothIntegral

/-!
# Algebraization of Hecke arrows

* Packet pullback on adapted labels, extending equivariantly.
  This handles the base map.
* Vélu formulas on charts, including the normalizing scalar
  extracted by evaluation on markings.
* On charts we realize the prescribed map on the cubic powers:
away from the isogeny kernel this uses the Vélu expressions;
in general one just translates by markings to reduce to this case.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P6.Esis.Garden.Fount

open Edge Polar Y BSD.Modular GF Auto
open scoped UpperHalfPlane

variable {L D p : ℕ} [Tall L] [Tall D] (f : Fount L D p)


private def stretch (f : Fount L D p) (τ : ℍ) : ℍ :=
  ⟨p * (τ : ℂ), by simp; exact mul_pos (by exact_mod_cast f.pos) τ.im_pos⟩

private lemma stretch_coe (τ) : (f.stretch τ : ℂ) = p * (τ : ℂ) := rfl

include f in
private lemma ne : (p : ℂ) ≠ 0 := by exact_mod_cast f.pos.ne'

section Base

variable (a : Shore D)

private def mat (f : Fount L D p) : GQ := GQ.diag p 1 (by simpa using f.pos)

/-- First prescription (on adapted labels). -/
private def first (M : Label L) : Shore D →+* F :=
  (F.slash f.mat).toRingHom.comp (Shore.entry (f.d M))

private lemma first_mer (M) :
    (f.first M a).mer = Mer.slash f.mat (Shore.mer (f.d M) a) := by
  rw [← Shore.mer_entry, ← F.mer_slash]
  rfl

private lemma first_apply (M) (τ) :
    (f.first M a).mer τ = Shore.eval (f.d M) (f.stretch τ) a := by
  rw [first_mer,Mer.slash_apply,Shore.eval_coe]
  congr 1
  apply UpperHalfPlane.ext
  simp [mat,Mer.diag,stretch_coe]

/-- Extended prescription. -/
private def packet (M : Label L) : Shore D →+* F :=
  let γ := (f.adapt M).choose
  (F.slash (GQ.int γ)).toRingHom.comp (f.first (tag γ M))

private lemma turn (M) (γ) (h : f.good M) (k : f.good (tag γ M)) (τ) :
    (f.first (tag γ M) a).mer (γ • τ) = (f.first M a).mer τ := by
  obtain ⟨δ,e,b⟩ := f.orbit M γ h k
  have eq : mz δ (f.stretch τ) = f.stretch (γ • τ) := by
    rw [stretch_coe, b _ τ.im_pos, mz_smul, stretch_coe]
  rw [first_apply,first_apply,e,← eq,Shore.eval_switch _ _ (f.stretch τ).im_pos]

private lemma read (M) (γ) (h : f.good (tag γ M)) (τ) :
    (f.packet M a).mer τ = (f.first (tag γ M) a).mer (γ • τ) := by
  let δ := (f.adapt M).choose
  change (F.slash (GQ.int δ) (f.first (tag δ M) a)).mer τ = _
  have e : tag (δ * γ⁻¹) (tag γ M) = tag δ M := by rw [← tag_mul,inv_mul_cancel_right]
  rw [F.mer_slash,Mer.slash_int,← f.turn a _ (δ * γ⁻¹) h
    (by rw [e]; exact (f.adapt M).choose_spec),e,← mul_smul, inv_mul_cancel_right]

private lemma good_read {M} (h : f.good M) : f.packet M a = f.first M a := by
  refine F.ext (Mer.ext fun τ => ?_)
  rw [f.read a _ 1 (by simpa [tag_one]),tag_one,one_smul]

private lemma slash (M) (γ) :
    F.slash (GQ.int γ) (f.packet M a) = f.packet (M * (GF.red L γ).gl) a := by
  let N := M * (GF.red L γ).gl
  have e : tag γ N = M := mul_inv_cancel_right ..
  obtain ⟨δ,h⟩ := f.adapt M
  refine F.ext (Mer.ext fun τ => ?_)
  rw [F.mer_slash,Mer.slash_int,f.read a M δ h,
    f.read a N (δ * γ) (by rwa [tag_mul,e]),tag_mul,e,mul_smul]

private lemma gal_good (M) (h : f.good M) (σ) :
    F.gal σ (f.packet M a) = f.packet (M * (dmat L σ).gl) a := by
  obtain ⟨g,e⟩ := f.twist M h (cyc L σ)
  have he : ZMod.unitsMap f.dvd (cyc L σ) = cyc D σ := Units.ext (cast_cyc D σ f.dvd)
  rw [he] at e
  rw [dmat,f.good_read a h,f.good_read a g]
  change F.gal σ (F.slash f.mat (Shore.entry _ a)) =
      F.slash f.mat (Shore.entry (f.d (M * (GL2.diag 1 (cyc L σ)).gl)) a)
  rw [mat,F.gal_diag,e]
  congr 1
  exact Weight.gal_of (u := fun N => Shore.entry N.gl a)
    (a.weight.congr' fun _ => (Shore.mer_entry ..).symm)
    (GL2.gl.symm (f.d M)) σ

private lemma gal (M) (σ) :
    F.gal σ (f.packet M a) = f.packet (M * (dmat L σ).gl) a := by
  obtain ⟨γ,h⟩ := f.adapt M
  let N := tag γ M
  have he : M = N * (GF.red L γ).gl := (inv_mul_cancel_right ..).symm
  have l : (f.packet N a).Level L := fun δ k => by
    rw [slash,(mem_gamma _).mp k,map_one,mul_one]
  obtain ⟨δ,e⟩ := exists_twist L σ γ
  rw [he, ← slash,F.gal_slash σ l e,f.gal_good a N h,slash,
    mul_assoc,mul_assoc,← map_mul,← map_mul,e]

private def readout (f : Fount L D p) (a : Shore D) : Shore L :=
  Shore.mk (fun M => (f.packet M a).mer)
    (Weight.of_covariant (fun _ => f.slash a _) (fun _ => f.gal a _)) (fun M => by
      let γ := (f.adapt M).choose
      change (F.slash (GQ.int γ) (f.first (tag γ M) a)).mer.Hol
      rw [F.mer_slash,first_mer]
      exact ((a.hol _).slash _).slash _)

private lemma mer (M) : Shore.mer M (f.readout a) = (f.packet M a).mer :=
  Shore.mer_mk ..

private def base (f : Fount L D p) : Shore D →+* Shore L where
  toFun := f.readout
  map_zero' := Shore.mer_injective 1 (by simp [mer])
  map_one' := Shore.mer_injective 1 (by simp [mer])
  map_add' _ _ := Shore.mer_injective 1 (by simp [mer])
  map_mul' _ _ := Shore.mer_injective 1 (by simp [mer])

private lemma base_eq (M) (h : f.good M) (τ : ℍ) :
    (Shore.eval M τ).comp f.base = Shore.eval (f.d M) (f.stretch τ) := by
  refine RingHom.ext fun a => ?_
  change Shore.eval M τ (f.readout a) = _
  rw [Shore.eval_coe,mer,f.good_read a h,first_apply]

end Base

/-! ### Coordinates by Vélu -/

open Wave

/-- Index for the kernel markings. -/
private abbrev K (f : Fount L D p) := ↥(f.probe 0)

private lemma tor (τ : ℍ) (w : ℂ) :
    f.T (Y.per τ w) = Y.per (f.stretch τ) (p*w) :=
  f.per _ τ.im_pos w

private lemma kernel (M) (h : f.good M) (x) :
    f.T x = 0 ↔ ∃ k : f.K, spot M k = x := by
  simpa [K] using f.fiber M h 0 x

private lemma probe_nonempty (P) : (f.probe P).Nonempty := by
  obtain ⟨γ,h⟩ := f.adapt 1
  let τ : ℍ := ⟨Complex.I,by simp⟩
  obtain ⟨w,e⟩ := per_surjective (f.stretch τ).im_pos (spot (f.d (tag γ 1)) P)
  obtain ⟨Q,hQ,-⟩ := (f.fiber _ h P (Y.per τ (w/p))).mp (by rw [tor,mul_div_cancel₀ _ f.ne,e])
  exact ⟨Q,hQ⟩

private def lift (f : Fount L D p) (P : Tile D) : Tile L :=
  (f.probe_nonempty P).choose

private lemma lift_eq (M) (h : f.good M) (P) :
    f.T (spot M (f.lift P)) = spot (f.d M) P :=
  (f.fiber M h P _).mpr ⟨_,(f.probe_nonempty P).choose_spec,rfl⟩

section Lattice

variable {f} {M : Label L} (h : f.good M) (τ : ℍ)
variable (s : f.K → ℂ) (hs : ∀ k, Y.per τ (s k) = spot M k)
include h hs

private lemma cosets :
    ∃ e : f.K × Ell.lattice τ ≃ Ell.lattice (f.stretch τ),
      ∀ k x, (e (k,x) : ℂ) = p * ((x : ℂ) - s k) := by
  let g : f.K × Ell.lattice τ → Ell.lattice (f.stretch τ) :=
    fun ⟨k,x⟩ => ⟨p*(x-s k),by
      rw [← per_lattice,← f.tor,map_sub,(per_lattice ..).mpr x.property,hs,map_sub,map_zero,
        (f.kernel M h _).mpr ⟨k,rfl⟩, sub_self]⟩
  refine ⟨Equiv.ofBijective g ⟨?_,?_⟩,fun _ _ => rfl⟩
  · rintro ⟨k,x⟩ ⟨l,y⟩ e
    have eq : (x : ℂ) - s k = y - s l :=
      mul_left_cancel₀ f.ne (congrArg Subtype.val e)
    have b := congrArg (Y.per τ) eq
    rw [map_sub,map_sub,(per_lattice ..).mpr x.property,
      (per_lattice ..).mpr y.property,hs,hs] at b
    have : k = l := Subtype.ext (spot_injective M (sub_right_injective b))
    subst l
    exact Prod.ext rfl (Subtype.ext (sub_left_injective eq))
  · rintro ⟨y,hy⟩
    obtain ⟨k,hk⟩ := (f.kernel M h (-Y.per τ (y/p))).mp (by
      rw [map_neg,tor,mul_div_cancel₀ _ f.ne,(per_lattice ..).mpr hy,neg_zero])
    refine ⟨(k,⟨y/p + s k,by rw [← per_lattice,map_add,hs,hk,add_neg_cancel]⟩),Subtype.ext ?_⟩
    change p * (_ - s k) = y
    rw [add_sub_cancel_right,mul_div_cancel₀ _ f.ne]

private lemma veluX (w : ℂ) :
    Ell.x (f.stretch τ) (p*w) = (∑ k, (Ell.x τ (w+s k) - Ell.x τ (s k))) / p^2 := by
  unfold Ell.x
  simp only [← sub_div, ← Finset.sum_div]
  rw [div_right_comm _ _ ((p:ℂ)^2)]
  congr 1
  obtain ⟨e,he⟩ := cosets h τ s hs
  have b := e.hasSum_iff.mpr ((Ell.pair _).hasSum_weierstrassP (p*w))
  rw [Finset.sum_div]
  refine (b.prod_fiberwise ?_).unique (hasSum_fintype _)
  intro k
  refine (((Ell.pair τ).hasSum_weierstrassP _).sub
    ((Ell.pair τ).hasSum_weierstrassP _)).div_const _ |>.congr_fun fun x => ?_
  rw [Function.comp_apply,he, ← mul_sub,mul_pow,mul_pow,
    show w - ((x : ℂ) - s k) = w + s k - x by ring, sub_sq_comm (x : ℂ),
    sub_sub_sub_cancel_right,sub_div,div_mul_eq_div_div_swap,div_mul_eq_div_div_swap]

private lemma veluY (w : ℂ) :
    Ell.y (f.stretch τ) (p*w) = (∑ k, Ell.y τ (w+s k)) / p^3 := by
  unfold Ell.y
  rw [← Finset.sum_div, div_right_comm _ _ ((p:ℂ)^3)]
  congr 1
  obtain ⟨e,he⟩ := cosets h τ s hs
  have b := e.hasSum_iff.mpr ((Ell.pair _).hasSum_derivWeierstrassP (p*w))
  rw [Finset.sum_div]
  refine (b.prod_fiberwise ?_).unique (hasSum_fintype _)
  intro k
  refine (((Ell.pair τ).hasSum_derivWeierstrassP _).div_const _).congr_fun fun x => ?_
  rw [Function.comp_apply,he, ← mul_sub,mul_pow,
    show w - ((x : ℂ) - s k) = w + s k - x by ring,
    div_mul_eq_div_div_swap]

end Lattice

section Factor

private def c (f : Fount L D p) (M : Label L) (τ : ℍ) : ℂ :=
  scale (f.d M) (f.stretch τ) / scale M τ / p

private lemma velu (M) (h : f.good M) (τ : ℍ) (u : Tor) :
    x (f.d M) (f.stretch τ) (f.T u) =
      f.c M τ ^ 2 * ∑ k : f.K, (x M τ (u + spot M k) - x M τ (spot M k)) ∧
    y (f.d M) (f.stretch τ) (f.T u) =
      f.c M τ ^ 3 * ∑ k : f.K, y M τ (u + spot M k) := by
  choose s hs using fun k : f.K => per_surjective τ.im_pos (spot M k)
  obtain ⟨w,rfl⟩ := per_surjective τ.im_pos u
  rw [tor,x_per,y_per,veluX h τ s hs,veluY h τ s hs]
  simp_rw [← hs, ← map_add, x_per, y_per, ← mul_sub, ← Finset.mul_sum, c]
  constructor <;> field_simp [scale_ne,f.ne]

private def barX (f : Fount L D p) (P : Tile D) : Shore L :=
  ∑ k : f.K, (markX (f.lift P + k.val) - markX k)

private def barY (f : Fount L D p) (P : Tile D) : Shore L :=
  ∑ k : f.K, markY (f.lift P + k.val)

private lemma at_mark (M) (h : f.good M) (τ : ℍ) (P) :
    Shore.eval (f.d M) (f.stretch τ) (markX P) =
      f.c M τ ^ 2 * Shore.eval M τ (f.barX P) ∧
    Shore.eval (f.d M) (f.stretch τ) (markY P) =
      f.c M τ ^ 3 * Shore.eval M τ (f.barY P) := by
  simpa only [f.lift_eq M h, barX,barY,map_sum,map_sub, ← x_spot,← y_spot,map_add] using
    f.velu M h τ (spot M (f.lift P))

private def one (D : ℕ) : Tile D := Ell.unitRow D 0

private lemma normalization (M : Label D) (τ : ℍ) :
    Shore.eval M τ (markY (one D)) ≠ 0 ∧
    2 * Shore.eval M τ (markY (one D)) =
      Shore.eval M τ (markX (one D)) - Shore.eval M τ (markX (one D + one D)) := by
  have a : display M (one D) = M.val 0 := Ell.act_unitRow (GL2.gl.symm M) 0
  have h : 4 ≤ addOrderOf (M.val 0) := by
    rw [show addOrderOf (M.val 0) = D from Ell.order_row (GL2.gl.symm M) 0]
    exact Tall.min D
  have n := Ell.Y_nz (le_trans (by decide) h) τ
  rw [eval_markY, eval_markX, eval_markX, map_add, a]
  refine ⟨mul_ne_zero (pow_ne_zero _ (scale_ne M τ)) n, ?_⟩
  rw [← mul_sub,show 3 = 2+1 from rfl,pow_succ,mul_assoc,mul_left_comm]
  congr 1
  rw [Wave.scale,Mer.inv_apply, (Ell.gauge_spec h τ).eq, inv_div]
  field_simp

private def num (f : Fount L D p) := f.barX (one D) - f.barX (one D + one D)
private def bot (f : Fount L D p) := 2 * f.barY (one D)

private lemma ratio (M) (h : f.good M) (τ : ℍ) :
    Shore.eval M τ f.bot ≠ 0 ∧
    Shore.eval M τ f.num = f.c M τ * Shore.eval M τ f.bot := by
  have b := normalization (f.d M) (f.stretch τ)
  rw [(f.at_mark M h τ _).2,(f.at_mark M h τ _).1,(f.at_mark M h τ _).1] at b
  obtain ⟨hc,hy⟩ := mul_ne_zero_iff.mp b.1
  have hc' : f.c M τ ≠ 0 := fun e => hc (by simp [e])
  rw [bot,map_mul,map_ofNat,num,map_sub]
  refine ⟨mul_ne_zero (by norm_num) hy,mul_left_cancel₀ (pow_ne_zero 2 hc') ?_⟩
  rw [mul_sub,← b.2]
  ring

private lemma unit : IsUnit f.bot := by
  refine Shore.unit_of_eval fun M z hz => ?_
  obtain ⟨γ,h⟩ := f.adapt M
  rw [← Shore.eval_switch γ M hz,mz_smul γ ⟨z,hz⟩]
  exact (f.ratio _ h _).1

private def factor (f : Fount L D p) : Shore L :=
  f.num * ↑(f.unit.unit⁻¹)

private lemma factor_apply (M) (h : f.good M) (τ : ℍ) :
    Shore.eval M τ f.factor = f.c M τ := by
  rw [factor,map_mul,(f.ratio M h τ).2,mul_assoc,← map_mul,
    show f.bot * _ = 1 from f.unit.unit.mul_inv,map_one,mul_one]

private lemma coords (M) (h : f.good M) (τ : ℍ) (u : Tor) :
    x (f.d M) (f.stretch τ) (f.T u) =
      Shore.eval M τ f.factor ^ 2 *
        ∑ k : f.K, (x M τ (u + spot M k) - Shore.eval M τ (markX k)) ∧
    y (f.d M) (f.stretch τ) (f.T u) =
      Shore.eval M τ f.factor ^ 3 * ∑ k : f.K, y M τ (u + spot M k) := by
  simpa only [f.factor_apply M h, x_spot] using f.velu M h τ u

private lemma tile_ne_zero (D : ℕ) [Tall D] : ∃ P : Tile D, P ≠ 0 := by
  refine ⟨one D,fun e => ?_⟩
  have : addOrderOf (one D) = D := Ell.order_unitRow _
  rw [e,addOrderOf_zero] at this
  exact (lt_of_lt_of_le (by decide : 1 < 4) (Tall.min D)).ne this

end Factor
end BSD.P6.Esis.Garden.Fount

namespace BSD.P6.Esis.Garden.Fount

open BSD.Common BSD.Plate
open CategoryTheory AlgebraicGeometry

private abbrev ι := algebraMap ℚ ℂ

/-! ### Chartwise criterion -/

section

open Sch

variable {U V : Sch ℚ} [Smooth U.scheme.hom]

private lemma test [Smooth V.scheme.hom] [IsSeparated V.scheme.hom]
    {g h : U ⟶ V} (a : ∀ x, g.app ι x = h.app ι x) : g = h := by
  have : Smooth (U.bc ι).scheme.hom := GeoOps.prop_bc_obj @Smooth inferInstance ι
  have : Smooth (V.bc ι).scheme.hom := GeoOps.prop_bc_obj @Smooth inferInstance ι
  have : IsSeparated (V.bc ι).scheme.hom := GeoOps.prop_bc_obj @IsSeparated inferInstance ι
  have := SmoothIntegral.reduced (U.bc ι).scheme.hom
  apply bc_injective_ff (ff_field ι)
  exact hom_ext_ac a

local instance (c : U.AffChart) : Smooth (spec c.a).scheme.hom := by
  rw [← Over.w c.hom.scheme]
  infer_instance

private lemma coord_test (c : U.AffChart) {x y : c.S}
    (h : ∀ z : (spec c.a).pt ι, z.val x = z.val y) : x = y := by
  have e : (QP.ga ℚ).space.ofPt (a := c.a) x = (QP.ga ℚ).space.ofPt y := test h
  exact congrArg (fun g => g.app c.a (specId c.a)) e

variable [Smooth V.scheme.hom] [IsSeparated V.scheme.hom]

private lemma agree (c d : U.AffChart) (g : spec c.a ⟶ V) (l : spec d.a ⟶ V)
    (h : ∀ x y, c.hom.app ι x = d.hom.app ι y → g.app ι x = l.app ι y)
    {R} [CommRing R] {a : ℚ →+* R} (x y) (e : c.hom.app a x = d.hom.app a y) :
    g.app a x = l.app a y := by
  have : IsOpenImmersion (fiberFst c.hom d.hom).scheme.left :=
    MorphismProperty.of_isPullback (fiberSquare _ _).scheme.flip inferInstance
  have : Smooth (fiberProd c.hom d.hom).scheme.hom := by
    rw [← Over.w (fiberFst c.hom d.hom).scheme]
    infer_instance
  have b : fiberFst c.hom d.hom ≫ g = fiberSnd c.hom d.hom ≫ l :=
    test fun z => h _ _ z.property
  exact congrArg (fun k => k.app a ⟨(x,y),e⟩) b

private lemma glue {I : Type} (s : I → U.pt ι) (r : I → V.pt ι)
    (hs : Function.Surjective s)
    (h : ∀ i, ∃ (c : U.AffChart) (y : V.pt c.a), c.contains (s i) ∧
      ∀ j z, c.hom.app ι z = s j → V.map z.val z.property y = r j) :
    ∃ g : U ⟶ V, ∀ i, g.app ι (s i) = r i := by
  choose c y hc he using h
  have cov : IsCover (fun i => (c i).hom) := by
    refine ⟨fun i => inferInstance,fun p => ?_⟩
    obtain ⟨x,hx⟩ := Y.specializes_to ι p
    obtain ⟨i,rfl⟩ := hs x
    refine ⟨i,?_⟩
    rw [(c i).range_hom]
    exact hx.mem_open (c i).opens.isOpen (((c i).contains_iff _).mp (hc i))
  obtain ⟨g,hg⟩ := cov.exists_glue (fun i => V.ofPt (y i)) (fun i j =>
    agree _ _ _ _ (fun z z' e => by
      obtain ⟨k,hk⟩ := hs ((c i).hom.app ι z)
      exact (he i k z hk.symm).trans (he j k z' (hk.trans e).symm).symm))
  refine ⟨g,fun i => ?_⟩
  obtain ⟨j,z,e⟩ := cov.exists_lift (s i)
  rw [← e]
  exact (congrArg (fun k => k.app ι z) (hg j)).trans (he j i z e)

end

/-! ### Affine coordinate charts -/

open Edge Polar Y Y.Wave Cubic
open scoped UpperHalfPlane

private abbrev power (L t : ℕ) [Tall L] := X (model L) t

local instance (L t : ℕ) [Tall L] : Smooth (power L t).scheme.hom :=
  ((leaf L).vine t).smooth

local instance (L t : ℕ) [Tall L] : IsSeparated (power L t).scheme.hom :=
  ((leaf L).vine t).separated

variable {L D p t : ℕ} [Tall L] [Tall D] {f : Fount L D p}

private structure Sample (f : Fount L D p) (t : ℕ) where
  M : Label L
  h : f.good M
  τ : ℍ
  u : Fin t → Tor

namespace Sample

private def src (s : Sample f t) : (power L t).pt ι :=
  (leaf L).entry ι s.M s.τ s.u

private def tgt (s : Sample f t) : (power D t).pt ι :=
  (leaf D).entry ι (f.d s.M) (f.stretch s.τ) (fun i => f.T (s.u i))

private lemma onto : Function.Surjective (@src L D p t _ _ f) := by
  intro x
  obtain ⟨M,q,hq,rfl⟩ := (leaf L).ch_onto x
  obtain ⟨γ,h⟩ := f.adapt M
  exact ⟨⟨_,h,⟨_,move_pos γ hq⟩,positions (move γ q).2⟩,(leaf L).ch_switch γ M hq⟩

private def shift (s : Sample f t) (P : Tile D) (i) :=
  s.u i + spot s.M (f.lift P)

private lemma safe (s : Sample f t) (i) : ∃ P, f.T (s.shift P i) ≠ 0 := by
  simp_rw [shift,map_add,f.lift_eq s.M s.h]
  rcases eq_or_ne (f.T (s.u i)) 0 with h|h
  · obtain ⟨P,hP⟩ := tile_ne_zero D
    rw [h]
    exact ⟨P,by simpa [map_ne_zero_iff _ (spot_injective _)]⟩
  · exact ⟨0,by simpa⟩

/-- Translate in coordinate i and land in a single cubic. -/
private def moveTo (P : Tile D) (i : Fin t) (k : f.K) :
    power L t ⟶ C (model L) :=
  (leaf L).rowMap (Pi.single i 1) (f.lift P + k.val)

private lemma readMove (s : Sample f t) (P i k) :
    (moveTo P i (f := f) k).app ι s.src =
      (leaf L).chC s.M s.τ (s.shift P i + spot s.M k) := by
  have a := (leaf L).rowRel_fib (Pi.single i 1) (f.lift P + k.val) s.M s.τ.im_pos s.u
  have eq : (∑ j, (Pi.single i 1 : Fin t → ℤ) j • s.u j) + spot s.M (f.lift P + k.val)
      = s.shift P i + spot s.M k := by simp [Pi.single_apply,shift,add_assoc]
  rw [eq] at a
  exact congrArg (Sigma.mk _) a

private lemma contains_iff (s : Sample f t) (P i k) :
    (chart (model L)).contains ((moveTo P i (f := f) k).app ι s.src) ↔
      s.shift P i + spot s.M k ≠ 0 := by
  rw [readMove]
  refine ⟨fun h e => ?_,fun h => ((leaf L).chC_xy _ s.τ.im_pos h).1⟩
  rw [chart, Sch.AffChart.restrict_contains,Plane.xy_contains,e,Leaf.chC,map_zero] at h
  obtain ⟨a,b,k',hk⟩ := h
  exact aff_ne_zero (model L) a b k' hk.symm

/-- Around a complex point we can use one translation tuple and all
the resulting coordinates of the Vélu formulas. -/
private lemma patch (s : Sample f t) :
    ∃ (c : (power L t).AffChart), c.contains s.src ∧
      ∃ P : Fin t → Tile D, ∀ i k, (chart (model L)).contains ((moveTo (P i) i (f := f) k).app c.a c.pt) := by
  choose P hP using s.safe
  have n (i) (k : f.K) : s.shift (P i) i + spot s.M k ≠ 0 := by
    intro e
    have b := congrArg f.T e
    rw [map_zero,map_add,(f.kernel _ s.h _).mpr ⟨k,rfl⟩,add_zero] at b
    exact hP i b
  let A := chart (model L)
  let V : Set (power L t).scheme.left :=
    ⋂ i, ⋂ k : f.K, (moveTo (P i) i k).scheme.left ⁻¹' A.opens
  have o : IsOpen V := isOpen_iInter_of_finite fun _ =>
    isOpen_iInter_of_finite fun _ => A.opens.isOpen.preimage (Scheme.Hom.continuous _)
  have mem : (power L t).support s.src ∈ V := by
    refine Set.mem_iInter₂.mpr fun i k => ?_
    rw [Set.mem_preimage, ← Sch.support_app]
    exact (A.contains_iff _).mp ((s.contains_iff ..).mpr (n i k))
  obtain ⟨c,hc,h⟩ := Sch.exists_affChart_le (V := ⟨V,o⟩) mem
  refine ⟨c,(c.contains_iff _).mpr hc, P, fun i k => ?_⟩
  rw [Sch.AffChart.contains,Sch.probe_app]
  rintro _ ⟨z,rfl⟩
  exact Set.mem_iInter₂.mp (show (power L t).probe c.pt z ∈ V from h ⟨z,rfl⟩) i k

/-! ### Local algebraization -/

variable {c : (power L t).AffChart}
  {s : Sample f t} {z : (Sch.spec c.a).pt ι}

private abbrev ground (f : Fount L D p) (c : (power L t).AffChart) :=
  c.pt.1.val.comp f.base

private lemma source (e : c.hom.app ι z = s.src) :
    z.val.comp c.pt.1.val = Shore.eval s.M s.τ :=
  congrArg (fun w => w.1.val) e

private lemma target (e : c.hom.app ι z = s.src) :
    z.val.comp (ground f c) = Shore.eval (f.d s.M) (f.stretch s.τ) := by
  rw [ground, ← RingHom.comp_assoc,source e,f.base_eq _ s.h]

private lemma coordinates (P i)
    (h : ∀ k, (chart (model L)).contains ((moveTo P i (f := f) k).app c.a c.pt)) :
    ∃ a b : c.S, ∀ (s : Sample f t) z, c.hom.app ι z = s.src →
      f.T (s.shift P i) ≠ 0 ∧
      z.val a = x (f.d s.M) (f.stretch s.τ) (f.T (s.shift P i)) ∧
      z.val b = y (f.d s.M) (f.stretch s.τ) (f.T (s.shift P i)) := by
  let q (k : f.K) := (moveTo P i k).app c.a c.pt
  let A := chart (model L)
  refine ⟨(c.pt.1.val f.factor)^2 * ∑ k : f.K,
      (A.coord (Plane.xy.x _) (q k) - c.pt.1.val (markX k)),
    (c.pt.1.val f.factor)^3 * ∑ k : f.K, A.coord (Plane.xy.y _) (q k),
    fun s z e => ?_⟩
  have moved (k) : (C (model L)).map z.val z.property (q k) = (moveTo P i k).app ι s.src := by
    rw [← e]
    exact ((moveTo P i k).naturality _ z.property _).symm
  have n (k : f.K) : s.shift P i + spot s.M k ≠ 0 := by
    rw [← s.contains_iff,← moved]
    exact A.contains_map (h k) _ _
  constructor
  · intro b
    obtain ⟨k,hk⟩ := (f.kernel _ s.h (-(s.shift P i))).mp (by simp [b])
    exact n k (by rw [hk,add_neg_cancel])
  have xy (k) :
      z.val (A.coord (Plane.xy.x _) (q k)) = x s.M s.τ (s.shift P i + spot s.M k) ∧
      z.val (A.coord (Plane.xy.y _) (q k)) = y s.M s.τ (s.shift P i + spot s.M k) := by
    rw [← A.coord_map (x := q k) (h k) _ z.property,
      ← A.coord_map (x := q k) (h k) _ z.property,moved,s.readMove]
    exact ((leaf L).chC_xy _ s.τ.im_pos (n k)).2
  have on_base v := DFunLike.congr_fun (source e) v
  simp only [RingHom.comp_apply] at on_base
  simp only [map_mul,map_pow,map_sum,map_sub,on_base,xy]
  exact ⟨(f.coords _ s.h _ _).1.symm, (f.coords _ s.h _ _).2.symm⟩

private lemma point (P i)
    (h : ∀ k, (chart (model L)).contains ((moveTo P i (f := f) k).app c.a c.pt)) :
    ∃ y, ∀ (s : Sample f t) z (e : c.hom.app ι z = s.src),
      (grp (model D)).map z.val (target e) y =
        fib (f.d s.M) (f.stretch s.τ) (f.T (s.u i)) := by
  obtain ⟨a,b,ab⟩ := coordinates P i h
  have eqn : ((model D).map (ground f c)).toAffine.Equation a b := by
    rw [WeierstrassCurve.Affine.equation_iff]
    refine coord_test c (fun z => ?_)
    obtain ⟨s,hs⟩ := onto (f := f) (c.hom.app ι z)
    obtain ⟨n,x,y⟩ := ab s z hs.symm
    simp only [map_add,map_mul,map_pow,x,y]
    obtain ⟨he,-⟩ := fib_aff (f.d s.M) (f.stretch s.τ).im_pos n
    rw [← target hs.symm] at he
    exact (WeierstrassCurve.Affine.equation_iff ..).mp he
  refine ⟨aff (model D) (ground f c) a b eqn -
      (grp (model D)).map (ground f c) rfl (sec P), fun s z e => ?_⟩
  obtain ⟨n,x,y⟩ := ab s z e
  obtain ⟨_,g⟩ := fib_aff (f.d s.M) (f.stretch s.τ).im_pos n
  have m : (grp (model D)).map z.val (target e)
      ((grp (model D)).map (ground f c) rfl (sec P)) =
      fib (f.d s.M) (f.stretch s.τ) (spot (f.d s.M) P) := by
    rw [← sec_eval _ (f.stretch s.τ).im_pos]
    exact GS.map_map_eq _ (target e) _
  rw [map_sub,map_aff,m,sub_eq_iff_eq_add,← map_add,
    ← f.lift_eq s.M s.h P,← map_add,← shift,g,aff_eq_aff]
  exact ⟨x,y⟩

private lemma assemble (f : Fount L D p) (t : ℕ) :
    ∃ g : power L t ⟶ power D t, ∀ s : Sample f t, g.app ι s.src = s.tgt := by
  refine glue src tgt onto (fun s => ?_)
  obtain ⟨c,hc,P,h⟩ := s.patch
  choose y hy using fun i => point (P i) i (h i)
  refine ⟨c,⟨⟨ground f c,Subsingleton.elim _ _⟩,y⟩, hc, fun s z e => ?_⟩
  refine Xeq (Subtype.ext (target e)) (fun i => ?_)
  exact Eq.trans (GS.map_map_eq (grp (model D)) (j := .id ℂ) (i := z.val)
    (hi := rfl) (hj := target e) (hij := target e) rfl (y i)) (hy i s z e)

end Sample

/-- The prescribed Hecke arrow exists algebraically. -/
public lemma arrow_proof (f : Fount L D p) (t : ℕ) :
    ∃ g : vine L t ⟶ vine D t,
      ∀ r M, f.good M → ∀ z : ℂ, 0 < z.im → ∀ x,
        g.hom.app r (ch r M z x) = ch r (f.d M) (p*z) (fun i => f.T (x i)) := by
  unfold ch vine
  rw [seed_eq,seed_eq]
  obtain ⟨g,h⟩ := Sample.assemble f t
  refine ⟨⟨g⟩,fun r M hM z hz x => ?_⟩
  obtain rfl : r = ι := Subsingleton.elim ..
  exact h ⟨M,hM,⟨z,hz⟩,x⟩

end BSD.P6.Esis.Garden.Fount

end OAI.NumberTheory.BirchSwinnertonDyer
