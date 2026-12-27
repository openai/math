module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Cross
public import Mathlib.RingTheory.PowerSeries.Substitution
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.Etale

/-!
# Functoriality in maps over the auxiliary base

Transport across levels and involutions. In particular, canonical disk
coordinates agree up to roots of unity. We record also the variant for
a general radical disk.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Common CategoryTheory

namespace BSD.P4.Interp

local notation "Ω" => AlgebraicClosure ℚ

open LineBundle PowerSeries

variable {K : Type} [Field K]

lemma radical_root [CharZero K] {e : ℕ} (he : 0 < e) {ψ : K⟦X⟧} (h : ψ^e = X^e) :
    ∃ ζ : K, ζ ^ e = 1 ∧ ψ = ζ • X := by
  have hd : X ∣ ψ := by
    rw [X_dvd_iff]
    simpa [he.ne'] using congrArg constantCoeff h
  obtain ⟨t,rfl⟩ := hd
  have ht : t^e = 1 := by
    apply mul_left_cancel₀ (pow_ne_zero e X_ne_zero)
    rwa [← mul_pow,mul_one]
  have hz : t.constantCoeff^e = 1 := by rw [← map_pow,ht,map_one]
  have hn : t.constantCoeff ≠ 0 := by
    intro h0; simp [h0,he.ne'] at hz
  refine ⟨_,hz,?_⟩
  rw [Algebra.smul_def,mul_comm]
  change _ = C t.constantCoeff * X
  have hg := geom_sum₂_mul t (C t.constantCoeff) e
  rw [ht, ← map_pow, hz, map_one, sub_self,mul_eq_zero,sub_eq_zero] at hg
  rcases hg with h0|h0
  · have := congrArg constantCoeff h0
    simp [geom_sum₂_self,he.ne',hn] at this
  · exact congrArg (· * X) h0

lemma total_ext {Y : Sch K} {L : LineBundle Y} {S : Type} [CommRing S] {f : K →+* S}
    {u v : L.Total f} {s : L.Section}
    (h : u.point = v.point) (hu : u.coord s = 1) (hv : v.coord s = 1) : u = v := by
  rcases u with ⟨x,a⟩
  rcases v with ⟨y,b⟩
  change x = y at h; subst y
  have ha : s.app x = a.val := a.coord.injective (hu.trans a.coord_val.symm)
  have hb : s.app x = b.val := b.coord.injective (hv.trans b.coord_val.symm)
  rw [LineMod.Frame.ext (ha.symm.trans hb)]

variable {T : Tower} {m n : ℕ+} (σ : AlgebraicClosure ℚ →+* K)
variable {U : DivTable T}

namespace DivTable.Index

/-- Every normalized framed arc at the table center is a reparametrization. -/
lemma reparam (a : U.Index n) (v : ((T.line n).bc σ).Total C)
    (hc : ((T.X n).toSch.bc σ).center v.point = (T.X n).bcPoint σ a.pt)
    (hr : v.coord ((T.liftSection n T.R).bc σ) = 1) :
    ∃ ψ : K⟦X⟧, HasSubst ψ ∧
      v.coord ((U.sec n).bc σ) = ψ ^ a.mult ∧
      ∀ (d : ℕ) (s : (((T.line n).bc σ)^d).Section),
        v.read s = PowerSeries.subst ψ (a.jet σ s) := by
  obtain ⟨ψ,⟨hψ,hp⟩,-⟩ := (a.param σ).existsUnique_subst v.point hc
  let φ : K⟦X⟧ →ₐ[K] K⟦X⟧ := substAlgHom hψ
  have hφ : φ.toRingHom.comp C = C := φ.comp_algebraMap
  have hv : v = ((T.line n).bc σ).mapTotal φ.toRingHom hφ (a.ev σ) := by
    apply total_ext hp.symm hr
    rw [mapTotal_coord,ev_R,map_one]
  refine ⟨ψ,hψ,?_,fun d s => ?_⟩
  · rw [hv,mapTotal_coord,ev_sec,map_pow]
    exact congrArg (· ^ a.mult) (substAlgHom_X hψ)
  · rw [hv,Total.map_read,jet_eq]
    rw [← coe_substAlgHom hψ]
    rfl

/-- Any other arc on which the normalized coordinate is exactly `X^e`
reads the same coefficients up to roots of unity. -/
lemma rescaled (a : U.Index n) (v : ((T.line n).bc σ).Total C)
    (hc : ((T.X n).toSch.bc σ).center v.point = (T.X n).bcPoint σ a.pt)
    (hr : v.coord ((T.liftSection n T.R).bc σ) = 1)
    (hu : v.coord ((U.sec n).bc σ) = X ^ a.mult) :
    ∃ ζ : K, ζ ^ a.mult = 1 ∧
      ∀ (d : ℕ) (s : (((T.line n).bc σ)^d).Section), v.read s = rescale ζ (a.jet σ s) := by
  have : CharZero K := ⟨fun x y h => by
    have : (x:Ω) = (y:Ω) := σ.injective (by simpa)
    exact_mod_cast this⟩
  obtain ⟨ψ,-,he,h⟩ := a.reparam σ v hc hr
  obtain ⟨ζ,hζ,rfl⟩ := radical_root a.pos (he.symm.trans hu)
  exact ⟨ζ,hζ,fun d s => (h d s).trans (rescale_eq_subst _ _).symm⟩

end DivTable.Index

namespace Tower

/-- Morphism over B. -/
structure Transfer (T : Tower) (n m : ℕ+) where
  f : (T.X n).Hom (T.X m)
  compatible : f ≫ T.toBase m = T.toBase n

def inv (T : Tower) (n : ℕ+) : T.Transfer n n := ⟨T.i n, T.i_over n⟩

def drop (T : Tower) (h : (m : ℕ) ∣ n) : T.Transfer n m :=
  ⟨T.down h, by rw [toBase, ← Category.assoc, T.down_p]⟩

namespace Transfer

variable (g : T.Transfer n m)

def alignCore {A B : Sch K} (L : LineBundle B) {f f' : A ⟶ B} (h : f = f') :
    (L.pull f).Iso (L.pull f') := by subst f'; exact .refl _

lemma alignCore_sec {A B : Sch K} (L : LineBundle B) {f f' : A ⟶ B} (h : f = f') (s : L.Section) :
    (alignCore L h).sections (s.pull f) = s.pull f' := by subst f'; rfl

def align : ((T.line m).pull g.f).Iso (T.line n) :=
  alignCore T.L g.compatible

lemma align_sec (s : T.L.Section) :
    g.align.sections ((T.liftSection m s).pull g.f) = T.liftSection n s :=
  alignCore_sec _ _ _

lemma order_restrict (s : T.L.Section) (x : (T.X n).pts Ω) :
    (T.liftSection m s).order (g.f.onPts Ω x) ≤ (T.liftSection n s).order x := by
  rw [← g.align_sec, Iso.order_sections, (T.liftSection m s).order_pull g.f]
  exact le_mul_of_one_le_right' (Order.one_le_iff_pos.mpr (g.f.ramification_pos x))

def alignBC : (((T.line m).bc σ).pull (g.f.bc σ)).Iso ((T.line n).bc σ) :=
  g.align.bc σ

lemma alignBC_sec (s : T.L.Section) :
    (g.alignBC σ).sections (((T.liftSection m s).bc σ).pull (g.f.bc σ)) =
      (T.liftSection n s).bc σ := by
  rw [← g.align_sec]; rfl

variable {d : ℕ}

def lift :
    (((T.line m).bc σ)^d).Section →ₗ[K] (((T.line n).bc σ)^d).Section :=
  ((g.alignBC σ).pow d).sections.toLinearMap.comp
    ((((T.line m).bc σ)^d).pullSection (g.f.bc σ))

variable {S : Type} [CommRing S] {f : K →+* S}

def push (u : ((T.line n).bc σ).Total f) : ((T.line m).bc σ).Total f :=
  ((g.alignBC σ).total.symm u).ofPull (g.f.bc σ)

lemma push_coord (u : ((T.line n).bc σ).Total f) (s : T.L.Section) :
    (g.push σ u).coord ((T.liftSection m s).bc σ) =
      u.coord ((T.liftSection n s).bc σ) := by
  rw [push, ← Total.coord_pull, ← (g.alignBC σ).total_coord,
    Equiv.apply_symm_apply,g.alignBC_sec]

lemma push_read (u : ((T.line n).bc σ).Total f)
    (s : (((T.line m).bc σ)^d).Section) :
    (g.push σ u).read s = u.read (g.lift σ s) := by
  rw [push, ← Total.read_pull, ← Total.iso_read (g.alignBC σ),
    Equiv.apply_symm_apply]
  rfl

lemma push_point (u : ((T.line n).bc σ).Total f) :
    (g.push σ u).point = (g.f.bc σ).app f u.point := rfl

lemma jet_lift (a : U.Index n) (b : U.Index m) (hp : g.f.onPts Ω a.pt = b.pt)
    (he : a.mult = b.mult) :
    ∃ ζ : K, ζ ^ b.mult = 1 ∧ ∀ (d : ℕ) (s : (((T.line m).bc σ)^d).Section),
      a.jet σ (g.lift σ s) = rescale ζ (b.jet σ s) := by
  let v := g.push σ (a.ev σ)
  have hc : ((T.X m).toSch.bc σ).center v.point = (T.X m).bcPoint σ b.pt := by
    have ctr : constantCoeff.comp (PowerSeries.C (R := K)) = algebraMap K K := by ext; simp
    refine ((g.f.bc σ).naturality constantCoeff ctr (a.ev σ).point).symm.trans ?_
    change (g.f.bc σ).onPts K (((T.X n).toSch.bc σ).center (a.param σ).arc) = _
    rw [(a.param σ).center, ← hp]
    exact g.f.naturality σ (g:=σ) rfl a.pt
  obtain ⟨ζ,hζ,h⟩ := b.rescaled σ v hc
    ((g.push_coord σ (a.ev σ) T.R).trans (a.ev_R σ))
    ((g.push_coord σ (a.ev σ) U.U).trans ((a.ev_sec σ).trans (by rw [he])))
  exact ⟨ζ,hζ,fun d s => (g.push_read σ (a.ev σ) s).symm.trans (h d s)⟩

end Transfer
end Tower

namespace DivTable.Index

private lemma ipt (x : (T.X n).pts Ω) :
    (T.i n).onPts Ω ((T.i n).onPts Ω x) = x := by
  change (T.i n ≫ T.i n).onPts Ω x = _
  rw [T.i_sq]; rfl

lemma i_order (U : DivTable T) (x : (T.X n).pts Ω) :
    (U.sec n).order ((T.i n).onPts Ω x) = (U.sec n).order x := by
  have h (x) : (U.sec n).order ((T.i n).onPts Ω x) ≤ (U.sec n).order x :=
    (T.inv n).order_restrict U.U x
  exact le_antisymm (h x) (by simpa only [ipt] using h ((T.i n).onPts Ω x))

lemma exists_flip (a : U.Index n) : ∃ b : U.Index n, b.pt = (T.i n).onPts Ω a.pt := by
  rw [← sec_app_eq_zero, ← Section.one_le_order_iff, i_order, sec_order]
  exact_mod_cast a.pos

def flip (a : U.Index n) := a.exists_flip.choose

lemma flip_pt (a : U.Index n) : a.flip.pt = (T.i n).onPts Ω a.pt := a.exists_flip.choose_spec

@[simp] lemma flip_flip (a : U.Index n) : a.flip.flip = a :=
  pt_injective (by rw [flip_pt,flip_pt,ipt])

@[simp] lemma flip_mult (a : U.Index n) : a.flip.mult = a.mult := by
  have h : (U.sec n).order a.flip.pt = (U.sec n).order a.pt := by rw [flip_pt,i_order]
  rw [sec_order,sec_order] at h
  exact_mod_cast h

lemma flip_branch (a : U.Index n) (h : U.Branch) : a.flip = a :=
  pt_injective (a.flip_pt.trans (h n a))

lemma flip_ne (a : U.Index n) (h : U.Paired) : a.flip ≠ a :=
  fun he => h n a (by rw [← flip_pt,he])

end DivTable.Index
end BSD.P4.Interp

end OAI.NumberTheory.BirchSwinnertonDyer
