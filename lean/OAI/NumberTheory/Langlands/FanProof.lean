module

public import OAI.NumberTheory.Langlands.LatticeModificationsFan
public import OAI.NumberTheory.Langlands.LatticeModifications.Locale
public import OAI.NumberTheory.Langlands.LatticeModifications.TrajLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.RepLaw
import OAI.NumberTheory.Langlands.MaskBounds
import OAI.NumberTheory.Langlands.Plaque.Geo.GeoTransversal
import OAI.NumberTheory.Langlands.Plaque.GeoPi

/-!
# Bounded-loss sectors

To control the exceptional set of labels, strip off the growing
archimedean factor at the expense of a conjugation of offsets,
then apply uniform injectivity in a fixed compact set. A roof
bound controls the price of conjugation.
-/

open Set MeasureTheory Topology

namespace OAI.NumberTheory.Langlands

open Topology.Langlands

namespace Plaque.Geo.OK

variable {J D H : Type} [MeasurableSpace J] [MeasurableSpace D] [MeasurableSpace H]
  [TopologicalSpace J] [TopologicalSpace D] [TopologicalSpace H]
  [Group J] [MulAction Jᵐᵒᵖ D] [Nonempty D] [Group H]
  [IsTopologicalGroup J] [IsTopologicalGroup H]
  [T2Space J] [T2Space D] [T2Space H]
  [SecondCountableTopology J] [SecondCountableTopology D] [SecondCountableTopology H]
  [BorelSpace J] [BorelSpace D] [BorelSpace H]
  [LocallyCompactSpace J] [LocallyCompactSpace D] [LocallyCompactSpace H]

lemma fan {G : Geo J D H} (ok : G.OK) {K : Subgroup J} (hK : IsCO K)
    (Ω : Jordan G.ν) {ε η : ℝ} (hε : 0 < ε)
    {C} (hC : IsCompact C) (loss : G.μ.real Cᶜ ≤ η)
    (hinj : ∀ d ∈ C, InjOn (G.view d) ((Ω : Set H) ×ˢ ((K : Set J) ×ˢ univ))) :
    Nonempty (G.Fan K Ω ε η) := by
  classical
  let := ok.isHaarMeasure; let := ok.prob
  have ha := Ω.isJordan.toRegularSet.interior_mass_eq
  have hb := Ω.isJordan.toRegularSet.closure_mass_eq
  obtain ⟨s,hs,ks,es⟩ := inner (μ := G.ν)
    (isOpen_interior (s := (Ω : Set H))).measurableSet (ha.trans_ne Ω.finite) hε
  obtain ⟨t,ht,ot,kt,et⟩ := outer (hb.trans_ne Ω.finite) hε
  obtain ⟨a,_,sa,as'⟩ := Jordan.exists_between G.ν ks isOpen_interior hs
  obtain ⟨b,ob,tb,bt⟩ := Jordan.exists_between G.ν Ω.isJordan.compact ot ht
  have e1 : G.ν.real Ω - ε ≤ G.ν.real a := by
    rw [Measure.real,ha] at es
    exact (sub_le_iff_le_add.mpr es).trans (measureReal_mono sa a.finite)
  have e2 : G.ν.real b ≤ G.ν.real Ω + ε :=
    (measureReal_mono (subset_closure.trans bt) kt).trans (et.trans_eq (by
      simp [Measure.real,hb]))
  have ab : a ≤ b := fun _ h => tb (subset_closure (interior_subset (as' (subset_closure h))))

  obtain ⟨u,z,ou,_,iu,iz,huz⟩ := generalized_tube_lemma (isCompact_singleton (x := (1 : H)))
    a.isJordan.compact (isOpen_interior.preimage
      (continuous_fst.inv.mul continuous_snd)) (by
        rintro ⟨x,y⟩ ⟨(rfl : x = 1),hy⟩
        simpa using as' hy)
  obtain ⟨v,w,ov,_,iv,iw,hvw⟩ := generalized_tube_lemma (isCompact_singleton (x := (1 : H)))
    Ω.isJordan.compact (ob.preimage continuous_mul) (by
        rintro ⟨x,y⟩ ⟨(rfl : x = 1),hy⟩
        simpa using tb hy)
  obtain ⟨q,oq,iq,quv⟩ := Jordan.exists_open G.ν
    (Filter.inter_mem (ou.mem_nhds (iu (mem_singleton _))) (ov.mem_nhds (iv (mem_singleton _))))
  let T (d) (g) := (⟨d,g⟩ : G.Foot).tube K
  obtain ⟨t',ht',cover⟩ := hC.elim_nhds_subcover (fun d => T d q) fun d _ =>
    (ok.tube_open (a := ⟨d,q⟩) hK.isOpen oq).mem_nhds
      (ok.trace_subset _ _ ⟨_,iq,ok.shift_one d⟩)
  let d := (Fintype.equivFin t').symm
  let V i := T (d i) q
  have hv i : G.Stable K (disjointed V i) :=
    (ok.stable_tube hK _).sdiff (Stable.sup _ fun _ _ => ok.stable_tube hK _)
  have sm i p : T (d i) p ∈ G.plaques.small :=
    (ok.matches.small _).mpr (ok.small_tube hK _)
  refine ⟨{
    n := _
    V := disjointed V
    X := fun i => T (d i) a
    Y := fun i => T (d i) b
    smallV := fun i => G.plaques.mono ((ok.matches.large _).mpr (hv i).1)
      (sm i _) (disjointed_le V i)
    smallX := fun i => sm i _
    smallY := fun i => sm i _
    fixedV := fun i => (hv i).2
    fixedX := fun i => ok.fixed_tube _ _
    fixedY := fun i => ok.fixed_tube _ _
    sub := fun _ => image_mono (prod_mono ab Subset.rfl)
    apart := disjoint_disjointed V
    loss := ?_
    lower := ?_
    upper := ?_
    inner := ?_
    outer := ?_
  }⟩
  · rw [ok.matches.μ, iUnion_disjointed]
    refine (measureReal_mono (compl_subset_compl.mpr (cover.trans ?_))).trans loss
    refine iUnion₂_subset fun x hx => ?_
    obtain ⟨i,hi⟩ := d.surjective ⟨x,hx⟩

    apply subset_iUnion_of_subset i
    simp [V,hi]
  · intro i
    rw [ok.matches.μ]
    have read : (⟨_,a⟩ : G.Foot).Reads K :=
      (hinj _ (ht' _ (d i).prop)).mono (prod_mono (as'.trans interior_subset) Subset.rfl)
    unfold T
    rw [ok.tube_eq hK read,mul_div_cancel_right₀ _ (ok.vol_pos hK).ne']
    exact e1
  · intro i
    rw [ok.matches.μ]
    exact le_trans ((div_le_iff₀ (ok.vol_pos hK)).mpr (ok.tube_le hK _)) e2
  · intro i x y hx hy
    obtain ⟨⟨g,j,r⟩,⟨hg,hj,-⟩,rfl⟩ := disjointed_le V i hx
    obtain ⟨⟨h,k,f⟩,⟨hh,hk,-⟩,rfl⟩ := hy
    refine ⟨_,interior_subset (huz (a := (g,h))
      ⟨(quv (subset_closure hg)).1,iz (subset_closure hh)⟩),
      j⁻¹*k,K.mul_mem (K.inv_mem hj) hk,r⁻¹*f,?_⟩
    change G.view (G.view _ _) ((g,j,r)⁻¹ * (h,k,f)) = _
    rw [ok.act,mul_inv_cancel_left]
  · intro i x h hx hh
    obtain ⟨⟨g,j,r⟩,⟨hg,hj,-⟩,rfl⟩ := disjointed_le V i hx
    rw [← ok.as_shift, ok.act]
    exact ⟨(g,j,r) * (h,1,1), ⟨show g*h ∈ b from hvw (a := (g,h)) ⟨(quv (subset_closure hg)).2,iw (subset_closure hh)⟩,
      K.mul_mem hj K.one_mem,trivial⟩, rfl⟩

end Plaque.Geo.OK

namespace LatticeModifications.FieldSetup.Scope

open MGL Matrix
open scoped Matrix.Norms.Operator

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  (l : S.Scope p)

local notation "fin" => MGL.finite

lemma fin_split (S : FieldSetup F) (x) : fin (MGL.split S.n F x) = 1 := by
  refine Subtype.ext (ext_eval ?_)
  intro v
  rw [Subgroup.coe_one,map_one]
  cases v with
  | finite v => exact (eval_finite _ v).trans (eval_split_finite S v x)
  | infinite v => exact mem_finGL.mp (fin _).property v

variable [HaveRep] [HaveLocale] [HaveTrajectory]

lemma clear_roof {K : Subgroup l.J} (hK : IsCompact (K : Set l.J))
    {Q : Set (FinGL S.n F)} (hQ : IsCompact Q) :
    letI := l.action
    ∃ c > (0 : ℝ), ∀ H : ℝ, ∀ d ∈ S.roof Q H, ∀ Ω : Set (Offset S.n F),
      (∀ g ∈ Ω, ∀ h ∈ Ω, H ^ 2 * ‖(S.offsetW (g*h⁻¹)).val - 1‖ ≤ c) →
        InjOn (l.geometry.view d) (Ω ×ˢ ((K : Set l.J) ×ˢ univ)) := by
  let := l.action
  have ok := l.geometry_OK
  obtain ⟨U,hU,inj⟩ := ok.uniform_reads hK (hQ.image
    (continuous_toAuto.comp (continuous_centered.comp continuous_subtype_val)))
  have he : IsEmbedding (Units.val ∘ S.offsetW) :=
    Units.isOpenEmbedding_val.isEmbedding.comp S.okLie.embedding
  have one := mem_of_mem_nhds hU
  rw [he.nhds_eq_comap] at hU
  obtain ⟨V,hV,inc⟩ := hU
  rw [Function.comp_apply,map_one,Units.val_one] at hV
  obtain ⟨r,hr,small⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hV
  obtain ⟨B,hB,nb⟩ := S.rep.bound
  refine ⟨r / B^2, by positivity, ?_⟩
  rintro H d ⟨a,rfl,ha,aq,hH⟩ Ω narrow
  let b := centered (fin a).val
  let w := b⁻¹*a
  have hf : fin w = 1 := by
    rw [show w = _ from rfl, map_mul,map_inv]
    simp [b,centered_apply,fin_split]

  have hw : ofArch (arch w) = w := by simpa [hf] using ofArch_mul_finite w
  let z : Offset S.n F := ⟨arch w, show logDet (ofArch (arch w)) = 1 by
    rw [hw]; simp [w,b,logDet_eq_one.mpr ha]⟩
  have zw : Offset.adel z = w := hw
  let t : l.geometry.Frame := (z,1,1)
  have eq : toAuto a = l.geometry.view (toAuto b) t := by
    rw [ok.as_shift]
    change _ = (Offset.adel z)⁻¹ • toAuto b
    rw [← toAuto_mul,zw, show b*w = a from mul_inv_cancel_left _ _]
  rw [eq]
  specialize inj (toAuto b) ⟨_,aq,rfl⟩
  rintro x ⟨hx,hj,_⟩ y ⟨hy,hk,_⟩ h
  rw [ok.act,ok.act] at h
  have eqv : l.geometry.view (toAuto b) ((t*x)*(t*y)⁻¹) = l.geometry.view (toAuto b) 1 := by
    rw [← ok.act,h,ok.act,mul_inv_cancel]
  suffices (t*x)*(t*y)⁻¹ = 1 by exact mul_left_cancel (mul_inv_eq_one.mp this)
  refine inj ⟨?_,by simpa [t] using K.mul_mem hj (K.inv_mem hk),trivial⟩
    ⟨one,K.one_mem,trivial⟩ eqv
  let u := x.1 * y.1⁻¹
  have : ((t*x)*(t*y)⁻¹).1 = z*u*z⁻¹ := by simp [t,u,mul_assoc]
  rw [this]
  apply inc
  apply small
  rw [Metric.mem_closedBall,Function.comp_apply,dist_eq_norm]
  let v := z*u*z⁻¹
  have va : Offset.adel v = a * Offset.adel u * a⁻¹ := by
    have c : Commute b (Offset.adel v) := Commute.mul_left
      (split_commute _ _) (commute_ofArch _ (fin a).prop).symm
    apply mul_right_cancel (b := b)
    rw [← c.eq]
    unfold v
    rw [map_mul,map_mul,map_inv,zw]
    unfold w
    group
  let f := (GeneralLinearGroup.map Adele.real).comp S.W.toMonoidHom
  have fo (h) : f (Offset.adel h) = S.offsetW h := rfl
  rw [← fo,va,map_mul,map_mul,fo,Units.val_mul,Units.val_mul]
  have ew : (f a).val * ((S.offsetW u).val - 1) * (f a⁻¹).val =
      (f a).val * (S.offsetW u).val * (f a⁻¹).val - 1 := by
    rw [mul_sub,mul_one,sub_mul,map_inv,Units.mul_inv]
  rw [← ew]
  have hH' : 0 < H := (height_pos a).trans_le hH
  calc
    _ ≤ (B * H) * ‖(S.offsetW u).val - 1‖ * (B * H) := by
      refine (norm_mul_le _ _).trans (mul_le_mul
        ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
          ((nb _).trans (by gcongr)) (norm_nonneg _)))
        ((nb _).trans (by rw [height_inv]; gcongr))
        (norm_nonneg _) (by positivity))
    _ = (H ^ 2 * ‖(S.offsetW u).val - 1‖) * B ^ 2 := by ring
    _ ≤ _ := (le_div_iff₀ (sq_pos_of_pos hB)).mp (narrow _ hx _ hy)

end LatticeModifications.FieldSetup.Scope

namespace LatticeModifications

public theorem haveFans [HaveRep] [HaveLocale] [HaveTrajectory] : HaveFans where
  fans {F _ _ S p} l := by
    let := l.action
    let := (l.setting Unit).action
    have ok := l.geometry_OK.pi Unit
    obtain ⟨Q,hQ,α,hα,B,hB,tail⟩ := S.roofs.tail
    let γ := α/2
    have hg : 0 < γ := by unfold γ; positivity
    refine ⟨γ,hg,?_⟩
    intro L hL
    let e : (Unit → l.J) →* l.J := Pi.evalMonoidHom _ ()
    have he : Continuous e := continuous_apply ()
    obtain ⟨c,hc,read⟩ := l.clear_roof (K := L.map e) (hL.image he) hQ
    refine ⟨max 1 B / c ^ γ, by positivity, ?_⟩
    intro δ hδ Ω narrow ε hε K hK le
    have co : IsCO K := ⟨hL.of_isClosed_subset
      (K.isClosed_of_isOpen hK) le,hK⟩
    rw [div_mul_eq_mul_div,mul_div_assoc,← Real.div_rpow hδ.le hc.le]
    rcases le_total c δ with h|h
    · apply ok.fan co _ hε isCompact_empty _ (by simp)
      let := ok.prob
      rw [compl_empty,probReal_univ]
      exact one_le_mul_of_one_le_of_one_le (le_max_left _ _)
        (Real.one_le_rpow ((one_le_div hc).mpr h) hg.le)
    let H := Real.sqrt (c / δ)
    have hH : 1 ≤ H := Real.one_le_sqrt.mpr ((one_le_div hδ).mpr h)
    let C := S.roof Q H
    let f := Homeomorph.funUnique Unit (MGL.AutoSpace S.n F)
    have hC : IsCompact (f ⁻¹' C) :=
      f.isCompact_preimage.mpr (S.roofs.compact hQ H)
    apply ok.fan co _ hε hC
    · have hz : (l.geometry.pi Unit).μ ((f ⁻¹' C)ᶜ) = MGL.markMeasure S.n F (Cᶜ) :=
        (measurePreserving_piUnique (fun _ : Unit => l.geometry.μ)).measure_preimage_emb
          (MeasurableEquiv.piUnique _).measurableEmbedding Cᶜ
      rw [Measure.real,hz]
      refine (tail H hH).trans ?_
      have q : H ^ (-α) = (δ / c) ^ γ := by
        unfold H γ
        rw [Real.sqrt_eq_rpow,← Real.rpow_mul (by positivity),
          show 1/2 * -α = -(α/2) by ring,
          Real.rpow_neg (by positivity),← Real.inv_rpow (by positivity),inv_div]
      rw [q]
      gcongr
      exact le_max_right _ _
    intro d hd
    specialize read H (d ()) hd Ω (fun g hg h hh => by
      refine (mul_le_mul_of_nonneg_left (narrow _ hg _ hh) (sq_nonneg _)).trans ?_
      dsimp [H]; rw [Real.sq_sqrt (by positivity),div_mul_cancel₀ _ hδ.ne'])
    rintro x ⟨hx,hj,-⟩ y ⟨hy,hk,-⟩ eq
    have e' : (x.1 (),x.2.1 (),x.2.2 ()) = (y.1 (),y.2.1 (),y.2.2 ()) := by
      apply read
      · exact ⟨hx,⟨_,le hj,rfl⟩,trivial⟩
      · exact ⟨hy,⟨_,le hk,rfl⟩,trivial⟩
      exact congrFun eq ()
    simp only [Prod.mk.injEq] at e'
    exact Prod.ext (funext fun _ => e'.1) (Prod.ext (funext fun _ => e'.2.1)
      (funext fun _ => e'.2.2))

end LatticeModifications
end OAI.NumberTheory.Langlands
