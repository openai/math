module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SchematicImage
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Slicing.TrackChain
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.DivisionArrays
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.AbsoluteAction

/-!
# Height cost of division arrays and local approach to zero
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory Filter BSD.Common

namespace BSD.P4.Slicing

open Interp

local notation "Ω" => AlgebraicClosure ℚ

attribute [local instance] Site.j_open

variable {I : Type} {S : Camera I} {W : Site}

open BSD.P2

variable {G : GS ℚ}



open Sch

namespace Height

open BoundedArray

def algebra (I : Type) : Subalgebra Ω (I → Ω) where
  carrier := {x | ∃ c : ℝ, ∀ i, hgt (x i) ≤ c}
  algebraMap_mem' a := ⟨hgt a,fun _ => le_rfl⟩
  add_mem' := by
    rintro x y ⟨c,h⟩ ⟨d,k⟩
    exact ⟨c + d + Real.log 2,fun i => (hgt_add_le ..).trans
      (add_le_add_left (add_le_add (h i) (k i)) _)⟩
  mul_mem' := by
    rintro x y ⟨c,h⟩ ⟨d,k⟩
    exact ⟨c + d,fun i => (hgt_mul_le ..).trans (add_le_add (h i) (k i))⟩

lemma regular (a : algebra I) : ∃ b, a*b*a = a := by
  obtain ⟨c,h⟩ := a.property
  exact ⟨⟨fun i => (a.val i)⁻¹,c,fun i => by simpa using h i⟩,
    Subtype.ext (funext fun _ => mul_inv_mul_cancel _)⟩


open PrimeSpectrum in
lemma t2_regular {A : Type} [CommRing A] (h : ∀ a : A, ∃ b, a*b*a = a) :
    T2Space (PrimeSpectrum A) := by
  have sep {x y : PrimeSpectrum A} {a} (hx : a ∈ x.asIdeal) (hy : a ∉ y.asIdeal) :
      ∃ u v, IsOpen u ∧ IsOpen v ∧ x ∈ u ∧ y ∈ v ∧ Disjoint u v := by
    obtain ⟨b,hb⟩ := h a
    refine ⟨basicOpen (1 - a*b),basicOpen a,(basicOpen _).isOpen,(basicOpen _).isOpen,
      ?_,hy,?_⟩
    · intro hnx
      exact (Ideal.IsPrime.one_notMem x.isPrime)
        (by simpa using x.asIdeal.add_mem hnx (x.asIdeal.mul_mem_right b hx))
    · rw [Set.disjoint_iff_inter_eq_empty]
      change ((basicOpen (1-a*b) ⊓ basicOpen a : TopologicalSpace.Opens _) : Set (PrimeSpectrum A)) = _
      rw [← basicOpen_mul,sub_mul,hb,one_mul,sub_self,basicOpen_zero]
      rfl
  constructor
  intro x y h
  by_cases he : x.asIdeal ≤ y.asIdeal
  · obtain ⟨a,hy,hx⟩ := Set.not_subset.mp
      (show ¬ y.asIdeal ≤ x.asIdeal from fun k => h (PrimeSpectrum.ext (le_antisymm he k)))
    obtain ⟨u,v,o,p,i,j,d⟩ := sep hy hx
    exact ⟨v,u,p,o,j,i,d.symm⟩
  · obtain ⟨a,hx,hy⟩ := Set.not_subset.mp he
    exact sep hx hy

def incl (I : Type) : algebra I →+* (I → Ω) := (algebra I).val.toRingHom

lemma surj (I : Type) : Function.Surjective (spMap (incl I)) := by
  have h : DenseRange (PrimeSpectrum.comap (incl I)) := by
    rw [PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical,
      (RingHom.injective_iff_ker_eq_bot (incl I)).mp Subtype.val_injective]
    exact bot_le
  have := t2_regular (A := algebra I) regular
  exact fun x => (isCompact_range (PrimeSpectrum.continuous_comap _)).isClosed.closure_subset (h x)


lemma mem_of_bounded (x : I → Ω) (hx : IsBounded x) : x ∈ algebra I := by
  obtain ⟨⟨C,hC,ha⟩,d,hd,hf⟩ := hx
  let c := ‖(d : ℂ)‖ * C
  let p := c • Pole.H
  have hp : 0 ≤ p := smul_nonneg (mul_nonneg (norm_nonneg _) hC) Pole.H_nonneg
  refine ⟨hgt ((d : Ω)⁻¹) + p.width,fun i => ?_⟩
  have h : p.Fits ((d : Ω) * x i) := by
    intro v
    unfold p
    rw [Pole.smul_apply,Pole.H_inl]
    split_ifs with hv
    · obtain ⟨σ,hσ⟩ := hv.exists_complex
      rw [mul_one,← hσ,map_mul,norm_mul,map_intCast]
      exact (mul_le_mul_of_nonneg_left (ha i σ) (norm_nonneg _)).trans
        (by linarith [Real.add_one_le_exp c])
    · rw [mul_zero, Real.exp_zero]
      exact AbsPlace.abs_le_one hv (hf i)
  have hd' : (d : Ω) ≠ 0 := by exact_mod_cast hd
  rw [← inv_mul_cancel_left₀ hd' (x i)]
  exact (hgt_mul_le ..).trans (add_le_add le_rfl (h.hgt_le hp))

def send (I : Type) : R I →+* algebra I :=
  (RingHom.pi fun i => (R.eval i).toRingHom).codRestrict (algebra I) fun x =>
    mem_of_bounded _ x.property


lemma coordinate [G.IsSplitSemiAV] [G.Separated] (P : Patch G)
    (x : I → P.obj.pts Ω) (m : I → ℕ+) (hf :
      (Set.range (fun i => (m i : ℕ) • P.val (x i))).Finite)
    (b : P.c.S) :
    ∃ C : ℝ, ∀ i, hgt ((x i).val b) ≤ C := by
  let a := algebraMap ℚ Ω
  let g := RingHom.pi (fun _ : I => a)
  let f := (send I).comp (algebraMap ℚ _)
  obtain ⟨y,hy⟩ := G.divisionArrays_rat (fun i => P.val (x i))
    (fun i => (m i : ℕ)) (fun i => (m i).pos) hf
  let z : G.pt f := G.map (send I) rfl y
  let u : P.obj.pt g :=
    ⟨RingHom.pi fun i => (x i).val, RingHom.ext fun r =>
      funext fun i => DFunLike.congr_fun (x i).property r⟩
  have w : (incl I).comp f = g := rfl
  have e : G.map _ w z = P.val u := by
    apply G.pi_injective (fun _ : I => a)
    funext i
    dsimp only
    rw [← P.natural]
    unfold z
    rw [G.map_map,G.map_map]
    exact hy i
  have hz : P.c.contains z := by
    have k : P.c.contains (G.space.map _ w z) :=
      (P.c.contains_iff_range _).mpr ⟨u,e.symm⟩
    rw [AffChart.contains,probe_map] at k
    rintro _ ⟨p,rfl⟩
    obtain ⟨p,rfl⟩ := surj I p
    exact k ⟨p,rfl⟩

  obtain ⟨v,hv⟩ := (P.c.contains_iff_range _).mp hz
  have q : P.obj.map _ w v = u :=
    P.inj (by rw [P.natural, show P.val v = z from hv, e])
  change ∃ C, ∀ i, hgt (u.val b i) ≤ C
  rw [← q]
  exact (v.val b).property

end Height


namespace Lens

attribute [local instance] Track.pt_space

open Topology Chain
open scoped BSD.Common.Analytic

variable (P : Patch G)

lemma tracks_iff (y : I → G.pts Ω) :
    Tracks S y ↔ ∃ x : I → P.obj.pts Ω,
      (fun i => P.val (x i)) =ᶠ[S.base] y ∧
      ∀ b, S.scene.scalar.Good ((P.origin (algebraMap ℚ Ω)).val b)
        (fun i => (x i).val b) := by
  let q := algebraMap ℚ Ω
  let m := P.c.hom.bc q
  have := Sch.prop_bc (@IsOpenImmersion) P.c.hom inferInstance q
  let o : (P.obj.bc q).pts Ω := P.origin q
  unfold Tracks
  rw [← show m.onPts Ω o = (0 : (Target G).pts Ω) from P.val_origin q]
  constructor
  · intro h
    obtain ⟨x,hx,he⟩ := Control.tracks_lift m h
    refine ⟨x,he,fun b => ?_⟩
    let u : P.obj.bc q ⟶ (GS.Ga Ω).space :=
      { app _ z := z.val b, naturality _ _ _ := rfl }
    exact (Control.tracks_ga ..).mp (hx.map u)
  · rintro ⟨x,he,hx⟩
    have h : S.scene.scalar.Tracks (P.obj.bc q) o x :=
      ⟨⟨S.scene.scalar.lift _ _ hx, Subsingleton.elim ..⟩,rfl,EventuallyEq.rfl⟩
    exact (h.map m).congr he

variable {K : Type} [NontriviallyNormedField K] [Algebra ℚ K]
variable (f : Lens K S)


lemma coord_limit {y : I → G.pts Ω} {x : I → P.obj.pts Ω}
    (e : (fun i => P.val (x i)) =ᶠ[S.base] y) :
    Tendsto (fun i => G.mapPts (f.σ i) (y i)) S.base (𝓝 0) ↔
      ∀ b, Tendsto (fun i => S.view i ((x i).val b -
        (P.origin (algebraMap ℚ Ω)).val b)) S.base (𝓝 0) := by
  let z (i) := P.obj.mapPts (f.σ i) (x i)
  have k : (P.val ∘ z) =ᶠ[S.base] fun i => G.mapPts (f.σ i) (y i) := by
    filter_upwards [e] with i hi
    rw [← hi]
    exact P.natural ..
  have h : IsOpenEmbedding (P.val (a := algebraMap ℚ K)) := P.c.isOpenEmbedding _
  rw [← tendsto_congr' k,← P.val_origin (algebraMap ℚ K),← h.tendsto_nhds_iff,tendsto_spec_iff]
  apply forall_congr'
  intro b
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_congr (fun i => ?_)
  rw [← f.norm,map_sub,
    ← P.origin_map (f.σ i).toRingHom (show _ = algebraMap ℚ K from (f.σ i).comp_algebraMap)]
  rfl

include P in
lemma tends_of_tracks {y : I → G.pts Ω} (h : Tracks S y) :
    Tendsto (fun i => G.mapPts (f.σ i) (y i)) S.base (𝓝 0) :=
  let ⟨_,e,k⟩ := (tracks_iff P _).mp h
  (coord_limit P f e).mpr fun b => (k b).1


include P in
lemma tracks_division [G.IsSplitSemiAV] [G.Separated]
    {y : I → G.pts Ω} (h : Tendsto (fun i => G.mapPts (f.σ i) (y i)) S.base (𝓝 0))
    (m : I → ℕ+) (hf : S.mass → (Set.range fun i => (m i : ℕ) • y i).Finite) :
    Tracks S y := by
  classical
  have he : ∀ᶠ i in S.base, y i ∈ Set.range P.val := by
    have k : IsOpen (Set.range (P.val (a := algebraMap ℚ K))) :=
      (P.c.isOpenEmbedding _).isOpen_range
    filter_upwards [h.eventually (k.mem_nhds ⟨_,P.val_origin _⟩)] with i hi
    exact (P.c.contains_iff_range _).mp ((P.c.contains_map_local_iff _
      (f.σ i).toRingHom (f.σ i).comp_algebraMap).mp ((P.c.contains_iff_range _).mpr hi))
  let x := fun i => if h : y i ∈ Set.range P.val then h.choose else P.origin _
  have eq (i) (hi : y i ∈ Set.range P.val) : P.val (x i) = y i := by
    rw [show x i = hi.choose by exact _root_.dite_eq_left hi]; exact hi.choose_spec
  have e := he.mono eq
  refine (tracks_iff P _).mpr ⟨x,e,fun b => ⟨(coord_limit P f e).mp h b,fun k => ?_⟩⟩
  have hf' : (Set.range fun i => (m i : ℕ) • P.val (x i)).Finite := by
    apply ((hf k).insert 0).subset
    rintro _ ⟨i,rfl⟩

    dsimp only
    by_cases hi : y i ∈ Set.range P.val
    · rw [eq i hi]
      exact Set.mem_insert_of_mem _ (Set.mem_range_self i)
    · rw [show x i = P.origin _ from _root_.dite_eq_right hi,P.val_origin,smul_zero]
      exact Set.mem_insert _ _
  obtain ⟨C,hC⟩ := Height.coordinate P x m hf' b
  exact ⟨C,.of_forall hC⟩

lemma near_point [G.LocallyFiniteType] (σ : Ω →ₐ[ℚ] K) (x : G.pts Ω) :
    ∀ᶠ τ in near σ, G.mapPts τ x = G.mapPts σ x := by
  have : LocallyOfFiniteType G.space.scheme.hom :=
    inferInstanceAs (LocallyOfFiniteType G.scheme.hom)
  obtain ⟨c,hc⟩ := G.space.exists_affChart_contains x
  obtain ⟨z,hz⟩ := (c.contains_iff_range _).mp hc
  obtain ⟨n,u,hu⟩ := exists_generates c.finiteType
  filter_upwards [eventually_all.mpr fun j => near_eq σ (z.val (u j))] with τ h
  change G.space.mapPts _ _ = G.space.mapPts _ _
  rw [← hz]
  change _ = G.space.mapPts σ (c.hom.onPts Ω z)
  rw [← c.hom.onPts_mapPts,← c.hom.onPts_mapPts]
  exact congrArg _ (hu.injective_evalCoords (funext h))

end Lens


open Chain Lens Topology
open scoped BSD.Common.Analytic


theorem exists_gChain_fin (G : GS ℚ) [G.IsSplitSemiAV]
    (K : Type) [NontriviallyNormedField K] [CompleteSpace K]
    [Algebra ℚ K] [IsUltrametricDist K] [IsAlgClosed K] :
    ∃ L : GLimits, ∀ H : ℝ, ∀ U ∈ 𝓝 (0 : G.pts K), ∃ V ∈ 𝓝 (0 : G.pts K),
      ∀ (σ : Ω →ₐ[ℚ] K) (y : G.pts Ω), G.mapPts σ y ∈ V →
        ∃ A : GChain G L y, A.FinNear σ U H := by
  have := G.separated_field
  obtain ⟨P⟩ := Patch.exists_patch G
  let J := (Ω →ₐ[ℚ] K) × G.pts Ω
  let g (i : J) := G.mapPts i.1 i.2
  let S := Camera.ofEmb (comap g (𝓝 0)) Prod.fst False
  let f : Lens K S := ⟨.nonarch inferInstance,Prod.fst,fun _ _ => rfl⟩
  obtain ⟨L,δ,_,h⟩ := chain P f
    (tracks_division P f (y := Prod.snd) (tendsto_comap (f := g))
      (fun _ => 1) (fun k => False.elim k))
  refine ⟨L,fun H U hU => ?_⟩
  obtain ⟨V,hV,e⟩ := h H _ (P.law_finite hU)
  refine ⟨V,hV,fun σ y hy => ?_⟩
  obtain ⟨A,k⟩ := @e (σ,y) hy
  refine ⟨A,?_⟩
  change ∀ᶠ τ in near (f.σ (σ,y)), ∀ j, (A.leg j).FinFocus τ U L.c H
  exact eventually_all.mpr fun j =>
    (k j).2.2.mono fun _ h v hv => ⟨(h v hv).1, fun n hn => (h v hv).2 n hn.ge⟩


namespace Arch

lemma focus [G.LocallyFiniteType] {B : Branch G} {f : Lens ℂ S}
    {b H : ℝ} {δ : G.pts Ω} {i : I} {L : GBridge G δ}
    (h : f.Focus (rule B) b H i L)
    (hm : G.mapPts (f.σ i) δ ∈ B.f.target) :
    ∀ᶠ τ in near (f.σ i), L.ArchFocus τ (B.f.symm (G.mapPts (f.σ i) δ)) b H := by
  filter_upwards [h.2,near_point (f.σ i) δ] with τ k e
  refine ⟨by rw [e,B.exp,B.f.right_inv hm],fun v hv => ⟨(k v hv).1,?_⟩⟩
  intro n u a ha
  have hn : 1 ≤ ‖((n : ℕ) : ℂ)‖ := by
    rw [Complex.norm_natCast]
    exact_mod_cast n.pos
  obtain ⟨w,hc,r⟩ := (k v hv).2 n hn u a ha
  unfold rule at r
  rw [← map_nsmul,smul_sub,L.nsmul_last,L.nsmul_first a ha,sub_zero,e] at r
  exact ⟨w,hc,r⟩

structure Data (G : GS ℚ) (P : G.pts Ω) where
  σ : Ω →ₐ[ℚ] ℂ
  y : G.pts Ω
  v : G.LieOver ℂ
  e : G.mapPts σ y = G.expOver ℂ v
  m : ℕ+
  eq : (m : ℕ) • y = P

end Arch


open Arch

theorem exists_gChain_arch (G : GS ℚ) [G.IsSplitSemiAV] (P : G.pts Ω) :
    ∃ L : GLimits, ∀ H : ℝ, ∃ V ∈ 𝓝 (0 : G.LieOver ℂ),
      ∀ (σ : Ω →ₐ[ℚ] ℂ) (v : G.LieOver ℂ), v ∈ V →
      ∀ y : G.pts Ω, (∃ m : ℕ+, (m : ℕ) • y = P) →
        G.mapPts σ y = G.expOver ℂ v →
        ∃ (A : GChain G L y) (z : Fin L.d → G.LieOver ℂ),
          ∑ j, z j = v ∧ A.ArchNear σ z H := by
  have := G.separated_field
  obtain ⟨D⟩ := Patch.exists_patch G
  obtain ⟨B⟩ := branch G
  let S := Camera.ofEmb (comap Data.v (𝓝 0)) (fun i : Data G P => i.σ) True
  let f : Lens ℂ S := ⟨.complex,Data.σ,fun _ _ => rfl⟩
  have tv : Tendsto Data.v S.base (𝓝 0) := tendsto_comap
  have ty : Tracks S Data.y := by
    refine tracks_division D f ?_ Data.m (fun _ =>
      (Set.finite_singleton P).subset (by rintro _ ⟨i,rfl⟩; exact i.eq))
    rw [show (fun i => G.mapPts (f.σ i) i.y) = (G.expOver ℂ) ∘ Data.v from funext Data.e]
    simpa using ((G.isLocalHomeomorph_expOver (K := ℂ)).continuous.tendsto 0).comp tv
  obtain ⟨L,δ,t,h⟩ := chain D f ty
  let point (i) (j) := G.mapPts (f.σ i) (δ j i)
  let log (i) (j) := B.f.symm (point i j)
  have tj j : Tendsto (fun i => point i j) S.base (𝓝 0) :=
    tends_of_tracks D f (t j)
  have tsum : Tendsto (fun i => ∑ j, log i j) S.base (𝓝 0) := by
    simpa [log_zero] using tendsto_finsetSum Finset.univ fun j _ =>
      (B.f.continuousAt_symm (zero_mem B)).tendsto.comp (tj j)
  refine ⟨L,fun H => ?_⟩
  suffices g : ∀ᶠ i in S.base, ∃ A : GChain G L i.y,
      ∑ j, log i j = i.v ∧ A.ArchNear i.σ (log i) H by

    obtain ⟨V,hV,k⟩ := g
    refine ⟨V,hV,fun σ v hv y ⟨m,hm⟩ e => ?_⟩
    obtain ⟨A,tot,near⟩ := @k ⟨σ,y,v,e,m,hm⟩ hv
    exact ⟨A,_,tot,near⟩
  have src := B.f.open_source.mem_nhds B.zero
  filter_upwards [h H _ (law D B),tv.eventually src,tsum.eventually src,
    eventually_all.mpr fun j => (tj j).eventually (B.f.open_target.mem_nhds (zero_mem B))]
    with i hi hv hs ht
  obtain ⟨A,hA⟩ := hi
  refine ⟨A,?_,fun j => (hA j).2.1 trivial, ?_⟩
  · apply B.f.injOn hs hv
    rw [← B.exp,map_sum, ← i.e,← A.total,map_sum]
    exact Finset.sum_congr rfl fun j _ => by
      rw [B.exp,(hA j).1]
      exact B.f.right_inv (ht j)
  · change ∀ᶠ τ in near (f.σ i), ∀ j, (A.leg j).ArchFocus τ (log i j) L.c H
    refine eventually_all.mpr fun j => ?_
    have hm : G.mapPts (f.σ i) (A.δ j) ∈ B.f.target := by rw [(hA j).1]; exact ht j
    have e := focus (hA j).2 hm
    dsimp only [log,point]
    rw [← (hA j).1]
    exact e

end BSD.P4.Slicing

end OAI.NumberTheory.BirchSwinnertonDyer
