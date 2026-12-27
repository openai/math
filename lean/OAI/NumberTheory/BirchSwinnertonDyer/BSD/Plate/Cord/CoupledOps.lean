module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Cord.Coupled
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Rzn.Ops
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Rzn.Sum
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Rzn.Subobject
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Twist
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GeoTwist
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GeoProd
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GeoTensor

/-! # Operations preserving coupling -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Cord
open scoped TensorProduct
open ExtQ Function

variable {X Y : Cord meshQ} {r : Rzn X.space} {s : Rzn Y.space}

theorem coupled_of_edges (h : X.Honest) (hm : X.MH () r.H)
    (hg : ∀ g, X.Flight () () ⟨2,Nat.prime_two⟩ g (r.ρ g))
    (hd : ∀ σ x, X.fly (v := ()) (.dr σ) (changeV σ.ring x) = r.form.act σ x) :
    X.Coupled r :=
  ⟨h, hm.eq.symm, fun g => (hg g).eq.symm, hd⟩

theorem coupled_unit : (unit meshQ).Coupled Rzn.unit :=
  coupled_of_edges honest_unit (mh_unit placeQ ())
    (fun g => flight_unit placeQ ⟨2,Nat.prime_two⟩ g (joinsQ g))
    (fun σ x => by
      change changeV σ.ring x = _
      induction x using induction_emb with
      | emb q =>
        rw [changeV_emb]
        exact (Rzn.unit.form.act_of_mem σ (Rzn.unit_mem_D q)).symm
      | add => simp [*]
      | smul => simp [map_smulₛₗ, *])

theorem Coupled.twist (hx : X.Coupled r) (t : ℤ) :
    (X.twist t).Coupled (r.twist t) :=
  coupled_of_edges (hx.honest.twist t) (hx.mh.twist t) (fun g => (hx.flight g).twist t)
    (fun σ x => by
      rw [twist_fly]
      refine (congrArg ((meshQ.wave (.dr σ) : ℂ) ^ t • ·) (hx.dr σ x)).trans ?_
      let z := Rzn.tpi ^ t
      have n : z ≠ 0 := zpow_ne_zero _ Rzn.tpi_ne_zero
      have hz := ((r.twist t).form.maps_iff r.form (z • LinearMap.id)).mp (fun _ h => h) σ x
      change z • (r.twist t).form.act σ x = r.form.act σ (z • x) at hz
      apply smul_right_injective _ n
      dsimp only
      refine Eq.trans ?_ (hz.trans (map_smulₛₗ _ _ _)).symm
      rw [smul_smul]
      congr 1
      change Rzn.tpi ^ t * (σ Rzn.tpi / Rzn.tpi) ^ t = σ (Rzn.tpi ^ t)
      rw [← mul_zpow, mul_div_cancel₀ _ Rzn.tpi_ne_zero, map_zpow₀])

theorem coupled_tate (t : ℤ) : (tate meshQ t).Coupled (Rzn.tate t) :=
  coupled_unit.twist t

theorem Coupled.tensor (hx : X.Coupled r) (hy : Y.Coupled s) :
    (X.tensor Y).Coupled (r.tensor s) :=
  coupled_of_edges (hx.honest.tensor hy.honest) (hx.mh.tensor hy.mh)
    (fun g => (hx.flight g).tensor (hy.flight g))
    (fun σ x => by
      induction x using induction_pair with
      | pair => erw [changeV_pair, tensor_fly, hx.dr, hy.dr, Rzn.tensor_act]
      | add => simp [*])

section
variable {ι : Type} [Finite ι] {W : ι → Cord meshQ} {t : ∀ i, Rzn (W i).space}

theorem coupled_pi (h : ∀ i, (W i).Coupled (t i)) :
    (pi W).Coupled (Rzn.pi t) :=
  coupled_of_edges (honest_pi fun i => (h i).honest) (mh_pi fun i => (h i).mh)
    (fun g => flight_pi (joinsQ g) (fun i => (h i).flight g))
    (fun σ x => BC.proj_ext fun i => by
      erw [(hom_proj W i).comm, ← changeV_baseChange, (h i).dr,
        (Rzn.hom_proj (l := ⊤) t i).act]
      rfl)

theorem coupled_of_family (h : ∀ i, (W i).Coupled (t i))
    {f : ∀ i, X.space →ₗ[ℚ] (W i).space}
    (hf : ∀ i, X.HomQ (W i) (f i)) (hf' : ∀ i, r.Hom (t i) (f i) ⊤)
    (hi : ∀ x y, (∀ i, f i x = f i y) → x = y) :
    X.Coupled r :=
  (coupled_pi h).of_injective (hom_pi W hf) (Rzn.Hom.pi hf')
    (fun _ _ e => hi _ _ (congrFun e))

end

theorem Coupled.prod (hx : X.Coupled r) (hy : Y.Coupled s) :
    (X.prod Y).Coupled (r.prod s) := by
  let W : Bool → Cord meshQ
    | false => X
    | true => Y
  let t : ∀ i, Rzn (W i).space
    | false => r
    | true => s
  let f : ∀ i, (X.prod Y).space →ₗ[ℚ] (W i).space
    | false => LinearMap.fst ..
    | true => LinearMap.snd ..
  apply coupled_of_family (W := W) (t := t) (f := f)
  · rintro (_|_)
    · exact hx
    · exact hy
  · rintro (_|_)
    · exact hom_fst X Y
    · exact hom_snd X Y
  · rintro (_|_)
    · exact r.hom_fst s
    · exact r.hom_snd s
  · exact fun _ _ h => Prod.ext (h false) (h true)

theorem Coupled.pull (hy : Y.Coupled s) {f} (hf : X.HomQ Y f)
    (hi : Injective f) (h) : X.Coupled (s.pull f hi h) := by
  exact hy.of_injective hf ((hy.stable (p := f.range) hf.range).hom_pull hi h) hi

theorem Coupled.push (hx : X.Coupled r) {f} (hf : X.HomQ Y f)
    (hs : Surjective f) (h) : Y.Coupled (r.push f hs h) := by
  exact hx.of_surjective hf ((hx.stable (p := f.ker) hf.ker).hom_push hs h) hs

theorem Coupled.sub (hx : X.Coupled r) {p} (hp : X.StableQ p) (h) :
    (X.subQ p hp).Coupled (r.sub p h) :=
  hx.pull hp.subtype p.subtype_injective (by rwa [Submodule.range_subtype])

theorem Coupled.quot (hx : X.Coupled r) {p} (hp : X.StableQ p) (h) :
    (X.quotQ p hp).Coupled (r.quot p h) :=
  hx.push hp.mkQ p.mkQ_surjective (by rwa [Submodule.ker_mkQ])

theorem Coupled.map (hx : X.Coupled r) {f} (hf : X.OverQ Y f) :
    Y.Coupled (r.map f) := by
  unfold Rzn.map
  exact hx.pull hf.symm _ _

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Cord
