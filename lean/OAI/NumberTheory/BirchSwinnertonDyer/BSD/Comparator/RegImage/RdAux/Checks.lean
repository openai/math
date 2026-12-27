module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.RegImage.Copy
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Cabin
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GeoTwist
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.RegImage.Witness
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.RealizeHodge

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Et.ProofFleet

/-!
# Joined stages and Galois comparison

Uniqueness uses Plate's weather systems. Existence uses the connecting
property of Plate's Galois comparisons. We get a biconditional for
finite cyclic coefficients, then one for integral p-adic coefficients.

We also check conjugation, Hodge filtration, and honesty.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.RegImage
namespace RdAux
open BSD.Common CategoryTheory BSD.Plate BSDSpec.RegImage



variable {n : ℤ} {j k : Ω →+* ℂ}

section
open Et

variable {A : Type} [CommRing A] (gen : ∀ a : A, ∃ m : ℤ, m • (1:A) = a)

private abbrev unit (A : Type) [CommRing A] (j : Ω →+* ℂ) :=
  Sing.bCnst (root.pt j) A (1:A)

include gen in
private lemma flight {p} (hp : Theory.Connect (snow A j).T (snow A k).T p)
    (h : p pt (unit A j) = unit A k) : Cloud.Flight (snow A j) (snow A k) p := by
  apply flight_of_connect hp
  intro X a
  have e : p (.of root) ((snow A j).s.cl root a) = (snow A k).s.cl root a := by
    rw [snow_cl, snow_cl]
    obtain ⟨m,rfl⟩ := gen a
    unfold label
    rw [map_zsmul, map_zsmul, map_zsmul]
    exact congrArg (m • ·) h
  rw [← (snow A j).s.pull_cl X.toTrivial, ← (snow A k).s.pull_cl X.toTrivial, ← e]
  exact hp.natural (Dia.ofHom X.toTrivial) _

variable [Finite A]

private abbrev cmp (A : Type) [CommRing A] [Finite A] (j k : Ω →+* ℂ) :
    (snow A j).T.Pass (snow A k).T :=
  fun D => D.gal A (.id Ω) j k

private lemma cmp_unit : cmp A j k pt (unit A j) = unit A k :=
  Dia.gal_bCnst (.id Ω) j k root A 1

private lemma cmp_connect : Theory.Connect _ _ (cmp A j k) :=
  Dia.connect_gal (.id Ω) j k A

include gen in
private lemma compare {p} (hp : Theory.Connect (snow A j).T (snow A k).T p)
    (h : p pt (unit A j) = unit A k) : p = cmp A j k :=
  (((storm Ω).climate A).forced j k (flight gen hp h)).trans
    (((storm Ω).climate A).forced j k (flight gen cmp_connect cmp_unit)).symm

end

open Theory

section
variable {D : Dia (QP Ω)} {T U T' U' : Theory (QP Ω)}
variable (x : (D.eval T).H) (u : (pt.eval T).H)
  (y : (D.eval U).H) (v : (pt.eval U).H)

private def Lands : Prop :=
  ∃ p, Connect T U p ∧ p D x = y ∧ p pt u = v

private lemma lands {a : T.Pass T'} {b : U.Pass U'}
    (ha : Connect _ _ a) (hb : Connect _ _ b) :
    Lands x u y v ↔ Lands (a D x) (a pt u) (b D y) (b pt v) := by
  constructor
  · rintro ⟨p,hp,ex,eu⟩
    refine ⟨_, (hb.comp hp).comp (ha.inv ha.iso), ?_, ?_⟩
    · rw [Pass.comp_apply, Pass.inv_apply, Pass.comp_apply, ex]
    · rw [Pass.comp_apply, Pass.inv_apply, Pass.comp_apply, eu]
  · rintro ⟨p,hp,ex,eu⟩
    refine ⟨_, (hb.inv hb.iso).comp (hp.comp ha), ?_, ?_⟩
    · rw [Pass.comp_apply, Pass.comp_apply, ex, Pass.inv_apply]
    · rw [Pass.comp_apply, Pass.comp_apply, eu, Pass.inv_apply]

end

variable {D : Dia (QP ℚ)} (L : Layout D)

private lemma hop_iff {A : Type} [CommRing A] [Finite A]
    (gen : ∀ a : A, ∃ m : ℤ, m • (1:A) = a)
    (x : Page (over D) j A n) (y : Page (over D) k A n) :
    Reader.Joined (hop L x 1) (hop L y 1) ↔
      D.gal A (placeQ ()) j k (value x) = value y := by
  refine (L.geo.joined_iff (Sm.positive j A) (Sm.positive k A) x
    (pin j 1) y (pin k 1)).trans ?_
  refine (lands _ _ _ _ (passage_conn j A) (passage_conn k A)).trans ?_
  change Lands (D := over D) (T := (Et.snow A j).T) (U := (Et.snow A k).T)
    (value x) (value (pin j (1:A))) (value y) (value (pin k (1:A))) ↔ _
  rw [value_pin, value_pin]
  constructor
  · rintro ⟨p,hp,e,h⟩
    rw [compare gen hp h] at e
    exact e
  · intro e
    exact ⟨_,cmp_connect,e,cmp_unit⟩

variable (p : Nat.Primes)

private lemma reduced_iff {A : Type} [CommRing A] [Finite A]
    (gen : ∀ a : A, ∃ m : ℤ, m • (1:A) = a) (f : ℤ_[p] →+* A)
    (x : Page (over D) j ℤ_[p] n) (y : Page (over D) k ℤ_[p] n) :
    (∃ (r : Reader.Reduction models j L.diagram n f 1 (L.geo.total x))
      (s : Reader.Reduction models k L.diagram n f 1 (L.geo.total y)),
      Reader.Joined r.stage s.stage) ↔
      (story D k).extB f (D.gal ℤ_[p] (placeQ ()) j k (value x)) =
        (story D k).extB f (value y) := by
  obtain ⟨x',r,rx,ex⟩ := reduce L f.toAddMonoidHom 1 x
  obtain ⟨y',s,sy,ey⟩ := reduce L f.toAddMonoidHom 1 y
  refine Iff.trans (b := Reader.Joined r.stage s.stage) ?_ ?_
  · exact ⟨fun ⟨u,v,h⟩ => reduction_unique u r ▸ reduction_unique v s ▸ h, fun h => ⟨r,s,h⟩⟩
  · rw [rx, sy, hop_iff L gen, ex, ey, D.extB_gal (placeQ ()) j k f]

theorem reductions_iff (x : Page (over D) j ℤ_[p] n) (y : Page (over D) k ℤ_[p] n) :
    (∀ e, ∃ (r : Reader.Reduction models j L.diagram n (PadicInt.toZModPow e) 1 (L.geo.total x))
      (s : Reader.Reduction models k L.diagram n (PadicInt.toZModPow e) 1 (L.geo.total y)),
      Reader.Joined r.stage s.stage) ↔
      D.gal ℤ_[p] (placeQ ()) j k (value x) = value y := by
  have gen (b : ℕ) (a : ZMod b) : ∃ m : ℤ, m • (1 : ZMod b) = a := by
    simp only [zsmul_one]
    exact ZMod.intCast_surjective _
  refine (forall_congr' (fun e =>
    reduced_iff L p (gen _) (PadicInt.toZModPow e) x y)).trans ?_
  exact ⟨((Et.ft D _).adic p).red_ext _ _, fun h e => congrArg _ h⟩

open scoped TensorProduct
variable (g : G)

private lemma parcel_gal (n t) (v : ℚ_[p] ⊗[ℚ] (parcel D n t).space) :
    Reader.cyclo p g ^ (-t) • (parcel D n t).gal p g v =
      D.taxiN p g (joinsQ g).eq n v := by
  have e : (parcel D n t).gal p g =
      Mesh.cycl p g ^ t • D.taxiN p g (joinsQ g).eq n :=
    ((D.cordN_flight placeQ n p g (joinsQ g)).twist t).eq
  rw [e, show Reader.cyclo p g = Mesh.cycl p g from rfl, zpow_neg]
  exact inv_smul_smul₀ (zpow_ne_zero t (Mesh.cycl_ne_zero p g)) (D.taxiN p g (joinsQ g).eq n v)

private abbrev nextJ := arch (placeAlg g)

private lemma rehome_gal {s : ℚ →+* Ω} (h : (placeAlg g).comp (placeQ ()) = s)
    (x : (story D inc).B ℚ_[p]) :
    rehome D (arch s) (D.gal ℚ_[p] (placeQ ()) inc (nextJ g) x) =
      D.leg p g h x := by
  subst s
  rw [D.leg_rfl]
  rfl

private lemma rehome_gal_inflate (v : ℚ_[p] ⊗[ℚ] ((story D inc).B ℚ).slice n) :
    rehome D (floorQ inc)
        (D.gal ℚ_[p] (placeQ ()) inc (nextJ g) ((story D inc).inflateN _ n v)) =
      (story D inc).inflateN _ n (D.taxiN p g (joinsQ g).eq n v) := by
  refine (rehome_gal p g (joinsQ g).eq _).trans ?_
  exact congrArg Subtype.val (D.inflate_taxiN p g (joinsQ g).eq n v).symm

private lemma clear (S : Dia TopCat.{0}) (h : S.FiniteType) (v : ℚ_[p] ⊗[ℚ] (S.B ℚ).slice n) :
    ∃ a : ℚ_[p], a ≠ 0 ∧ ∃ y, (S.B ℤ_[p]).Deg n y ∧ S.rational p y = S.inflateN _ n (a • v) := by
  obtain ⟨k,y,e⟩ := (h.adic p).rat_span (S.inflateN ℚ_[p] n v)
  refine ⟨(p.val ^ k : ℕ), ?_, (S.rational p).lift_deg₀ (S.inflateN _ n _).property ⟨y, ?_⟩⟩
  · exact_mod_cast pow_ne_zero k p.prop.ne_zero
  · rw [e, map_smul, Nat.cast_smul_eq_nsmul]
    rfl

private abbrev embed := algebraMap ℤ_[p] ℚ_[p]

private lemma reach (t) (x : Page (over D) inc ℤ_[p] n)
    (y : Page (over D) (nextJ g) ℤ_[p] n)
    (e : D.gal ℤ_[p] (placeQ ()) inc (nextJ g) (value x) = value y)
    (v w : ℚ_[p] ⊗[ℚ] ((story D inc).B ℚ).slice n)
    (hx : (L.basis n t).Read inc v (embed p) (L.geo.total x)) :
    (L.basis n t).Read (nextJ g) w (embed p) (L.geo.total y) ↔
      D.taxiN p g (joinsQ g).eq n v = w := by
  have dx := (read_iff L t v (embed p).toAddMonoidHom x).mp hx
  rw [rehome_self] at dx
  refine (read_iff L t w (embed p).toAddMonoidHom y).trans ?_
  change rehome D _ ((story D (nextJ g)).extB (embed p) (value y)) = _ ↔ _
  rw [← e, D.extB_gal (placeQ ()) inc (nextJ g) (embed p), dx,
    rehome_gal_inflate]
  exact Subtype.val_injective.eq_iff.trans ((story D inc).inflateN_injective ℚ_[p] n).eq_iff

theorem galois (n t) : Reader.GaloisCheck (L.basis n t) t := by
  intro p g v w
  dsimp only
  rw [parcel_gal]
  constructor
  · rintro rfl
    obtain ⟨a,ha,z,d,hz⟩ := clear p (story D inc) (Et.ft D _) v
    obtain ⟨x,rfl⟩ := value_surj (D := over D) (j := inc) d
    obtain ⟨y,e⟩ := value_surj (D := over D) (j := nextJ g)
      ((D.gal ℤ_[p] (placeQ ()) inc (nextJ g)).deg₀ d)
    have hx := (read_iff L t (a • v) (embed p).toAddMonoidHom x).mpr hz
    exact ⟨a,ha,_,_,hx, (reach L p g t x y e.symm _ _ hx).mpr (map_smul _ a v),
      (reductions_iff L p x y).mpr e.symm⟩
  · rintro ⟨a,ha,_,_,hx,hy,r⟩
    obtain ⟨x,rfl⟩ := L.geo.total_surj hx.1
    obtain ⟨y,rfl⟩ := L.geo.total_surj hy.1
    have e := (reductions_iff L p x y).mp r
    have h := (reach L p g t x y e (a • v) (a • w) hx).mp hy
    rw [map_smul] at h
    exact smul_right_injective _ ha h.symm

end RdAux

/-!
# Conjugation and Hodge filtration
-/

namespace RdAux
open BSD.Common CategoryTheory BSD.Plate BSDSpec.RegImage



variable {D : Dia (QP ℚ)} (L : Layout D) {n : ℤ}
open Sm

section

private abbrev r := floorQ inc

private lemma StarEq : (starRingEnd ℂ).comp r = r := Subsingleton.elim _ _

-- As in OAI/NumberTheory/BirchSwinnertonDyer/BSD/Plate/TheorySmooth.lean.
open scoped BSD.Common.Analytic in
private lemma lens_stage (X : QP ℚ) :
    ((lens r).obj X).stage = (X.scene r).toStage :=
  congrArg Scene.toStage (@Sch.scene_bc _ _ X.space _ _ _ _ _ r (.id ℂ)
    (X.bc r).smooth (X.bc r).separated (X.bc r).qc)

open scoped BSD.Common.Analytic in
private def icon : lens r ⟶ lens r where
  app X := ⟨X.space.map (starRingEnd ℂ) StarEq, by
    rw [lens_stage]
    exact (X.space.hol_map_conj StarEq).smooth⟩
  naturality _ _ u := StageCat.ext fun x => (u.hom.naturality _ StarEq x).symm

open Sing Floor

private lemma icon_copy (x : sheet D r ℚ n) :
    ∃ y : sheet D r ℚ n,
      (∀ i b c, (shape r (D.X i)).good c →
        eval D y i b c =
          eval D x i b (icon.app (D.X i) ∘ c)) ∧
      bridge ℚ (viewD D r) y.cl =
        (D.ptConj StarEq).hom.B ℚ (bridge ℚ (viewD D r) x.cl) := by
  refine ⟨x.map ((D.nat icon).eval (SmRawTh ℚ)), ?_, ?_⟩
  · intro i b c hc
    unfold eval Leaf.map
    dsimp only
    rw [Dia.eval_nat]
    have e := ((SmRawTh ℚ).nat icon).get_eval₀ D x.val i
    refine (congrArg (fun z => look (shape r (D.X i)) b z c) e).trans ?_
    exact look_natural _ (sm_map (icon.app _).smooth) _ hc
  · rw [Leaf.cl_map]
    exact (bridge_conn ℚ).natural (D.nat icon) _

private lemma parcel_real (t) (v : (parcel D n t).space) :
    ((-1 : ℚ) ^ (-t)) • (parcel D n t).real v =
      ((D.ptConj StarEq).hom.B ℚ).sliceQ n v := by
  change _ • ((D.cordNQ n).twist t).real v = _
  rw [(D.cordNQ_honest n).real_twist, D.cordNQ_real n StarEq, zpow_neg]
  exact inv_smul_smul₀ (zpow_ne_zero t (by simp : (-1 : ℚ) ≠ 0))
    (((D.ptConj StarEq).hom.B ℚ).sliceQ n v)

private lemma conjugate_copy (x : Page (over D) inc ℚ n) :
    ∃ y : Page (over D) inc ℚ n,
      (∀ i b c, (Reader.geo (L.diagram.X i)).SmoothCube inc c →
        (models.singular inc ℚ).eval (L.diagram.geo.term i) b (L.geo.total y i) c =
        (models.singular inc ℚ).eval (L.diagram.geo.term i) b (L.geo.total x i)
          (Reader.conjugate inc (L.diagram.X i) ∘ c)) ∧
      value y = (D.ptConj StarEq).hom.B ℚ (value x) := by
  obtain ⟨y,hy,e⟩ := icon_copy (D := D) (n := n) x
  exact ⟨y, fun i b c hc => hy i b c ((plots inc ((over D).X i) _ _).mp hc), e⟩

theorem real (n t) : Reader.RealCheck (L.basis n t) t := by
  intro v
  obtain ⟨y,hy,e⟩ := conjugate_copy L (pick (M := ℚ) (n := n) (over D) inc v)
  refine ⟨L.geo.total y, hy, (L.geo.rep_boundary y _).mpr ?_⟩
  rw [e, value_pick, parcel_real]; rfl

theorem honest (n t) : ((D.cordNQ n).twist t).Honest :=
  (D.cordNQ_honest n).twist t

end

open Sing

private lemma witness_congr {X : Space Ω} {p : ℤ} {b : ℕ}
    {v w : (Box b → X.pt inc) → ℂ}
    (h : X.FWitness inc p v) (e : ∀ c, X.SmoothCube inc c → w c = v c) :
    X.FWitness inc p w := by
  obtain ⟨Y,hY,j,s⟩ := h
  refine ⟨Y,hY,j,fun y => ?_⟩
  obtain ⟨U,hy,hU,t,ht,f⟩ := s y
  exact ⟨U,hy,hU,t,ht,fun g hg h => (e _ ⟨g,hg,rfl⟩).trans (f g hg h)⟩

private lemma vertex_iff (X : QP Ω) (p) (z : (shape inc X).raw ℂ) :
    VertexF X inc p z ↔
      ∀ b, (spaceQP X).FWitness inc p (look (shape inc X) b z) := by
  constructor
  · intro h b
    exact h b _ (fun _ hg => look_good _ z ⟨_,SmoothCube.mk hg⟩)
  · intro h b v hv
    apply witness_congr (h b)
    intro c hc
    obtain ⟨g,hg,hc⟩ := (plots _ X b c).mp hc
    obtain rfl : Space.cut g = c := funext hc
    exact (hv g hg).trans (look_good _ z ⟨_,SmoothCube.mk hg⟩).symm

open scoped TensorProduct

private lemma witness_iff (t p) (v : ℂ ⊗[ℚ] ((story D inc).B ℚ).slice n) :
    HasWitness (over D) inc p n ((story D inc).inflateN ℂ n v) ↔
      ∃ x, (L.basis n t).Read inc v id x ∧
        ∀ i b, (Reader.geo (L.diagram.X i)).FWitness inc p
          ((models.singular inc ℂ).eval (L.diagram.geo.term i) b (x i)) := by
  constructor
  · rintro ⟨z,c,d,e,h⟩
    let y : Page (over D) inc ℂ n := ⟨z,d,c⟩
    exact ⟨_, (read_id L t v y).mpr ((bridge_iff ..).mpr e),
      fun i => (vertex_iff _ p _).mp (h i)⟩
  · rintro ⟨x,hx,h⟩
    obtain ⟨y,rfl⟩ := L.geo.total_surj hx.1
    exact ⟨y.val,y.cycle,y.deg,(bridge_iff ..).mp ((read_id L t v y).mp hx),
      fun i => (vertex_iff _ p _).mpr (h i)⟩

private lemma parcel_F (n t p) :
    (parcel D n t).F p = (D.realizeN (placeQ ()) n).H.F (p+t) :=
  congrArg (fun h => h.F p) ((D.cordN_mh placeQ n ()).twist t).eq


theorem filtration (n t) : Reader.FiltrationCheck (L.basis n t) t := by
  intro p v
  rw [parcel_F, D.mem_realizeN_F]
  refine Iff.trans ?_ (witness_iff L t (p+t) v)
  let x := (story D inc).inflateN ℂ n v
  change (x.val ∈ ((over D).MH inc).F (p+t)) ↔ HasWitness (over D) inc (p+t) n x.val
  exact ⟨hasWitness_of_F _ _ _ _ _ x.property, F_of_hasWitness _ _ _ _ _⟩

end RdAux
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.RegImage
