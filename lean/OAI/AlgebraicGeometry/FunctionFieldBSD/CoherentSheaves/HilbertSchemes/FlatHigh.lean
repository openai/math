module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.AffineTensor
public import OAI.NumberTheory.Transcendence.Geo.QC.SectionsBC
public import OAI.NumberTheory.Transcendence.Geo.Proj.AmplePowers
public import OAI.NumberTheory.Transcendence.Geo.Proj.LineExtension
public import OAI.NumberTheory.Transcendence.Geo.QC.Cohom
public import OAI.NumberTheory.Transcendence.Geo.Point.Residue
public import OAI.NumberTheory.Transcendence.Geo.Proj.TwistQC
public import Mathlib.RingTheory.Flat.EquationalCriterion

/-! # Flatness from flat high sections -/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Function Filter

namespace OAI.NumberTheory.Transcendence.ModSh

variable {X : Scheme.{0}} [CompactSpace X] [QuasiSeparatedSpace X]
  {R : Type} [CommRing R] {M : X.Mod} {L : X.Line}

lemma QC.extend_germ (hm : M.QC) (ha : L.IsAmple)
    {x : X} (m : M x) (N : ℕ) :
    ∃ n ≥ N, ∃ (s : (M.twist (L^n)).Sections) (u : X.𝒪 x), u • (s x ()) = m := by
  obtain ⟨t,ht,rfl⟩ := M.exists_regAt m
  obtain ⟨U,hU,o,hx⟩ := mem_nhds_iff.mp ht.eventually
  obtain ⟨a,pos,s,hs,hx',-,le⟩ := ha.exists_unitOpen_le (U := ⟨U,o⟩) hx
  obtain ⟨n,⟨w,hw,e⟩,hn⟩ := ((hm.eventually_extend hs (m := t)
    (fun _ hy => hU (le hy))).and (eventually_ge_atTop N)).exists
  refine ⟨a*n, hn.trans (Nat.le_mul_of_pos_left _ pos), ?_⟩
  rw [pow_mul]
  obtain ⟨u,eu⟩ := (hs.mem_unitOpen.mp hx').pow n
  refine ⟨Sheets.mkGlobal _ w (Sheets.global_of_regAt (fun _ => hw trivial)), (u⁻¹).val, ?_⟩
  change (u⁻¹).val • w x = _
  rw [e x hx', ← eu, smul_smul, Units.inv_mul, one_smul]

lemma flatOver_of_flat_high (f : X ⟶ Sp R) (hm : M.QC) (ha : L.IsAmple)
    (h : ∀ᶠ n : ℕ in atTop,
      letI := Module.compHom (M.twist (L^n)).Sections f.spSections
      Module.Flat R (M.twist (L^n)).Sections) :
    M.FlatOver f := by
  intro x
  let (y : X) := Module.compHom (M y) (f.spStalk y)
  refine Module.Flat.of_forall_isTrivialRelation ?_
  intro l a v eq
  let g : (pi (fun _ : Fin l => M)).Hom M :=
    Hom.lsum (fun i => M.smulEnd (f.spSections (a i)))
  have val (y : X) (w : Fin l → M y) : g y w = ∑ i, a i • w i := by
    unfold g; rw [Hom.lsum_stalk, LinearMap.sum_apply]
    rfl
  let m : g.ker.mod x := ⟨v, (val x v).trans eq⟩
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  obtain ⟨n,hn,s,u,e⟩ := (QC.ker g (QC.pi fun _ => hm) hm).extend_germ ha m N
  let T := (M.twist (L^n)).Sections
  let t (i : Fin l) : T :=
    (((proj (fun _ : Fin l => M) i).comp g.ker.subtype).twist _).sections s
  let := Module.compHom T f.spSections
  have : Module.Flat R T := hN n hn
  let ev (y : X) : T →ₗ[R] M y :=
    { toFun := fun r => r y ()
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have ez : ∑ i, a i • t i = 0 := by
    ext y ⟨⟩
    change ev y (∑ i, a i • t i) = 0
    rw [map_sum]
    simp only [map_smul]
    exact (val y (s y ()).val).symm.trans (s y ()).property
  obtain ⟨k,b,z,et,eb⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero ez
  refine ⟨k,b,fun j => u • ev x (z j), ?_,eb⟩
  intro i
  calc v i
    _ = u • ev x (t i) :=
      (congrArg (fun r : g.ker.mod x => r.val i) e).symm
    _ = _ := by
      rw [et, map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul]
      exact smul_comm u (f.spStalk x (b i j)) _

omit [CompactSpace X] [QuasiSeparatedSpace X] in
lemma flat_of_flatOver_self (f : X ⟶ Sp R) (h : X.𝒪.self.FlatOver f) : Flat f := by
  apply Flat.of_stalkMap
  intro x
  let := ((Sp R).ptOs (f x)).toRingHom.toAlgebra
  have := Sp.isLocalization_ptOs (f x)
  let := (f.mapOs x).toAlgebra
  let φ : R →+* X.Os x := f.spStalk x
  let := φ.toAlgebra
  have : IsScalarTower R ((Sp R).Os (f x)) (X.Os x) :=
    .of_algebraMap_eq (fun a => by rfl)
  let z : PrimeSpectrum R := f x
  exact (Module.flat_iff_of_isLocalization ((Sp R).Os z) z.asIdeal.primeCompl (X.Os x)).mpr (h x)

lemma flat_of_flat_high (f : X ⟶ Sp R) (ha : L.IsAmple)
    (h : ∀ᶠ n : ℕ in atTop,
      letI := Module.compHom (L^n).toMod.Sections f.spSections
      Module.Flat R (L^n).toMod.Sections) :
    Flat f := by
  apply flat_of_flatOver_self
  rw [← LineBundle.toMod_one]
  refine flatOver_of_flat_high f (LineBundle.qc _) ha ?_
  filter_upwards [h] with n hn
  rw [← LineBundle.toMod_mul, mul_one]
  exact hn

end OAI.NumberTheory.Transcendence.ModSh
