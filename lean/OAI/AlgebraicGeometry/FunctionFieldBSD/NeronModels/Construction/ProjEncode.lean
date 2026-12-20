module
public import OAI.NumberTheory.Transcendence.Geo.Proj.VectorLine

/-!
A linear combination of a system of projective coordinates encodes
an embedding over a field extension. Therefore the system already
defines an embedding. Also, evaluation explicitly recovers the embedding
on any local points.
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Neron

open PSpace

variable {K F : Type} [Field K] [Field F] [Algebra K F]
variable {A A' : Scheme.{0}} {π : A ⟶ Sp K} {π' : A' ⟶ Sp F} {b : A' ⟶ A}
variable {σ τ J : Type} [Fintype J]
variable {g : A' ⟶ PSpace σ} {e : A ⟶ PSpace τ}

variable {v : τ → A.Raw} {w : J → F} {slot : σ → J → τ}

def Decode (b : A' ⟶ A) (π' : A' ⟶ Sp F) (g : A' ⟶ PSpace σ)
    (v : τ → A.Raw) (slot : σ → J → τ) (w : J → F) : Prop :=
  HasCoords g (fun s => ∑ j, π'.spCoord (w j) * b.rawMap (v (slot s j)))

namespace Decode

lemma exists_hom {L : A.Line} (reg : ∀ i, L.Reg (v i))
    (sq : IsPullback b π' π (Sp.map (algebraMap K F)))
    (d : Decode b π' g v slot w) :
    ∃ e, HasCoords e v := by
  apply PSpace.exists_hom (L := L)
  refine ⟨reg,fun x => ?_⟩
  have : Surjective b := MorphismProperty.of_isPullback sq.flip inferInstance
  obtain ⟨y,rfl⟩ := b.surjective x
  obtain ⟨s,h⟩ := (HasCoords.generates d).exists_isUnit y
  simp only [Finset.sum_apply, Pi.mul_apply, Scheme.Hom.rawMap_apply] at h
  obtain ⟨j,_,u⟩ := IsLocalRing.exists_of_isUnit_sum h
  exact ⟨_, (isUnit_map_iff (b.mapOs y) _).mp (IsUnit.mul_iff.mp u).2⟩

lemma eval (d : Decode b π' g v slot w) (c : HasCoords e v)
    {R : Type} [CommRing R] [IsLocalRing R] (y : A'.pt R)
    {T : τ → R} (r : Rep (e.pt (b.pt y)) T) :
    Rep (g.pt y) (fun s => ∑ j, (π'.pt y).toRingHom (w j) * T (slot s j)) := by
  obtain ⟨u,rfl⟩ := (c.rep _).exists_unit_smul r
  convert (HasCoords.rep d y).unit_smul u using 1
  funext
  simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul, Scheme.pt.eval_pt, map_sum, map_mul,
    Scheme.Hom.eval_spCoord, mul_left_comm, Finset.mul_sum]

lemma eq_comp (d : Decode b π' g v slot w) (c : HasCoords e v)
    {Z : Scheme} (x y : Z ⟶ A') (p : x ≫ π' = y ≫ π') (q : x ≫ b ≫ e = y ≫ b ≫ e) :
    x ≫ g = y ≫ g := by
  obtain ⟨u,hu⟩ := (((c.comp b).comp x).eq_iff ((c.comp b).comp y)).mp q
  refine ((HasCoords.comp d x).eq_iff (HasCoords.comp d y)).mpr ⟨u,fun i => ?_⟩
  rw [map_sum,Finset.mul_sum,map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul,mul_left_comm,hu,map_mul, ← Scheme.Hom.comp_spCoord,p, Scheme.Hom.comp_spCoord]

lemma mono (sq : IsPullback b π' π (Sp.map (algebraMap K F))) [Mono (prod.lift π' g)]
    (d : Decode b π' g v slot w) (c : HasCoords e v) :
    Mono (prod.lift π e) := by
  constructor
  intro Z x y h
  have p : x ≫ π = y ≫ π := by simpa only [Category.assoc,prod.lift_fst] using h =≫ prod.fst
  have q : x ≫ e = y ≫ e := by simpa only [Category.assoc,prod.lift_snd] using h =≫ prod.snd
  let i := pullback.fst (x ≫ π) (Sp.map (algebraMap K F))
  let j := pullback.snd (x ≫ π) (Sp.map (algebraMap K F))
  obtain ⟨s,sb,sj⟩ := sq.exists_lift (i ≫ x) j (by rw [Category.assoc,pullback.condition])
  obtain ⟨t,tb,tj⟩ := sq.exists_lift (i ≫ y) j (by rw [Category.assoc,← p,pullback.condition])
  have pp := sj.trans tj.symm
  have qq := d.eq_comp c s t pp (by rw [reassoc_of% sb,reassoc_of% tb,q])
  have r : s = t := by
    rw [← cancel_mono (prod.lift π' g),prod.comp_lift,prod.comp_lift,pp,qq]
  have := Flat.epi_of_flat_of_surjective i
  rw [← cancel_epi i,← sb,← tb,r]

end Decode

lemma eval_relation (c : HasCoords e v)
    {i : τ} {a : J → K} {f : J → τ}
    (h : v i = ∑ j, π.spCoord (a j) * v (f j))
    {R : Type} [CommRing R] [IsLocalRing R] {y : A.pt R}
    {T : τ → R} (r : Rep (e.pt y) T) :
    T i = ∑ j, (π.pt y).toRingHom (a j) * T (f j) := by
  obtain ⟨u,rfl⟩ := (c.rep y).exists_unit_smul r
  simp only [Pi.smul_apply,Units.smul_def,smul_eq_mul,h,map_sum,map_mul,
    Scheme.Hom.eval_spCoord,mul_left_comm,Finset.mul_sum]

end OAI.AlgebraicGeometry.FunctionFieldBSD.Neron
