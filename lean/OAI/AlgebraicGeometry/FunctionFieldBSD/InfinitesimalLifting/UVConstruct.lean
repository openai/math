module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.Coord
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Product
import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.CocyLocal
import OAI.NumberTheory.Transcendence.MixedTate.AV.CodeExt
import OAI.NumberTheory.Transcendence.MixedTate.AV.AffineTorsor
import OAI.NumberTheory.Transcendence.MixedTate.AV.GeomProof

/-! # Construction of UVEs from cohomology hypotheses -/

noncomputable section

open CategoryTheory _root_.AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.AGp.UVBase

variable {K R T : Type} [CommRing K] [CommRing R] [CommRing T]
  {A : AGp (Sp K)}

/-- Input: global functions, H¹-primitive and H¹ basis universally. -/
public structure Criteria (A : AGp (Sp K)) where
  abVar : A.AbVar
  n : ℕ
  dim (x : A.alg.X) : A.alg.π.rdim x = n
  rigid : Rigid A
  prim (a : A.alg.X.OH 1) :
    (copair (𝟙 A) (𝟙 A)).alg.hom.pullO 1 a =
      (A.fst A).alg.hom.pullO 1 a + (A.snd A).alg.hom.pullO 1 a
  v : Fin n → A.alg.X.OH 1
  basis {R : Type} [CommRing R] {s : K →+* R} (e : Edge A s) :
    letI := e.q.osc
    Function.Bijective (fun a : Fin n → R => ∑ m, a m • e.p.pullO 1 (v m))

namespace Criteria

variable (P : Criteria A)

public lemma copair_alg :
    (copair (𝟙 A) (𝟙 A)).alg = A.addHom := by
  apply SFT.Hom.ext_pt
  intro R _ s x
  obtain ⟨x,rfl⟩ := ((A.prod A).rawEquiv s).surjective x
  rw [← raw_run, ← raw_run, run_addHom, run_fst, run_snd]
  simp

def c (m : Fin P.n) := (Scheme.Cocy.cl_surjective (P.v m)).choose

def defect (m : Fin P.n) : (A.alg.prod A.alg).X.Cocy :=
  (P.c m).pull A.addHom.hom - (P.c m).pull (A.alg.fst A.alg).hom -
    (P.c m).pull (A.alg.snd A.alg).hom

lemma defect_triv (m : Fin P.n) : Nonempty (P.defect m).Triv := by
  rw [← Scheme.Cocy.cl_eq_zero,defect,map_sub,map_sub]
  simp only [Scheme.Cocy.cl_pull]
  have h := P.prim (Scheme.Cocy.cl (P.c m))
  rw [copair_alg,fst_alg,snd_alg] at h
  simp [h]

def t (m : Fin P.n) := (P.defect_triv m).some

variable {p : (Sp K).pt R} {q : (Sp K).pt T}

def b (m : Fin P.n) (x y : A.pt p) :=
  (P.t m).val (A.duo x y).val

lemma b_map (m : Fin P.n) (φ : R →+* T) (h : p.map φ = q) (x y : A.pt p) :
    P.b m (A.map φ h x) (A.map φ h y) =
      φ (P.b m x y) + ((P.c m).val (x+y).val φ -
        (P.c m).val x.val φ - (P.c m).val y.val φ) := by
  unfold b
  rw [← transfer_duo]
  refine ((P.t m).nat _ φ).trans ?_
  congr 1
  simp [defect,duo,← SFT.pt_val]

lemma b_comm (m : Fin P.n) (x y : A.pt p) : P.b m x y = P.b m y x := by
  obtain ⟨i,rfl⟩ := Sp.ptEquiv.symm.surjective p
  have h := Rigid.two P.rigid (.id K) (fun _ x y => P.b m x y - P.b m y x) ?_ i x y
  · exact sub_eq_zero.mp (h.trans (sub_self _))
  intro R T _ _ i j φ h x y
  rw [mapPt_eq,b_map,b_map,map_sub,add_comm x y]
  abel

def delta (m : Fin P.n) (x y z : A.pt p) :=
  P.b m x y + P.b m (x+y) z - (P.b m y z + P.b m x (y+z))

lemma delta_nat (m : Fin P.n) (φ : R →+* T) (h : p.map φ = q) (x y z : A.pt p) :
    P.delta m (A.map φ h x) (A.map φ h y) (A.map φ h z) =
      φ (P.delta m x y z) := by
  unfold delta
  rw [← map_add, ← map_add,b_map,b_map,b_map,b_map,map_sub,map_add,map_add,
      add_assoc x y z]
  abel

lemma b_assoc (m : Fin P.n) (x y z : A.pt p) :
    P.b m x y + P.b m (x+y) z = P.b m y z + P.b m x (y+z) := by
  obtain ⟨s,rfl⟩ := Sp.ptEquiv.symm.surjective p
  change A.atPt s at y
  have h := Rigid.two P.rigid s (fun i x z => P.delta m x (A.mapPt i rfl y) z) ?_
    (.id R) x z
  · change P.delta m x (A.mapPt _ (RingHom.id_comp _) y) z =
      P.delta m 0 (A.mapPt _ (RingHom.id_comp _) y) 0 at h
    rw [mapPt_id] at h
    apply sub_eq_zero.mp
    exact h.trans (by simp [delta,add_comm])
  · intro T D _ _ i j φ w x z
    subst j
    rw [← P.delta_nat m φ (q := Sp.pt _) (by rw [Sp.pt_map,over s rfl])]
    rw [← A.mapPt_eq φ (over s rfl),mapPt_mapPt]

variable {V : AGp (Sp K)} (w : V.VectorCoords (Fin P.n))

def code : V.Code A.alg where
  val φ _ x := (w.pt _).symm (fun m => (P.c m).val x.val φ)
  cocycle φ _ ψ _ x := (w.pt _).injective (by
    funext m
    rw [map_add,Pi.add_apply,w.naturality]
    simp only [AddEquiv.apply_symm_apply]
    rw [Scheme.Cocy.comp,add_comm]
    rfl)

def law : V.Cochain (A.alg.prod A.alg) :=
  ⟨fun z => (w.pt _).symm (fun m => (P.t m).val z.val)⟩

lemma bin [IsLocalRing R] (x y : A.pt p) (m) :
    w.pt p ((P.law w).binary x y) m = P.b m x y := by
  simp [Cochain.binary,law,b]

lemma isLaw : (P.code w).IsLaw (P.law w) where
  comm x y := (w.pt _).injective (funext fun m => by rw [bin,bin,b_comm])
  assoc x y z := (w.pt _).injective (funext fun m => by
    simp only [map_add,Pi.add_apply,bin]; exact b_assoc ..)
  sec := by
    apply (Cochain.d_eq ..).mpr
    intro R T _ _ _ _ p q φ h z
    apply (w.pt _).injective
    funext m
    rw [map_add,Pi.add_apply,w.naturality]
    simp [Code.defect,code,law]
    exact ((P.t m).nat z.val φ).trans (by simp [defect, ← SFT.pt_val,add_comm])

variable [IsNoetherianRing K]

lemma zlt : (P.code w).ZLT := by
  intro x
  obtain ⟨U,hu,hx,-⟩ := exists_isAffineOpen_mem_and_subset (x := x) (U := ⊤) trivial
  have : IsAffine (A.alg.openSub U).X := hu
  let z (m) := ((P.c m).pull (A.alg.openImm U).hom).triv_of_affine.some
  refine ⟨U,hx,⟨fun y => (w.pt _).symm (fun m => (z m).val y.val)⟩,
    (Cochain.d_eq ..).mpr ?_⟩
  intro R T _ _ _ _ p q φ h y
  apply (w.pt _).injective
  funext m
  simp [code,w.naturality]
  exact ((z m).nat y.val φ).trans (add_comm ..)

section
variable {E : AGp (Sp K)} {i : V ⟶ E} {f : E ⟶ A} (r : (P.code w).ExtRep i f)

def base : A.UVBase where
  n := P.n
  E := E
  p := f
  i p := (i.pt p).comp (w.pt p).symm.toAddMonoidHom
  map_i φ h v := by
    simp only [AddMonoidHom.coe_comp,AddEquiv.toAddMonoidHom_eq_coe,
      Function.comp_apply, ← i.naturality]
    congr 1
    apply (w.pt _).injective
    funext m
    simp [w.naturality]
  inj p := (r.seq.inj p).comp (w.pt _).symm.injective
  exact p z := by
    rw [r.seq.exact]
    constructor
    · rintro ⟨v,rfl⟩; exact ⟨w.pt p v,by simp⟩
    · rintro ⟨v,rfl⟩; exact ⟨_,rfl⟩
  surj p x := by
    obtain ⟨y,h⟩ := r.seq.torsor.surj_vector w.isVector (A.rawEquiv _ x)
    let t : E.alg.pt p := y
    exact ⟨(E.rawEquiv _).symm t, (A.rawEquiv _).injective ((alg_pt f t).symm.trans h)⟩

lemma local_prop (m) :
    ∃ g : ((P.c m).pull f.alg.hom).Triv,
      ∀ {R : Type} [CommRing R] [IsLocalRing R] {p : (Sp K).pt R} (z : E.pt p),
        g.val z.val = w.pt p (r.val z) m := by
  obtain ⟨g,hg⟩ := ((P.c m).pull f.alg.hom).extend_local
    (fun z => w.pt _ (r.val (E.mkPt z rfl)) m) (by
    intro R T _ _ _ _ z φ
    change w.pt _ (r.val (E.map φ (Scheme.pt.pt_map ..).symm (E.mkPt z rfl))) m = _
    rw [r.val_map,map_add,Pi.add_apply,w.naturality]
    simp [code]
    rw [← alg_val,val_mkPt,add_comm]) E.alg.π
  · refine ⟨g,fun z => ?_⟩
    obtain ⟨z,hz⟩ := z
    cases hz
    exact hg z

def coord (z : E.pt p) (m) := (P.local_prop w r m).choose.val z.val

lemma coord_map (φ : R →+* T) (h : p.map φ = q) (z : E.pt p) (m) :
    P.coord w r (E.map φ h z) m =
      φ (P.coord w r z m) + (P.c m).val (f.pt _ z).val φ := by
  unfold coord
  rw [val_map, Scheme.Cocy.Triv.nat, Scheme.Cocy.pull_val, alg_val]

lemma coord_move (z : E.pt p) (v : V.pt p) (m) :
    P.coord w r (z + i.pt _ v) m = P.coord w r z m + w.pt _ v m := by
  have h {D : Type} [CommRing D] [IsLocalRing D] {p : (Sp K).pt D} (z : E.pt p) :
      P.coord w r z m = w.pt _ (r.val z) m :=
    (P.local_prop w r m).choose_spec z
  apply Scheme.Cocy.local_ext
  intro D _ _ φ
  have h1 := P.coord_map w r φ rfl (z + i.pt _ v) m
  rw [map_add, ← i.naturality,h,r.act,map_add,Pi.add_apply,w.naturality, ← h,
      P.coord_map,map_add,r.seq.zero_pt,add_zero] at h1
  rw [map_add]
  exact add_right_cancel (h1.symm.trans (add_right_comm ..))

def ruler : (P.base w r).Ruler where
  c := P.c
  coord := P.coord w r
  nat := P.coord_map w r
  move := by
    intro T _ t z v
    funext m
    change E.pt t at z
    change Fin P.n → T at v
    change Fin P.n at m
    exact (P.coord_move w r z ((w.pt _).symm v) m).trans (by
      rw [AddEquiv.apply_symm_apply]
      rfl)

lemma ok {s : K →+* T} (e : Edge A s) : (P.ruler w r).BasisOK e := by
  let := e.q.osc
  change Function.Bijective (fun a : Fin P.n → T =>
    ∑ m, a m • e.p.pullO 1 (Scheme.Cocy.cl (P.c m)))
  have h (m : Fin P.n) : Scheme.Cocy.cl (P.c m) = P.v m :=
    (Scheme.Cocy.cl_surjective (P.v m)).choose_spec
  simp only [h]
  exact P.basis e

def ext : A.UVE where
  toUVBase := P.base w r
  abVar := P.abVar
  rdim := P.dim
  smooth := (r.seq.total_good w.isVector.goodAffine.1 P.abVar.toGood).smooth
  universal s := by
    obtain ⟨e⟩ := (inferInstance : Nonempty (Edge A s))
    exact (P.ruler w r).universal e (P.ok w r e) P.rigid

end

include P in
public lemma outcome : Nonempty A.UVE := by
  obtain ⟨V,⟨w⟩⟩ := exists_VectorCoords (Sp K) (Fin P.n)
  obtain ⟨E,i,f,r,_⟩ := (P.isLaw w).exists_extRep (P.zlt w)
  exact ⟨P.ext w r⟩

end Criteria
end OAI.NumberTheory.Transcendence.AGp.UVBase
