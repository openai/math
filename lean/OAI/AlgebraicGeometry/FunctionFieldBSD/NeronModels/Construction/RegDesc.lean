module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.NeronModels.Construction.Rep
public import OAI.AlgebraicGeometry.FunctionFieldBSD.NeronModels.Construction.Vertical
public import OAI.NumberTheory.Transcendence.Geo.Point.LocalFamily
import OAI.NumberTheory.Transcendence.Geo.Point.LocalYoneda

/-!
# Descent of regularity

Two descent lemmas for maps into a quasi-projective target.
The second will drive the diagonal argument:
for `q : S ⟶ X`, suppose the map on X becomes regular
on pullback to S. If it is regular on X at `q s'` for one `s'`
generically in the special fiber, it is regular at `q s` whenever
`s'` specializes to `s` in that fiber.
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits _root_.AlgebraicGeometry

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Neron

variable {B : Base} {W X Y Z : SFT B.X}

open SFT
variable {R R' : Type} [CommRing R] [IsLocalRing R] [CommRing R'] [IsLocalRing R']
variable {s : B.X.pt R} {t : B.X.pt R'}

lemma flat_os {x x' : X.X} {φ : X.X.Os x →+* X.X.Os x'}
    {h : (osBase x).map φ = osBase x'}
    (e : mv φ h (osPt x) = osPt x') : φ.Flat := by
  have g : Sp.map φ ≫ (X.X.ptOs x).hom = (X.X.ptOs x').hom :=
    congrArg (fun a => a.val.hom) e
  have pb : IsPullback (Sp.map φ) (𝟙 _) (X.X.ptOs x).hom (X.X.ptOs x').hom :=
    .of_vert_isIso_mono ⟨by rw [g, Category.id_comp]⟩
  have hf : Flat (Sp.map φ) := MorphismProperty.of_isPullback pb.flip inferInstance
  exact Flat.SpecMap_iff.mp hf

omit [IsLocalRing R] in
lemma pt_injective (j : X ⟶ Y) [Mono j.hom] :
    Function.Injective (j.pt : X.pt s → _) := fun _ _ e =>
  Subtype.ext (Scheme.Hom.pt_injective j.hom (congrArg Subtype.val e))

/-- A chosen quasi-projective presentation. -/
def HasCompactification (Y : SFT B.X) : Prop :=
  ∃ (Z : SFT B.X) (j : Y ⟶ Z) (ι : Type) (_ : Finite ι)
    (p : Z.X ⟶ PSpace ι), IsOpenImmersion j.hom ∧
      IsClosedImmersion (Limits.prod.lift Z.π p)

namespace Hor

variable {f : Hor X Y} {x : X.pt s}

lemma match_iff_post (j : Y ⟶ Z) [Mono j.hom] (y : Y.pt s) :
    f.Match x y ↔ (f.seq (ofHom j)).Match x (j.pt y) := by
  refine ⟨fun m => m.seq (match_ofHom ..), ?_⟩
  intro m _ _ _ _ φ h u
  apply pt_injective j
  rw [pt_mv]
  exact m φ h u

section
variable (j : Y ⟶ Z) [IsOpenImmersion j.hom]
variable {a : X.X}

lemma reg_of_post (d : HDense t)
    {w : X.pt t} {b : Y.pt t} (m : f.Match w b) (e : loc w = a)
    (r : (f.seq (ofHom j)).Reg a) : f.Reg a := by
  obtain ⟨z,n,u⟩ := r.rel_of_match d ((match_iff_post j _).mp m) e
  obtain ⟨y,hy⟩ := (j.mem_range_pt z).mpr
    (show loc z ∈ _ from ⟨_,(u.trans (loc_pt ..)).symm⟩)
  exact ⟨y, (match_iff_post j y).mpr (hy.symm ▸ n)⟩

end

variable [Smooth X.π]

lemma rel_of_flat (c : HasCompactification Y) (a : X.X) [IsDomain R]
    (φ : X.X.Os a →+* R) [IsLocalHom φ] (hf : φ.Flat)
    (h : (osBase a).map φ = s) (d : HDense s) {b : Y.pt s}
    (m : f.Match (mv φ h (osPt a)) b) :
    f.Rel a (loc b) := by
  obtain ⟨Z,j,ι,_,p,_,_⟩ := c
  refine Reg.rel_of_match (reg_of_post j d m (by simp) ?_) d m (by simp)
  obtain ⟨T,r,t⟩ := (f.seq (ofHom j)).exists_vec p (osDense a) (osPt a)
  have r' := r.rep_of_flat t φ hf h d ((match_iff_post j _).mp m)
  obtain ⟨_,n,_⟩ := r.lift (osDense _) (unimod_of_map φ r'.unimod)
  exact ⟨_,n⟩

lemma Vec.unimod_of_reg {ι : Type} {p : Y.X ⟶ PSpace ι} {a : X.X} {T : ι → X.X.Os a}
    (r : f.Vec p (osPt a) T) (t : Primitive T)
    (φ : X.X.Os a →+* R) (h : (osBase a).map φ = s)
    (g : f.Reg (loc (mv φ h (osPt a)))) : PSpace.Unimod (φ ∘ T) := by
  generalize ez : mv φ h (osPt a) = z at g
  generalize hz : loc z = b at g
  have le : a ≤ b := by
    rw [← hz, ← ez]
    exact (loc_osPt a).ge.trans (loc_le_mv ..)
  obtain ⟨ψ,k,e⟩ := mv_osPt_le le
  have comp : (z.val.evalOs' b hz).comp ψ = φ := by
    obtain ⟨l,eq⟩ := mv_osPt z hz
    rw [← e,mv_mv] at eq
    exact Scheme.ptOs_map_injective a (congrArg Subtype.val (eq.trans ez.symm))
  obtain ⟨u,n⟩ := g
  have ru := r.rep_of_flat t ψ (flat_os e) k (osDense _) (y := u) (by rwa [e])
  rw [← comp]
  exact ru.unimod.map (z.val.evalOs' b hz)

/-- Descent of regularity along a non-flat map, via regularity at
an auxiliary vertical point generalizing this one. -/
lemma rel_of_vertical (c : HasCompactification Y)
    [IsDomain R] [UniqueFactorizationMonoid R] {v : B.V}
    (hv : Over v s) (hp : Prime hv.par) (d : HDense s)
    {y : Y.pt s} (m : f.Match x y)
    (ψ : R →+* R') (k : s.map ψ = t)
    (hv' : Over v t)
    (r : f.Reg (loc (mv ψ k x))) :
    f.Rel (loc x) (loc y) := by
  generalize hx : loc x = a
  obtain ⟨Z,j,ι,_,p,_,_⟩ := c
  refine Reg.rel_of_match (reg_of_post j d m hx ?_) d m hx
  obtain ⟨T,b,u⟩ := (f.seq (ofHom j)).exists_vec p (osDense a) (osPt a)
  have hx' : x.val.support = a := hx
  let φ := x.val.evalOs' a hx'
  have : IsLocalHom φ := by
    change IsLocalHom (x.val.evalOs' a hx')
    infer_instance
  obtain ⟨h,e⟩ := mv_osPt x hx
  have b' := b.map φ h
  rw [e] at b'
  have g : PSpace.Unimod (ψ ∘ φ ∘ T) := by
    have k' : (osBase a).map (ψ.comp φ) = t := by rw [← Scheme.pt.map_map,h,k]
    apply b.unimod_of_reg u (ψ.comp φ) k'
    rw [← mv_mv φ h ψ k,e]
    obtain ⟨z,n⟩ := r
    exact ⟨_, n.seq (match_ofHom ..)⟩
  have u' : Primitive (φ ∘ T) := by
    obtain ⟨i,hi⟩ := g.exists_isUnit
    refine b'.primitive hv hp ⟨i, fun a => hv'.not_unit ?_⟩
    rw [← hv.map_par ψ k hv']
    exact isUnit_of_dvd_unit (map_dvd ψ a) hi
  have g' := (b'.rep u' d ((match_iff_post j _).mp m)).unimod
  obtain ⟨_,n,_⟩ := b.lift (osDense _) (unimod_of_map φ g')
  exact ⟨_,n⟩

variable [Smooth W.π]

lemma rel_pull_flat (c : HasCompactification Y)
    (q : W ⟶ X) [Flat q.hom] {a : W.X}
    {y : Y.pt (osBase a)} (m : f.Match (q.pt (osPt a)) y) :
    f.Rel (q.hom a) (loc y) := by
  obtain ⟨h,e⟩ := mv_osPt_hom q a
  rw [← e] at m
  exact rel_of_flat c _ (q.hom.mapOs a) (Flat.stalkMap _ _) h (osDense _) m

lemma rel_pull_le (c : HasCompactification Y)
    (q : W ⟶ X) {v : B.V} {a a' : W.X}
    {y : Y.pt (osBase a)} (m : f.Match (q.pt (osPt a)) y)
    (ha : W.π a = v.x) (ha' : W.π a' = v.x) (e : a ≤ a')
    (r : f.Reg (q.hom a')) :
    f.Rel (q.hom a) (loc y) := by
  obtain ⟨ψ,k,u⟩ := mv_osPt_le e
  simpa using rel_of_vertical c (overOs ha) (os_prime ha) (osDense _) m ψ k
    (overOs ha') (by rwa [← pt_mv, u, loc_pt, loc_osPt])

end OAI.AlgebraicGeometry.FunctionFieldBSD.Neron.Hor
