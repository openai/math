module
public import OAI.NumberTheory.BSD.RADCOM.C08.Extension.LocalGap
import OAI.NumberTheory.BSD.RADCOM.C03.Slice.Tensor
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.RedPlus
import OAI.NumberTheory.BSD.RADCOM.C03.Limit.PlaceArr
import OAI.NumberTheory.BSD.RADCOM.Cat.Endpt.Graph

/-!
# Local endpoint comparison: biproduct operations
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Renew.LocalMatch
open Sheet Coh Filter

variable {W : Coh} [W.Strict] {v : W.Place} {d : ℝ}
variable [UPTheory] {ι : Type*} [Small.{1} ι] {U : Ultrafilter ι}
variable {D : Coh} {L : Ultra U (fun _ => W) D}
variable {a b a' b' : L.BLink}
  {x y x' y' : ι → W.C.Slice} {e e' : ι → W.C.Arr} {l l' : L.g.UPLink}
variable {w : D.Place}
variable [D.Strict]

section
variable (h : LocalMatch v d a b x y e l) (k : LocalMatch v d a' b' x' y' e' l')
include h

omit [D.Strict] in
theorem right : LocalMatch v d b b y y (fun i => (b.src i).id) b.g := by
  refine ⟨h.sat_y, h.sat_y, .of_forall fun _ => rfl, h.src,
    h.src.mono fun i hi => ⟨rfl,hi⟩, .of_forall fun i => ?_, ?_, .refl h.align.tgt⟩
  · rw [Place.redArr_id]
    exact Ob.iso_id _
  · rw [b.eta_tgt]
    refine (.id b.g : b.g.Arr b.g _ _).congr ?_
    filter_upwards [b.eta_src] with i hi
    rwₒ [W.η.arr_id, hi]


include k

omit [D.Strict] in
private theorem e_plus :
    ∀ᶠ i in U, v.redArr d (e i ⊞ e' i) = v.redArr d (e i) ⊞ v.redArr d (e' i) := by
  filter_upwards [h.on,k.on,a.bundle_src,a'.bundle_src,h.sat_x,k.sat_x] with i o p u t s r
  rwₒ [v.redArr_plus]

theorem plus :
    LocalMatch v d (a.plus a') (b.plus b') (fun i => x i ⊞ x' i) (fun i => y i ⊞ y' i)
      (fun i => e i ⊞ e' i) (l.plus l') where
  sat_x := (h.sat_x.and k.sat_x).mono fun _ q => q.1.plus q.2
  sat_y := (h.sat_y.and k.sat_y).mono fun _ q => q.1.plus q.2
  host := (h.host.and k.host).mono fun _ q => congrArg₂ (· ⊞ ·) q.1 q.2
  src := (h.src.and k.src).mono fun _ q => congrArg₂ (· ⊞ ·) q.1 q.2
  on := by
    filter_upwards [h.on,k.on] with i o p
    change _ :ₒ a.src i ⊞ a'.src i ⟶ (x i).obj ⊞ (x' i).obj
    wt
  iso := by
    filter_upwards [h.e_plus k,h.iso,k.iso] with i g j j'
    rw [g]
    exact j.plus j'
  pass := by
    rwₒ [Ultra.BLink.tgt_plus,D.η.ob_plus,← Arr.id_plus_id]
    refine (h.pass.plus k.pass).congr (.of_forall fun i => ?_)
    rwₒ [W.η.arr_plus]
  align := by
    refine (h.align.plus k.align).replace ?_ ?_
    · filter_upwards [h.sat_x,k.sat_x] with i j j'
      rw [← j.eta_plus j']
      exact (j.plus j').eta.same
    · filter_upwards [h.sat_y,k.sat_y] with i j j'
      rw [← j.eta_plus j']
      exact (j.plus j').eta.same

end

variable [L.FractionLaws] [L.CutLaws] [L.ArrowLaws]
variable (p : L.Specializes (fun _ => v) w) (hd : 0 ≤ d)

def Arrows (_h : LocalMatch v d a b x y e l) (_k : LocalMatch v d a' b' x' y' e' l')
    (F G : D.C.Arr) : Prop :=
  ∃ f g, (p.red hd a).Arr (p.red hd a') f F ∧
    (p.red hd b).Arr (p.red hd b') g G ∧
    ∀ᶠ i in U, Square v d (x i) (y i) (e i) (x' i) (y' i) (e' i) (f i) (g i)

section
variable {p hd} {h : LocalMatch v d a b x y e l}
variable {k : LocalMatch v d a' b' x' y' e' l'} {F G : D.C.Arr}

omit [D.Strict] in
theorem Arrows.gap (arr : h.Arrows p hd k F G)
    {Z Z'} (hz : Z ≤ (D.η.ob a.tgt).full) (hz' : Z' ≤ (D.η.ob a'.tgt).full) :
    D.charge.gap (F.map (w.spec d a.tgt Z)) (w.spec d a'.tgt Z') =
      D.charge.gap (G.map (w.spec d b.tgt Z)) (w.spec d b'.tgt Z') :=
  let ⟨_,_,hf,hg,sq⟩ := arr
  h.gap k p hd hf hg sq hz hz'

theorem Arrows.block (arr : h.Arrows p hd k F G) :
    (h.plus h.right).Arrows p hd (k.plus k.right) (F ⊞ G) (G ⊞ G) := by
  obtain ⟨f,g,hf,hg,sq⟩ := arr
  refine ⟨_, _, (hf.plus hg).same (p.red_plus hd a b).symm (p.red_plus hd a' b').symm,
    (hg.plus hg).same (p.red_plus hd b b).symm (p.red_plus hd b' b').symm, ?_⟩
  filter_upwards [h.sat_x,h.sat_y,k.sat_x,k.sat_y,sq,h.on,k.on,hf.host,hg.host,
    h.e_plus h.right,k.e_plus k.right] with i xx yy xx' yy' s o o' j j' ep ep'
  change f i :ₒ v.red d (a.src i) ⟶ v.red d (a'.src i) at j
  change g i :ₒ v.red d (b.src i) ⟶ v.red d (b'.src i) at j'
  obtain ⟨r,t,hx,hy,k⟩ := s
  unfold Square
  rw [ep,ep',Place.redArr_id,Place.redArr_id,xx.red_plus v d yy,xx'.red_plus v d yy',
    yy.red_plus v d yy, yy'.red_plus v d yy']
  refine ⟨_,_,hx.plus hy,hy.plus hy,?_⟩
  have ti : t.src = v.red d (x i).obj := hx.obj.src
  rwₒ [Arr.plus_comp_plus,Arr.plus_comp_plus,Arr.comp_id,Arr.id_comp,k]

end

theorem fst (h : LocalMatch v d a b x y e l)
    (k : LocalMatch v d a' b' x' y' e' l') :
    (h.plus k).Arrows p hd h
      ((w.red d a.tgt).fst (w.red d a'.tgt))
      ((w.red d b.tgt).fst (w.red d b'.tgt)) := by
  refine ⟨_, _, (Ultra.TLink.Arr.fst (p.red hd a) (p.red hd a')).same
      (p.red_plus hd a a').symm (.refl _),
    (Ultra.TLink.Arr.fst (p.red hd b) (p.red hd b')).same
      (p.red_plus hd b b').symm (.refl _), ?_⟩
  filter_upwards [h.sat_x,h.sat_y,k.sat_x,k.sat_y,h.on,k.on,h.host,k.host,h.src,k.src,h.e_plus k]
    with i xx yy xx' yy' o o' hh hh' s s' eq
  simp only [Square, eq, xx.red_plus v d xx', yy.red_plus v d yy', Ultra.Lines.src_red, s, s']
  refine ⟨_, _, (xx.red v d).over_fst (xx'.red v d), ?_, ?_⟩
  · rw [Place.redSlice_host,Place.redSlice_host,hh,hh']
    exact (yy.red v d).over_fst (yy'.red v d)
  · rwₒ [Place.redSlice_obj, Place.redSlice_obj, Arr.fst_plus, Place.src_redArr, Place.src_redArr,
      o.src,o'.src]

theorem snd (h : LocalMatch v d a b x y e l)
    (k : LocalMatch v d a' b' x' y' e' l') :
    (h.plus k).Arrows p hd k
      ((w.red d a.tgt).snd (w.red d a'.tgt))
      ((w.red d b.tgt).snd (w.red d b'.tgt)) := by
  refine ⟨_, _, (Ultra.TLink.Arr.snd (p.red hd a) (p.red hd a')).same
      (p.red_plus hd a a').symm (.refl _),
    (Ultra.TLink.Arr.snd (p.red hd b) (p.red hd b')).same
      (p.red_plus hd b b').symm (.refl _), ?_⟩
  filter_upwards [h.sat_x,h.sat_y,k.sat_x,k.sat_y,h.on,k.on,h.host,k.host,h.src,k.src,h.e_plus k]
    with i xx yy xx' yy' o o' hh hh' s s' eq
  simp only [Square, eq, xx.red_plus v d xx', yy.red_plus v d yy', Ultra.Lines.src_red, s, s']
  refine ⟨_, _, (xx.red v d).over_snd (xx'.red v d), ?_, ?_⟩
  · rw [Place.redSlice_host,Place.redSlice_host,hh,hh']
    exact (yy.red v d).over_snd (yy'.red v d)
  · rwₒ [Place.redSlice_obj, Place.redSlice_obj, Arr.snd_plus, Place.src_redArr, Place.src_redArr,
      o.src,o'.src]

end OAI.NumberTheory.BSD.RADCOM.Renew.LocalMatch
