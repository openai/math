module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context.Covers.Overlap
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context.Covers.Play

/-! ## Hinge -/

namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public noncomputable section
set_option maxHeartbeats 30000

namespace BSD.P4.Context.Covers

open P6 Motion P2 _root_.CategoryTheory CategoryTheory SharedCat _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Log

variable {C : Context} {k} {G : EdgeKit C.R.W.arch (Cab k)}
variable {s t z : Finset ℝ} {I J : Type} {u : I → ℝ} {v : J → ℝ}
variable {h : C.Covers G s}

variable (hz : C.Covers G z) (d : SplitZone s t z)
variable {X : ((hz.left d).wx u).vp} {Y : ((hz.right d).wx u).vp}

abbrev lens (u : I → ℝ) := hz.zone.exactTensor d (mag u k)

abbrev hinge (X : ((hz.left d).wx u).vp) (Y : ((hz.right d).wx u).vp) :=
  ((hz.inkPair d u).cmp.app X Y).hom

lemma hinge_pull (X : ((hz.left d).wx u).vp) (Y : ((hz.right d).wx u).vp)
    (r : J → I) :
    (hz.widen u r).map (hz.hinge d X Y) ≫ (hz.refocus r _).hom =
      (hz.lens d _).map ((hz.left d).refocus r X).hom ((hz.right d).refocus r Y).hom ≫
        hz.hinge d _ _ := by
  have f := hz.zone.ink_flat d (r := row r) (.refl _) X Y
  unfold BiAdd.Compare.FlatAt at f
  erw [Category.id_comp, CategoryTheory.Functor.map_id, Category.comp_id] at f
  exact f

abbrev bindEye (u : I → ℝ) := Vec.prodIso (hz.lens d u)

abbrev bindPage (u : I → ℝ) := Vec.prodIso (hz.productD d u)

lemma hinge_unit (u : I → ℝ) :
    (hz.bindEye d u).hom ≫
      (hz.lens d u).map ((hz.left d).glassId u).hom ((hz.right d).glassId u).hom ≫
      hz.hinge d _ _ =
    (hz.glassId u).hom ≫ (hz.photo u).map (hz.bindPage d u).hom := by
  have p := hz.zone.inkPair_pointed d (mag u k)
  have f := congrArg Vec.hom p
  simp [Vec.hom_prod,Vec.hom_push] at f
  exact f

variable (r : J → I)

namespace PivotCube

variable {P Q R A B E : Type*} [Category* P] [Category* Q] [Category* R]
  [Category* A] [Category* B] [Category* E] [Preadditive P] [Preadditive Q]
  [Preadditive R] [Preadditive A] [Preadditive B] [Preadditive E]
variable {μ : BiAdd P Q R} {ν : BiAdd A B E}
variable {F : P ⥤ A} {G : Q ⥤ B} {H : R ⥤ E} (j : μ.Compare ν F G H)
variable {x x₀ : P} {y y₀ : Q} {w₀ : R} {a a₀ : A} {b b₀ : B} {c c₀ : E}
variable {l : a ≅ F.obj x} {r : b ≅ G.obj y} {q : c ≅ H.obj (μ.obj x y)}
variable {l₀ : a₀ ≅ F.obj x₀} {r₀ : b₀ ≅ G.obj y₀} {q₀ : c₀ ≅ H.obj w₀}
variable {p : w₀ ≅ μ.obj x₀ y₀} {e : c₀ ≅ ν.obj a₀ b₀}
variable {k : ν.obj a b ⟶ c}
variable (nat : k ≫ q.hom = ν.map l.hom r.hom ≫ (j.app _ _).hom)
variable (un : e.hom ≫ ν.map l₀.hom r₀.hom ≫ (j.app _ _).hom =
  q₀.hom ≫ H.map p.hom)
include nat un

private lemma out {f g f' g' j'}
    (lf : f' ≫ l.hom = l₀.hom ≫ F.map f)
    (rg : g' ≫ r.hom = r₀.hom ≫ G.map g)
    (qj : j' ≫ q.hom = q₀.hom ≫ H.map (p.hom ≫ μ.map f g)) :
    j' = e.hom ≫ ν.map f' g' ≫ k := by
  rw [← cancel_mono q.hom,qj,Category.assoc,Category.assoc,nat,
    BiAdd.comp_map_assoc,lf,rg,BiAdd.map_comp,Category.assoc,
    j.naturality,reassoc_of% un,H.map_comp]

private lemma back {f g f' g' j'}
    (lf : f' ≫ l₀.hom = l.hom ≫ F.map f)
    (rg : g' ≫ r₀.hom = r.hom ≫ G.map g)
    (qj : j' ≫ q₀.hom = q.hom ≫ H.map (μ.map f g ≫ p.inv)) :
    k ≫ j' = ν.map f' g' ≫ e.inv := by
  rw [← cancel_mono q₀.hom, ← cancel_mono (H.map p.hom)]
  simp only [Category.assoc]
  rw [← un, Iso.inv_hom_id_assoc,BiAdd.comp_map_assoc,lf,rg,BiAdd.map_comp,
    Category.assoc,j.naturality,un,reassoc_of% qj,
    ← H.map_comp,Category.assoc,Iso.inv_hom_id,Category.comp_id,reassoc_of% nat]

end PivotCube

lemma flare_join
    (f : (hz.left d).plain (u ∘ r) ⟶ ((hz.left d).recut u r).obj X)
    (g : (hz.right d).plain (u ∘ r) ⟶ ((hz.right d).recut u r).obj Y) :
    hz.flare (X := (hz.productD d u).obj X Y) r
        ((hz.bindPage d _).hom ≫ (hz.productD d _).map f g) =
      (hz.bindEye d _).hom ≫
      (hz.lens d _).map ((hz.left d).flare r f) ((hz.right d).flare r g) ≫
      (hz.widen u r).map (hz.hinge d X Y) :=
  PivotCube.out (hz.inkPair d _).cmp (hz.hinge_pull d X Y r)
    (hz.hinge_unit d _) ((hz.left d).flare_eq r f) ((hz.right d).flare_eq r g)
    (hz.flare_eq r _)

lemma flash_join
    (f : ((hz.left d).recut u r).obj X ⟶ (hz.left d).plain (u ∘ r))
    (g : ((hz.right d).recut u r).obj Y ⟶ (hz.right d).plain (u ∘ r)) :
    (hz.widen u r).map (hz.hinge d X Y) ≫ hz.flash (X := (hz.productD d u).obj X Y) r
        ((hz.productD d _).map f g ≫ (hz.bindPage d _).inv) =
      (hz.lens d _).map ((hz.left d).flash r f) ((hz.right d).flash r g) ≫
      (hz.bindEye d _).inv := by
  have t := PivotCube.back (hz.inkPair d _).cmp (hz.hinge_pull d X Y r)
    (hz.hinge_unit d _) ((hz.left d).flash_eq r f) ((hz.right d).flash_eq r g)
    (hz.flash_eq (X := (hz.productD d u).obj X Y) r ((hz.productD d _).map f g ≫ (hz.bindPage d _).inv))
  exact t

end BSD.P4.Context.Covers
end

/-! ## Overprint -/

@[expose] public noncomputable section
set_option maxHeartbeats 30000

namespace BSD.P4.Context.Covers

open P6 Motion P2 _root_.CategoryTheory CategoryTheory SharedCat _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Log

variable {C : Context} {k} {G : EdgeKit C.R.W.arch (Cab k)}
variable {s t z : Finset ℝ} {I J : Type} {u : I → ℝ} {v : J → ℝ}
variable {h : C.Covers G s}

section
open Proj
variable {R : I → Type*} [∀ i, Ring (R i)] {A B E : Control R} [E.Exact]
  (t : Kronecker A B E) {X : Proj A} {Y : Proj B}
private lemma snup (f : X ⟶ one _) (g : Y ⟶ one _) (i a b) :
    (t.map f g ≫ (Vec.prodIso t.biAdd).inv).mat i () (a,b) =
      f.mat i () a * g.mat i () b := by
  change (t.map f g ≫ t.unitRelabel.symm.hom).mat i () (a,b) = _
  rw [Hom.mat_comp, t.mat_map, Relabel.mat_hom, MF.mul_apply, Matrix.mul_apply]
  let : Unique ((t.obj (one _) (one _)).n i) := ⟨⟨((),())⟩,fun _ => rfl⟩
  rw [Fintype.sum_unique]
  exact one_mul _

-- Cf. Kronecker.vec_prod
private lemma snip (f : one _ ⟶ X) (g : one _ ⟶ Y) (i a b) :
    ((Vec.prodIso t.biAdd).hom ≫ t.map f g).mat i (a,b) () =
      f.mat i a () * g.mat i b () := by
  change (t.unitRelabel.hom ≫ t.map f g).mat _ _ _ = _
  rw [← Relabel.pre_eq, Relabel.mat_pre, t.mat_map]
  rfl
end

open Drum
variable {X : (h.base u).Cat (Cab k)} {m n : I → Log.Shape}

structure Loop (h : C.Covers G s) (X : (h.base u).Cat (Cab k)) (m : I → Log.Shape) where
  small : (h.base u).Static m

  press : ((h.base u).sigProj (shaft m)).obj X ⟶ h.white (u ∘ Sigma.fst)
  release : h.white (u ∘ Sigma.fst) ⟶ ((h.base u).sigProj (shaft m)).obj X

abbrev Loop.rod (a : h.Loop X m) : Rod X.format X.format :=
  wand m a.small (Proj.frame a.press) (Proj.frame a.release)

variable {hz : C.Covers G z} {d : SplitZone s t z}
variable {x : ((hz.left d).base u).Cat (Cab k)} {y : ((hz.right d).base u).Cat (Cab k)}
  {w : (hz.base u).Cat (Cab k)}

abbrev sideL (h : C.Covers G s) (u : I → ℝ) (m n) :=
  h.widen (u ∘ Sigma.fst) (scaleLeft m n)
abbrev sideR (h : C.Covers G s) (u : I → ℝ) (m n) :=
  h.widen (u ∘ Sigma.fst) (scaleRight m n)

variable (a : (hz.left d).Loop x m) (b : (hz.right d).Loop y n)
  (c : hz.Loop w (scaleDouble m n))
  (j : (hz.lens d u).obj x y ⟶ w)

abbrev panelK (hz : C.Covers G z) (d : SplitZone s t z) (u : I → ℝ) (m n) :=
  (hz.external d (u ∘ Sigma.fst (β := shaft (scaleDouble m n)))).kron (Cab k)

abbrev sheetK (hz : C.Covers G z) (d : SplitZone s t z) (u : I → ℝ) :=
  (hz.external d u).kron (Cab k)

abbrev bindK (hz : C.Covers G z) (d : SplitZone s t z) (u : I → ℝ) (m n) :=
  Vec.prodIso (hz.panelK d u m n).biAdd

structure Plait : Prop where
  f : ((hz.base u).sigProj (shaft (scaleDouble m n))).map j ≫ c.press =
        (hz.panelK d u m n).map (((hz.left d).sideL u m n).map a.press)
          (((hz.right d).sideR u m n).map b.press) ≫ (hz.bindK d u m n).inv
  g : c.release =
        (hz.bindK d u m n).hom ≫
        (hz.panelK d u m n).map (((hz.left d).sideL u m n).map a.release)
          (((hz.right d).sideR u m n).map b.release) ≫
        ((hz.base u).sigProj (shaft (scaleDouble m n))).map j

variable {a b c j}

lemma Plait.forward (p : Plait a b c j) :
    Proj.frame j ≫ c.rod.f = (hz.sheetK d u).fmap a.rod.f b.rod.f := by
  ext ⟨i,d'⟩ ⟨r,s⟩ ⟨u',v'⟩
  have e := congrArg (fun f => Proj.Hom.mat f (⟨i,r,s⟩,d') () (u',v')) p.f
  erw [snup, Proj.Hom.mat_comp, Reindex.mat_map, Reindex.mat_map, Reindex.mat_map] at e
  exact e

lemma Plait.backward (p : Plait a b c j) :
    (hz.sheetK d u).fmap a.rod.g b.rod.g ≫ Proj.frame j = c.rod.g := by
  ext ⟨i,d'⟩ u' ⟨r,s⟩
  have e := congrArg (fun f => Proj.Hom.mat f (⟨i,r,s⟩,d') u' ()) p.g.symm
  erw [← Category.assoc, Proj.Hom.mat_comp, Reindex.mat_map, MF.mul_apply, Matrix.mul_apply] at e
  refine Eq.trans ?_ e
  rw [FMat.Hom.comp_mat, MF.mul_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl ?_
  rintro ⟨a',b'⟩ _
  erw [snip, Reindex.mat_map, Reindex.mat_map]
  rfl

lemma Plait.blend (p : Plait a b c j)
    {r : ((hz.left d).edge u).Hom x x} (hr : r.val = sound G a.rod)
    {s : ((hz.right d).edge u).Hom y y} (hs : s.val = sound G b.rod)
    {t : (hz.edge u).Hom w w} (ht : t.val = sound G c.rod) :
    (hz.edge u).Equivar j ((hz.tensor d u).edge r s) t := by
  apply Subtype.ext
  erw [Bimod.projs_pre_val, Bimod.projs_post_val, EdgeKit.tensor_val, hr,hs,ht]
  unfold sound
  erw [Bimod.Map₂.post,Bimod.Map₂.pre,EdgeKit.tensorMask,
    ← Bimod.pre_post, ← Bimod.comp_pre,Bimod.post_post,p.forward,p.backward]

abbrev LineRow.loop {U : (h.wx u).vp} (A : h.LineRow U) :
    h.Loop ((h.photo u).obj U) A.m := ⟨A.small,A.press,A.release⟩

variable (hz d) {U : ((hz.left d).wx u).vp} {V : ((hz.right d).wx u).vp}

set_option maxHeartbeats 50000 in
lemma plait (A : (hz.left d).LineRow U) (B : (hz.right d).LineRow V) :
    Plait A.loop B.loop (hz.accord d A B).loop (hz.hinge d U V) := by
  let r := Sigma.fst (β := shaft (scaleDouble A.m B.m))
  constructor
  · erw [(hz.left d).flash_deeper (X := U) Sigma.fst A.c (scaleLeft A.m B.m),
      (hz.right d).flash_deeper (X := V) Sigma.fst B.c (scaleRight A.m B.m)]
    exact hz.flash_join d r (paneLeft _ _ A.c) (paneRight _ _ B.c)
  · erw [(hz.left d).flare_deeper (X := U) Sigma.fst A.b (scaleLeft A.m B.m),
      (hz.right d).flare_deeper (X := V) Sigma.fst B.b (scaleRight A.m B.m)]
    exact hz.flare_join d r (paneLeft _ _ A.b) (paneRight _ _ B.b)

end BSD.P4.Context.Covers
end

/-! ## Perform -/

@[expose] public noncomputable section
set_option maxHeartbeats 30000

namespace BSD.P4.Context.Covers

open P6 Motion P2 _root_.CategoryTheory CategoryTheory SharedCat _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Log

variable {C : Context} {k} {G : EdgeKit C.R.W.arch (Cab k)}
variable {s t z : Finset ℝ} {I J : Type} {u : I → ℝ} {v : J → ℝ}
variable {h : C.Covers G s}

lemma Score.on_paper (S : h.Score) {X : (h.wx u).vp} (A : h.LineRow X)
    {a} (ha : h.Heard S.ear (S.edge A) a) : a.val = A.print := by
  obtain ⟨_,b,t⟩ := S.printed A
  exact ha.uniq b ▸ t

lemma Score.song_raw (S : h.Score) {w n} (x : h.Token u w [] n) :
    ((S.song u w []).act (t := n) x.pose).val = x.stave.print :=
  S.on_paper x.stave (S.edge_eq x ▸ S.song_base x)

variable {hz : C.Covers G z} {d : SplitZone s t z} (D : Duet hz d)
variable (L : Score (hz.left d)) (R : Score (hz.right d))
variable {a b c n m}
variable (p : WX.Limb.Weft (hz.limbL d u) (hz.limbR d u) a b c)
variable (x : (hz.left d).Token u a [] n) (y : (hz.right d).Token u b [] m)

abbrev hingerep := (hz.ink u).rep (hz.clothRep d x y.extra (p.nil _))

lemma hinge_rep :
    (((hz.inkPair d u).model p).repIso x.pose y.pose (hingerep p x y)).hom =
    hz.hinge d x.obj y.obj := by
  have e := (hz.inkPair d u).repIso (p.nil _) x.rep y.rep (x.rep.viaStack (p.nil (.clear _)).stack y.rep)
  rw [RepBy.repIso_viaStack] at e
  have f := congrArg Iso.hom e
  rw [Iso.trans_hom, Functor.mapIso_hom, Iso.refl_hom,
    CategoryTheory.Functor.map_id, Category.comp_id] at f
  exact f

lemma Duet.script (hp : hz.FixedPair d p) (sc : Still c) :
    ((D.S.song u c []).actAt (hz.join_tm d n m).symm (hingerep p x y)).val =
    (hz.accord d x.stave y.stave).print := by
  apply D.S.on_paper
  have e : D.scan x y.extra (p.nil _) = D.S.edge (hz.accord d x.stave y.stave) :=
    (D.reweave _ _ p hp sc).symm.trans (D.accord_eq x y)
  rw [← e]
  exact D.S.heard_at p.final sc _ (hz.clothRep d x y.extra (p.nil _))

lemma Duet.match (hp : hz.FixedPair d p) (sc : Still c) :
    (hz.edge u).Equivar (((hz.inkPair d u).model p).repIso x.pose y.pose (hingerep p x y)).hom
      ((hz.tensor d u).edge ((L.song u a []).act (t := n) x.pose)
        ((R.song u b []).act (t := m) y.pose))
      ((D.S.song u c []).actAt (hz.join_tm d n m).symm (hingerep p x y)) := by
  rw [hinge_rep]
  exact (hz.plait d x.stave y.stave).blend (L.song_raw x) (R.song_raw y) (D.script p x y hp sc)

private lemma move {v'} (e : hz.join d u ((hz.left d).tm u n) ((hz.right d).tm u m) = v') :
    ((hz.inkPair d u).model p).repIsoTo e x.pose y.pose (e ▸ hingerep p x y) =
    ((hz.inkPair d u).model p).repIso x.pose y.pose (hingerep p x y) := by
  subst v'
  exact Stack.repIsoTo_rfl ..

theorem Duet.perform
    (hp : hz.FixedPair d p) (sa : Still a) (sb : Still b) (sc : Still c) :
    (hz.onJoin d ((hz.inkPair d u).model p)).Matches
      (hz.tensor d u)
      (L.song u a []) (R.song u b []) (D.S.song u c []) := by
  apply Stack.matches_high ((hz.left d).panelPM_nil p.left)
    ((hz.right d).panelPM_nil p.right) (hz.panelPM_nil p.final)
    d.rays_stackNT_left d.rays_stackNT_right
  filter_upwards [tokens_high (h := hz.left d) p.left sa] with n x
  filter_upwards [tokens_high (h := hz.right d) p.right sb] with m y
  let w := hz.join_tm d n m ▸ hingerep p x y
  refine Stack.matched_of x.pose y.pose w ?_
  erw [Stack.trunc_repIso, move p x y]
  exact D.match L R p x y hp sc

end BSD.P4.Context.Covers
end

end OAI.NumberTheory.BirchSwinnertonDyer
