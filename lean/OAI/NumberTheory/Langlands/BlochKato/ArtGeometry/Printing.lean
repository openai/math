module

public import OAI.NumberTheory.Langlands.BlochKato.ArtGeometry.Film
public import OAI.NumberTheory.Langlands.BlochKato.ArtGeometry.Horizontal
public import OAI.NumberTheory.Langlands.AG.Grass.API
public import OAI.NumberTheory.Langlands.AG.AmpleAPI
import OAI.NumberTheory.Langlands.AG.Coordinates
import OAI.NumberTheory.Langlands.AG.Fibers
import OAI.NumberTheory.Langlands.AG.Ample
import OAI.NumberTheory.Langlands.AG.Projective
import OAI.NumberTheory.Langlands.AG.Finite
import OAI.NumberTheory.Langlands.AG.Smooth
import OAI.NumberTheory.Langlands.AG.QC.FreeRank

/-!
# Spreading projective windows
-/


noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.ArtGeometry

open _root_.CategoryTheory AG Space AlgebraicGeometry.Langlands.EtaleTheory HTheory

set_option autoImplicit false

open Horizontal Var Filter

variable {F : Type} [Field F] {x y : Piece F} {R S : Stage F}

namespace Printing

-- As in AG.ChartBuild.Retraction.
lemma dense {A B : CommAlgCat.{0} ℤ} (φ : A ⟶ B)
    (hi : Function.Injective φ) : DenseRange (ptMap (Spec.map φ)) := by
  have h := (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical φ.hom.toRingHom).mpr
    (by rw [(RingHom.injective_iff_ker_eq_bot φ.hom.toRingHom).mp hi]; exact bot_le)
  apply ((ptSpec A).symm.surjective.denseRange.comp h (ptSpec A).symm.continuous).mono
  rintro _ ⟨z,rfl⟩
  exact ⟨(ptSpec B).symm z,(ptSpec A).injective (by simp; rfl)⟩

lemma detect_dim {P : Over (spec R)} (a : Change R.inc P x.X)
    (s : Smooth P.hom) : FibersPureDim P.hom x.d := by
  apply s.fibersPureDim_of_dense (sp R.inc) (dense _ (fun _ _ => Subtype.ext))
  exact x.spd.pure.base ((pb.isPullback ..).of_right' (h₂₁ := 𝟙 _) a.sq)

variable [Grass.API]

lemma fp (A : Type) [CommRing A] (n : ℕ) :
    FinitePresentation (pro A n).hom :=
  Var.fp ⟨_,Grass.smooth_π (QC.free_fin_hasRank _ _).isBundle _,proper_projSpace ..⟩

lemma point [AffineLimitLaw] {n : ℕ} (v : apex F ⟶ pro F n) :
    ∃ (R : Stage F) (c : Change R.inc (pro R n) (pro F n)) (u : apex R ⟶ pro R n),
      v.left ≫ c.top = sp R.inc ≫ u.left := by
  obtain ⟨S⟩ : Nonempty (Stage F) := inferInstance
  obtain ⟨a,-⟩ := change_pro S.inc n
  obtain ⟨R,h,w,e,g⟩ := (Stage.limit.law.approx_lfp (fp S n).locallyFinitePresentation).lift
    (v.left ≫ a.top) (i := S) (𝟙 _) (by
      exact (congrArg (v.left ≫ ·) a.sq.w).trans (congrArg (· ≫ sp S.inc) (Over.w v)))
  obtain ⟨b,-⟩ := change_pro (@Stage.up F _ S R h) n
  obtain ⟨c,t⟩ := b.factor (ψ := R.inc) a rfl
  let u : apex R ⟶ pro R n :=
    Over.homMk (b.sq.lift w (𝟙 _) g) (b.sq.lift_snd ..)
  have eq : u.left ≫ b.top = w := b.sq.lift_fst ..
  refine ⟨R,c,u,b.sq.hom_ext ?_ ?_⟩
  · exact (congrArg (v.left ≫ ·) t).trans
      (e.symm.trans (congrArg (sp R.inc ≫ ·) eq.symm))
  · exact (congrArg (v.left ≫ ·) c.sq.w).trans
      ((congrArg (· ≫ sp R.inc) (Over.w v)).trans (congrArg (sp R.inc ≫ ·) (Over.w u).symm))

variable [AffineSpreadLaw] [AmpleAPI]

lemma refine_stage (p : Front x.X x.d) (P : Over (spec R))
    (a : Change R.inc P x.X)
    (c : Change R.inc (pro R (x.d+1)) (pro F (x.d+1)))
    (f : P ⟶ pro R (x.d+1)) (hf : FiniteMap f.left) (hfp : FinitePresentation f.left)
    (sq : IsPullback a.top p.f.left f.left c.top)
    (u : apex R ⟶ pro R (x.d+1)) (h : p.v.left ≫ c.top = sp R.inc ≫ u.left) :
    ∃ S : Stage F, Nonempty (Print S x) := by
  have proj : ProjMap P.hom := by
    rw [← Over.w f]
    exact hf.projMap.comp ⟨proper_projSpace ..,_,ProjSpace.relAmple_O1 ..⟩
  have hp : FinitePresentation P.hom := by
    rw [← Over.w f]; exact hfp.comp (fp ..)
  obtain ⟨_,s⟩ := probe_sq sq h
  obtain ⟨S,hS,e,g⟩ := ((eventually_ge_atTop R).and
    ((AffineSpreadLaw.smooth Stage.limit hp a.sq x.spd.smooth).and
      (AffineSpreadLaw.etale Stage.limit (hfp.pb_snd _) s p.etale))).exists
  let b := Change.std (@Stage.up F _ R S hS) P
  obtain ⟨a',-⟩ := b.factor (ψ := S.inc) a rfl
  have sm := e hS b.sq
  refine ⟨S, ⟨⟨_,a',sm,proj.proper.base b.sq,detect_dim a' sm,proj.base b.sq,?_⟩⟩⟩
  obtain ⟨d,-⟩ := change_pro (@Stage.up F _ R S hS) (x.d+1)
  have t := b.map_sq d f
  obtain ⟨_,v⟩ := probe_sq t ((Change.apex _).map_top d u)
  exact ⟨⟨_,hf.base t,_,g hS v⟩⟩

omit [AffineSpreadLaw] [Grass.API] [AmpleAPI] in
lemma vertex {n : ℕ} (v : apex F ⟶ pro F n)
    {h : R ≤ S}
    (c : Change R.inc (pro R n) (pro F n))
    (b : Change (@Stage.up F _ R S h) (pro R n) (pro S n))
    (q : Change S.inc (pro S n) (pro F n))
    (e : q.top ≫ b.top = c.top)
    (u : apex R ⟶ pro R n) (hu : v.left ≫ c.top = sp R.inc ≫ u.left) :
    ∃ w : apex S ⟶ pro S n, v.left ≫ q.top = sp S.inc ≫ w.left :=
  let d := Change.apex (@Stage.up F _ R S h)
  let w := d.map b u
  ⟨w,b.sq.hom_ext
    ((congrArg (v.left ≫ ·) e).trans
      (hu.trans (congrArg (sp S.inc ≫ ·) (d.map_top b u).symm)))
    ((congrArg (v.left ≫ ·) q.sq.w).trans
      ((congrArg (· ≫ sp S.inc) (Over.w v)).trans (congrArg (sp S.inc ≫ ·) (Over.w w).symm)))⟩

lemma print [SpreadProper] (p : Front x.X x.d) :
    ∃ R : Stage F, Nonempty (Print R x) := by
  have hp := fp F (x.d+1)
  have hg : FinitePresentation p.f.left :=
    FinitePresentation.of_comp (by rw [Over.w]; exact x.var.fp)
      hp.finiteType.locallyFiniteType hp.quasiSeparated
  obtain ⟨R,c,u,t⟩ := point p.v
  choose b _ using fun i : Set.Ici R => change_pro (@Stage.up F _ R i.val i.property) (x.d+1)
  choose q e using fun i => (b i).factor (ψ := i.val.inc) c rfl
  have lim := Horizontal.limit b c q (proper_projSpace ..) e
  obtain ⟨i,Z,k,f,s,hf,ha,hp⟩ := AffineSpreadLaw.descend lim hg
    (AffineSpreadLaw.affine.and SpreadProper.proper) ⟨p.finite.affine,p.finite.proper⟩
  let P : Over (spec i.val) := Over.mk (f ≫ (pro i.val (x.d+1)).hom)
  let a : Change i.val.inc P x.X := ⟨k,by
    rw [← Over.w p.f]
    exact s.paste_vert (q i).sq⟩
  obtain ⟨w,g⟩ := vertex p.v c (b i) (q i) (e i) u t
  exact refine_stage p P a (q i) (Over.homMk f rfl) (hp.finiteMap ha) hf s w g

end Printing

lemma Print.rise (i : Print R x) (h : R ≤ S) :
    ∃ (i' : Print S x) (b : Change (@Stage.up F _ R S h) i.P i'.P),
      i'.base.top ≫ b.top = i.base.top := by
  let b := Change.std (@Stage.up F _ R S h) i.P
  obtain ⟨a,e⟩ := b.factor (ψ := S.inc) i.base rfl
  obtain ⟨q,-⟩ := i.window.some.change b
  exact ⟨⟨_,a,i.smooth.base b.sq,i.proper.base b.sq,
    i.pure.base b.sq,i.proj.base b.sq,⟨q⟩⟩,b,e⟩

lemma Film.rise {i : Print R x} {j : Print R y} {w : Wire x y} (m : Film i j w)
    {i' : Print S x} {j' : Print S y} {h : R ≤ S}
    (b : Change (@Stage.up F _ R S h) i.P i'.P) (e : i'.base.top ≫ b.top = i.base.top)
    (d : Change (@Stage.up F _ R S h) j.P j'.P) (g : j'.base.top ≫ d.top = j.base.top) :
    Nonempty (Film i' j' w) := by
  refine ⟨⟨_,m.rank.pull (b.box d).top,?_⟩⟩
  have t := b.box_comp d _ _ _ _ e g
  exact (eqToIso (congrArg (fun z => (QC.pull z).obj m.W) t)).trans m.iso

lemma Printing.film [AffineLimitLaw] (i : Print R x) (j : Print R y) (w : Wire x y) :
    ∃ (S : Stage F) (i' : Print S x) (j' : Print S y),
      Nonempty (Film i' j' w) ∧
      ∀ u : Wire y x, Film j i u → Nonempty (Film j' i' u) := by
  choose i' b e using fun k : Set.Ici R => i.rise (S := k.val) k.property
  choose j' d g using fun k : Set.Ici R => j.rise (S := k.val) k.property
  have t := Horizontal.limit (fun k => (b k).box (d k))
    (i.base.box j.base) (fun k => (i' k).base.box (j' k).base)
    ((j.proper.base (boxSq i.P j.P).flip).comp i.proper)
    (fun k => (b k).box_comp _ _ _ _ _ (e k) (g k))
  obtain ⟨k,W,h,⟨iso⟩⟩ := t.law.lift_bundle_rank w.rank
  exact ⟨k.val,i' k,j' k,⟨⟨W,h,iso⟩⟩,fun _ m => m.rise (d k) (g k) (b k) (e k)⟩

public theorem filmAPI [Grass.API] [AmpleAPI] [AffineSpreadLaw] [SpreadProper]
    (h : ∀ F : Type, ∀ [Field F] [CharZero F], HasFronts F) : FilmAPI where
  produce {F} _ _ {x y} w u := by
    obtain ⟨R,⟨i⟩⟩ := Printing.print (x := x) (h F _ _ x.spd).some
    obtain ⟨S,⟨j⟩⟩ := Printing.print (x := y) (h F _ _ y.spd).some
    obtain ⟨T,a,b⟩ := exists_ge_ge R S
    obtain ⟨_,i₁,j₁,⟨m⟩,-⟩ := Printing.film (i.rise a).choose (j.rise b).choose w
    obtain ⟨_,j₂,i₂,n,r⟩ := Printing.film j₁ i₁ u
    exact ⟨_,i₂,j₂,r w m,n⟩

end OAI.NumberTheory.Langlands.BlochKato.ArtGeometry
