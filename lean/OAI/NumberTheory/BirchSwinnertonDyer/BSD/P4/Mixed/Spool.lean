module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Mixed.Test.Pigment
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Mixed.Reel.ReelWork
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Factorial.Projection


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Category Limits Preadditive
namespace BSD.P4.Mixed
open P2 P3 Log Columns Factorial _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {R : Realization} [R.World] {α : Type} {m n : BSD.Shape}

namespace Band

variable (r : Band)

lemma matches' (t : ℝ) : (archBand r.s t).Matches r.D := by
  intro x _; simp [D, Pole.H, s, archBand]

lemma below (t : ℝ) : (archBand r.s t).Below r.D := by
  intro x
  simp [D, Pole.H, s, archBand]

abbrev profile : Factorial.Profile where
  x := realAxis r.x
  X := r.D
  S := archBand r.s r.t
  below := (r.below _)
  level := by rw [archBand, Pane.width_band_depth, Pane.band_depth]


lemma height (h : 0 ≤ r.h) : r.D.width = (archBand r.s 0).depth.width := by
  simp [D, archBand, s, h]

variable (R)

abbrev W := R.sWire (realAxis r.x)

def spin : (archBand r.s r.t).obj (r.W R) ⟶ (r.W R).obj r.D :=
  if h : 0 ≤ r.h then
    Pane.crop arch (r.W R) r.s r.t r.s 0 ≫
      (Pane.readIso (R.binary_sWire _) (r.matches' _) (r.height h)).inv
  else 0

abbrev scan := (archBand r.s r.t).read (r.W R) r.D

lemma spin_scan : r.scan R ≫ r.spin R ≫ r.scan R = r.scan R := by
  have bin := R.binary_sWire (realAxis r.x)
  unfold spin scan archBand
  split
  next h =>
    let e := Pane.readIso bin (r.matches' _) (r.height h)
    rcases le_total 0 r.t with ht|ht
    · rw [assoc, ← assoc, Pane.read_crop _ bin le_rfl ht (r.below _)]
      exact e.hom_inv_id_assoc _
    · have k : e.hom ≫ Pane.crop arch (r.W R) r.s 0 r.s r.t = r.scan R :=
        Pane.read_crop _ bin le_rfl ht (r.below _)
      unfold scan archBand at k
      rw [assoc, ← k, e.inv_hom_id_assoc, Pane.crop_comp _ bin, Pane.crop_id _ bin, comp_id]
      exact fun _ hx => ⟨hx.1.1,hx.1.2.trans_le ht⟩
  next h => exact (bin.zero r.D (by simpa [D] using (not_le.mp h).le)).eq_of_src _ _

end Band

namespace Reel

variable (r : Reel α) (R)

abbrev face (i : α) := (r.band i).profile

lemma height : ScaledModerate r.b.v r.b.T (fun i => (r.band i).h) :=
  r.b.scaledModerate_of_expLin r.h.expLin

lemma wide : WidthOK r.b (fun i => (r.face i).X) :=
  .of_bound r.height (fun i => show (r.band i).D.width ≤ _ by simp [Band.D])

lemma deep : WidthOK r.b (fun i => (r.face i).S.τ) :=
  WidthOK.band_iff.mpr r.scaled_span

lemma tidy_spin : r.Tidy (fun i => ((r.band i).spin R).raw) := by
  suffices h : R.plot.GoodOver r.b (fun i => (r.band i).spin R) from
    h.tidy.enlarge (fun i => R.live_of_mem ((r.B i).mem ()))
  have wa := R.tidy_sWire r.b (fun i => (r.face i).x)
  apply Plot.GoodOver.cases (fun i => 0 ≤ (r.band i).h)
  · have crit : WidthOK r.b (fun i => (archBand (r.band i).s 0).τ) := by
      rw [archBand,WidthOK.band_iff]
      simpa [Band.s,face,Band.profile,Band.D] using r.wide.sm
    refine (((wa.crop r.deep crit).pull _).comp
      ((wa.pull (Subtype.val (p := fun i => 0 ≤ (r.band i).h))).pane_readIso_inv (r.wide.pull _) (fun i => (r.band i.val).matches' _)
        (fun i => (r.band i.val).height i.property))).congr ?_
    intro i
    rw [Band.spin,dite_eq_left i.property]
  · refine ((Plot.GoodOver.zero (wa.fits r.deep) (wa.fits r.wide)).pull _).congr ?_
    intro i
    rw [Band.spin,dite_eq_right i.property]

end Reel

abbrev Band.dot {r : Band} (G : r.roll R m ⟶ r.roll R n) (a : n) (b : m) :
    r.slot R ⟶ r.slot R :=
  Raw.sumIncl (fun _ => r.slot R) b ≫ G ≫ Raw.sumProj (fun _ => r.slot R) a

namespace Reel

variable (r : Reel α)

lemma tidy_dot (G : r.path R m n) (h : r.Tidy G) (a : n) (b : m) :
    r.Tidy (fun i => Band.dot (G i) a b) := by
  have k := ((R.tidy_sWire r.b (fun i => (r.face i).x)).fits r.deep)
  refine ⟨Plot.Good.test k k (fun t u v => ?_), fun i x y => ?_⟩
  · simp only [Band.dot, Raw.sumIncl_comp_matrix, Raw.comp_sumProj_matrix]
    exact h.good.entry_reindex t .rfl (fun j => ⟨a,u j⟩) (fun j => ⟨b,v j⟩)
  · rw [Band.dot, Raw.sumIncl_comp_matrix, Raw.comp_sumProj_matrix]
    exact h.over ..

abbrev cell := ∀ i, (r.band i).slot R ⟶ (r.band i).slot R

lemma tidy_matrix (f : n → m → r.cell (R := R)) (h : ∀ a b, r.Tidy (f a b)) :
    r.Tidy (fun i => Test.swatch _ _ (fun a b => f a b i)) := by
  refine ⟨Plot.Good.test (r.clean R n).src (r.clean R m).src ?_,?_⟩
  · intro β t u v
    apply Plot.Tame.cover (fun k : n × m => {j | k.1 = (u j).1 ∧ k.2 = (v j).1})
      (fun j => ⟨((u j).1,(v j).1),rfl,rfl⟩)
    rintro ⟨a,b⟩
    refine (((h a b).good.entry_reindex t .rfl
      (fun j => (u j).2) (fun j => (v j).2)).comp Subtype.val).congr ?_
    rintro ⟨j,ha,hb⟩
    dsimp at ha hb
    subst a b
    rfl
  · exact fun i => Raw.sumDesc_over fun b => Raw.sumLift_over fun a => (h a b).over i

end Reel

namespace Test

variable (u : Test R)

lemma cell_dot (G : u.r.roll R m ⟶ u.r.roll R n) (a b) :
    u.cell (u.eye.map G) a b = u.eye.map (Band.dot G a b) := by
  rw [Band.dot,Functor.map_comp,Functor.map_comp]
  rfl

lemma seen {A : Coeff} (G : u.r.roll R A.ι ⟶ u.r.roll R n) (a : n)
    (σ : Matrix A.ι m Pigment) (b : m) :
    u.r.profile.seen (Band.dot G a) u.p u.n (fun i => σ i b) =
    u.cell (u.read _ ≫ u.paint σ ≫ u.eye.map G) a b := by
  rw [cell_read, cell_comp, comp_sum]
  unfold Factorial.Profile.seen
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [cell_paint,cell_dot,← assoc]
  rfl

lemma kills {A : Coeff} (G : u.r.roll R A.ι ⟶ u.r.roll R n)
    (hG : u.scan A ≫ u.eye.map G = 0) (a b) :
    u.r.profile.seen (Band.dot G a) u.p u.n (fun i => u.sig A i b) = 0 := by
  rw [u.seen G a (u.sig A) b, paint_sig, ← assoc, ← scan, hG, cell,zero_comp,comp_zero]


lemma turn (H : u.reel m ⟶ u.reel n) (a b) (f : u.r.wire R ⟶ u.r.slot R)
    (h : u.eye.map f = u.cell (u.read _ ≫ H) a b) :
    u.brush ≫ u.eye.map ((u.r.spin R).raw ≫ f) = u.brush ≫ u.cell H a b := by
  have s : u.brush ≫ u.eye.map (u.r.spin R).raw ≫ u.brush = u.brush := by
    rw [brush, ← Functor.map_comp, ← Functor.map_comp]
    exact congrArg u.eye.map (congrArg Proj.Hom.raw (Band.spin_scan R u.r))
  rw [Functor.map_comp,h,cell_read]
  simp only [← assoc]
  rw [assoc u.brush, s]

end Test

namespace Reel

variable {A B C : Coeff} {i : A ⟶ B} {j : B ⟶ C}
    {s : Matrix.Splitting i.matrix j.matrix}

variable {r : Reel α}

def Kill (G : r.path R A.ι n) :=
  ∀ k p v, (r.test R k p v).scan A ≫ (R.eye p v).map (G k) = 0

def paint (s : Matrix.Splitting i.matrix j.matrix) (G : r.path R A.ι n)
    (kill : Kill G) (a : n) (c : C.ι) (k : α) :
    (r.face k).Painted s c (Band.dot (G k) a) where
  σ p v := (r.test R k p v).sig A
  τ p v d := (r.test R k p v).tau s d c
  σ_eq p v x d b := Matrix.ext_iff.mpr ((r.test R k p v).wash_sig A x) d b
  τ_eq p v x d := Matrix.ext_iff.mpr ((r.test R k p v).wash_tau s x) d c
  kills p v b := (r.test R k p v).kills (G k) (kill ..) a b

lemma row (light : r.b.Light) (o : Proxy.Output R s)
    (G : r.path R A.ι n) (h : r.Tidy G) (kill : Kill G) (a : n) (c : C.ι) :
    ∃ f : r.cell (R := R), r.Tidy f ∧ ∀ k p v,
      let u := r.test R k p v
      u.brush ≫ u.eye.map (f k) =
      u.brush ≫ u.cell (u.crossP s ≫ u.eye.map (G k)) a c := by
  have hx k : (r.face k).x ∈ physical (r.B k).s :=
    Set.mem_image_of_mem _ (Set.mem_image_of_mem _ ((r.B k).mem ()))
  have t := r.tidy_dot G h a
  obtain ⟨f,good,supp,test⟩ :=
    project light r.face r.wide r.deep hx o c (Box.Fast.single _ r.deep)
      (fun k => Band.dot (G k) a) (fun b => (t b).good)
      (fun k b => (t b).over k) (paint s G kill a c)
  refine ⟨fun k => ((r.band k).spin R).raw ≫ f k,
    (tidy_spin R r).comp ⟨good,supp⟩, fun k p v => ?_⟩
  let u := r.test R k p v
  exact u.turn (u.crossP s ≫ u.eye.map (G k)) a c (f k)
    ((test ..).trans (u.seen (G k) a (u.tau s) c))

lemma corrected (light : r.b.Light) (o : Proxy.Output R s)
    (G : r.path R A.ι n) (h : r.Tidy G) (kill : Kill G) :
    ∃ w : r.path R C.ι n, r.Tidy w ∧ ∀ k p v,
      let u := r.test R k p v
      u.read C.ι ≫ u.eye.map (w k) =
      u.read C.ι ≫ u.crossP s ≫ u.eye.map (G k) := by
  choose f hf see using row light o G h kill
  refine ⟨_,r.tidy_matrix f hf,fun k p v => ?_⟩
  intro u
  refine u.cell_ext fun a c => ?_
  rw [u.cell_read,u.cell_read,u.cell_swatch]
  exact see a c k p v

private lemma stop {A : Primary} (p : Tape R r (.plus A)) :
    Kill (A := A.obj) (fun k => 𝟙 _ - p.f k) := by
  intro k ℓ h
  apply Subobject.image_le_kernel_iff.mp
  exact ((r.test R k ℓ h).effective A).trans ((p.range k ℓ h).ge.trans
    (Subobject.image_le_kernel_iff.mpr (by erw [← Functor.map_comp,comp_sub,comp_id,p.idem,sub_self,Functor.map_zero])))

variable (r)

/-- Integral realization of the projected affine off-diagonal of a proxy,
with no primarity assumption on the middle term. -/
public lemma spool {A C : Primary} {B : Coeff} {i : A.obj ⟶ B} {j : B ⟶ C.obj}
    {s : Matrix.Splitting i.matrix j.matrix}
    (light : r.b.Light) (g : Proxy.Output R s) (hC : C.obj.KTrivial)
    (p : Tape R r (.plus A)) (q : Tape R r (.plus C)) :
    ∃ w : r.path R C.obj.ι A.obj.ι, r.Tidy w ∧ ∀ k ℓ h,
      (R.eye ℓ h).map (w k) =
        q.see k ℓ h ≫ (r.test R k ℓ h).crossP s ≫ (𝟙 _ - p.see k ℓ h) := by
  obtain ⟨w,tidy,e⟩ := corrected light g (fun k => 𝟙 _ - p.f k)
    ((r.clean R A.obj.ι).sub p.tidy) (stop p)
  refine ⟨fun k => q.f k ≫ w k, q.tidy.comp tidy, fun k ℓ h => ?_⟩
  rw [Functor.map_comp, ← sub_eq_zero, ← comp_sub]
  apply Subobject.image_le_kernel_iff.mp
  let u := r.test R k ℓ h
  rw [q.range,u.line_plus _ hC,Test.J]
  apply Subobject.image_le_kernel_iff.mpr
  rw [u.scan_line hC,comp_sub,sub_eq_zero]
  have t := e k ℓ h
  dsimp only at t
  rw [Functor.map_sub,u.eye.map_id] at t
  exact t

end Reel
end BSD.P4.Mixed

end OAI.NumberTheory.BirchSwinnertonDyer
