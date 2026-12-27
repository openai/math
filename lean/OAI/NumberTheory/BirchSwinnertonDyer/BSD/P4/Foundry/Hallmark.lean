module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Foundry.Cast
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Mixed.Paid
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Mixed.Carousel
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Station.Works
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Has
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WOp.MacroGlobal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RayData.LocalHigh


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Foundry

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory Limits P2 Log BSD.Bound SharedCat Short Mixed Filter
open scoped Kronecker

variable {R : Realization} [R.World] {M N : ModelPlan}
    {α I : Type} [Finite I] [LinearOrder I]
    {b : Budget α} {B : α → AxBlock ℝ I} {w : α → Wrd I}

private lemma abs_pair {D : Type*} [Category* D] [Abelian D] {A B C : D}
    {i : A ⟶ B} {p : B ⟶ C} (h : AbsExact i p) :
    ExactPair i p :=
  ⟨h.zero,(ShortComplex.exact_iff_kernel_ι_comp_cokernel_π_zero _).mpr
    (h.orthogonal _ _ (kernel.condition _) (cokernel.condition _))⟩

private lemma pair_of_clear {C : Catalog R M ⊤} (u : C.Pure)
    {f : BrushAll ∅ w w} (h : (C.station b B).Has [] 0 (fun i => (f i).op))
    {k} {v : Urn R b B w}
    (x : v.Pure k) (g : Clear R b B k f) :
    let d := (C.station b B).evalX0 (fun i => (f i).op)
    ExactPair d d := by
  have pm := C.isPMat h.src.valid
  have t := pm.toIsSheaf
  apply t.exact_of_high t t
  have l := (g x).of_tints ((u h.src.valid).weave x (fun _ => .refl _))
    (fun _ => Tracks.refl.square)
  filter_upwards [pm.repr_high, ((atlas (Ctrl b.u Pole)).wideWith_high
    (S := Ctrl b.u Seam) (x.ctrl.tab k))] with x hx hg
  exact abs_pair ((l hg).abs_exact ((Rig.ap_injective_of _ _ (saw_injective hx hx)))
    (h.ap_app x x (add_zero x).le))

private structure Scene (C : Catalog R M ⊤) (b : Budget α) (B : α → AxBlock ℝ I)
    (x : I) (c : α → ℝ) (w : α → Wrd I) : Prop where
  pure : C.Pure
  light : b.Light
  valid : M.Valid b B w
  lin : Lin b.u c

private lemma corner {D : Type*} [Category* D] [Abelian D] {A B C X : D}
    {d : X ⟶ X} (h : ExactPair d d)
    {i : A ⟶ B} {p : B ⟶ C} (z : i ≫ p = 0)
    (u : B ⟶ X) (v : X ⟶ B)
    (a : X ⟶ A) (c : C ⟶ X)
    (e : u ≫ v = 𝟙 _)
    (l : d ≫ v = a ≫ i) (r : u ≫ d = p ≫ c) :
    ExactPair i p := by
  refine ⟨z, (ShortComplex.exact_iff_kernel_ι_comp_cokernel_π_zero _).mpr ?_⟩
  have t : (kernel.ι p ≫ u) ≫ v ≫ cokernel.π i = 0 :=
    h.comp_eq_zero
      (by rw [Category.assoc, r, kernel.condition_assoc, zero_comp])
      (by rw [← Category.assoc, l, Category.assoc, cokernel.condition, comp_zero])
  rwa [Category.assoc, ← Category.assoc u, e, Category.id_comp] at t

namespace Scene
variable {x : I} {c : α → ℝ}

omit [Finite I] [LinearOrder I] in
private lemma mat (v z : UW) (f : v.coeff ⟶ z.coeff) (i p h) :
    (path x c w v z f i).mat p h =
      f.matrix.castInt _ ⊗ₖ (1 : Matrix (w i).ι _ _) := by
  rfl

variable {C : Catalog R M ⊤} (s : Scene C b B x c w)
variable {u v z t : UW}
include s

omit [Finite I] [LinearOrder I] in
private lemma focus (hz : M.Accepts z) :
    M.Valid b B (fun i => z.focus x (c i)) :=
  ModelPlan.Valid.focus s.light s.valid.allows hz _ s.lin

omit [Finite I] [LinearOrder I] in
private lemma good (hz : M.Accepts z) :
    M.Valid b B (fun i => z.focus x (c i) * w i) :=
  (s.focus hz).mul s.valid

private lemma works (hv : M.Accepts v) (hz : M.Accepts z) (f : v.coeff ⟶ z.coeff) :
    (C.station b B).Works .glob 0 (path x c w v z f) :=
  ((Catalog.Pure.shortWorks s.pure b B).hom v z f x s.lin
    (s.focus hv) (s.focus hz)).right s.valid

omit s in
private def map (_s : Scene C b B x c w) (_ : M.Accepts v) (_ : M.Accepts z)
    (f : v.coeff ⟶ z.coeff) :=
  (C.station b B).evalX0 (path x c w v z f)

private lemma id (hz : M.Accepts z) :
    s.map hz hz (𝟙 _) = 𝟙 _ :=
  ((s.works hz hz _).eval0_eq ((C.station b B).id Gate.wf_glob (s.good hz)) (by
    intros; simp)).trans ((C.station b B).slotNil (s.good hz)).eval0_id

private lemma zero (hv : M.Accepts v) (hz : M.Accepts z) :
    s.map hv hz 0 = 0 :=
  congrArg Sat.nat ((s.works hv hz _).eval_zero (by intros; simp))

variable (hu : M.Accepts u) (hv : M.Accepts v) (hz : M.Accepts z) (ht : M.Accepts t)

private lemma comp (f : u.coeff ⟶ v.coeff) (g : v.coeff ⟶ z.coeff) :
    s.map hu hv f ≫ s.map hv hz g = s.map hu hz (f ≫ g) := by
  symm
  exact ((s.works hu hz _).eval0_eq ((s.works hu hv f).comp0 (s.works hv hz g)) (by
    intro i p h k
    rw [WOp.mat_comp,mat,mat,mat,Coeff.comp_matrix,Matrix.castInt_mul]
    simpa only [mul_one] using! Matrix.mul_kronecker_mul
      (g.matrix.castInt ℤ_[p]) (f.matrix.castInt ℤ_[p])
      (1 : Matrix (w i).ι (w i).ι _) (1 : Matrix (w i).ι (w i).ι _))).trans
    ((s.works hu hv f).has.eval0_comp (s.works hv hz g).has)

private lemma detach
    {a : Pocket u.coeff t.coeff} {b' : Pocket v.coeff t.coeff}
    {c' : Pocket z.coeff t.coeff}
    {f : u.coeff ⟶ v.coeff} {g : v.coeff ⟶ z.coeff} {d : t.coeff ⟶ t.coeff}
    (l : a.Step b' f d) (r : b'.Step c' g d) (e : f ≫ g = 0)
    (h : ExactPair (s.map ht ht d) (s.map ht ht d)) :
    ExactPair (s.map hu hv f) (s.map hv hz g) :=
  corner h (by rw [comp, e, zero])
    (s.map hv ht b'.ins) (s.map ht hv b'.out)
    (s.map ht hu a.out) (s.map hz ht c'.ins)
    (by rw [comp, b'.pair, Scene.id])
    (by rw [comp, comp, l.out])
    (by rw [comp, comp, r.ins])

private lemma transfer (q : Rod u v z) (k : Carousel q.i q.p t.coeff)
    (h : ExactPair (s.map ht ht k.d) (s.map ht ht k.d)) :
    IsSES (s.map hu hv q.i) (s.map hv hz q.p) where
  toExactPair := s.detach hu hv hz ht k.ha k.hb q.zero h
  mono := (s.detach hz hu hv ht k.hc k.ha (zero_comp ..) h).mono_iff.mpr (s.zero ..)
  epi := (s.detach hv hz hu ht k.hb k.hc (comp_zero ..) h).epi_iff.mpr (s.zero ..)

end Scene

public lemma accepts_twig (a : Letter) :
    M.Accepts (twig a) ↔ a ∈ M.alphabet := by
  simp [ModelPlan.Accepts, twig]

namespace Stove

variable {P : Pantry} (h : Stove R P N)
    {F : Orchard P} {C : Catalog R (F.layer ⊤ N) ⊤}
    {x : I} {c : α → ℝ}

omit [Finite I] [LinearOrder I] in
private lemma scene (u : C.Pure) {a : Letter}
    (g : (F.layer ⊤ N).Valid b B (fun i => Wrd.ins a x (c i) * w i)) :
    Scene C b B x c w :=
  ⟨u,light g (by simp),g.of_mul_right,g.of_mul_left.ctrl.radius.of_le' (fun _ => le_rfl)⟩

include h

private lemma cast_pair (s : Scene C b B x c w)
    (a : Actor) (ha : (F.layer ⊤ N).Accepts (twig a.a))
    (k : a.Split) {g r} (hs : Germ.Offers R (P.style r).Allows a.a a.d.matrix g) :
    ExactPair (s.map ha ha a.d) (s.map ha ha a.d) := by
  classical
  -- Temporarily raise the price of this one letter to cover this seed.
  let k' (z : Letter) := if z = a.a ∧ N.cost z ≤ g then g + 1 else N.cost z
  have le (z : Letter) : N.cost z ≤ k' z := by
    unfold k'
    split
    · rename_i hk; exact hk.2.trans (lt_add_one _).le
    · exact le_rfl
  have gt : g < k' a.a := by
    unfold k'
    split
    · exact lt_add_one _
    · rename_i hk; exact lt_of_not_ge (fun e => hk ⟨rfl,e⟩)
  let T := { N with cost := k', paysCost := fun z => (N.paysCost z).trans_le (le z) }
  have boost : Stove R P T :=
    fun z hz => let ⟨_,_,lt,s⟩ := h z hz; ⟨hz,_,lt.trans_le (le z),s⟩
  have p : a.Pass R P T := ⟨(accepts_twig ..).mp ha,g,gt,r,hs⟩
  have cast := boost.cast_top (F := F)
  obtain ⟨_,pure⟩ := cast.catalog
  have fit : (F.layer ⊤ N).Fits (F.layer ⊤ T) := ⟨le_rfl,fun _ _ => le_rfl⟩
  have valid : (F.layer ⊤ T).Valid b B w :=
    ⟨fun i => fit.allows (s.valid.allows i),s.valid.ctrl,s.valid.accepts,s.valid.weight⟩
  exact pair_of_clear s.pure (s.works ha ha a.d).has
    (pure (a.valid (M := F.layer ⊤ T) p.mem s.light valid x s.lin))
    (cast.clear p k x s.light valid s.lin (fun _ => WithTop.coe_lt_top _))

public theorem pay (u : C.Pure)
    {x y z t : Letter} (q : Stem x y z) (k : Carousel q.i q.p t.coeff)
    (hx : x ∈ N.alphabet) (hy : y ∈ N.alphabet) (hz : z ∈ N.alphabet)
    (ht : t ∈ N.alphabet)
    {g r} (hs : Germ.Offers R (P.style r).Allows t k.d.matrix g) :
    q.PaidOn C := by
  have m {a} (ha : a ∈ N.alphabet) : (F.layer ⊤ N).Accepts (twig a) := (accepts_twig a).mpr ha
  refine ⟨m hx, m hy, m hz, ?_⟩
  intro α I _ _ b B i c w hu _ _
  have s := scene u hu
  exact s.transfer (m hx) (m hy) (m hz) (m ht) q k
    (h.cast_pair s ⟨t,k.d,k.sq⟩ (m ht) k.contract hs)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Foundry.Stove
