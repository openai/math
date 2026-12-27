module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Absolute.Screen

/-!
# Lifted comparison

Given the palette-compatible identification on mounts, construct
the comparison with absolute diagrams from wire-applied cover cochains.
An individual cochain becomes visible at a sufficiently fine palette;
evaluation there gives a compatible evaluation already at the coarse
palette, using the refinement statement on deck invariants.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Set _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Absolute
open P2 SharedCat
open scoped Cut Classical
universe v u
variable {I : Type} {p : Nat.Primes}

open Mobile

variable {C : Type u} [Category.{v} C]
variable [Abelian C]

open Common
open EW (gen)
variable {G D : Type} [Group G] [TopologicalSpace G] [Group D] [TopologicalSpace D]
variable [IsTopologicalGroup G] [CompactSpace G]
variable {ι : D →ₜ* G} {M : CRep ℤ D} {j : ℕ}
variable {E : ModuleCat.{0} ℤ ⥤ C} [E.Additive]
variable {J : Finset ℝ} {X : Diagram J (Pro C)}

namespace Screen

variable {v : View p ι} {ev : MapType E M ι X}
variable {N : Camera J I p (E.obj (Deck.Under M))} (S : Screen v ev N)
variable {s t : Faces J} {u : Fin (j+1) → ℝ}

variable {d d' : S.Level}
variable [TotallyDisconnectedSpace G] [DiscreteTopology M]

lemma descend (u : Fin (j+1) → ℝ) (hu : ∀ i, u i ∈ s.val) (f : (S.cover d).X j) :
    ∃ z, ∀ ⦃k : S.Level⦄ (e : k ≤ d), Visible k.val (S.val f) →
      z ≫ (S.refineMap e).app s = S.ray k u hu (S.val f) := by
  obtain ⟨k,e,h⟩ := S.deeper d f
  have inv (x) (hx : x ∈ (S.palette d).kernel p) :
      S.ray k u hu (S.val f) ≫ (S.turn k x).app s = S.ray k u hu (S.val f) := by
    rw [S.ray_turn _ _ _ h, funext (S.invariant f _ (v.mem.mp hx))]
  obtain ⟨z,r⟩ := Camera.Mount.of_fixed (S.compat e d.property) inv
  refine ⟨z,fun l i g => ?_⟩
  obtain ⟨m,a,b⟩ := S.common k l
  apply S.cancel b
  rw [Category.assoc,refine_two,S.ray_refine _ _ _ _ g,
      ← S.refine_two e a,← Category.assoc,r,S.ray_refine _ _ _ _ h]

variable (u) (hu : ∀ i, u i ∈ s.val)
include hu

def light (f : (S.cover d).X j) := (S.descend u hu f).choose

lemma light_ray (f : (S.cover d).X j) (e : d' ≤ d) (h : Visible d'.val (S.val f)) :
    S.light u hu f ≫ (S.refineMap e).app s = S.ray d' u hu (S.val f) :=
  (S.descend u hu f).choose_spec e h

lemma light_add (f g : (S.cover d).X j) :
    S.light u hu (f+g) = S.light u hu f + S.light u hu g := by
  obtain ⟨a,x,h⟩ := S.deeper d f
  obtain ⟨b,y,k⟩ := S.deeper a g
  obtain ⟨c,z,l⟩ := S.deeper b (f+g)
  apply S.cancel (z.trans (y.trans x))
  rw [Preadditive.add_comp,S.light_ray _ _ _ _ l,S.light_ray _ _ _ _ (h.mono (z.trans y)),
      S.light_ray _ _ _ _ (k.mono z),val_add,ray_add]

lemma light_natural (f : (S.cover d).X j) (g : s ⟶ t) :
    S.light u hu f ≫ (S.Y d).map g =
      S.light u (fun i => leOfHom g (hu i)) f := by
  obtain ⟨k,e,h⟩ := S.deeper d f
  apply S.cancel e
  rw [Category.assoc, (S.refineMap e).naturality,← Category.assoc,
      S.light_ray _ _ _ _ h,S.light_ray _ _ _ _ h,ray_natural]

lemma light_res (f : (S.cover d).X j) (e : d' ≤ d) :
    S.light u hu f ≫ (S.refineMap e).app s = S.light u hu ((S.res e).f j f) := by
  obtain ⟨k,g,h⟩ := S.deeper d' f
  apply S.cancel g
  rw [Category.assoc,refine_two,S.light_ray _ _ _ _ h,S.light_ray, val_res]
  rwa [val_res]

lemma light_turn [IsTopologicalGroup D] (f : (S.cover d).X j) (x) :
    S.light u hu f ≫ (S.turn d x).app s =
      S.light u hu ((S.act d x).f j f) := by
  obtain ⟨k,g,h⟩ := S.deeper d f
  obtain ⟨l,i,a⟩ := S.deeper k ((S.act d x).f j f)
  apply S.cancel (i.trans g)
  rw [Category.assoc,turn_refine,← Category.assoc,S.light_ray _ _ _ _ (h.mono i),
      S.light_ray _ _ _ _ a,S.ray_turn _ _ _ (h.mono i),val_act]

omit hu

lemma light_d (y : Fin (j+2) → ℝ) (hy : ∀ i, y i ∈ s.val) (f : (S.cover d).X j) :
    S.light y hy ((S.cover d).d j ↑(j+1) f) =
      ∑ k : Fin (j+2), ((-1 : ℤ)^k.val) • S.light (y ∘ k.succAbove) (fun _ => hy _) f := by
  obtain ⟨k,g,h⟩ := S.deeper d f
  obtain ⟨l,i,a⟩ := S.deeper k ((S.cover d).d j ↑(j+1) f)
  apply S.cancel (i.trans g)
  rw [S.light_ray _ _ _ _ a,val_d,ray_d,Preadditive.sum_comp]
  exact Finset.sum_congr rfl (fun _ _ => by rw [Preadditive.zsmul_comp,
    S.light_ray _ _ _ _ (h.mono i)])

open FaceRead (vertices)

lemma light_incl (f : (M.ambient ι).X j) (hs : s.val.card = j+1) :
    S.light (vertices s.val hs) (FaceRead.mem _ _) ((S.incl d).f j f) =
      gen (PW E) f ≫ ev.f j ≫ (F J).π X j s ≫ (S.inc d).app s := by
  obtain ⟨k,e,h⟩ := S.deeper d ((S.incl d).f j f)
  apply S.cancel e
  rw [S.light_ray _ _ _ _ h,val_incl,
      Category.assoc, Category.assoc, Category.assoc, inc_refine, S.ray_ambient]
  rwa [val_incl] at h

lemma light_const (y : Fin (0+1) → ℝ) (hy : ∀ i, y i ∈ s.val) (x : Deck.Under M) :
    S.light y hy (S.const d x) = lit E M x ≫ (N.legs (S.palette d)).app s := by
  have h : Visible d.val (S.val (j := 0) (S.const d x)) := by
    rw [val_const]; exact fun _ _ _ => rfl
  have r := S.light_ray y hy _ le_rfl h
  rwa [refine_id,NatTrans.id_app,Category.comp_id,val_const,ray_const] at r

/-! ## Lifted face readings -/

variable [PreservesColimitsOfSize.{0,0} (PW E)]

def read (d : S.Level) (u : Fin (j+1) → ℝ) (hu : ∀ i, u i ∈ s.val) :
    (PW E).obj ((S.cover d).X j) ⟶ (S.Y d).obj s :=
  EW.desc (PW E) (AddMonoidHom.mk' (S.light u hu) (S.light_add u hu))

include hu

@[reassoc] lemma gen_read (f : (S.cover d).X j) :
    gen (PW E) f ≫ S.read d u hu = S.light u hu f := by
  rw [read,EW.gen_desc]
  rfl

lemma read_natural (g : s ⟶ t) :
    S.read d u hu ≫ (S.Y d).map g = S.read d u (fun i => leOfHom g (hu i)) :=
  EW.ext (PW E) _ _ fun f =>
    (S.gen_read_assoc u hu f ((S.Y d).map g)).trans ((S.light_natural u hu f g).trans
      (S.gen_read u (fun i => leOfHom g (hu i)) f).symm)

lemma read_res (e : d' ≤ d) :
    S.read d u hu ≫ (S.refineMap e).app s =
      (PW E).map ((S.res e).f j) ≫ S.read d' u hu :=
  EW.ext (PW E) _ _ fun f => by
    rw [EW.gen_map_assoc]
    exact (S.gen_read_assoc u hu f ((S.refineMap e).app s)).trans ((S.light_res u hu f e).trans
      (S.gen_read u hu ((S.res e).f j f)).symm)

lemma read_turn [IsTopologicalGroup D] (x) :
    (PW E).map ((S.act d x).f j) ≫ S.read d u hu =
      S.read d u hu ≫ (S.turn d x).app s :=
  EW.ext (PW E) _ _ (fun _ => by erw [EW.gen_map_assoc,gen_read,gen_read_assoc,light_turn])

omit hu

lemma read_d (y : Fin (j+2) → ℝ) (hy : ∀ i, y i ∈ s.val) :
    (PW E).map ((S.cover d).d j ↑(j+1)) ≫ S.read d y hy =
      ∑ k : Fin (j+2), ((-1 : ℤ)^k.val) • S.read d (y ∘ k.succAbove) (fun _ => hy _) :=
  EW.ext (PW E) _ _ (fun _ => by
    rw [EW.gen_map_assoc,gen_read,light_d, Preadditive.comp_sum]
    exact Finset.sum_congr rfl (fun _ _ => by rw [Preadditive.comp_zsmul,gen_read]))

lemma read_incl (hs : s.val.card = j+1) :
    (PW E).map ((S.incl d).f j) ≫ S.read d (vertices s.val hs) (FaceRead.mem _ _) =
      ev.f j ≫ (F J).π X j s ≫ (S.inc d).app s :=
  EW.ext (PW E) _ _ (fun _ => by rw [EW.gen_map_assoc,gen_read]; exact S.light_incl _ hs)

lemma read_const (y : Fin (0+1) → ℝ) (hy : ∀ i, y i ∈ s.val) :
    (PW E).map (S.const d) ≫ S.read d y hy = (N.legs (S.palette d)).app s :=
  EW.ext (PW E) _ _ (fun x => by
    rw [EW.gen_map_assoc]
    exact (S.gen_read y hy _).trans (S.light_const y hy x))

/-! ## Cochain map (as for FaceRead) -/

def row (d : S.Level) (j : ℕ) :
    (PW E).obj ((S.cover d).X j) ⟶ (chain (S.Y d)).X j :=
  (F J).lift (S.Y d) j (fun s hs =>
    S.read d (vertices s.val (by rw [deg] at hs; omega)) (FaceRead.mem _ _))

@[reassoc] lemma row_π (hs : s.val.card = j+1) :
    S.row d j ≫ (F J).π (S.Y d) j s =
      S.read d (vertices s.val hs) (FaceRead.mem _ _) :=
  (F J).lift_π _ _ _ (by rw [deg,hs]; omega)

lemma row_comm (d : S.Level) (j : ℕ) :
    S.row d j ≫ (chain (S.Y d)).d j ↑(j+1) =
      (PW E).map ((S.cover d).d j ↑(j+1)) ≫ S.row d (j+1) := by
  refine (F J).π_ext _ (fun s hs => ?_)
  have h : s.val.card = j+2 := by rw [deg] at hs; omega
  have eq := ((F J).d_π (S.Y d) j s).trans (FaceRead.δ s h _ _)
  rw [Category.assoc,Category.assoc,row_π _ h]
  erw [eq]
  rw [Preadditive.comp_sum, read_d]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [Preadditive.comp_zsmul, row_π_assoc _ (FaceRead.card_drop s h k),read_natural]
  congr 2
  exact FaceRead.vertices_drop ..

def compMap (d : S.Level) :
    (Deck.wire (PW E)).obj (S.cover d) ⟶ chain (S.Y d) :=
  Nonneg.mkHom (fun h => (PW E).map_isZero (Deck.cover_neg _ _ _ _ h))
    (S.row d) (S.row_comm d)

@[reassoc] lemma comp_π (hs : s.val.card = j+1) :
    (S.compMap d).f j ≫ (F J).π (S.Y d) j s =
      S.read d (vertices s.val hs) (FaceRead.mem _ _) := S.row_π hs

lemma hom_ext {B : Type*} [Category* B] [Abelian B] {W : Diagram J B}
    {T : CochainComplex B ℤ} {f g : T ⟶ chain W}
    (h : ∀ (j : ℕ) (s : Faces J), s.val.card = j+1 →
      f.f j ≫ (F J).π W j s = g.f j ≫ (F J).π W j s) :
    f = g := by
  ext i
  cases i with
  | ofNat j =>
    exact (F J).π_ext _ (fun _ k => h j _ (by change _ = (j:ℤ) at k; rw [deg] at k; omega))
  | negSucc j => exact (neg (Int.negSucc_lt_zero j)).eq_of_tgt ..

lemma comp_refine (e : d' ≤ d) :
    S.compMap d ≫ Mobile.map (S.refineMap e) =
      (Deck.wire (PW E)).map (S.res e) ≫ S.compMap d' :=
  hom_ext (fun _ _ hs => by
    rw [HomologicalComplex.comp_f,HomologicalComplex.comp_f, Category.assoc,Category.assoc,
        Cell.cochainMap_π,comp_π_assoc _ hs, comp_π _ hs]
    exact S.read_res _ _ e)

lemma comp_incl (d : S.Level) :
    (Deck.wire (PW E)).map (S.incl d) ≫ S.compMap d = ev ≫ Mobile.map (S.inc d) :=
  hom_ext (fun _ _ hs => by
    rw [HomologicalComplex.comp_f,HomologicalComplex.comp_f, Category.assoc,Category.assoc,
        Cell.cochainMap_π, comp_π _ hs]
    exact S.read_incl hs)

lemma comp_turn [IsTopologicalGroup D] (d : S.Level) (x) :
    (Deck.wire (PW E)).map (S.act d x) ≫ S.compMap d =
      S.compMap d ≫ Mobile.map (S.turn d x) :=
  hom_ext (fun _ _ hs => by
    rw [HomologicalComplex.comp_f,HomologicalComplex.comp_f, Category.assoc,Category.assoc,
        Cell.cochainMap_π, comp_π_assoc _ hs, comp_π _ hs]
    exact S.read_turn _ _ x)

lemma comp_const (d : S.Level) :
    (PW E).map (S.const d) ≫ (S.compMap d).f 0 = start (N.legs (S.palette d)) := by
  apply point_ext
  intro i hi
  rw [Category.assoc]
  refine Eq.trans ?_ (start_point (N.legs _) hi).symm
  have h : (point hi).val.card = 0+1 := Finset.card_singleton _
  erw [S.comp_π h]
  exact S.read_const _ _

variable [IsTopologicalGroup D]
variable {τ : Prop} {P : Fee (Pro C)}
variable (up : P.Upgrade) (exp : ∀ W, Expect τ (reach J) (N.legs W) P)
include up exp

def lift (d : S.Level) : Deck.LiftAt M ι v.deg v.w (PW E) τ (reach J) ev d.val
    (S.splits.mono d.property) where
  Y := chain (S.Y d)
  ρ := ((F J).cochainFunctor.mapEnd _).comp (N.action S.spin (S.palette d))
  trivial x h := by
    have k := v.mem.mpr h
    change (F J).cochainFunctor.map (N.turn S.spin _ x) = _
    rw [N.turn_trivial _ k ((S.mount d.property).trivial k),
        CategoryTheory.Functor.map_id]
    rfl
  includeMap := Mobile.map (S.inc d)
  invariant x := ((F J).cochainFunctor.map_comp (S.inc d) (S.turn d x)).symm.trans
    (congrArg _ ((S.mount d.property).invariant x))
  product n := by
    rw [v.kernel]
    exact (S.mount d.property).terms _
  compMap := S.compMap d
  restrict := S.comp_incl d
  equivariant := S.comp_turn d
  degree_zero :=
    letI := (exp (S.palette d)).degree_zero
    let e := asIso (aug (N.legs (S.palette d)))
    ⟨e, (S.comp_const d).trans (aug_i _).symm⟩
  vanish := (exp _).vanish
  upgrade h _ := up ((exp _).price h)

include S in
/-- Lifts for deck descent from the compatible system of mounts and
the absolute-simplex result. -/
public theorem lifts : Deck.HasLifts M ι v.deg v.w (PW E) τ (reach J) ev := by
  let d : S.Level := ⟨S.floor,le_rfl⟩
  refine ⟨S.floor,S.splits,S.lift up exp d, fun k l => ?_⟩
  let d' : S.Level := ⟨k,l⟩
  have e : d' ≤ d := l
  refine ⟨S.lift up exp d',Mobile.map (S.refineMap e), fun x => ?_, S.comp_refine e⟩
  show (F J).cochainFunctor.map (S.turn d x) ≫
      (F J).cochainFunctor.map (S.refineMap e) =
    (F J).cochainFunctor.map (S.refineMap e) ≫
      (F J).cochainFunctor.map (S.turn d' x)
  rw [← CategoryTheory.Functor.map_comp,← CategoryTheory.Functor.map_comp,N.turn_refine]

end Screen
end BSD.P3.Absolute

end OAI.NumberTheory.BirchSwinnertonDyer
