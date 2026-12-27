module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop.Soil
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Spout
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Clay
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Box.SoundG.Repr
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.QuotConc

/-!
# Kernel spanning across several restrictions

Suppose a slot X projects onto Y (further restriction). Suppose X
itself is a further restriction of each U_i, and U_i restricts
also to V_i. Assume for every cut defining Y it occurs in some V_i.
Then on the ambient model the kernel of X → Y is contained in
the span of the
images of kernels of U_i → V_i. One doesn't need exactness in
either direction beyond X an epi image of the ambient slot and
Y being given by projection in the strong sense.

To apply on sections we first widen by common pin increases,
invertible on each packet involved: this works for same-face packets.
For X, Y the plate at two heights, we take for each plate leg
a thick step with that root as U_i; Y's leg is one of the cuts
of V_i (the corresponding step at lower height).

Our statement includes splitting data with support control.
We do all this within a single window before taking raw coordinates.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open P2 SharedCat

open _root_.CategoryTheory CategoryTheory Limits

namespace WX.Causeway

section
variable {A : Type*} [Category* A] [Abelian A]
variable {ι : Type} [Fintype ι] {X Y : A} {U V : ι → A}

private def Spans (q : X ⟶ Y) (r : ∀ i, U i ⟶ X) (f : ∀ i, U i ⟶ V i) : Prop :=
  ∃ σ : Y ⟶ X, ∃ τ : ∀ i, X ⟶ U i,
    q ≫ σ + ∑ i, τ i ≫ r i = 𝟙 _ ∧ ∀ i, τ i ≫ f i = 0

private lemma lift {Z : A} (p : Projective X) (f : Z ⟶ Y) (g : X ⟶ Y)
    (h : g ≫ cokernel.π f = 0) :
    ∃ t, t ≫ f = g := by
  have b := (ExactPair.cokernel f).exact.epi_kernelLift
  change Epi (kernel.lift _ f (cokernel.condition f)) at b
  let e := kernel.lift _ f (cokernel.condition f)
  let k := kernel.lift _ _ h
  refine ⟨Projective.factorThru k e, ?_⟩
  simpa [e, k] using Projective.factorThru_comp_assoc k e (kernel.ι _)

private lemma spans (px : Projective X) (py : Projective Y)
    {q : X ⟶ Y} {r : ∀ i, U i ⟶ X} {f : ∀ i, U i ⟶ V i}
    (eq : Epi q)
    (h : ∀ ⦃Z⦄ (g : X ⟶ Z),
      (∀ i ⦃T⦄ (u : T ⟶ U i), u ≫ f i = 0 → u ≫ r i ≫ g = 0) →
      ∃ k, q ≫ k = g) :
    Spans q r f := by
  have : HasFiniteBiproducts A := .of_hasFiniteProducts
  let b := biproduct.desc (fun i => kernel.ι (f i) ≫ r i)
  obtain ⟨k, hk⟩ := h (cokernel.π b) (by
    intro i T u e
    have c := congrArg (fun z => kernel.lift _ _ e ≫ biproduct.ι (fun i => kernel (f i)) i ≫ z)
      (cokernel.condition b)
    simpa only [b,comp_zero,biproduct.ι_desc_assoc,Category.assoc,kernel.lift_ι_assoc] using c)
  let σ := Projective.factorThru (𝟙 Y) q
  obtain ⟨t, ht⟩ := lift px b (𝟙 _ - q ≫ σ) (by
    rw [← hk]
    simp [σ, Preadditive.sub_comp])
  refine ⟨σ, fun i => t ≫ biproduct.π _ i ≫ kernel.ι _, ?_, fun i => by simp⟩
  rw [← eq_sub_iff_add_eq', ← ht]
  conv => rhs; rw [← Category.id_comp b, ← biproduct.total]
  simp only [b, Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc, biproduct.ι_desc]

open QSlot

variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]

private lemma spans_projection {F : T ⥤ A} {e : T}
    (px : Projective X) (py : Projective Y)
    {q : X ⟶ Y} {r : ∀ i, U i ⟶ X} {f : ∀ i, U i ⟶ V i}
    {ps : List (Cut T)} {vs : ι → List (Cut T)}
    {x : F.obj e ⟶ X} {y : F.obj e ⟶ Y}
    (u : ∀ i, F.obj e ⟶ U i) (v : ∀ i, F.obj e ⟶ V i)
    (ex : Epi x) (pr : IsProjection F ps y)
    (sq : x ≫ q = y)
    (ru : ∀ i, u i ≫ r i = x)
    (fu : ∀ i, u i ≫ f i = v i)
    (vk : ∀ i, Kills F (vs i) (v i))
    (cover : ∀ c ∈ ps, ∃ i, c ∈ vs i) :
    Spans q r f := by
  have : Epi (x ≫ q) := sq.symm ▸ pr.epi
  apply spans px py (epi_of_epi x q)
  intro Z g zg
  have h : Kills F ps (x ≫ g) := by
    intro c m
    obtain ⟨i, mem⟩ := cover c m
    rw [← ru i,Category.assoc,←Category.assoc]
    apply zg
    rw [Category.assoc,fu]
    exact vk i c mem
  obtain ⟨k,hk⟩ := pr.factors _ h
  exact ⟨k,by rw [← cancel_epi x,←Category.assoc,sq,hk]⟩

private lemma pull_back {F : T ⥤ A} {ps : List (Cut T)} {e : T}
    {f : F.obj e ⟶ X} (p : IsProjection F ps f) (g : Y ⟶ X) [IsIso g] :
    IsProjection F ps (f ≫ inv g) where
  kills c m := by rw [←Category.assoc,p.kills c m,zero_comp]
  epi := by have := p.epi; infer_instance
  factors h hk := by
    obtain ⟨k,rfl⟩ := p.factors h hk
    exact ⟨g ≫ k, by simp⟩

end

open Rect Backdrop QSlot LegTwist Filter

variable {ι : Type} [Fintype ι]
variable {C : Context} {W : WX C} {i : W.α} {D : Backdrop C}
variable {n m : ℕ} {p q : Packet} {S : Finset ℝ}
variable {d e : W.T}

private structure Port (i : W.α) (D : Backdrop C) (S : Finset ℝ) (n : ℕ) (p : Packet) where
  ps : List (Cut W.T)
  x : W.I
  face : p.face = S
  anchor : W.Anchor i D n p ps x

private abbrev field (W : WX C) := W.XG (.rat _) 1

namespace Port

variable (X : Port i D S n p) (Y : Port i D S m q)
private abbrev slot := Γ (QSlot (field W) X.ps)
private abbrev box (d) := (W.shelf X.ps 1).box d
private abbrev pr : Γ (field W) ⟶ X.slot := Γmap (π _ _)
private abbrev see (hd : W.stamp i d = D.rect) :
    (X.box d).SeesG (.rat _) i (D.baseFloor n p) :=
  X.anchor.baseFloor _ hd
private abbrev drop (h : Spanway n p m q) : X.slot ⟶ Y.slot :=
  Γmap (res _ _ _ (X.anchor.restr Y.anchor _ h 1))

private lemma plumb_eq (hd : W.stamp i d = D.rect) (h : Spanway n p m q) :
    plumb (le_refl D) h = (X.see hd).send (Y.see hd) ((X.drop Y h).app d) :=
  X.anchor.cast_res Y.anchor h hd

private lemma projective (hd : W.stamp i d = D.rect) :
    Projective (X.slot.obj d) := by
  obtain ⟨_,⟨t⟩⟩ := ((X.see hd).sound X.anchor.one).repr
  exact Projective.of_iso t inferInstance

private structure Ample (d e : W.T) : Prop where
  le : d ≤ e
  iso : IsIso (X.slot.map (homOfLE le))
  pr : IsProjection (Γ (field W)) X.ps (X.pr.app e)

private def back (h : X.Ample d e) : (Γ (field W)).obj e ⟶ X.slot.obj d :=
  have := h.iso
  X.pr.app e ≫ inv (X.slot.map (homOfLE h.le))

private lemma project (h : X.Ample d e) :
    IsProjection (Γ (field W)) X.ps (X.back h) :=
  have := h.iso
  pull_back h.pr _

private lemma comm (h : X.Ample d e) (k : Y.Ample d e) (t : Spanway n p m q) :
    X.back h ≫ (X.drop Y t).app d = Y.back k := by
  have := h.iso
  have := k.iso
  rw [← cancel_mono (Y.slot.map (homOfLE k.le)),Category.assoc,
    ← (X.drop Y t).naturality,back,back,Category.assoc,Category.assoc,
    IsIso.inv_hom_id_assoc, IsIso.inv_hom_id,Category.comp_id]
  rw [← NatTrans.comp_app]
  have r : X.pr ≫ X.drop Y t = Y.pr := by rw [pr,drop,←Γmap_comp,π_res]
  rw [r]

private def grown (i : W.α) (S : Finset ℝ) (d : W.T) (b : W.Depth) :=
  d + rectangle (Box.seedPin (Finset.univ.filter fun x => W.k i x ∈ S) b)

private lemma grow (hd : W.stamp i d = D.rect) :
    ∀ᶠ b in atTop, X.Ample d (grown i S d b) := by
  let h := X.anchor
  have td := (W.deck_zero i D (p := p)).mpr hd
  have v := W.valid_singleton h.one 1
  filter_upwards [Box.eventually_corners_pins (x := X.box d) v h.nodes
    (fun _ => h.quiet td (by simp)) (.rat _)] with b g
  obtain ⟨r0,pin,off,c⟩ := g
  have r : grown i S d b = d + rectangle (Box.seedPin h.nodes b) := by
    rw [grown, Anchor.nodes, X.face]
  rw [r]
  exact ⟨le_add_of_nonneg_right (map_nonneg _ r0),
    h.canopy_iso 1 _ r0 (fun y => pin y i) off rfl _,
    (W.loose_rat.regular v h.forest_canopy).isProjection c⟩

private lemma lower_spans (hd : W.stamp i d = D.rect)
    {w : ι → Packet}
    (U : ∀ j, Port i D S n (w j))
    (V : ∀ j, Port i D S m (w j))
    (h : Spanway n p m q)
    (t : ∀ j, Spanway n (w j) n p)
    (cover : ∀ c ∈ Y.ps, ∃ j, c ∈ (V j).ps) :
    Spans ((X.drop Y h).app d) (fun j => ((U j).drop X (t j)).app d)
      (fun j => ((U j).drop (V j) (.lower _ h.le)).app d) := by
  obtain ⟨b,⟨x,y⟩,u,v⟩ := (((X.grow hd).and (Y.grow hd)).and
    ((eventually_all.mpr (fun j => (U j).grow hd)).and
     (eventually_all.mpr (fun j => (V j).grow hd)))).exists
  exact spans_projection (X.projective hd) (Y.projective hd)
    (fun j => (U j).back (u j)) (fun j => (V j).back (v j))
    (X.project x).epi (Y.project y) (X.comm Y x y h)
    (fun j => (U j).comm X (u j) x _) (fun j => (U j).comm (V j) (u j) (v j) _)
    (fun j => ((V j).project (v j)).kills) cover

private def pushAdd (hd : W.stamp i d = D.rect) :
    (X.slot.obj d ⟶ X.slot.obj d) →+ (D.ground n p ⟶ D.ground n p) where
  toFun := (X.see hd).send (X.see hd)
  map_zero' := Box.SeesG.send_zero ..
  map_add' _ _ := by simp only [Box.SeesG.send, Functor.map_add, RepBy.send_add]

include X in
private lemma down (hd : W.stamp i d = D.rect) {w : ι → Packet}
    (U : ∀ j, Port i D S n (w j))
    (V : ∀ j, Port i D S m (w j))
    (h : Spanway n p m q) (t : ∀ j, Spanway n (w j) n p)
    (cover : ∀ c ∈ Y.ps, ∃ j, c ∈ (V j).ps) :
    ∃ σ : D.ground m q ⟶ D.ground n p, ∃ τ : ∀ j, D.ground n p ⟶ D.ground n (w j),
      σ.over ((Glass.rat _).live (W.support i)) ∧
      (∀ j, (τ j).over ((Glass.rat _).live (W.support i))) ∧
      plumb (le_refl D) h ≫ σ + ∑ j, τ j ≫ plumb (le_refl D) (t j) = 𝟙 _ ∧
      ∀ j, τ j ≫ plumb (le_refl D) (.lower _ h.le) = 0 := by
  obtain ⟨σ,τ,r,z⟩ := X.lower_spans Y hd U V h t cover
  refine ⟨(Y.see hd).send (X.see hd) σ, fun j => (X.see hd).send ((U j).see hd) (τ j),
    Box.SeesG.send_over _ _ _, fun _ => Box.SeesG.send_over _ _ _, ?_, ?_⟩
  · have g := congrArg (X.pushAdd hd) r
    rw [map_add,map_sum] at g
    rw [X.plumb_eq Y hd, ← Box.SeesG.send_comp]
    refine Eq.trans ?_ (g.trans (X.see hd).send_id)
    refine congrArg₂ _ rfl (Finset.sum_congr rfl fun j _ => ?_)
    rw [(U j).plumb_eq X hd, ← Box.SeesG.send_comp]
    rfl
  · intro j
    rw [(U j).plumb_eq (V j) hd, ← Box.SeesG.send_comp,z,Box.SeesG.send_zero]

private lemma exists_port (here : W.Covers (D.foot S) i)
    (n : ℕ) (p : Packet) (e : p.face = S) :
    Nonempty (Port i D S n p) := by
  subst S
  obtain ⟨ps,x,h⟩ := here.anchor n
  exact ⟨ps,x,rfl,h⟩


private lemma cover {A : Plate} (Y : Port i D S m (.cell A))
    {s : A.face → Scene} (root : ∀ j, (s j).root = j)
    (V : ∀ j, Port i D S m (.step (s j) (A.slab (s j).root))) :
    ∀ c ∈ Y.ps, ∃ j, c ∈ (V j).ps := by
  intro c mc
  have h : (W.stamp i).cut c ∈ (Packet.cell A).cuts m := by
    rw [← Y.anchor.cuts]
    exact Multiset.mem_coe.mpr (List.mem_map.mpr ⟨_,mc,rfl⟩)
  obtain ⟨x,hx,e⟩ := Multiset.mem_map.mp h
  let j : A.face := ⟨x,hx⟩
  have r : (s j).root = x := root j
  exact ⟨j,(V j).anchor.cut_mem (by rw [← e, Packet.step_cuts,r]; exact Multiset.mem_cons_self ..)⟩

end Port

variable (D)

public theorem plumb_kernel {n m : ℕ} (le : m ≤ n)
    (A : Plate) (ha : Here C A.face)
    (s : A.face → Scene)
    (th : ∀ i, Thick n (s i) A)
    (root : ∀ i, (s i).root = i) :
    ∃ (σ : D.ground m (.cell A) ⟶ D.ground n (.cell A))
      (τ : ∀ i, D.ground n (.cell A) ⟶ D.ground n (.step (s i) (A.slab (s i).root))),
      σ.over (C.inBlockQ (D.foot A.face)) ∧
      (∀ i, (τ i).over (C.inBlockQ (D.foot A.face))) ∧
      plumb (le_refl D) (.lower _ le) ≫ σ +
        ∑ i, τ i ≫ plumb (le_refl D) (.showCell (th i)) = 𝟙 _ ∧
      (∀ i, τ i ≫ plumb (le_refl D) (.lower _ le) = 0) := by
  obtain ⟨W',i',here,r⟩ := (D.foot_block (.cell A) ha).exists_exact
  change W'.Covers (D.foot A.face) i' at here
  change W'.support i' = C.model.spread (D.foot A.face) at r
  obtain ⟨X⟩ := Port.exists_port here n (.cell A) rfl
  obtain ⟨Y⟩ := Port.exists_port here m (.cell A) rfl
  let pick (k) (j) := (Port.exists_port here k
    (.step (s j) (A.slab (s j).root)) (th j).face).some
  rw [Context.inBlockQ, ← r]
  exact X.down Y X.anchor.base_stamp (pick n) (pick m)
    (.lower _ le) (fun j => .showCell (th j)) (Y.cover root _)

end WX.Causeway
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
