module

public import OAI.NumberTheory.Langlands.AG.FrameOrbit
public import OAI.NumberTheory.Langlands.AG.FixedVector
public import OAI.NumberTheory.Langlands.AG.QC.PullComm

/-!
# Norming sections along frame covers
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.AG

open Set Function Filter _root_.CategoryTheory Space QC

variable {k : Type} [Field k] {X Y : Space k} {G : GD X} {H : GD Y}

variable {Z : Space k} {Γ : Type} [Group Γ] {A : CommAlgCat.{0} k}

namespace QC.Sec

variable {M : QC X} {f : Y ⟶ X}

def evalOver (s : ((QC.pull f).obj M).Sec) (y : Y A) {x} (e : f.app y = x) : M.obj x :=
  M.move e (s.eval y)

lemma evalOver_congr (s : ((QC.pull f).obj M).Sec) {y z : Y A} {x}
    {e : f.app y = x} {e' : f.app z = x} (h : y = z) :
    s.evalOver y e = s.evalOver z e' := by cases h; rfl

def along (M : QC X) (g : Z ⟶ Y) {a : Z ⟶ X} (h : g ≫ f = a) :
    ((QC.pull f).obj M).Sec →ₗ[k] ((QC.pull a).obj M).Sec :=
  (Sec.mapL ((pullCongr h).hom.app M)).comp (Sec.pullL g _)

lemma eval_along (s : ((QC.pull f).obj M).Sec) (g : Z ⟶ Y) {a : Z ⟶ X} (h : g ≫ f = a)
    (z : Z A) :
    (along M g h s).eval z = s.evalOver (g.app z) (congrArg (·.app z) h) :=
  pullCongr_hom_app h M z (s.eval _)

lemma evalOver_along (s : ((QC.pull f).obj M).Sec) (g : Z ⟶ Y) {a : Z ⟶ X} (h : g ≫ f = a)
    (z : Z A) {x} (e : a.app z = x) :
    evalOver (along M g h s) z e =
      s.evalOver (g.app z) ((show a.app z = x from e) ▸ congrArg (·.app z) h) := by
  cases e; exact eval_along ..

end QC.Sec

lemma EQC.act_move (M : EQC G) {x y x' y' : X A} (e : x = x') (e' : y = y')
    {a} (h : G.Edge a x y) (h' : G.Edge a x' y') (v : M.val.obj x) :
    M.act h' (M.val.move e v) = M.val.move e' (M.act h v) := by
  subst x' y'; rfl

private lemma EQC.inv_lin_add {M : EQC G} {s t : M.val.Sec} (hs : M.Inv s) (ht : M.Inv t) :
    M.Inv (s+t) := by
  intro _ _ _ _ e
  rw [Sec.eval_add, Sec.eval_add, map_add, hs e, ht e]

private lemma EQC.inv_lin_smul {M : EQC G} {s : M.val.Sec} (hs : M.Inv s) (r : k) :
    M.Inv (r • s) := by
  intro _ _ _ _ e
  rw [Sec.eval_smul, Sec.eval_smul, map_smul, hs e]

namespace GD.FrameCover

variable {f : Y ⟶ X} (P : G.FrameCover f Γ) (L : ELine G)

lemma over (g : Γ) : P.right g ≫ f = f := by
  ext A y; exact (P.equivariant g).over y

/-- Use nonequivariant type for action API. -/
abbrev SpaceOf (f : Y ⟶ X) (L : ELine G) := ((pull f).obj L.sheaf.val).Sec

def rep : Γ →* Module.End k (SpaceOf f L) where
  toFun g := Sec.along L.sheaf.val _ (P.over g)
  map_one' := by
    refine LinearMap.ext fun s => Sec.ext fun A y => ?_
    change (Sec.along _ _ _ s).eval y = s.evalOver y rfl
    rw [Sec.eval_along]; exact s.evalOver_congr (by rw [P.one]; rfl)
  map_mul' g h := by
    refine LinearMap.ext fun s => Sec.ext fun A y => ?_
    rw [Sec.eval_along, Module.End.mul_apply, Sec.eval_along, Sec.evalOver_along]
    exact s.evalOver_congr (by rw [P.mul]; rfl)

lemma rep_fg [ChartDimAPI k] (s : SpaceOf f L) :
    (orbitSpan (P.rep L) s).FG := by
  obtain ⟨T, ht, a, e, h⟩ := P.family
  refine OrbitAux.family_fg (L := L.val.pull f) _ ht (Sec.along L.sheaf.val a e s) ?_ P.charted
  intro g
  obtain ⟨t, he⟩ := h g
  refine ⟨t, fun A y => ?_⟩
  change (Sec.along _ _ (P.over g) s).eval y =
    (Sec.along L.sheaf.val a e s).eval (y, _)
  erw [Sec.eval_along, Sec.eval_along]
  exact s.evalOver_congr (he _ _)

def Good (U : Set X.Pt) (s : SpaceOf f L) : Prop :=
  (L.pull P.action.map).sheaf.Inv s ∧ s.nonvanishing ⊆ ptMap f ⁻¹' U

lemma good_rep {U} {s : SpaceOf f L} (hs : P.Good L U s) (g : Γ) :
    P.Good L U (P.rep L g s) := by
  let F := P.action.map
  constructor
  · intro A x y a h
    let D := (P.equivariant g).map
    have hx := h.push D
    change L.sheaf.act (h.push F) ((Sec.along _ _ (P.over g) s).eval x) =
      (Sec.along L.sheaf.val _ (P.over g) s).eval y
    rw [Sec.eval_along, Sec.eval_along]
    unfold Sec.evalOver
    exact (L.sheaf.act_move _ _ (hx.push F) _ _).trans (congrArg _ (hs.1 hx))
  · intro y hy
    suffices ptMap (P.right g) y ∈ s.nonvanishing by
      have := mem_preimage.mp (hs.2 this)
      rwa [← ptMap_comp, P.over] at this
    induction y using Pt.inductionField with | point _ y =>
      rw [Sec.nonvanishing_field] at hy
      rw [ptMap_point, Sec.nonvanishing_field]
      intro hz
      apply hy
      exact (Sec.eval_along s _ (P.over g) y).trans
        ((congrArg (L.sheaf.val.move _) hz).trans (L.sheaf.val.move_zero _))

lemma good_span {U} {s : SpaceOf f L} (hs : P.Good L U s) {t}
    (ht : t ∈ orbitSpan (P.rep L) s) : P.Good L U t := by
  induction ht using Submodule.span_induction with
  | mem _ ht =>
    obtain ⟨g, rfl⟩ := ht
    exact P.good_rep L hs g
  | zero =>
    exact ⟨fun _ _ _ _ e => map_zero ((L.pull _).sheaf.act e), by
      rw [Sec.nonvanishing_zero]; exact empty_subset _⟩
  | add _ _ _ _ h₁ h₂ =>
    exact ⟨EQC.inv_lin_add h₁.1 h₂.1,
      (Sec.nonvanishing_add_subset ..).trans (union_subset h₁.2 h₂.2)⟩
  | smul r t _ h =>
    constructor
    · exact EQC.inv_lin_smul h.1 r
    · intro p hp
      apply h.2
      induction p using Pt.inductionField with | point _ y =>
        rw [Sec.nonvanishing_field] at hp ⊢
        exact fun he => hp (by rw [Sec.eval_smul, he, smul_zero])

lemma product {U : Set X.Pt} {S : Finset (SpaceOf f L)} (hn : S.Nonempty)
    {y : Y.Pt} (hs : ∀ s ∈ S, P.Good L U s ∧ y ∈ s.nonvanishing) :
    ∃ M : ELine G, M.cls = S.card • L.cls ∧
      ∃ t : SpaceOf f M, P.Good M U t ∧ y ∈ t.nonvanishing ∧
        ∀ (x : X (baseAlg k)) (d : L.val.Frame x), ∃ j : M.val.Frame x,
          ∀ z (e : f.app z = x),
            j.coeff (t.evalOver z e) = ∏ s ∈ S, d.coeff (s.evalOver z e) := by
  induction hn using Finset.Nonempty.cons_induction with
  | singleton s =>
    obtain ⟨hg, hy⟩ := hs s (Finset.mem_singleton_self _)
    exact ⟨L, by simp, s, hg, hy, fun x d => ⟨d, by simp⟩⟩
  | cons s S _ _ ih =>
    obtain ⟨hg, hy⟩ := hs s (by simp)
    obtain ⟨M, e, t, ht, hyt, eq⟩ := ih (fun s h => hs s (by simp [h]))
    let w : SpaceOf f (L.mul M) := s.tensor t
    have nv : w.nonvanishing = s.nonvanishing ∩ t.nonvanishing :=
      s.nonvanishing_tensor t (M.isLine.isBundle.pull f)
    refine ⟨L.mul M, by rw [ELine.cls_mul, e, Finset.card_cons, succ_nsmul, add_comm],
      w, ⟨inv_mul_pull P.action.map L M hg.1 ht.1, nv.subset.trans
        (inter_subset_left.trans hg.2)⟩, nv.symm.subset ⟨hy, hyt⟩, fun x d => ?_⟩
    obtain ⟨j, hj⟩ := eq x d
    refine ⟨d.mul j, fun z e => ?_⟩
    rw [Finset.prod_cons, ← hj]
    cases e
    exact d.coeff_mul j (s.eval z) (t.eval z)

lemma fiber_product {w : SpaceOf f L} (hw : (range (P.rep L · w)).Finite)
    (x : X (baseAlg k)) (d : L.val.Frame x)
    (a b : Y (baseAlg k)) (ha : f.app a = x) (hb : f.app b = x) :
    ∏ s ∈ hw.toFinset, d.coeff (s.evalOver a ha) =
      ∏ s ∈ hw.toFinset, d.coeff (s.evalOver b hb) := by
  obtain ⟨g, eg⟩ := P.transitive b a (hb.trans ha.symm)
  have mem (g : Γ) (s) (hs : s ∈ hw.toFinset) : P.rep L g s ∈ hw.toFinset := by
    obtain ⟨h, rfl⟩ := hw.mem_toFinset.mp hs
    exact hw.mem_toFinset.mpr ⟨g*h, by simp only [map_mul, Module.End.mul_apply]⟩
  have inv (g : Γ) (s) : P.rep L g⁻¹ (P.rep L g s) = s := by
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
  refine Finset.prod_nbij _ (mem g) ((show LeftInverse _ _ from inv g).injective.injOn) ?_ ?_
  · intro s hs
    exact ⟨_, mem _ _ hs, by simpa only [inv_inv] using inv g⁻¹ s⟩
  · intro s _
    apply congrArg d.coeff
    exact (s.evalOver_congr eg.symm).trans (Sec.evalOver_along s _ (P.over g) b hb).symm

lemma orbit_product [ChartDimAPI k] [IsAlgClosed k]
    (p : ℕ) [Fact p.Prime] [CharP k p] (hp : VirtuallyP p Γ)
    {U : Set X.Pt} {s : SpaceOf f L} (hs : P.Good L U s) (hn : s ≠ 0) :
    ∃ M : ELine G, (∃ n : ℕ, 0 < n ∧ M.cls = n • L.cls) ∧ ∃ t : SpaceOf f M,
      P.Good M U t ∧ t.nonvanishing.Nonempty ∧
      ∀ a b : Y (baseAlg k), ∀ e : f.app a = f.app b,
        M.sheaf.val.move e (t.eval a) = t.eval b := by
  obtain ⟨N, hN, _, ht⟩ := hp
  obtain ⟨v, _, hv, choose⟩ := fixed_then_avoid (P.rep L) p N hN ht hn (P.rep_fg L s)
  have nv : v.nonvanishing.Nonempty := by
    by_contra he
    refine hv (v.zero_of_dense_zero (L.isLine.isBundle.pull f) P.charted.reduced ?_)
    rw [v.zeroSet_eq, not_nonempty_iff_eq_empty.mp he, compl_empty]
    exact dense_univ
  obtain ⟨y, hy⟩ := P.charted.ground_point_in (v.isOpen_nonvanishing (L.isLine.isBundle.pull f)) nv
  obtain ⟨w, hwm, hw, hw'⟩ := choose (LinearMap.ker (Sec.evalL _ y)) (by
    exact fun h => ((v.nonvanishing_field y).mp hy) (LinearMap.mem_ker.mp h))
  have ne : hw.toFinset.Nonempty := ⟨_, hw.mem_toFinset.mpr (mem_range_self (1:Γ))⟩
  obtain ⟨M, hM, t, htg, hy, eq⟩ := P.product (U := U) (y := point y ⊥) L ne (by
    intro z hz
    obtain ⟨g, rfl⟩ := hw.mem_toFinset.mp hz
    exact ⟨P.good_rep L (P.good_span L hs hwm) g,
      (Sec.nonvanishing_field _ y).mpr (fun h => hw' g (LinearMap.mem_ker.mpr h))⟩)
  refine ⟨M, ⟨_, Finset.card_pos.mpr ne, hM⟩, t, htg, ⟨_, hy⟩, fun a b e => ?_⟩
  obtain ⟨d⟩ := Line.Frame.nonempty L.val (f.app b)
  obtain ⟨j, hj⟩ := eq _ d
  exact j.coeff_injective ((hj a e).trans
    ((P.fiber_product L hw _ d a b e rfl).trans (hj b rfl).symm))

lemma norm [ChartDimAPI k] [IsAlgClosed k]
    (p : ℕ) [Fact p.Prime] [CharP k p] (hp : VirtuallyP p Γ) (hb : G.TileBase)
    {U : Set X.Pt} {s : SpaceOf f L} (hs : P.Good L U s) (hn : s ≠ 0) :
    ∃ W, W.Nonempty ∧ (EPicR.cls L).Shade W ∧ W ⊆ U := by
  obtain ⟨M, ⟨n, hpos, hM⟩, t, htg, ne, eq⟩ := P.orbit_product L p hp hs hn
  have hc := P.charted.pb P.charted hb.obj f f
  obtain ⟨u, eu⟩ := P.cover.glue_reduced hc.reduced M.isLine.isBundle t (by
    intro W ho hn
    obtain ⟨x, hx⟩ := hc.ground_point_in ho hn
    exact ⟨_, x, ⊥, hx, eq ..⟩)
  subst t
  refine ⟨_, ne.image (ptMap f), EPicR.shade_of.mpr ⟨n, hpos, ?_⟩, image_subset_iff.mpr htg.2⟩
  rw [← hM]
  exact M.cut_supported P.action.cart hb.arr htg.1 rfl (fun _ _ => P.cover.pt _)

end GD.FrameCover
end OAI.NumberTheory.Langlands.AG
