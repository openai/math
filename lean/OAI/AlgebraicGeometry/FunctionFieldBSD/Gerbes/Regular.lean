module
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.Open
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.Germ

/-!
# Local regularity of vectors

`A.RegAt x s` means horizontal near x. Can choose or check Zariski locally,
use for germs.

Also `A.IsFrameAt x F` for a global raw invertible matrix whose columns
are regular at x.

-/

@[expose] public section
noncomputable section
open CategoryTheory OAI.NumberTheory.Transcendence

namespace AlgebraicGeometry.Scheme
open Function Matrix Filter Topology

namespace TB

variable {X Y : Scheme.{0}} {i j : Type}
  [Fintype i] [DecidableEq i] [Fintype j] [DecidableEq j]

def RegAt (A : X.TB i) (x : X) (s : i → X.R0) : Prop :=
  ∀ᶠ p in geomNear x,
    p.r1 ∘ (X.v1 ∘ s) = p.r1 ∘ (A.mat *ᵥ (X.v0 ∘ s))

def RegOn (A : X.TB i) (W : Set X) (s : i → X.R0) : Prop :=
  ∀ x ∈ W, A.RegAt x s

variable {A : X.TB i} {B : X.TB j} {x : X} {s t : i → X.R0} {U : X.Opens} {W : Set X}

lemma RegAt.eval {p : X.GeomPt} (h : A.RegAt p.center s) :
    p.r1 ∘ (X.v1 ∘ s) = p.r1 ∘ (A.mat *ᵥ (X.v0 ∘ s)) := by
  obtain ⟨_,hp,h⟩ := eventually_geomNear.mp h
  exact h p hp

lemma RegAt.agree {p : X.GeomPt} (hs : A.RegAt p.center s)
    (ht : A.RegAt p.center t) (e : p.r0 ∘ s = p.r0 ∘ t) :
    ∀ᶠ q in geomNear p.center, q.r0 ∘ s = q.r0 ∘ t := by
  have h : p.r1 ∘ (X.v1 ∘ s) = p.r1 ∘ (X.v1 ∘ t) := by
    rw [hs.eval, ht.eval, rmap_mulVec, rmap_mulVec,
      vmap_sq (eval_v0 p), vmap_sq (eval_v0 p), e]
  simp only [funext_iff, eventually_all, Function.comp_apply]
  exact fun a ↦ (eval_v1_eq_iff p).mp (congrFun h a)

lemma Reg.regAt (h : A.Reg s) (x : X) : A.RegAt x s :=
  .of_forall fun _ ↦ by rw [h.eq]

lemma regOn_univ : A.RegOn Set.univ s ↔ A.Reg s :=
  ⟨fun h ↦ R1.vec_ext fun _ ↦ (h _ trivial).eval, fun h x _ ↦ h.regAt x⟩

lemma regOn_iff (hW : IsOpen W) :
    A.RegOn W s ↔ ∀ p : X.GeomPt, p.center ∈ W →
      p.r1 ∘ (X.v1 ∘ s) = p.r1 ∘ (A.mat *ᵥ (X.v0 ∘ s)) :=
  ⟨fun h _ hp ↦ (h _ hp).eval,
    fun h _ hx ↦ eventually_geomNear.mpr ⟨⟨W,hW⟩,hx,h⟩⟩

lemma reg_pull_etale (f : Y ⟶ X) [Etale f] :
    (A.pull f).Reg (f.r0 ∘ s) ↔ A.RegOn (Set.range f) s := by
  rw [regOn_iff f.isOpenMap.isOpen_range, ← R1.pull_vec_eq_iff, rmap_mulVec,
    vmap_sq f.r1_v1, vmap_sq f.r1_v0]
  rfl

lemma regOn_iff_reg :
    A.RegOn U s ↔ (A.pull U.ι).Reg (U.ι.r0 ∘ s) := by
  rw [reg_pull_etale, U.range_ι]

lemma RegAt.open (h : A.RegAt x s) : ∃ U : X.Opens, x ∈ U ∧ A.RegOn U s := by
  obtain ⟨U,hx,h⟩ := eventually_geomNear.mp h
  exact ⟨U,hx,(regOn_iff U.isOpen).mpr h⟩

lemma RegAt.eventually (h : A.RegAt x s) : ∀ᶠ y in 𝓝 x, A.RegAt y s := by
  obtain ⟨U,hx,h⟩ := h.open
  exact eventually_of_mem (U.isOpen.mem_nhds hx) fun _ ↦ h _

lemma RegOn.mono (h : A.RegOn W s) {W'} (k : W' ⊆ W) : A.RegOn W' s :=
  fun _ hx ↦ h _ (k hx)

end TB

variable {X : Scheme.{0}}

/-- Filter of increasingly small open neighborhoods of x. -/
def smallOpens (x : X) : Filter X.Opens where
  sets := {s | ∃ U : X.Opens, x ∈ U ∧ ∀ V : X.Opens, x ∈ V → V ≤ U → V ∈ s}
  univ_sets := ⟨⊤, trivial, fun _ _ _ ↦ trivial⟩
  sets_of_superset := fun ⟨U,hx,h⟩ k ↦ ⟨U,hx,fun V a b ↦ k (h V a b)⟩
  inter_sets := fun ⟨U,hx,h⟩ ⟨V,hx',k⟩ ↦
    ⟨U ⊓ V,⟨hx,hx'⟩,fun W a b ↦
      ⟨h W a (b.trans inf_le_left), k W a (b.trans inf_le_right)⟩⟩

instance smallOpens_neBot (x : X) : (smallOpens x).NeBot :=
  Filter.neBot_iff.mpr fun e ↦
    let ⟨U,hx,h⟩ := show ∀ᶠ _ in smallOpens x, False by rw [e]; simp
    h U hx le_rfl

lemma smallOpens_mem (x : X) : ∀ᶠ U in smallOpens x, x ∈ U :=
  ⟨⊤,trivial,fun _ h _ ↦ h⟩

lemma smallOpens_le {x : X} {U : X.Opens} (h : x ∈ U) : ∀ᶠ V in smallOpens x, V ≤ U :=
  ⟨U,h,fun _ _ k ↦ k⟩

lemma nhds_small {x : X} {P : X → Prop} (h : ∀ᶠ y in 𝓝 x, P y) :
    ∀ᶠ U in smallOpens x, ∀ y ∈ U, P y := by
  obtain ⟨U,hP,hU,hx⟩ := mem_nhds_iff.mp h
  exact ⟨⟨U,hU⟩,hx,fun _ _ k _ hy ↦ hP (k hy)⟩

lemma geomNear_iff_small {x : X} {P : X.GeomPt → Prop} :
    (∀ᶠ p in geomNear x, P p) ↔
      ∀ᶠ U in smallOpens x, ∀ p : X.GeomPt, p.center ∈ U → P p := by
  rw [eventually_geomNear]
  constructor
  · exact fun ⟨U,hx,h⟩ ↦ ⟨U,hx,fun _ _ k p hp ↦ h p (k hp)⟩
  · exact fun h ↦ ((smallOpens_mem x).and h).exists

namespace TB

variable {Y : Scheme.{0}} {i j : Type}
  [Fintype i] [DecidableEq i] [Fintype j] [DecidableEq j]
  {A : X.TB i} {B : X.TB j} {x : X} {s t : i → X.R0} {U : X.Opens}

lemma regAt_iff_small :
    A.RegAt x s ↔ ∀ᶠ U in smallOpens x, (A.pull U.ι).Reg (U.ι.r0 ∘ s) :=
  (geomNear_iff_small.trans (eventually_congr (Eventually.of_forall fun U ↦
    (regOn_iff U.isOpen).symm.trans regOn_iff_reg)))

lemma RegAt.small (h : A.RegAt x s) :
    ∀ᶠ U in smallOpens x, (A.pull U.ι).Reg (U.ι.r0 ∘ s) := regAt_iff_small.mp h

lemma RegAt.congr (h : A.RegAt x s)
    (e : ∀ᶠ p in geomNear x, p.r0 ∘ s = p.r0 ∘ t) :
    A.RegAt x t := by
  apply regAt_iff_small.mpr
  filter_upwards [h.small, geomNear_iff_small.mp e] with U h e
  rwa [← (R0.restrict_vec_eq_iff U _ _).mpr e]

@[simp] lemma regAt_zero (A : X.TB i) (x : X) : A.RegAt x 0 := A.reg_zero.regAt x

lemma RegAt.add (h : A.RegAt x s) (k : A.RegAt x t) : A.RegAt x (s+t) := by
  apply regAt_iff_small.mpr
  filter_upwards [h.small,k.small] with U h k
  rw [vmap_add]
  exact h.add k

lemma RegAt.neg (h : A.RegAt x s) : A.RegAt x (-s) := by
  apply regAt_iff_small.mpr
  filter_upwards [h.small] with U h
  rw [vmap_neg]
  exact h.neg

lemma Hom.regAt {F} (h : A.Hom B F) (hs : A.RegAt x s) : B.RegAt x (F *ᵥ s) := by
  apply regAt_iff_small.mpr
  filter_upwards [hs.small] with U hs
  rw [rmap_mulVec]
  exact (h.pull U.ι).mulVec hs

lemma v_restrict_rawR0 (U : X.Opens) (a : X.Raw) :
    U.toScheme.v1 (U.ι.r0 (X.rawR0 a)) = U.toScheme.v0 (U.ι.r0 (X.rawR0 a)) ↔
      X.RegOn U a := by
  rw [Scheme.Hom.r0_rawR0, v_rawR0, Scheme.Hom.regOn_rawMap_iff, Set.image_univ, U.range_ι]

lemma RegAt.smul (h : A.RegAt x s) {a} (ha : X.RegAt x a) : A.RegAt x (X.rawR0 a • s) := by
  apply regAt_iff_small.mpr
  filter_upwards [h.small,nhds_small ha.eventually] with U h ha
  rw [vmap_smul]
  exact h.smul_reg ((v_restrict_rawR0 U _).mpr ha)

lemma RegAt.sum {k : Type*} {u : Finset k} {v : k → i → X.R0}
    (h : ∀ a ∈ u, A.RegAt x (v a)) :
    A.RegAt x (∑ a ∈ u, v a) :=
  Finset.sum_induction _ (A.RegAt x) (fun _ _ ↦ add) (regAt_zero ..) h

lemma regOn_one_raw (U : X.Opens) (a : i → X.Raw) :
    (1 : X.TB i).RegOn U (X.rawR0 ∘ a) ↔ ∀ b, X.RegOn U (a b) := by
  rw [regOn_iff_reg, pull_one, reg_one]
  exact forall_congr' fun _ ↦ v_restrict_rawR0 ..

lemma regAt_one_raw (a : i → X.Raw) :
    (1 : X.TB i).RegAt x (X.rawR0 ∘ a) ↔ ∀ b, X.RegAt x (a b) := by
  constructor
  · intro h b
    obtain ⟨U,hx,h⟩ := h.open
    exact (regOn_one_raw U a).mp h b x hx
  · intro h
    apply regAt_iff_small.mpr
    filter_upwards [nhds_small (eventually_all.mpr fun b ↦ (h b).eventually)] with U h
    exact regOn_iff_reg.mp ((regOn_one_raw U _).mpr (fun b y hy ↦ h y hy b))

lemma regAt_one_exists (h : (1 : X.TB i).RegAt x s) :
    ∃ a : i → X.Raw, (∀ b, X.RegAt x (a b)) ∧
      ∀ᶠ p in geomNear x, p.r0 ∘ s = p.ofOs ∘ (fun b ↦ a b p.center) := by
  obtain ⟨U,hx,hU⟩ := h.open
  rw [regOn_iff_reg,pull_one,reg_one] at hU
  have h' (b : i) : ∃ a : X.Raw, U.ι.r0 (s b) = U.ι.r0 (X.rawR0 a) := by
    obtain ⟨c,_,hc⟩ := v_eq_raw_iff.mp (hU b)
    obtain ⟨a,rfl⟩ := U.ι.rawMap_surjective c
    exact ⟨a,by rw [Scheme.Hom.r0_rawR0]; exact hc.symm⟩
  choose a ha using h'
  have e : ∀ᶠ p in geomNear x, p.r0 ∘ s = p.r0 ∘ (X.rawR0 ∘ a) :=
    eventually_geomNear.mpr ⟨U,hx,(R0.restrict_vec_eq_iff U _ _).mp (funext ha)⟩
  refine ⟨a, (regAt_one_raw _).mp (h.congr e), e.mono (fun p e ↦ ?_)⟩
  exact e.trans (funext fun _ ↦ eval_rawR0 ..)

lemma RegAt.pull (f : Y ⟶ X) {y : Y} (h : A.RegAt (f y) s) :
    (A.pull f).RegAt y (f.r0 ∘ s) := by
  obtain ⟨U,hy,hU⟩ := h.open
  have k := (regOn_iff_reg.mp hU).pull (f ∣_ U)
  rw [← pull_comp, ← vmap_comp, ← Scheme.Hom.r0_comp, morphismRestrict_ι,
    Scheme.Hom.r0_comp, vmap_comp, pull_comp] at k
  exact regOn_iff_reg.mpr k y hy

/-- A global raw frame, regular at x. -/
structure IsFrameAt (A : X.TB i) (x : X) (F : Matrix i i X.R0) : Prop where
  equiv : F.IsEquiv
  reg (a : i) : A.RegAt x (F.col a)

namespace IsFrameAt

variable {F : Matrix i i X.R0}

lemma eventually (h : A.IsFrameAt x F) :
    ∀ᶠ y in 𝓝 x, A.IsFrameAt y F := by
  filter_upwards [eventually_all.mpr fun a ↦ (h.reg a).eventually] with y k using ⟨h.equiv,k⟩

lemma small (h : A.IsFrameAt x F) :
    ∀ᶠ U in smallOpens x, (A.pull U.ι).Frame (F.map U.ι.r0) := by
  filter_upwards [eventually_all.mpr fun a ↦ (h.reg a).small] with U k
  exact ⟨hom_from_one_col.mpr k,h.equiv.map _⟩

lemma regAt_mulVec (h : A.IsFrameAt x F) :
    A.RegAt x (F *ᵥ s) ↔ (1 : X.TB i).RegAt x s := by
  rw [regAt_iff_small, regAt_iff_small]
  apply eventually_congr
  filter_upwards [h.small] with U h
  rw [rmap_mulVec, h.reg_mulVec_iff, pull_one]

lemma exists_coeff (h : A.IsFrameAt x F) (hs : A.RegAt x s) :
    ∃ a : i → X.Raw, (∀ b, X.RegAt x (a b)) ∧
      ∀ᶠ p in geomNear x, p.r0 ∘ s =
        F.map p.r0 *ᵥ (p.ofOs ∘ (fun b ↦ a b p.center)) := by
  obtain ⟨t,rfl⟩ := h.equiv.surjective s
  obtain ⟨a,ha,e⟩ := regAt_one_exists (h.regAt_mulVec.mp hs)
  refine ⟨a,ha,?_⟩
  filter_upwards [e] with p e
  rw [rmap_mulVec,e]

lemma pull (f : Y ⟶ X) {y : Y} (h : A.IsFrameAt (f y) F) :
    (A.pull f).IsFrameAt y (F.map f.r0) :=
  ⟨h.equiv.map _,fun a ↦ (h.reg a).pull f⟩

end IsFrameAt

lemma neutral_of_isFrameAt (h : ∀ x, ∃ F, A.IsFrameAt x F) : A.Neutral := by
  apply neutral_etale
  apply EtLocally.opens
  intro x
  obtain ⟨F,hF⟩ := h x
  obtain ⟨U,hx,k⟩ := ((smallOpens_mem x).and hF.small).exists
  exact ⟨U,hx,k.neutral⟩

end TB
end AlgebraicGeometry.Scheme
