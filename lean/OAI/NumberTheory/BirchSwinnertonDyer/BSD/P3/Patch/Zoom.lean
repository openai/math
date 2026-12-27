module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.Reindex
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.CompSlot

/-!
# Restricting total spaces to an affine family of twists

For example, in the presence of an additional leg multigrading, zooms to
individual leg degrees. Compatible with adic completion in a non-leg
direction, and tower actions there.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.SharedCat _root_.CategoryTheory CategoryTheory CategoryTheory.Limits Function
open scoped BSD.SharedCat.Cut

namespace BSD.P3.Patch

universe u v w z
open Space
variable {C : Type} [Preorder C]
variable {T : Type} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {I : Type}
variable {U : Type} [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
variable {D : Type*} [Category* D]
variable (F G : U ⥤ C ⥤ D)
variable (r : D ⥤ AddCommGrpCat.{u})
variable (τ : TMap T U)

/-- Zoom to a family of twists. -/
def zoom : test F r →+ test (τ.functor ⋙ F) r where
  toFun x := testPack _ _ fun t i => testRead F r (τ t) i x
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] theorem testRead_zoom (t i x) :
    testRead _ _ t i (zoom F r τ x) = testRead F r (τ t) i x := rfl

theorem zoom_shift (a x) :
    zoom F r τ ((test F r).shift (τ.cut a) x) =
      (test (τ.functor ⋙ F) r).shift a (zoom F r τ x) := by
  apply test_ext_add a.val
  intro t i
  have h : τ t + τ.cut a = τ (t + a) := (τ.add ..).symm
  rw [testRead_zoom, testRead_shift _ _ h, testRead_shift _ _ rfl, testRead_zoom]
  rfl


variable {F G}
theorem zoom_map (σ : TMap T U) {e d} (f : Sat F G e)
    (g : Sat (τ.functor ⋙ F) (σ.functor ⋙ G) d)
    (he : ∀ t, τ t + e = σ (t+d))
    (hg : ∀ t, g.app t (t+d) le_rfl = f.app _ _ (he t).le) (x) :
    zoom G r σ (testMap f r x) = testMap g r (zoom F r τ x) := by
  apply test_ext_add d
  intro t i
  rw [testRead_zoom, testRead_map _ _ (he t), testRead_map _ _ rfl, testRead_zoom, hg]
  rfl

theorem zoom_nat (f : F ⟶ G) (x) :
    zoom G r τ (testNat f r x) =
      testNat (CategoryTheory.Functor.whiskerLeft τ.functor f) r (zoom F r τ x) := by
  apply test_ext; intro t i
  rw [testRead_zoom, testRead_nat, testRead_nat, testRead_zoom]
  rfl

variable (F)

/-- Joint zooms are bijective if the twist parameters are. -/
theorem zoom_bijective {L : Type*} (s : L → TMap T U)
    (h : Bijective (fun w : L × T => s w.1 w.2)) :
    Bijective (fun x l => zoom F r (s l) x) := by
  constructor
  · intro x y he
    refine test_ext fun t i => ?_
    obtain ⟨⟨l,a⟩,rfl⟩ := h.2 t
    exact congrArg (testRead _ _ a i) (congrFun he l)
  · intro y
    let P (t : U) := ∀ i, r.obj ((F.obj t).obj i)
    let y' : ∀ w : L × T, P (s w.1 w.2) :=
      fun w i => testRead ((s w.1).functor ⋙ F) r w.2 i (y w.1)
    let e := Equiv.ofBijective _ h
    obtain ⟨x,hx⟩ := (e.piCongrLeft P).symm.surjective y'
    refine ⟨testPack _ _ x, funext fun l => test_ext fun t i => ?_⟩
    exact congrFun (congrFun hx (l,t)) i

variable {a : Cut T} {b : Cut U} (h : τ.cut a = b)

/-- Restriction respects congruence. -/
theorem zoom_congr (h : τ.cut a = b) (n : ℕ) (x y)
    (he : (test F r).π [n • b] x = (test F r).π [n • b] y) :
    (test _ _).π [n • a] (zoom F r τ x) = (test _ _).π [n • a] (zoom F r τ y) := by
  rw [← sub_eq_zero, ← map_sub, π_singleton_eq_zero] at he
  rw [← sub_eq_zero, ← map_sub, ← map_sub, π_singleton_eq_zero]
  obtain ⟨z,hz⟩ := he
  rw [← hz, ← h, ← map_nsmul, zoom_shift]
  exact ⟨_, rfl⟩


private theorem zoom_exists (h : τ.cut a = b) (x) :
    ∃ y, ∀ (n : ℕ) z, (test F r).ev b n x = (test F r).π _ z →
      (test (τ.functor ⋙ F) r).ev a n y = (test _ _).π _ (zoom F r τ z) := by
  choose z hz using fun n => (test F r).surjective_π _ ((test F r).ev b n x)
  refine ⟨(test _ _).compMk _ (fun n => (test _ _).π _ (zoom F r τ (z n))) ?_, ?_⟩
  · intro m n mn
    rw [res_π]
    apply zoom_congr F r τ h
    rw [← res_π (.nsmul b mn), hz, res_ev mn, hz]
  · intro n w hw
    exact zoom_congr F r τ h n _ _ ((hz n).trans hw)

private def zf (h : τ.cut a = b) (x) := (zoom_exists F r τ h x).choose

private theorem ezf (h : τ.cut a = b) (x) (n : ℕ) (z)
    (hz : (test F r).ev b n x = (test F r).π _ z) :
    (test _ _).ev a n (zf F r τ h x) = (test _ _).π _ (zoom F r τ z) :=
  (zoom_exists F r τ h x).choose_spec n z hz


/-- Restriction on completion. -/
@[no_expose] def zoomComp (h : τ.cut a = b) :
    (test F r).compAt b →+ (test (τ.functor ⋙ F) r).compAt a where
  toFun := zf F r τ h
  map_zero' := comp_ext fun n => by rw [ezf _ _ _ _ _ _ 0 (by simp)]; simp
  map_add' x y := comp_ext fun n => by
    obtain ⟨z,hz⟩ := (test F r).surjective_π _ ((test F r).ev b n x)
    obtain ⟨w,hw⟩ := (test F r).surjective_π _ ((test F r).ev b n y)
    rw [ezf _ _ _ _ _ _ (z+w) (by rw [map_add, map_add, hz, hw]), map_add, map_add, map_add,
      ezf _ _ _ _ _ _ _ hz.symm, ezf _ _ _ _ _ _ _ hw.symm]

theorem ev_zoomComp (x) (n : ℕ) (z)
    (hz : (test F r).ev b n x = (test F r).π _ z) :
    (test _ _).ev a n (zoomComp F r τ h x) = (test _ _).π _ (zoom F r τ z) :=
  ezf F r τ h x n z hz

theorem zoomComp_toComp (x) :
    zoomComp F r τ h ((test F r).toComp b x) =
      (test _ _).toComp a (zoom F r τ x) :=
  comp_ext fun n => ev_zoomComp F r τ h _ n x rfl


variable {F}

theorem zoomComp_natural (σ : TMap T U) (k : σ.cut a = b)
    (f : Map (test F r) (test G r))
    (g : Map (test (τ.functor ⋙ F) r) (test (σ.functor ⋙ G) r))
    (e : ∀ x, zoom G r σ (f x) = g (zoom F r τ x)) (x) :
    zoomComp G r σ k (f.compAt b x) = g.compAt a (zoomComp F r τ h x) := by
  refine comp_ext fun n => ?_
  obtain ⟨z,hz⟩ := (test F r).surjective_π _ ((test F r).ev b n x)
  rw [Map.ev_compAt, ev_zoomComp _ _ _ _ _ _ _ hz.symm, Map.slot_π, ← e]
  apply ev_zoomComp
  rw [Map.ev_compAt, ← hz, Map.slot_π]

theorem zoomComp_map (σ : TMap T U) (k : σ.cut a = b)
    {e d} (f : Sat F G e)
    (g : Sat (τ.functor ⋙ F) (σ.functor ⋙ G) d)
    (he : ∀ t, τ t + e = σ (t+d))
    (hg : ∀ t, g.app t (t+d) le_rfl = f.app _ _ (he t).le) (x) :
    zoomComp G r σ k ((testMap f r).compAt b x) =
      (testMap g r).compAt a (zoomComp F r τ h x) :=
  zoomComp_natural r τ h σ k _ _ (zoom_map r τ σ f g he hg) x


theorem zoomComp_shift (c x) :
    zoomComp F r τ h (((test F r).compAt b).shift (τ.cut c) x) =
      ((test _ _).compAt a).shift c (zoomComp F r τ h x) := by
  rw [← Map.compAt_shift, ← Map.compAt_shift]
  exact zoomComp_natural r τ h τ h _ _ (zoom_shift F r τ c) x

variable (F)

section
variable {L : Type*} (s : L → TMap T U)
variable (k : ∀ l, (s l).cut a = b) (hs : Bijective (fun w : L × T => s w.1 w.2))
include k hs

theorem congr_of_zoom (n : ℕ) (x y)
    (he : ∀ l, (test _ _).π [n • a] (zoom F r (s l) x) =
      (test _ _).π [n • a] (zoom F r (s l) y)) :
    (test F r).π [n • b] x = (test F r).π [n • b] y := by
  simp only [← sub_eq_zero (b := (test _ _).π _ (zoom F r _ y)), ← map_sub,
    π_singleton_eq_zero] at he
  choose z hz using he
  obtain ⟨w,rfl⟩ := (zoom_bijective F r s hs).2 z
  rw [← sub_eq_zero, ← map_sub, π_singleton_eq_zero]
  refine ⟨w, (zoom_bijective F r s hs).1 (funext fun l => ?_)⟩
  dsimp only
  rw [← k l, ← map_nsmul, zoom_shift]
  exact hz l


theorem zoomComp_bijective :
    Bijective (fun x l => zoomComp F r (s l) (k l) x) := by
  constructor
  · intro x y he
    refine comp_ext fun n => ?_
    obtain ⟨z,hz⟩ := (test F r).surjective_π _ ((test F r).ev b n x)
    obtain ⟨w,hw⟩ := (test F r).surjective_π _ ((test F r).ev b n y)
    rw [← hz, ← hw]
    refine congr_of_zoom F r s k hs n z w fun l => ?_
    have eq : zoomComp F r (s l) (k l) x = zoomComp F r (s l) (k l) y := congrFun he l
    rw [← ev_zoomComp _ _ _ (k l) _ _ _ hz.symm, ← ev_zoomComp _ _ _ (k l) _ _ _ hw.symm,
      eq]
  · intro y
    have hz (n : ℕ) : ∃ z, ∀ l, (test _ _).π _ (zoom F r (s l) z) =
        (test _ _).ev a n (y l) := by
      choose w hw using fun l => (test _ _).surjective_π _ ((test _ _).ev a n (y l))
      obtain ⟨z,rfl⟩ := (zoom_bijective F r s hs).2 w
      exact ⟨z,hw⟩
    choose z hz using hz
    refine ⟨(test _ _).compMk _ (fun n => (test _ _).π _ (z n)) ?_, funext fun l => ?_⟩
    · intro m n mn
      rw [res_π]
      refine congr_of_zoom F r s k hs m _ _ fun l => ?_
      rw [← res_π (.nsmul a mn), hz, res_ev mn, hz]
    · exact comp_ext fun n => (ev_zoomComp F r _ (k l) _ n (z n) rfl).trans (hz n l)

end


variable [Abelian D] [PreservesFiniteLimits r]

theorem zoom_winπ {ps} (hp : QSlot.Live F [b] (ps.map τ.cut))
    (hq : QSlot.Live (τ.functor ⋙ F) [a] ps) (x) :
    zoom _ r τ (winπ F r hp x) = testNat (QSlot.reindex F ps τ).hom r
      (winπ _ r hq (zoomComp F r τ h x)) := by
  obtain ⟨n,hn⟩ := hp b (by simp)
  obtain ⟨z,hz⟩ := (test F r).surjective_π _ ((test F r).ev b n x)
  obtain ⟨y,hy⟩ := ((test F r).isSlot_ev b n).ker_singleton
    (x - (test F r).toComp b z) |>.mp (by rw [map_sub, ev_toComp, hz, sub_self])
  have hn' : QSlot.Killed (τ.functor ⋙ QSlot F (ps.map τ.cut)) (n • a) :=
    QSlot.Killed.reindex τ (by rw [map_nsmul, h]; exact hn)
  rw [sub_eq_iff_eq_add'.mp hy.symm, map_add, Map.map_shift, test_shift_zero _ r _ hn,
    Map.zero_apply, add_zero, map_add,
    show n • b = τ.cut (n • a) by rw [map_nsmul, h],
    zoomComp_shift, zoomComp_toComp, map_add, Map.map_shift, map_add, Map.map_shift,
    test_shift_zero _ r _ hn', Map.zero_apply, add_zero, winπ_toComp, winπ_toComp,
    zoom_nat, ← Map.comp_apply, ← testNat_comp, QSlot.π_reindex_hom]

variable [PreservesFiniteColimits r] [r.Additive]

theorem zoomComp_tower (f x) :
    zoomComp F r τ (a := a) rfl (testTower F r (τ.cut a) f x) =
      testTower _ r a (TowerEnd.pull τ F [a] f) (zoomComp F r τ rfl x) := by
  refine lev_ext fun n => ?_
  have hp : QSlot.Live F [τ.cut a] ([n • a].map τ.cut) :=
    TowerEnd.liveLevel τ F [a] n
  apply injective_testNat (QSlot.reindex F [n • a] τ).hom r
  unfold levπ
  rw [← zoom_winπ _ _ _ _ hp, winπ_testTower, winπ_testTower, zoom_nat,
    zoom_winπ _ _ _ rfl _ (live_at _ a n), ← Map.comp_apply,
    ← Map.comp_apply (testNat (QSlot.reindex F [n • a] τ).hom r),
    ← testNat_comp, ← testNat_comp]
  erw [TowerEnd.pull_hom τ (ps := [a]) f hp]
  rfl

variable {F}

theorem zoomComp_act (N : Net I T) (s : Skylight (N.push τ) F) (i y x) :
    zoomComp F r τ (a := N.c i) rfl (((s.test r).w i).act y x) =
      ((((s.pull τ N).test r).w i).act y) (zoomComp F r τ rfl x) :=
  zoomComp_tower F r τ (a := N.c i) (s.op i y) x

end BSD.P3.Patch

end OAI.NumberTheory.BirchSwinnertonDyer
