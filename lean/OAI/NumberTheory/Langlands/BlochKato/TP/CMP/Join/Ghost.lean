module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Join.Safe
import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Compact

/-!
# Ghost killing

The first-stage transfer sends a cut contribution arbitrarily deep (if the
cut clears a uniform input threshold). Compactness then shows the class
is zero.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP

noncomputable section
namespace Join
open DC Function Finset

section
variable {R : Type} [Ring R]

variable {I K : Finset ℕ} {F : FanPlan I} {G : FanPlan K}
  {h : ℝ} {X : Germ R h} {V : Vault X} {P : Sys R Area}
  {sh : Brief F h} {cut : Finset ℕ → ℝ}

abbrev tidings (V : Vault X) (f : X.Hom (P.germ h)) :=
  (f.reindex _ V.mono).comp V.pay

def Safe.pay (a : Safe V sh cut) (f : X.Hom (P.germ h)) :
    V.slot.co a.board.scene ⟶d P.cx F.plan :=
  ((tidings V f).cell _).total

theorem Safe.pay_apply (a : Safe V sh cut) (f : X.Hom (P.germ h)) (x t l) :
    (a.pay f).f x t l = f.app (sh.atFan t l.down) (x t l).val :=
  (tidings V f).cell_total _ _ _ _

/-- Representatives in deep tails at all faces (needn't obey depth-cut relations). -/
def Paid (V : Vault X) (f : X.Hom (P.germ h)) (gs : Brief G h)
    (level : ℝ) {e} (x : (P.cx G.plan).H e) : Prop :=
  ∃ y, (P.cx G.plan).p e y = y ∧ (P.cx G.plan).d y = 0 ∧
    (P.cx G.plan).cls e y = x ∧
    ∀ t l, ∃ z ∈ V.tail (gs.atFan t l) level,
      f.app (gs.atFan t l) z = y t ⟨l⟩

theorem Bridge.paid {e : ℤ} (B : Bridge F.plan G.plan) (active : B.Active P)
    (lo : e < I.card)
    (f : X.Hom (P.germ h)) (a : Safe V sh cut)
    (gs : Brief G h) (level : ℝ)
    (A : Arch a.board K) (acts : A.Active V.slot)
    (same : ∀ t l, B.area t l = (A.area t l).fan.val.area)
    (target : ∀ σ (l : Play K σ),
        (⟨gs.atFan σ l,level⟩ : V.Key) ≤ A.area σ (l.right I))
    (x : (V.slot.co a.board.scene).H e) :
    Paid V f gs level (B.transfer active lo ((a.pay f).H e x)) := by
  let S := A.total.scene.map (fun y ↦ y.fan.val.area)
    (fun _ _ h ↦ Fan.area_mono (V.mono h))
  have r : S.Arrow B.plan.scene :=
    ⟨fun h ↦ h, fun h _ _ ↦ h, fun h ↦ (same _ h).le⟩
  let push : V.slot.co A.total.scene ⟶d P.cx B.plan :=
    (P.arr r).total.comp ((tidings V f).cell _).total
  have apply (y t l) : push.f y t l =
      P.res ((same t l.down).le) (f.app (A.area t l.down).fan (y t l).val) := by
    unfold push; rw [Hom.comp_f, LinearMap.comp_apply,P.arr_total,
      (tidings V f).cell_total]
    rfl
  have src : (a.pay f).comp (V.slot.arr A.arrow).total =
      (P.restrict B.toLeft).comp push := by
    apply Hom.ext_apply
    intro y
    funext t l
    rw [Hom.comp_f,LinearMap.comp_apply,a.pay_apply,V.slot.arr_total,
      Hom.comp_f,LinearMap.comp_apply,P.restrict_apply,apply,P.res_res]
    exact f.map_res (V.mono (A.arrow.le l.down)) _
  obtain ⟨z,rfl⟩ := (A.through acts).surj e lo x
  rw [← LinearMap.comp_apply ((a.pay f).H e),← Hom.comp_H,src,Hom.comp_H,LinearMap.comp_apply,
    B.eval,← LinearMap.comp_apply,← Hom.comp_H]
  let g := (P.restrict B.toRight).comp push
  obtain ⟨w,p,c,rfl⟩ := (V.slot.co A.total.scene).exists_cls z
  rw [Hom.H_cls _ _ c]
  refine ⟨g.f w,g.homog p,g.cycle c,rfl,?_⟩
  intro t l
  obtain ⟨le,h⟩ := target t l
  let u := w t ⟨l.right I⟩
  refine ⟨X.res le u.val,h u.property,?_⟩
  unfold g
  rw [Hom.comp_f,LinearMap.comp_apply,P.restrict_apply,apply,P.res_res]
  exact f.map_res le _

end

variable {E : Point}

private theorem buried {K : DC E.R} {D : Ob E.R}
    (ks : E.Stone K) (ds : E.Stone D)
    (f : D →ₗ[E.R] K) (A : ℝ → Set D)
    (anti : Antitone A) (closed : ∀ t, E.Compact (A t))
    (sep : ∀ x, (∀ t, x ∈ A t) → x = 0)
    {e} (x : K.H e) (lifts : ∀ t, ∃ y ∈ A t,
      K.p e (f y) = f y ∧ K.d (f y) = 0 ∧ K.cls e (f y) = x) :
    x = 0 := by
  obtain ⟨z,p,c,rfl⟩ := K.exists_cls x
  let B (t) := (A t) ×ˢ (Set.univ : Set K)
  let g : D × K →ₗ[E.R] K := f.coprod K.d
  have m : z ∈ g '' (⋂ t, B t) := by
    have a : Antitone B :=
      fun _ _ h ↦ Set.prod_mono (anti h) le_rfl
    rw [(ds.prod ks).image_iInter ks (E.equivar_linearMap g)
      a.directed_ge (fun t ↦ ds.compact_prod ks (closed t) ks.compact)]
    refine Set.mem_iInter.mpr (fun t ↦ ?_)
    obtain ⟨y,hy,py,cy,eq⟩ := lifts t
    have zero : K.cls e (z - f y) = 0 := by rw [K.cls_sub _ c cy,eq,sub_self]
    obtain ⟨w,hw⟩ := (K.cls_eq_zero (by rw [map_sub,p,py]) (by rw [map_sub,c,cy,sub_self])).mp zero
    exact ⟨(y,w),⟨hy,trivial⟩,show f y + K.d w = z by rw [hw]; abel⟩
  obtain ⟨⟨y,w⟩,hy,eq⟩ := m
  change f y + K.d w = z at eq
  rw [sep y (fun t ↦ (Set.mem_iInter.mp hy t).1), map_zero,zero_add] at eq
  rw [← eq,K.cls_d]

variable {I K : Finset ℕ} {F : FanPlan I} {G : FanPlan K}
  {h : ℝ} {X : Germ E.R h} {V : Vault X} {P : Sys E.R Area}

private abbrev Drop (V : Vault X) (gs : Brief G h) (t : ℝ) : Ob E.R :=
  Ob.of E.R (∀ σ (l : PLift (Play K σ)), V.tail (gs.atFan σ l.down) t)

private def fall (V : Vault X) (gs : Brief G h) (f : X.Hom (P.germ h)) (t) :
    Drop V gs t →ₗ[E.R] P.cx G.plan where
  toFun x σ l := f.app (gs.atFan σ l.down) (x σ l).val
  map_add' _ _ := funext fun _ ↦ funext fun _ ↦ map_add _ _ _
  map_smul' _ _ := funext fun _ ↦ funext fun _ ↦ map_smul _ _ _

private def sink (V : Vault X) (gs : Brief G h) {s t : ℝ} (le : s ≤ t) :
    Drop V gs t →ₗ[E.R] Drop V gs s where
  toFun x σ l := ⟨(x σ l).val,V.anti _ le (x σ l).property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem ghost (f : X.Hom (P.germ h))
    (ps : ∀ D, E.Stone ((P.germ h).val D))
    (vs : ∀ D t, E.Stone (V.tail D t))
    (sep : ∀ D, (⨅ t, V.tail D t) = ⊥)
    (gs : Brief G h) {e} (x : (P.cx G.plan).H e)
    (paid : ∀ t, Paid V f gs t x) :
    x = 0 := by
  have ks : E.Stone (P.cx G.plan) :=
    Point.Stone.pi fun σ ↦ Point.Stone.pi fun l ↦ ps (gs.atFan σ l.down)
  have ds (t) : E.Stone (Drop V gs t) :=
    Point.Stone.pi fun _ ↦ Point.Stone.pi fun _ ↦ vs _ _
  let g t := sink V gs (le_max_left 0 t)
  refine buried ks (ds 0) (fall V gs f 0) (fun t ↦ Set.range (g t)) ?_
    (fun t ↦ (ds _).range (E.equivar_linearMap (g t))) ?_ x ?_
  · intro s t st
    rintro _ ⟨z,rfl⟩
    exact ⟨sink V gs (max_le_max le_rfl st) z,rfl⟩
  · intro y hy
    funext σ l
    have v : (y σ l).val ∈ (⨅ t, V.tail _ t) := by
      rw [Submodule.mem_iInf]
      intro t
      obtain ⟨z,hz⟩ := hy t
      rw [← hz]
      exact V.anti _ (le_max_right 0 t) (z σ l).property
    rw [sep] at v
    exact Subtype.ext (Submodule.mem_bot _ |>.mp v)
  · intro t
    obtain ⟨y,p,c,eq,k⟩ := paid (max 0 t)
    choose z hz v using k
    let w : Drop V gs (max 0 t) := fun σ l ↦ ⟨z σ l.down,hz σ l.down⟩
    have r : fall V gs f 0 (g t w) = y := by
      funext σ l
      exact v σ l.down
    refine ⟨g t w,⟨w,rfl⟩,?_⟩
    rw [r]; exact ⟨p,c,eq⟩

theorem Journey.kill {b : ℕ → ℝ} {U} {S : Spring F.plan b h U} (J : Journey S)
    (f : X.Hom (P.germ h))
    (ps : ∀ D, E.Stone ((P.germ h).val D))
    (vs : ∀ D t, E.Stone (V.tail D t))
    (sep : ∀ D, (⨅ t, V.tail D t) = ⊥)
    (p : P.Palm b h) (g : V.Deep b) {low} (lift : Lift V U low)
    {sh : Brief F h} {cut} (a : Safe V sh cut)
    (deep : ∀ s, Play I s → low ≤ cut s)
    {e : ℤ} (lo : e < I.card) (x : (V.slot.co a.board.scene).H e) :
    J.back p lo ((a.pay f).H e x) = 0 := by
  apply J.back_zero
  apply ghost f ps vs sep J.camp.brief
  intro t
  obtain ⟨n,A,act,r,v⟩ := J.trip.liftArch J.camp.brief a g lift deep t
  rw [first,J.trip.same n p lo]
  exact Bridge.paid _ (J.trip.active n 0 p) lo f a _ _ A act r v x

end Join
end
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP
