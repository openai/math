module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Spine.Market
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Sky
public import OAI.NumberTheory.Langlands.GField.Restrict
import OAI.NumberTheory.Langlands.BlochKato.TP.ColorFactor

/-!
# Interpolate a function of colors

It suffices to use leaf cuts by palette (for global interpolation:
a palette insensitive to the omitted inertias), and sector projections
on the root-place fiber.
-/

@[expose] public section

noncomputable section
open scoped Classical
namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP

open Studio
open scoped DC

namespace Kiosk

open GroupTheory.Langlands

variable {A : Type} {v : VPlace}

def lane (F : GField) (v : VPlace) (g : AbsGal ℚ) : Place F := (g • basePt v).place F

lemma lane_lc (F v) : IsLocallyConstant (lane F v) := lc_place _ _

def lamina (F : GField) (v) (g) := {x : PinPoint | x.place F = lane F v g}

lemma checker (F v g) :
    Checkers v (lamina F v g) (Pin.stud F (lane F v g)) := by
  intro x
  rw [Pin.stud_apply]
  by_cases e : x ∈ lamina F v g
  · have h : x.rational = v := by
      rw [← x.rational_place F,show x.place F = _ from e,lane,PinPoint.rational_place]
      rfl
    rw [ite_eq_left (show x.place F = _ from e)]
    simp [e,h]
  · rw [ite_eq_right (show ¬ x.place F = _ from e)]
    simp [e]

lemma via_lane {p : AbsGal ℚ → A} (lc : IsLocallyConstant p)
    (ins : ∀ g σ, p (g * v.loc.galMap σ) = p g) :
    ∃ F, Function.FactorsThrough p (lane F v) := by
  obtain ⟨F,k⟩ := (eventually_factors_proj lc).exists
  refine ⟨F,fun g h e => ?_⟩
  obtain ⟨τ,m,t⟩ := (place_eq_orbit ..).mp e
  obtain ⟨σ,s⟩ := (basePt_fixed v (g⁻¹*(τ*h))).mp (by rw [mul_smul,mul_smul,t,inv_smul_smul])
  rw [← ins g σ,s,mul_inv_cancel_left]
  exact k (by rw [map_mul,F.proj_eq_one.mpr m,one_mul])

variable {f : Labels → A} {s : Finset ℕ}

/-- Palette identifying two hues if they make no difference
to f in any one input with any root label. -/
def swatch (f : Labels → A) (z : AbsGal ℚ) (i : ℕ) (g : Labels) (k : AbsGal ℚ) :=
  f (Function.update g i (z*k))

lemma swatch_lc (o : Over s f) : IsLocallyConstant (swatch f) := by
  obtain ⟨F,h⟩ := (eventually_factors_proj_pi o.lc).exists
  have p : IsLocallyConstant F.proj := fun _ => (isOpen_discrete _).preimage F.continuous_proj
  refine (IsLocallyConstant.iff_eventually_eq _).mpr (fun x => ?_)
  filter_upwards [p.eventually_eq x] with y e
  funext i g k
  apply h
  funext j
  by_cases a : j = i <;> simp [a,e]

lemma swatch_calm {P h} (c : Scene P h) (o : OverGlob P s f) (n : v ∉ P) :
    Spine.Calm (swatch f) h v := by
  cases v with
  | infinite v => exact (n (c.arch v)).elim
  | finite q =>
    refine ⟨q,rfl,c.avoids q n,fun τ m a b => ?_⟩
    have e : GS.pi P (q.loc.galMap τ) = 1 := GS.loc_inertia P q n m
    funext i g k
    apply o.2.2
    intro j
    by_cases w : j = i <;> simp [w,e]

lemma replace (o : Over s f) (g h : Labels)
    (eq : ∀ i ∈ s, swatch f (g i) = swatch f (h i)) (k) :
    f (fun i => g i * k) = f (fun i => h i * k) := by
  let y (t : Finset ℕ) (i : ℕ) := (if i ∈ t then h i else g i) * k
  have aux (t : Finset ℕ) (ts : t ⊆ s) : f (y ∅) = f (y t) := by
    induction t using Finset.induction with
    | empty => rfl
    | @insert i t ne ih =>
      refine (ih ((Finset.subset_insert ..).trans ts)).trans ?_
      have u : Function.update (y t) i (g i * k) = y t := by
        funext j; by_cases e : j = i <;> simp [y,e,ne]
      have w : Function.update (y t) i (h i * k) = y (insert i t) := by
        funext j; by_cases e : j = i <;> simp [y,e]
      simpa [swatch,u,w] using congrArg (fun r => r i (y t) k) (eq i (ts (Finset.mem_insert_self ..)))
  exact (o.depends _ _ (fun i _ => by simp [y]) : _ = f (y ∅)).trans
    ((aux s le_rfl).trans (o.depends _ _ fun i m => by simp [y,m]))

variable {X : Test}

def Mono (X : Test) (χ : AbsGal ℚ → A) :=
  ∀ i ∈ X.leaves, ∀ g ∈ X.labels, ∀ h ∈ X.labels,
    χ (X.hue i g) = χ (X.hue i h)

lemma sync (o : Over X.face f) (e : Mono X (swatch f))
    {g h} (m : g ∈ X.labels) (n : h ∈ X.labels) :
    f g = f (fun i => X.hue i h * g X.root) := by
  have r : (fun i => X.hue i g * g X.root) = g := by simp [Test.hue]
  refine (congrArg f r.symm).trans (replace o (fun i => X.hue i g) _ ?_ _)
  intro i mi
  by_cases eq : i = X.root
  · simp [eq,Test.hue]
  exact e i (Finset.mem_erase.mpr ⟨eq,mi⟩) g m h n

lemma stationary {P} (o : OverGlob P X.face f) (e : Mono X (swatch f))
    {g h} (m : g ∈ X.labels) (n : h ∈ X.labels) : f g = f h := by
  rw [sync o.1 e m n]
  simpa [Test.hue,mul_assoc] using o.2.1 h ((h X.root)⁻¹ * g X.root)

lemma perched (o : OverLoc v X.face f) (e : Mono X (swatch f)) :
    ∃ p, IsLocallyConstant p ∧ (∀ g σ, p (g * v.loc.galMap σ) = p g) ∧
      ∀ g ∈ X.labels, f g = p (g X.root) := by
  by_cases k : X.labels.Nonempty
  · obtain ⟨h,n⟩ := k
    refine ⟨fun x => f (fun i => X.hue i h * x),
      o.1.lc.comp_continuous (continuous_pi fun _ => continuous_const.mul continuous_id),
      fun g σ => by simp only [← mul_assoc]; exact o.2 _ σ,fun g m => sync o.1 e m n⟩
  · exact ⟨fun _ => f 1,IsLocallyConstant.const _,fun _ _ => rfl,fun _ m => (k ⟨_,m⟩).elim⟩

end Kiosk

namespace Spine
open Kiosk

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
variable {S : Stage K} (J : Spine S)
variable {M N O : Coef} {X Y T : Test}
variable {v : VPlace} {g : Labels} {f : Labels → S.nominal.val M}

abbrev lit (M X v) := (J.fil M X).tail v 0
abbrev note (M X v) : S.nominal.val M →ₗ[S.E.R] (J.curve M X).L v := J.album.nomL M X v

lemma lit_note (M X v x) : J.note M X v x ∈ J.lit M X v :=
  ((J.fil _ _).mem_reg.mp (J.reg_nom M X x)) v

lemma thinner_note (M) (l : X ≤ Y) (v x) :
    (J.thin M l).loc v (J.note M Y v x) = J.note M X v x := by
  change (J.thin M l).loc v ((J.curve M Y).ev v (J.nom M Y x)) = _
  rw [Curve.Hom.comm,J.thin_nom]; rfl

lemma patch_shows (p : Y.Patch X) {y} (t : J.album.Shows f ((J.thin M p.le).loc v y))
    (m : g ∈ Y.labels) :
    J.album.At g y (J.note M X v (f g)) := by
  change y - J.note M X v (f g) ∈ J.shade M X v g
  apply J.shade_patch p m
  rw [map_sub,J.thinner_note]
  exact t g

lemma stripe_shows {i} (hi : i ∈ X.leaves) (U) {y}
    (t : J.album.Shows f ((J.thin M (X.stripe_patch i U).le).loc v y))
    (u : J.album.Shows f ((J.thin M (X.stripe_patch i Uᶜ).le).loc v y)) :
    J.album.Shows f y := by
  intro g
  by_cases m : g ∈ X.labels
  · exact (Test.stripe_or hi U m).elim (J.patch_shows (X.stripe_patch _ _) t)
      (J.patch_shows (X.stripe_patch _ _) u)
  exact J.shade_off m _

lemma shows_note (x) (c : ∀ g ∈ X.labels, f g = x) :
    J.album.Shows f (J.note M X v x) := by
  intro g
  by_cases m : g ∈ X.labels
  · rw [c _ m]; exact Album.at_refl _
  exact J.shade_off m _

/-- Glue along a root-sector decomposition; preserve the unit disk. -/
lemma sector_lit {U} (s : Sector v U) {x y} (a : x ∈ J.lit M X v) (b : y ∈ J.lit M X v) :
    ∃ z ∈ J.lit M X v, z - x ∈ J.dark M X v U ∧ z - y ∈ J.dark M X v Uᶜ := by
  obtain ⟨_,s⟩ := s
  obtain ⟨w,u,t⟩ := Port.dark_split (J.on M X) (J.tight M X) s (x-y)
  have d : x-w-x ∈ J.dark M X v U := by simpa using Submodule.neg_mem _ u
  have e : x-w-y ∈ J.dark M X v Uᶜ := by rwa [sub_right_comm]
  refine ⟨_,Port.bay_compl (U:=U) (J.on M X) (J.tight M X) ⟨?_,?_⟩,d,e⟩
  · simpa only [sub_add_cancel] using! Submodule.add_mem _ (J.bay_dark _ _ _ _ 0 d)
      ((J.port M X).tail_bay _ _ a)
  · simpa only [sub_add_cancel] using! Submodule.add_mem _ (J.bay_dark _ _ _ _ 0 e)
      ((J.port M X).tail_bay _ _ b)

lemma mono_lit (o : OverLoc v X.face f) (e : Mono X (swatch f)) :
    ∃ y ∈ J.lit M X v, J.album.Shows f y := by
  obtain ⟨p,c,i,a⟩ := perched o e
  obtain ⟨F,k⟩ := via_lane c i
  have aux (l : Finset (Set.range (lane F v))) :
      ∃ y ∈ J.lit M X v, ∀ g ∈ X.labels, ⟨lane F v (g X.root),Set.mem_range_self _⟩ ∈ l →
        J.album.At g y (J.note M X v (f g)) := by
    induction l using Finset.induction with
    | empty => exact ⟨0,Submodule.zero_mem _,by simp⟩
    | @insert b l _ ih =>
      obtain ⟨w,h,d⟩ := ih
      obtain ⟨_,z,rfl⟩ := b
      have s : Sector v (lamina F v z) := ⟨_,checker F v z⟩
      obtain ⟨y,h',u,t⟩ := J.sector_lit s (J.lit_note M X v (p z)) h
      refine ⟨y,h',fun g m r => ?_⟩
      by_cases n : lane F v (g X.root) = lane F v z
      · rw [a g m,k n]
        exact J.shade_dark s n u
      exact Album.At.trans (J.shade_dark s.compl n t)
        (d g m ((Finset.mem_insert.mp r).resolve_left fun eq => n (congrArg Subtype.val eq)))
  have := (lane_lc F v).range_finite.fintype
  obtain ⟨y,h,d⟩ := aux Finset.univ
  refine ⟨y,h,fun g => ?_⟩
  by_cases m : g ∈ X.labels
  · exact d g m (Finset.mem_univ _)
  exact J.shade_off m _

variable {J} {A : Type} {χ : AbsGal ℚ → A}

lemma palette (X : Test) (lc : IsLocallyConstant χ) (P : Test → Prop)
    (base : ∀ Y, Y.Patch X → Mono Y χ → P Y)
    (step : ∀ Y, Y.Patch X → ∀ i U, i ∈ Y.leaves → Test.Follows χ U →
      P (Y.stripe i U) → P (Y.stripe i Uᶜ) → P Y) : P X := by
  apply X.palette le_rfl lc (fun Y _ _ => P Y)
  · intro Y p h
    apply base Y p
    unfold Mono
    rwa [p.hue,p.leaves]
  · exact fun Y p _ i U hi => step Y p i U (by rwa [p.leaves])

theorem shows_local (s : J.Silk) (o : OverLoc v X.face f) :
    J.album.Shows f (J.album.showAt X v f) := by
  suffices h : ∃ y : (J.curve M X).L v, J.album.Shows f y by
    unfold Album.showAt
    split
    · next u => exact u.choose_spec
    · contradiction
  apply palette X (swatch_lc o.1) (fun Y => ∃ y : (J.curve M Y).L v, J.album.Shows f y)
  · intro Y p e
    obtain ⟨_,_,t⟩ := J.mono_lit (v:=v) (by rwa [p.face]) e
    exact ⟨_,t⟩
  · rintro Y _ i U hi _ ⟨y,t⟩ ⟨z,u⟩
    obtain ⟨_,a⟩ := s M Y i hi U
    obtain ⟨w,d,g⟩ := a.local_glue v y z
    subst y z
    exact ⟨_,J.stripe_shows hi U t u⟩

variable {P : Finset VPlace} {B : ℝ}

lemma Market.stitch (m : J.Market) (lc : IsLocallyConstant χ)
    (b : 0 < B) (k : X.Short B) (M) {i} (hi : i ∈ X.leaves)
    {U} (u : Test.Follows χ U) :
    ∃ d : Holes, (∀ v, Calm χ B v → d v = 0) ∧ J.Stitch M X i U (drip K i d) := by
  obtain ⟨_,p⟩ := m _ lc B b
  obtain ⟨_,bd⟩ := bounded_win (X.win i)
  refine ⟨_,?_,p.pay _ _ _ hi (k i hi) _ bd X (.refl X) U u⟩
  intro v c
  simp [p.calm v c]

/-- A showing that is constant on labels of each palette piece
with no local price is actually regular. -/
theorem Market.quiet (m : J.Market) (lc : IsLocallyConstant χ)
    (b : 0 < B) (k : X.Short B) (c : Calm χ B v)
    (mono : ∀ Y, Y.Patch X → Mono Y χ → ∃ x, ∀ g ∈ Y.labels, f g = x) :
    ∃ y ∈ J.lit M X v, J.album.Shows f y := by
  apply palette X lc (fun Y => ∃ y ∈ J.lit M Y v, J.album.Shows f y)
  · intro Y p e
    obtain ⟨x,h⟩ := mono Y p e
    exact ⟨_,J.lit_note M Y v x,J.shows_note _ h⟩
  · rintro Y p i U hi u ⟨y,e,t⟩ ⟨z,d,g⟩
    obtain ⟨_,l,a⟩ := m.stitch lc b (by rwa [p.fan]) M hi u
    obtain ⟨w,j,r⟩ := a.local_glue v y z
    subst y z
    exact ⟨w,a.tail_zero (Finset.mem_of_mem_erase hi) (l v c) e d,J.stripe_shows hi U t g⟩

theorem Market.glob (m : J.Market) (c : Scene P B) (k : X.Short B) (o : OverGlob P X.face f) :
    ∃ z ∈ (J.fil M X).mer P, ∀ v, J.album.Shows f ((J.curve M X).ev v z) := by
  apply palette X (swatch_lc o.1) (fun Y =>
    ∃ z ∈ (J.fil M Y).mer P, ∀ v, J.album.Shows f ((J.curve M Y).ev v z))
  · intro Y p e
    obtain ⟨x,h⟩ : ∃ x, ∀ g ∈ Y.labels, f g = x := by
      by_cases u : Y.labels.Nonempty
      · obtain ⟨_,a⟩ := u
        exact ⟨_, fun g n => stationary (P:=P) (by rwa [p.face]) e n a⟩
      · exact ⟨0,fun g n => (u ⟨g,n⟩).elim⟩
    exact ⟨_, (J.fil M Y).reg_mer (fun _ _ => rfl) (J.reg_nom M Y x), fun _ => J.shows_note _ h⟩
  · rintro Y p i U hi u ⟨y,e,t⟩ ⟨z,d,g⟩
    obtain ⟨_,l,a⟩ := m.stitch (swatch_lc o.1) c.pos (by rwa [p.fan]) M hi u
    obtain ⟨w,n,j,r⟩ := a.mer_glue (Finset.mem_of_mem_erase hi)
      (fun v h => l v (swatch_calm c o h)) e d
    refine ⟨w,n,fun v => J.stripe_shows hi U ?_ ?_⟩
    · rw [Curve.Hom.comm,j]; exact t v
    · rw [Curve.Hom.comm,r]; exact g v

variable (J) in
def OnAir :=
  ∀ (M) (r v g), ∀ x y : S.nominal.val M,
    J.album.At g (J.note M (Fan.vertex r).test v x) (J.note M (Fan.vertex r).test v y) → x = y

theorem sky (m : J.Market) (basic : J.album.Basic) (a : J.OnAir) :
    J.album.Sky where
  loc _ _ _ := shows_local (J.silk m.dapper)
  glob _ _ _ _ := m.glob
  tail_vertex := by
    intro M r v f o
    have h : OverLoc v (Fan.vertex r).test.face f := o
    obtain ⟨y,l,t⟩ := J.mono_lit h (fun i hi => by simp [Fan.test,Fan.vertex,Fan.leaves] at hi)
    rw [(shows_local (J.silk m.dapper) h).unique basic t]
    exact l
  vertex_at := fun {_ _ _ _ _ _} => a _ _ _ _ _ _

end Spine
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP
