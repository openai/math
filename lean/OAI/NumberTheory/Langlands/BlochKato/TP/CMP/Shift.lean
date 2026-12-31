module
import Mathlib.Topology.Separation.Profinite

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Shade
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Exam

/-!
# Changing roots with monodromy

Shift by an endomorphism depending locally constantly on a relative
label. Construct the canonical map on all of `Z`, with fees. All fees
for the map are charged on the old-root leaf of the new star.
-/

@[expose] public section

noncomputable section
open scoped Classical
namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP

open Studio
open scoped DC

namespace Test

open Filter Topology


variable {X Y T : Test} {g : Labels}

lemma around_hue {P : Set Labels} (op : IsOpen P)
    (dep : ∀ x y : Labels, (∀ i ∈ X.face, x i = y i) → x ∈ P → y ∈ P)
    (m : g ∈ X.labels) (k : (fun i => X.hue i g) ∈ P) :
    ∃ T, Patch T X ∧ g ∈ T.labels ∧ ∀ d ∈ T.labels, (fun i => X.hue i d) ∈ P := by
  have l := op.mem_nhds k
  rw [nhds_pi,mem_pi] at l
  obtain ⟨_,_,U,h,s⟩ := l
  choose V c n a using fun i => isTopologicalBasis_isClopen.mem_nhds_iff.mp (h i)
  let T : Test := ⟨X.toFan,fun i => X.tint i ⊓ ⟨V i,c i⟩⟩
  refine ⟨T, ⟨rfl,fun _ b i hi => (b i hi).1⟩,fun i hi => ⟨m i hi,n i⟩,fun d b => ?_⟩
  apply dep (fun i => if i ∈ X.leaves then X.hue i d else X.hue i g)
  · intro i hi; by_cases e : i = X.root <;> simp [e,Fan.leaves,hi,hue]
  apply s
  intro i _
  dsimp only
  split
  next hi => exact a i (b i hi).2
  next => exact a i (n i)

lemma hue_labels (X T : Test) : (fun i => X.hue i g) ∈ T.labels ↔ g ∈ T.labels := by
  simp [label_mem,hue,mul_assoc]

lemma around (l : X ≤ Y) (h : T.Patch Y) (m : g ∈ X.labels) (n : g ∈ T.labels) :
    ∃ A, Patch A X ∧ g ∈ A.labels ∧ A ≤ T := by
  have dep : ∀ x y : Labels, (∀ i ∈ X.face, x i = y i) → x ∈ T.labels → y ∈ T.labels := by
    have s : T.face ⊆ X.face := h.face ▸ l.1.1
    intro x y e k i hi
    rw [← e i (s (Finset.mem_of_mem_erase hi)),← e _ (s T.rooted)]
    exact k i hi
  obtain ⟨_,p,a,b⟩ := around_hue T.labels_clopen.isOpen dep m ((hue_labels _ _).mpr n)
  exact ⟨_,p,a,by rw [p.fan,h.fan]; exact l.1,
    fun _ k => (hue_labels _ _).mp (b _ k)⟩

end Test

namespace Spine

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
variable {S : Stage K} (J : Spine S)
variable {M N O : Coef} {X Y T : Test}

def Bow (l : X ≤ Y) (f : Labels → M →+ N) (α : J.Z M Y ⟶d J.Z N X) :=
  ∀ g ∈ X.labels, ∃ T, ∃ h : Test.Patch T X, g ∈ T.labels ∧
    (J.plain N h.le).comp α = (J.map (f g) T).comp (J.plain M (h.le.trans l))

variable {J} {l : X ≤ Y} {f : Labels → M →+ N}
  {α : J.Z M Y ⟶d J.Z N X}

lemma carry (q : T ≤ X) (u : M →+ N) {B} (p : B ≤ T)
    (e : (J.plain N q).comp α = (J.map u T).comp (J.plain M (q.trans l))) :
    (J.plain N (p.trans q)).comp α = (J.map u B).comp (J.plain M ((p.trans q).trans l)) := by
  rw [J.plain_comp N p q, DC.Hom.comp_assoc,e,←DC.Hom.comp_assoc,J.cross,DC.Hom.comp_assoc, ← J.plain_comp M p (q.trans l)]

namespace Bow

variable (a : J.Bow l f α)
include a

lemma unique (silk : J.Silk) {β} (b : J.Bow l f β) : α = β := by
  refine DC.Hom.ext <| LinearMap.ext fun z => sub_eq_zero.mp (J.spot silk _ ?_)
  intro g m
  obtain ⟨_,p,n,e⟩ := a g m
  obtain ⟨_,q,k,d⟩ := b g m
  obtain ⟨_,h,w,u⟩ := p.refine q n k
  refine ⟨_,h.trans p,u,?_⟩
  rw [map_sub,sub_eq_zero]
  exact congrArg (fun t => t.f z)
    ((carry (l:=l) _ _ h.le e).trans (carry (l:=l) _ _ w.le d).symm)

lemma kill (silk : J.Silk) z (h : (J.plain M l).f z = 0) : α.f z = 0 := by
  apply J.spot silk
  intro g m
  obtain ⟨_,p,n,e⟩ := a g m
  refine ⟨_,p,n,?_⟩
  rw [J.plain_comp M p.le l] at e
  simpa [h] using congrArg (fun t => t.f z) e

lemma restrict (q : T ≤ X) :
    J.Bow (q.trans l) f ((J.plain N q).comp α) := by
  intro g m
  obtain ⟨_,p,n,e⟩ := a g (q.2 m)
  obtain ⟨_,h,k,r⟩ := Test.around q p m n
  exact ⟨_,h,k,by
    rw [←DC.Hom.comp_assoc, ← J.plain_comp N h.le q]
    exact carry (l:=l) _ _ r e⟩

lemma curve (safe : J.Safe α) v g y :
    (J.read α).loc v y - (J.act (f g) X).loc v ((J.thin M l).loc v y)
      ∈ J.shade N X v g := by
  by_cases m : g ∈ X.labels
  · obtain ⟨_,p,n,e⟩ := a g m
    apply J.shade_patch p n
    rw [map_sub,J.thinner_act,J.thinner]
    have z := congrArg J.read e
    rw [J.read_comp (J.safe_plain N p.le) safe,
      J.read_comp (J.safe_map _ _) (J.safe_plain _ _)] at z
    exact (sub_eq_zero.mpr (congrArg (fun t => t.loc v y) z)) ▸ Submodule.zero_mem _
  · exact J.shade_off m _

end Bow

variable (J)

lemma mono_bow (l : X ≤ Y) (u : M →+ N) (e : ∀ g ∈ X.labels, f g = u) :
    J.Bow l f ((J.map u X).comp (J.plain M l)) := by
  intro g m
  exact ⟨_,.refl X,m,by rw [e g m,J.plain_id,DC.Hom.id_comp]⟩

lemma Bow.on_single {J : Spine S} {l : X ≤ Y} {α : J.Z M Y ⟶d J.Z N X}
    (a : J.Bow l f α) (silk : J.Silk) (u : M →+ N) (e : ∀ g ∈ X.labels, f g = u) :
    α = (J.map u X).comp (J.plain M l) :=
  a.unique silk (J.mono_bow l _ e)

def Spend (l : X ≤ Y) (f : Labels → M →+ N) (c) :=
  ∃ α, J.Bow l f α ∧ (J.port M Y).Fare (J.port N X) α c

lemma spend_single (l : X ≤ Y) (equal : ∀ g ∈ X.labels, ∀ g' ∈ X.labels, f g = f g') :
    J.Spend l f 0 := by
  obtain ⟨u,e⟩ : ∃ u, ∀ g ∈ X.labels, f g = u := by
    by_cases m : X.labels.Nonempty
    · obtain ⟨_,k⟩ := m; exact ⟨_,fun _ h => equal _ h _ k⟩
    · exact ⟨0,fun _ n => (m ⟨_,n⟩).elim⟩
  exact ⟨_,J.mono_bow l u e, by simpa using Port.Fare.comp (J.fare_plain M l) (J.fare_map u X)⟩

variable {J}

lemma Stitch.spend (l : X ≤ Y) {i U a b} (w : J.Stitch N X i U a)
    (hi : i ∈ X.leaves)
    (p : J.Spend ((X.stripe_patch i U).le.trans l) f b)
    (q : J.Spend ((X.stripe_patch i Uᶜ).le.trans l) f b) :
    J.Spend l f (b+a) := by
  obtain ⟨_,s,h⟩ := p
  obtain ⟨_,t,k⟩ := q
  obtain ⟨γ,r,e,d⟩ := w.meld h k
  refine ⟨γ,fun g m => ?_, r⟩
  rcases Test.stripe_or hi U m with n|n
  · obtain ⟨_,u,x,y⟩ := s g n
    refine ⟨_,u.trans (X.stripe_patch i U),x,?_⟩
    rw [J.plain_comp N u.le (X.stripe_patch i U).le,DC.Hom.comp_assoc,e]
    exact y
  · obtain ⟨_,u,x,y⟩ := t g n
    refine ⟨_,u.trans (X.stripe_patch i Uᶜ),x,?_⟩
    rw [J.plain_comp N u.le (X.stripe_patch i Uᶜ).le,DC.Hom.comp_assoc,d]
    exact y

variable (J) {A : Type}

def Budget (M) (χ : AbsGal ℚ → A) (X : Test) i (d : Holes) :=
  ∀ T, Test.Patch T X → ∀ U, Test.Follows χ U → J.Stitch M T i U (drip K i d)

lemma spend_palette (l : X ≤ Y) {i} (hi : i ∈ X.leaves) {χ : AbsGal ℚ → A}
    (lc : IsLocallyConstant χ) {d} (h : J.Budget N χ X i d)
    (factor : ∀ g g' : Labels, χ (X.hue i g) = χ (X.hue i g') → f g = f g') :
    J.Spend l f (drip K i ((Test.paintSet lc).card • d)) := by
  rw [← one_mul (Test.paintSet lc).card,← Finset.card_singleton i,map_nsmul]
  apply X.palette (Finset.singleton_subset_iff.mpr hi) lc
    (fun _ p n => J.Spend (p.le.trans l) f (n • drip K i d))
  · intro _ _ e
    rw [zero_smul]
    exact J.spend_single _ (fun _ m _ n => factor _ _ (e i (by simp) _ m _ n))
  · intro T p _ j U ji follow a b
    obtain rfl := Finset.mem_singleton.mp ji
    rw [succ_nsmul]
    exact Stitch.spend _ (h T p U follow) (by rwa [p.leaves]) a b

/-- Qualitative Fuse strength uniform on a palette. -/
def Dapper :=
  ∀ {A : Type} (χ : AbsGal ℚ → A), IsLocallyConstant χ →
    ∀ M (X : Test), ∀ i ∈ X.leaves, ∃ d, J.Budget M χ X i d

lemma silk (dp : J.Dapper) : J.Silk := by
  intro M X i hi U
  let χ := fun g => g ∈ U
  have lc : IsLocallyConstant χ := by
    refine (IsLocallyConstant.iff_eventually_eq _).mpr (fun g => ?_)
    by_cases m : g ∈ U
    · exact (U.isOpen.eventually_mem m).mono (fun _ n => propext (iff_of_true n m))
    · exact (U.isClopen.compl.isOpen.eventually_mem m).mono (fun _ n => propext (iff_of_false n m))
  obtain ⟨_,p⟩ := dp χ lc M X i hi
  exact ⟨_,p X (.refl X) U (fun _ _ e => cast e)⟩

def veer (a : Dye M) (X Y : Test) (g : Labels) := a (g X.root * (g Y.root)⁻¹)

def shift (a : Dye M) (l : X ≤ Y) :=
  if h : ∃ α, J.Bow l (veer a X Y) α then h.choose else 0

lemma turn_leaf (l : X ≤ Y) (ne : X.root ≠ Y.root) : Y.root ∈ X.leaves :=
  Finset.mem_erase.mpr ⟨ne.symm,l.1.1 Y.rooted⟩

variable {a : Dye M}

abbrev hand (a : Dye M) (g : AbsGal ℚ) := a g⁻¹

lemma hand_lc (h : a.Action) : IsLocallyConstant (hand a) :=
  h.locallyConstant.comp_continuous continuous_inv

lemma spend_turn (h : a.Action) (l : X ≤ Y) (ne : X.root ≠ Y.root)
    {d} (f : J.Budget M (hand a) X Y.root d) :
    J.Spend l (veer a X Y) (drip K Y.root ((Test.paintSet (hand_lc h)).card • d)) := by
  apply J.spend_palette l (turn_leaf l ne) (hand_lc h) f
  simp [hand,Test.hue,veer]

lemma spend_same (a : Dye M) (l : X ≤ Y) (e : X.root = Y.root) :
    J.Spend l (veer a X Y) 0 := J.spend_single _ (by simp [veer,e])

namespace Dapper

variable {J} (dp : J.Dapper)
include dp

lemma spend (h : a.Action) (l : X ≤ Y) : ∃ c, J.Spend l (veer a X Y) c := by
  by_cases e : X.root = Y.root
  · exact ⟨_,J.spend_same a l e⟩
  obtain ⟨_,f⟩ := dp _ (hand_lc h) M X _ (turn_leaf l e)
  exact ⟨_,J.spend_turn h l e f⟩

lemma bow (h : a.Action) (l : X ≤ Y) :
    J.Bow l (veer a X Y) (J.shift a l) := by
  obtain ⟨_,_,b,_⟩ := dp.spend h l
  have p : ∃ α, J.Bow l (veer a X Y) α := ⟨_,b⟩
  rw [shift,dite_eq_left p]; exact p.choose_spec

lemma fare (h : a.Action) {c} (p : J.Spend l (veer a X Y) c) :
    (J.port M Y).Fare (J.port M X) (J.shift a l) c :=
  let ⟨_,b,z⟩ := p; b.unique (J.silk dp) (dp.bow h l) ▸ z

lemma safe (h : a.Action) (l : X ≤ Y) : J.Safe (J.shift a l) :=
  let ⟨_,p⟩ := dp.spend h l; J.safe (dp.fare h p)

lemma swaps : J.Swaps :=
  fun h _ _ l => ⟨J.read (J.shift _ l), (dp.bow h l).curve (dp.safe h l)⟩

lemma switch_eq (basic : J.album.Basic) (h : a.Action) (l : X ≤ Y) :
    J.album.switch a l = J.read (J.shift a l) :=
  basic.loc_ext fun v y => basic.at_ext fun g =>
    (basic.switch_at h l g v y).trans (Album.At.symm ((dp.bow h l).curve (dp.safe h l) v g y))

lemma sync_shift (basic : J.album.Basic) (h : a.Action) (l : X ≤ Y) :
    J.Sync (J.shift a l) (J.album.switch a l) := by
  rw [dp.switch_eq basic h]; exact J.hears (dp.safe h l)

end Dapper

def affix : Affix S.F J.album where
  cut := Test.cut K
  uncolored := fun X => X.test_cut K
  Z := J.Z
  stamp := J.stamp
  port := J.port
  plain := fun M _ _ h => J.plain M h
  map := J.map
  shift := fun a _ _ h => J.shift a h

lemma illustrated (dp : J.Dapper) (basic : J.album.Basic) : J.affix.Illustrated where
  on := J.on
  tight := J.tight
  joined := J.joined
  plain_sync := fun M _ _ h => J.sync_plain M h
  map_sync := J.sync_map
  shift_sync := fun h _ _ l => dp.sync_shift basic h l
  converts := J.converts
  fits := fun M _ _ h => J.fits_plain M h
  spot := by
    intro M X z cover
    refine J.spot (J.silk dp) z (fun g m => ?_)
    obtain ⟨_,q,e,n,k⟩ := cover g m
    exact ⟨_,⟨e,q.2⟩,n,k⟩
  swatch := by
    intro M a h X Y T l q u
    exact ((dp.bow h l).restrict q).on_single (J.silk dp) u
  fits_map := J.fits_map
  opens := J.opens
  bound := fun h _ _ l => dp.safe h l
  reflect := fun q e _ _ h _ => J.shade_patch ⟨e,q.2⟩ h
  cut := fun _ => rfl
  dark := fun _ _ _ _ _ h _ =>
    ⟨fun d _ m => J.shade_dark ⟨_,h⟩ m d, J.dark_of_shades (J.silk dp) ⟨_,h⟩⟩

end Spine
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP
