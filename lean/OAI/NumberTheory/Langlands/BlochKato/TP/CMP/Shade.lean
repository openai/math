module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Spine.Fuse
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Test.Baton

/-!
# Shade on label space

Detection via splits and darkness on sectors of the root-place fiber.
-/

@[expose] public section

noncomputable section
open scoped Classical
namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP

open Studio
open scoped DC

def Sector (v : VPlace) (U : Set PinPoint) := ∃ p, Checkers v U p

namespace Sector

variable {v : VPlace} {U V : Set PinPoint}

lemma univ (v) : Sector v Set.univ := ⟨Pin.base v, fun _ => by simp⟩
lemma compl (u : Sector v U) : Sector v Uᶜ :=
  let ⟨_,k⟩ := u; ⟨_,k.compl⟩

lemma inter (u : Sector v U) (w : Sector v V) : Sector v (U ∩ V) := by
  obtain ⟨p,h⟩ := u
  obtain ⟨q,k⟩ := w
  refine ⟨p ⊓ q,fun x => ?_⟩
  change min (p x) (q x) = _
  by_cases m : x ∈ U <;> by_cases n : x ∈ V <;> by_cases e : x.rational = v <;>
    simp [h x,k x,m,n,e]

lemma clopen (u : Sector v U) : IsClopen {g : AbsGal ℚ | g • basePt v ∈ U} := by
  obtain ⟨p,h⟩ := u
  convert (lc_pin p (basePt v)).isClopen_fiber 1 using 1
  ext g
  simp [h _]

end Sector

namespace Spine

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
variable {S : Stage K} (J : Spine S)
variable {M N O : Coef} {X Y T : Test}

variable {v : VPlace} {U V : Set PinPoint} {g : Labels}

abbrev bay (M X) := (J.port M X).bay (J.fil M X) (J.stamp M X)

def Dusk (M X v) (s : PinPoint) y :=
  ∃ U, Sector v U ∧ s ∈ U ∧ y ∈ J.dark M X v U

lemma dusk_zero (M X v s) : J.Dusk M X v s 0 :=
  ⟨_,Sector.univ _, trivial, Submodule.zero_mem _⟩

lemma bay_dark (M X v U t) : J.dark M X v U ≤ J.bay M X v U t := iInf_le _ _

lemma dark_anti (s : U ⊆ V) : J.dark M X v V ≤ J.dark M X v U :=
  (J.port M X).dark_subset _ _ s

lemma dusk_add {s x y} (a : J.Dusk M X v s x) (b : J.Dusk M X v s y) : J.Dusk M X v s (x+y) :=
  let ⟨_,u,m,d⟩ := a
  let ⟨_,w,n,e⟩ := b
  ⟨_,u.inter w,⟨m,n⟩,Submodule.add_mem _ (J.dark_anti Set.inter_subset_left d)
    (J.dark_anti Set.inter_subset_right e)⟩

lemma dusk_thin {s y} (h : Y.Patch X) (a : J.Dusk M X v s y) :
    J.Dusk M Y v s ((J.thin M h.le).loc v y) :=
  let ⟨_,u,m,d⟩ := a; ⟨_,u,m,J.dark_plain M h.le h.root d⟩

def shade (M X v) (g : Labels) : Submodule S.E.R ((J.curve M X).L v) where
  carrier := {y | g ∈ X.labels →
    ∃ Y, ∃ h : Test.Patch Y X, g ∈ Y.labels ∧
      J.Dusk M Y v (g X.root • basePt v) ((J.thin M h.le).loc v y)}
  zero_mem' := fun m => ⟨_,.refl X,m,by rw [map_zero]; exact J.dusk_zero _ _ _ _⟩
  smul_mem' := by
    intro c y k m
    obtain ⟨_,h,n,_,u,p,d⟩ := k m
    exact ⟨_,h,n,_,u,p,by rw [map_smul]; exact Submodule.smul_mem _ _ d⟩
  add_mem' := by
    intro x y a b m
    obtain ⟨_,h,n,d⟩ := a m
    obtain ⟨_,k,o,e⟩ := b m
    obtain ⟨_,p,q,l⟩ := h.refine k n o
    exact ⟨_,p.trans h,l,by
      simpa only [J.thinner,map_add] using J.dusk_add (J.dusk_thin p d) (J.dusk_thin q e)⟩

theorem shade_act (f : M →+ N) X v g :
    J.shade M X v g ≤ (J.shade N X v g).comap ((J.act f X).loc v) := by
  intro y d m
  obtain ⟨_,h,n,_,u,p,a⟩ := d m
  exact ⟨_,h,n,_,u,p,by rw [J.thinner_act]; exact J.dark_act f _ a⟩

lemma shade_off (m : g ∉ X.labels) (y) : y ∈ J.shade M X v g :=
  fun k => (m k).elim

lemma shade_patch (h : Y.Patch X) (m : g ∈ Y.labels) {y} :
    (J.thin M h.le).loc v y ∈ J.shade M Y v g → y ∈ J.shade M X v g := by
  intro a _
  obtain ⟨_,k,n,d⟩ := a m
  rw [J.thinner,h.root] at d
  exact ⟨_,k.trans h,n,d⟩

lemma shade_dark (u : Sector v U) (m : g X.root • basePt v ∈ U) :
    J.dark M X v U ≤ J.shade M X v g :=
  fun _ d n => ⟨_,.refl X,n,_,u,m,by rw [thin_id]; exact d⟩

lemma bay_cover {t y} (u : Sector v U)
    (point : ∀ s : AbsGal ℚ, s • basePt v ∈ U →
      ∃ V, Sector v V ∧ s • basePt v ∈ V ∧ y ∈ J.bay M X v V t) :
    y ∈ J.bay M X v U t := by
  obtain ⟨z,h,m⟩ : ∃ z, ∃ _p : z ∈ (J.port M X).bight v ∅ t,
      (J.port M X).raft.Matches (J.fil M X) (J.stamp M X) v t z y := by
    obtain ⟨z,_,m,-⟩ := (J.on M X).one_match v y (Finsupp.single v t)
    obtain ⟨d,n⟩ := (J.on M X).cover z
    exact ⟨z,⟨jet d,n,by simp⟩,by simpa using m⟩
  let C := {V | Sector v V ∧ y ∈ J.bay M X v V t}
  obtain ⟨l,sub⟩ := u.clopen.isClosed.isCompact.elim_finite_subcover
    (fun V : C => {s | s • basePt v ∈ V.val})
    (fun V => V.prop.1.clopen.isOpen)
    (fun s n => by
      obtain ⟨_,w,p,e⟩ := point s n
      exact Set.mem_iUnion.mpr ⟨⟨_,w,e⟩,p⟩)
  have aux (f : Finset C) : z ∈ (J.port M X).bight v (⋃ V ∈ f, V.val) t := by
    induction f using Finset.induction with
    | empty => simpa
    | @insert V f _ ih =>
      rw [Finset.set_biUnion_insert]
      exact (J.tight M X).bight_union ⟨(Port.bay_iff (J.on ..) m).mp V.prop.2,ih⟩
  obtain ⟨p,d,k⟩ := aux l
  refine ⟨z,⟨p,d,fun x e n => k x e ?_⟩,m⟩
  obtain ⟨_,rfl⟩ := basePt_trans v x e
  obtain ⟨_,i,j⟩ := Set.mem_iUnion₂.mp (sub n)
  exact Set.mem_iUnion₂.mpr ⟨_,i,j⟩

lemma dark_cover {y} (u : Sector v U)
    (point : ∀ s : AbsGal ℚ, s • basePt v ∈ U → J.Dusk M X v (s • basePt v) y) :
    y ∈ J.dark M X v U := by
  rw [dark,Port.dark,Submodule.mem_iInf]
  intro t
  apply J.bay_cover u
  intro s m
  obtain ⟨_,w,n,d⟩ := point s m
  exact ⟨_,w,n,J.bay_dark _ _ _ _ _ d⟩

/-- The carrier is trivial when there are no labels. -/
lemma z_nil (a : ¬ X.Heard K) (z : J.Z M X) : z = 0 := by
  obtain ⟨d,_,x,rfl⟩ := (J.port M X).good.cover z
  obtain ⟨w,rfl⟩ := (S.F M).rf_surj _ _ x
  rw [((S.F M).rf_zero _ _ _).mpr _,map_zero]
  exact (S.F M).le_den (Test.mute a) le_rfl d (by simp)

lemma l_nil (a : ¬ X.Heard K) (y : (J.curve M X).L v) : y = 0 := by
  apply (J.on M X).sep
  intro t
  obtain ⟨z,_,m,_⟩ := (J.on M X).one_match v y (Finsupp.single v t)
  rw [Finsupp.single_eq_same,J.z_nil a z] at m
  exact ((J.on ..).mem_line_iff m).mp (Submodule.zero_mem _)

omit [MeasurableSpace K] [BorelSpace K] in
lemma labels_nil (n : ¬ X.labels.Nonempty) (e : X.Heard K) : False := by
  choose! z h using e
  let g i := if i = X.root then 1 else TimeGroup.gal K (z i)
  refine n ⟨g,fun i m => ?_⟩
  have p := h i m
  rw [Test.edge, Seam.tint_apply] at p
  split at p
  next k => simpa [g,(Finset.mem_erase.mp m).1]
  · exact (lt_irrefl _ p).elim

lemma thinner_z (M) (l : X ≤ Y) (k : Y ≤ T) z :
    (J.plain M l).f ((J.plain M k).f z) = (J.plain M (l.trans k)).f z := by
  rw [J.plain_comp M l k]; rfl

lemma spot (silk : J.Silk) (z : J.Z M X)
    (cover : ∀ g ∈ X.labels, ∃ Y, ∃ h : Test.Patch Y X, g ∈ Y.labels ∧
      (J.plain M h.le).f z = 0) : z = 0 := by
  suffices (J.plain M (le_refl X)).f z = 0 by rwa [plain_id] at this
  refine X.tight (fun Y h => (J.plain M h.le).f z = 0)
    (fun _ _ n => J.z_nil (labels_nil n) _) ?_ ?_
  · intro g m
    obtain ⟨_,h,n,e⟩ := cover g m
    exact ⟨_,h,n,fun _ _ k => by rw [←J.thinner_z M k.le h.le,e,map_zero]⟩
  · intro Y h i U hi a b
    obtain ⟨_,w⟩ := silk M Y i hi U
    apply w.double
    · rw [J.thinner_z]; exact a
    · rw [J.thinner_z]; exact b

private lemma turn_label (X : Test) (g : Labels) (σ : AbsGal ℚ) :
    (fun i => g i * σ) ∈ X.labels ↔ g ∈ X.labels := by
  simp [Test.label_mem,Test.hue,mul_assoc]

lemma dark_of_shades (silk : J.Silk) (u : Sector v U) {y}
    (pt : ∀ g : Labels, g X.root • basePt v ∈ U → y ∈ J.shade M X v g) :
    y ∈ J.dark M X v U := by
  apply J.dark_cover u
  intro s m
  let x := s • basePt v
  suffices J.Dusk M X v x ((J.thin M (le_refl X)).loc v y) by rwa [thin_id] at this
  apply X.tight (fun Y h => J.Dusk M Y v x ((J.thin M h.le).loc v y))
  · intro _ h n
    rw [J.l_nil (labels_nil n) ((J.thin M h.le).loc v y)]
    exact J.dusk_zero _ _ _ _
  · intro g k
    let g' i := g i * ((g X.root)⁻¹ * s)
    have e : g' X.root = s := by simp [g']
    obtain ⟨_,h,n,d⟩ := pt g' (by rwa [e]) ((turn_label ..).mpr k)
    rw [e] at d
    exact ⟨_,h,(turn_label ..).mp n,fun _ _ q => by
      rw [←J.thinner M q.le h.le]
      exact J.dusk_thin q d⟩
  · rintro Y h i V hi ⟨_,a,n,d⟩ ⟨_,b,p,l⟩
    obtain ⟨_,w⟩ := silk M Y i hi V
    refine ⟨_,a.inter b,⟨n,p⟩,w.dark rfl rfl ?_ ?_⟩
    · rw [J.thinner]; exact J.dark_anti Set.inter_subset_left d
    · rw [J.thinner]; exact J.dark_anti Set.inter_subset_right l

theorem detect (silk : J.Silk) {y} (pt : ∀ g, y ∈ J.shade M X v g) : y = 0 :=
  Port.dark_univ (J.on ..) (J.dark_of_shades silk (Sector.univ v) (fun g _ => pt g))

def album : Album S.nominal where
  curve := J.curve
  fil := J.fil
  map := J.act
  plain := fun M _ _ h => J.thin M h
  nom := J.nom
  shade := J.shade

def Localizes :=
  ∀ M {X Y} (h : X ≤ Y) v g, J.shade M Y v g ≤
    (J.shade M X v g).comap ((J.thin M h).loc v)

def ExactL :=
  ∀ {M N O : Coef} (f : M →+ N) (g : N →+ O) X v, Function.Exact f g →
    Function.Exact ((J.act f X).loc v) ((J.act g X).loc v)

def Swaps :=
  ∀ {M : Coef} {a : Dye M}, a.Action → ∀ {X Y} (h : X ≤ Y), ∃ f, J.album.Switches a h f

lemma basic (silk : J.Silk) (loc : J.Localizes) (ex : J.ExactL) (sw : J.Swaps) :
    J.album.Basic where
  good M X := (J.on M X).good
  switches := by
    intro M a ha X Y h
    rw [Album.switch,dite_eq_left (sw ha h)]; exact (sw ha h).choose_spec
  detect := J.detect silk
  off := fun _ _ _ _ m => top_unique (fun y _ => J.shade_off m y)
  shade_plain := loc
  shade_map := J.shade_act
  reg_nom := J.reg_nom
  vertex_nom := J.vertex_nom
  plain_id := J.thin_id
  plain_comp := fun M _ _ _ h => J.thin_comp M h
  map_id := J.act_id
  map_comp := J.act_comp
  cross := fun f _ _ h => J.thin_act f h
  map_nom := J.act_nom
  plain_nom := fun M _ _ h => J.thin_nom M h
  map_add f g X v y := congrArg (fun t => t.loc v y) (J.act_sum f g X)
  map_tail := J.act_tail
  plain_tail := fun M _ _ h => J.thin_tail M h
  plain_bound := fun M _ _ h => (J.sync_plain M h).awake
  loc_exact := ex

end Spine
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP
