module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Staves

/-!
# The meromorphic maps

Build ordinary restriction and vertical coefficient maps on a spine.
-/

@[expose] public section

noncomputable section
open scoped Classical
namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP

open Studio
open scoped DC

namespace Curve

variable {R : Type} [Ring R] {C D : Curve R}

def Hom.nil (C D : Curve R) : C.Hom D := ⟨0,fun _ => 0, by simp⟩
def Hom.plus (f g : C.Hom D) : C.Hom D :=
  ⟨f.glob + g.glob, fun v => f.loc v + g.loc v, by simp [comm]⟩

lemma Awake.plus {F : C.Fil} {G : D.Fil} {f g : C.Hom D}
    (a : Awake F G f) (b : Awake F G g) : Awake F G (f.plus g) := by
  intro v t
  obtain ⟨d,h⟩ := a v t
  obtain ⟨e,k⟩ := b v t
  refine ⟨max d e, fun x m => (G.tail v t).add_mem ?_ ?_⟩
  · exact h (F.anti v (le_max_left ..) m)
  · exact k (F.anti v (le_max_right ..) m)

end Curve

namespace Spine

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
variable {S : Stage K} (J : Spine S)
variable {M N O : Coef} {X Y T : Test}

lemma root (M X) : (J.port M X).Joined := J.joined M X _ X.rooted

section Read

abbrev Safe (α : J.Z M X ⟶d J.Z N Y) :=
  (J.port M X).raft.Bound (J.port N Y).raft α

lemma safe {α : J.Z M X ⟶d J.Z N Y} {a} (f : (J.port M X).Fare (J.port N Y) α a) :
    J.Safe α :=
  f.bound (J.root _ _) (J.joined _ _ _ _)

abbrev Sync (α : J.Z M X ⟶d J.Z N Y) :=
  Raft.Sync (J.fil M X) (J.fil N Y) (J.stamp M X) (J.stamp N Y) α

/-- Canonical reading, characterized by continuity and restrictions on globals. -/
def read (α : J.Z M X ⟶d J.Z N Y) :=
  if h : ∃ f, J.Sync α f then h.choose else Curve.Hom.nil _ _

variable {α α' : J.Z M X ⟶d J.Z N Y} {β : J.Z N Y ⟶d J.Z O T}

lemma hears (a : J.Safe α) : J.Sync α (J.read α) := by
  have h := a.realize (J.on ..) (J.on ..)
  rw [read,dite_eq_left h]
  exact h.choose_spec

lemma read_eq {f} (h : J.Sync α f) : J.read α = f := by
  have ex : ∃ f, J.Sync α f := ⟨_,h⟩
  rw [read,dite_eq_left ex]
  exact ex.choose_spec.ext (J.on ..) (J.on ..) h

lemma read_id (M X) : J.read (J.Z M X).id = Curve.Hom.id _ :=
  J.read_eq ⟨Curve.awake_id _,fun _ => rfl⟩

lemma read_zero : J.read (0 : J.Z M X ⟶d J.Z N Y) = Curve.Hom.nil _ _ :=
  J.read_eq ⟨fun v t => ⟨0,fun _ _ => ((J.fil N Y).tail v t).zero_mem⟩, by simp [Curve.Hom.nil]⟩

lemma read_add (a : J.Safe α) (a' : J.Safe α') :
    J.read (α + α') = (J.read α).plus (J.read α') :=
  J.read_eq ⟨(J.hears a).awake.plus (J.hears a').awake, fun _ => by
    simp [Curve.Hom.plus, (J.hears a).stamp, (J.hears a').stamp]⟩

lemma read_comp (b : J.Safe β) (a : J.Safe α) :
    J.read (β.comp α) = (J.read β).comp (J.read α) :=
  J.read_eq ⟨(J.hears b).awake.comp (J.hears a).awake, fun _ => by
    simp [Curve.Hom.comp, (J.hears a).stamp, (J.hears b).stamp]⟩

lemma safe_comp (b : J.Safe β) (a : J.Safe α) : J.Safe (β.comp α) := by
  intro v t; obtain ⟨u,h⟩ := b v t; obtain ⟨_,k⟩ := a v u
  exact ⟨_, fun _ m => h (k m)⟩

end Read

private theorem ascend (h : X.face ⊆ Y.face)
    (f : ∀ d, (S.F M).slot (X.cut K) d ⟶d (S.F N).slot (Y.cut K) d)
    (c : ∀ {d e} (le : d ≤ e) x,
      (f e).f (((S.F M).up _ le).f x) = ((S.F N).up _ le).f ((f d).f x)) :
    ∃ α, ∀ d, Pegs K X.face d → (J.port M X).Fits (J.port N Y) α (f d) := by
  apply (J.port M X).good.desc (directed_mist _ _) (fun d _ => ((J.port N Y).emb d).comp (f d))
  intro d e p q le x
  simp only [DC.Hom.comp_f,LinearMap.comp_apply,c]
  exact (J.port N Y).up (Pegs.widen p h) (Pegs.widen q h) le _

private theorem unpaid (h : X.face ⊆ Y.face) {α : J.Z M X ⟶d J.Z N Y}
    {f : ∀ d, (S.F M).slot (X.cut K) d ⟶d (S.F N).slot (Y.cut K) d}
    (g : ∀ d, Pegs K X.face d → (J.port M X).Fits (J.port N Y) α (f d)) :
    (J.port M X).Fare (J.port N Y) α 0 where
  axes := h
  fee := .zero
  travels p := by
    rw [add_zero]
    rintro _ ⟨x,rfl⟩
    exact ⟨_,(g _ p x).symm⟩

theorem plain_exists (M) (l : X ≤ Y) :
    ∃ α, ∀ d, Pegs K Y.face d →
      (J.port M Y).Fits (J.port M X) α (J.converts M l d).map := by
  apply J.ascend l.1.1
  intro d e le x
  obtain ⟨x,rfl⟩ := (S.F M).rf_surj _ _ x
  rw [Fabric.up_rf,Fabric.To.map_rf,Fabric.To.map_rf,Fabric.up_rf]

def plain (M) (l : X ≤ Y) := (J.plain_exists M l).choose

theorem fits_plain (M) (l : X ≤ Y) {d} (p : Pegs K Y.face d) :
    (J.port M Y).Fits (J.port M X) (J.plain M l) (J.converts M l d).map :=
  (J.plain_exists M l).choose_spec d p

theorem fare_plain (M) (l : X ≤ Y) :
    (J.port M Y).Fare (J.port M X) (J.plain M l) 0 :=
  J.unpaid l.1.1 (J.plain_exists M l).choose_spec

theorem safe_plain (M) (l : X ≤ Y) : J.Safe (J.plain M l) :=
  J.safe (J.fare_plain M l)

theorem map_exists (f : M →+ N) (X : Test) :
    ∃ α, ∀ d, Pegs K X.face d →
      (J.port M X).Fits (J.port N X) α (S.spools.slot f _ d) :=
  J.ascend (Finset.Subset.refl _) _ (S.spools.slot_up f _)

def map (f : M →+ N) X := (J.map_exists f X).choose

theorem fits_map (f : M →+ N) (X : Test) {d} (p : Pegs K X.face d) :
    (J.port M X).Fits (J.port N X) (J.map f X) (S.spools.slot f _ d) :=
  (J.map_exists f X).choose_spec d p

theorem fare_map (f : M →+ N) X :
    (J.port M X).Fare (J.port N X) (J.map f X) 0 :=
  J.unpaid (Finset.Subset.refl _) (J.map_exists f X).choose_spec

theorem safe_map (f : M →+ N) X : J.Safe (J.map f X) :=
  J.safe (J.fare_map f X)

theorem via {A : DC S.E.R} {α β : J.Z M X ⟶d A}
    (h : ∀ d, Pegs K X.face d → ∀ x,
      α.f (((J.port M X).emb d).f x) = β.f (((J.port M X).emb d).f x)) :
    α = β := by
  refine DC.Hom.ext <| LinearMap.ext fun z => ?_
  obtain ⟨d,p,x,rfl⟩ := (J.port M X).good.cover z
  exact h d p x

theorem plain_id (M X) : J.plain M (le_refl X) = (J.Z M X).id := by
  refine J.via fun d p x => ?_
  rw [J.fits_plain _ _ p x,Fabric.To.map_self]
  rfl

theorem plain_comp (M) (l : X ≤ Y) (k : Y ≤ T) :
    J.plain M (l.trans k) = (J.plain M l).comp (J.plain M k) := by
  refine J.via fun d p x => ?_
  rw [J.fits_plain _ _ p x,DC.Hom.comp_f,LinearMap.comp_apply,J.fits_plain _ _ p x,
    J.fits_plain _ _ (p.widen k.1.1) _,Fabric.To.map_trans]

theorem map_id (M : Coef) X : J.map (AddMonoidHom.id M) X = (J.Z M X).id := by
  refine J.via fun d p x => ?_
  rw [J.fits_map _ _ p x,S.spools.slot_id]; rfl

theorem map_sum (f g : M →+ N) X : J.map (f+g) X = J.map f X + J.map g X := by
  refine J.via fun d p x => ?_
  simp [J.fits_map _ _ p x]

theorem map_comp (g : N →+ O) (f : M →+ N) X :
    J.map (g.comp f) X = (J.map g X).comp (J.map f X) := by
  refine J.via fun d p x => ?_
  rw [J.fits_map _ _ p x,DC.Hom.comp_f,LinearMap.comp_apply,J.fits_map _ _ p x,
    J.fits_map _ _ p _, S.spools.slot_comp]
  rfl

theorem cross (f : M →+ N) (l : X ≤ Y) :
    (J.plain N l).comp (J.map f Y) = (J.map f X).comp (J.plain M l) := by
  refine J.via fun d p x => ?_
  simp only [DC.Hom.comp_f,LinearMap.comp_apply]
  rw [J.fits_map _ _ p x,J.fits_plain _ _ p _, J.fits_plain _ _ p x,
    J.fits_map _ _ (p.widen l.1.1) _]
  obtain ⟨y,rfl⟩ := (S.F M).rf_surj _ _ x
  rfl

/-- Read unshifted. -/
theorem low_exists (M X) (d) (e : d = -drip K (Test.toFan X).root 0) :
    ∃ u : ((S.F M).slot (X.cut K) d).cycles 0 ≃ₗ[S.E.R] (J.fil M X).reg 0,
      ∀ x, J.stamp M X (u x).val = ((J.port M X).emb d).f x.val := by
  subst d
  exact ⟨(J.on M X).cycleEquiv 0, (J.on M X).cycleRead_spec⟩

def low (M X) := (J.low_exists M X 0 (by simp)).choose

def net (M X) : S.nominal.val M →ₗ[S.E.R] (J.fil M X).reg 0 :=
  (J.low M X).toLinearMap ∘ₗ ((S.F M).rf _ 0).cycles 0 ∘ₗ ((S.F M).Wcycles 0).toLinearMap

def nom (M X) := Submodule.subtype _ ∘ₗ J.net M X

lemma reg_nom (M X x) : J.nom M X x ∈ (J.fil M X).reg 0 := (J.net M X x).prop

theorem opens (M X) (x : (S.F M).W 0) :
    J.stamp M X (J.nom M X x) =
      ((J.port M X).emb 0).f (((S.F M).rf _ 0).f ((S.F M).Wcycles 0 x).val) :=
  (J.low_exists M X 0 (by simp)).choose_spec
    (((S.F M).rf _ 0).cycles 0 ((S.F M).Wcycles 0 x))

open Function

private theorem cy_bij {R : Type} [Ring R] {A B : DC R} (f : A ⟶d B) (h : Bijective f.f) (i) :
    Bijective (f.cycles i) := by
  refine ⟨fun _ _ e => Subtype.ext (h.1 (congrArg Subtype.val e)), ?_⟩
  rintro ⟨y,e,k⟩
  obtain ⟨x,rfl⟩ := h.2 y
  exact ⟨⟨x,h.1 ((f.p_f i x).symm.trans e),h.1 (by rw [← f.d_f,map_zero]; exact k)⟩,rfl⟩

lemma net_bij (M X) (h : Test.cut K X = ∅) : Bijective (J.net M X) :=
  (J.low M X).bijective.comp
    ((cy_bij _ (by rw [h]; exact (S.F M).rf_empty_bij 0) _).comp ((S.F M).Wcycles 0).bijective)

lemma vertex_nom (M i) : Injective (J.nom M (Fan.vertex i).test) ∧
    (J.nom M (Fan.vertex i).test).range = (J.fil M (Fan.vertex i).test).reg 0 := by
  obtain ⟨a,b⟩ := J.net_bij M (Fan.vertex i).test (by simp [Fan.test_cut])
  refine ⟨Subtype.val_injective.comp a,le_antisymm ?_ ?_⟩
  · rintro _ ⟨_,rfl⟩; exact J.reg_nom _ _ _
  · intro x h; obtain ⟨w,e⟩ := b ⟨x,h⟩; exact ⟨w,congrArg Subtype.val e⟩

/-- Plain and coefficient maps on curves. -/
abbrev thin (M) (l : X ≤ Y) := J.read (J.plain M l)
abbrev act (f : M →+ N) X := J.read (J.map f X)

theorem sync_plain (M) (l : X ≤ Y) : J.Sync (J.plain M l) (J.thin M l) :=
  J.hears (J.safe_plain M l)
theorem sync_map (f : M →+ N) X : J.Sync (J.map f X) (J.act f X) :=
  J.hears (J.safe_map f X)

theorem thin_id (M X) : J.thin M (le_refl X) = Curve.Hom.id _ := by
  rw [thin,plain_id,read_id]

theorem thin_comp (M) (l : X ≤ Y) (k : Y ≤ T) :
    J.thin M (l.trans k) = (J.thin M l).comp (J.thin M k) := by
  rw [thin,plain_comp]
  exact J.read_comp (J.safe_plain M l) (J.safe_plain M k)

theorem thinner (M) (l : X ≤ Y) (k : Y ≤ T) (v y) :
    (J.thin M l).loc v ((J.thin M k).loc v y) = (J.thin M (l.trans k)).loc v y := by
  rw [J.thin_comp M l k]; rfl

theorem act_id (M : Coef) X : J.act (AddMonoidHom.id M) X = Curve.Hom.id _ := by
  rw [act,map_id,read_id]

theorem act_comp (g : N →+ O) (f : M →+ N) X :
    J.act (g.comp f) X = (J.act g X).comp (J.act f X) := by
  rw [act,map_comp]
  exact J.read_comp (J.safe_map g X) (J.safe_map f X)

theorem act_sum (f g : M →+ N) X :
    J.act (f+g) X = (J.act f X).plus (J.act g X) := by
  rw [act,map_sum]
  exact J.read_add (J.safe_map f X) (J.safe_map g X)

theorem thin_act (f : M →+ N) (l : X ≤ Y) :
    (J.thin N l).comp (J.act f Y) = (J.act f X).comp (J.thin M l) := by
  unfold thin act
  rw [← J.read_comp (J.safe_plain N l) (J.safe_map f Y),J.cross,
    J.read_comp (J.safe_map f X) (J.safe_plain M l)]

theorem thinner_act (f : M →+ N) (l : X ≤ Y) v y :
    (J.thin N l).loc v ((J.act f Y).loc v y) =
      (J.act f X).loc v ((J.thin M l).loc v y) :=
  congrArg (fun t => t.loc v y) (J.thin_act f l)

theorem thin_nom (M) (l : X ≤ Y) x :
    (J.thin M l).glob (J.nom M Y x) = J.nom M X x := by
  apply (J.on ..).mono
  erw [←(J.sync_plain M l).stamp, J.opens,J.opens,J.fits_plain M l .zero _]
  rfl

theorem act_nom (f : M →+ N) X x :
    (J.act f X).glob (J.nom M X x) = J.nom N X (S.nominal.map f x) := by
  apply (J.on ..).mono
  erw [←(J.sync_map f X).stamp,J.opens,J.opens,J.fits_map f X .zero _]
  rfl

theorem thin_tail (M) (l : X ≤ Y) v d (h : X.root = Y.root ∨ d = 0) :
    (J.fil M Y).tail v d ≤ ((J.fil M X).tail v d).comap ((J.thin M l).loc v) := by
  apply (J.sync_plain M l).tail (J.on ..) (J.on ..)
  rcases h with e|rfl
  · exact (J.fare_plain M l).same (J.root _ _) rfl e.symm _ _
  · exact (J.fare_plain M l).zero (J.root _ _) rfl _

theorem act_moves (f : M →+ N) X v d :
    (J.port M X).raft.Moves (J.port N X).raft (J.map f X) v d d :=
  (J.fare_map f X).same (J.root _ _) rfl rfl _ _

theorem act_tail (f : M →+ N) X v d :
    (J.fil M X).tail v d ≤ ((J.fil N X).tail v d).comap ((J.act f X).loc v) :=
  (J.sync_map f X).tail (J.on ..) (J.on ..) (J.act_moves f X v d)

end Spine
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP
