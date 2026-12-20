module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.Bundle
public import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.Gen
public import OAI.NumberTheory.Transcendence.Geo.ModSh.TopMap

/-! # Sheaf of sections of a bundle -/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Function OAI.NumberTheory.Transcendence
open Topology Filter

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Lift

namespace Bundle

variable {X Y : Scheme.{0}} {F G : Bundle X} {R S : Type} [CommRing R] [IsLocalRing R]
  [CommRing S] [IsLocalRing S] {x y : X}

abbrev Raw (F : Bundle X) := ∀ x : X, F.fiber (X.ptOs x)

def gen (F : Bundle X) (h : y ⤳ x) :
    F.fiber (X.ptOs x) →ₛₗ[X.generizationOs h] F.fiber (X.ptOs y) :=
  F.map _ (X.ptOs_map_generizationOs h)

def RegAt (F : Bundle X) (x : X) (t : F.Raw) : Prop :=
  ∀ᶠ z in 𝓝 x, ∀ (y : X) (h : y ⤳ z), F.gen h (t z) = t y

lemma RegAt.gen {t : F.Raw} (ht : F.RegAt x t) (h : y ⤳ x) :
    F.gen h (t x) = t y := ht.self_of_nhds _ h

namespace Frame

variable {U : X.Opens} {I : Type} (c : F.Frame U I)

def atOs (x : X) : F.fiber (X.ptOs x) →ₗ[X.Os x] (I → X.Os x) := by
  classical
  exact if h : x ∈ U then c.coord _ (by rw [Scheme.pt.support_ptOs]; exact h) else 0

lemma bij_atOs (hx : x ∈ U) : Bijective (c.atOs x) := by
  unfold atOs
  rw [dite_eq_left hx]
  apply c.bij

lemma gen_atOs (hx : x ∈ U) (h : y ⤳ x) (v : F.fiber (X.ptOs x)) (i : I) :
    c.atOs y (F.gen h v) i = X.generizationOs h (c.atOs x v i) := by
  unfold atOs
  rw [dite_eq_left hx, dite_eq_left (show y ∈ U from h.mem_open U.isOpen hx)]
  exact c.natural _ _ _ (X.ptOs_map_generizationOs h) v i

lemma regAt_iff [IsLocallyNoetherian X] [Finite I] (hx : x ∈ U) (t : F.Raw) :
    F.RegAt x t ↔ ∀ i, X.RegAt x (fun z => c.atOs z (t z) i) := by
  constructor
  · intro ht i
    apply X.regAt_of_gen
    filter_upwards [ht, U.isOpen.mem_nhds hx] with z hz hu y h
    rw [← c.gen_atOs hu, hz y h]
  · intro ht
    filter_upwards [eventually_all.mpr (fun i => (ht i).eventually),
      U.isOpen.mem_nhds hx] with z hz hu y h
    apply (c.bij_atOs (h.mem_open U.isOpen hu)).1
    funext i
    rw [c.gen_atOs hu]
    exact (hz i).generizationOs h

end Frame

variable [IsLocallyNoetherian X]

lemma exists_regAt (F : Bundle X) [Framed F] (v : F.fiber (X.ptOs x)) :
    ∃ t : F.Raw, F.RegAt x t ∧ t x = v := by
  obtain ⟨U, hx, I, hI, ⟨c⟩⟩ := Framed.frames (F := F) x
  choose s hs e using fun i => X.exists_regAt (c.atOs x v i)
  choose t et using show ∀ z : X, ∃ w, z ∈ U → c.atOs z w = fun i => s i z from by
    intro z
    by_cases hz : z ∈ U
    · obtain ⟨w, hw⟩ := (c.bij_atOs hz).2 (fun i => s i z)
      exact ⟨w, fun _ => hw⟩
    · exact ⟨0, fun h => (hz h).elim⟩
  refine ⟨t, (c.regAt_iff hx t).mpr (fun i => (hs i).congr ?_), (c.bij_atOs hx).1 ?_⟩
  · filter_upwards [U.isOpen.mem_nhds hx] with z hz
    rw [et z hz]
  · exact (et x hx).trans (funext e)

lemma RegAt.eventuallyEq [Framed F] {s t : F.Raw} (hs : F.RegAt x s)
    (ht : F.RegAt x t) (e : s x = t x) : ∀ᶠ z in 𝓝 x, s z = t z := by
  obtain ⟨U, hx, I, hI, ⟨c⟩⟩ := Framed.frames (F := F) x
  rw [c.regAt_iff hx] at hs ht
  filter_upwards [U.isOpen.mem_nhds hx,
    eventually_all.mpr (fun i => (hs i).eventuallyEq (ht i) (by rw [e]))] with z hz ez
  exact (c.bij_atOs hz).1 (funext ez)

def germData (F : Bundle X) [Framed F] : ModSh.GermData X.𝒪 (fun x => F.fiber (X.ptOs x)) where
  RegAt := F.RegAt
  eventually h := eventually_eventually_nhds.mpr h
  congr h e := by
    filter_upwards [h, eventually_eventually_nhds.mpr e] with z hz ez y g
    rw [← ez.self_of_nhds, hz y g]
    exact (ez.filter_mono g).self_of_nhds
  exists_regAt := exists_regAt F
  local_eq := RegAt.eventuallyEq
  zero := Eventually.of_forall fun _ _ _ => map_zero _
  add hs ht := by
    filter_upwards [hs, ht] with z hz gz y g
    rw [Pi.add_apply, map_add, hz y g, gz y g]; rfl
  neg hs := by
    filter_upwards [hs] with z hz y g
    rw [Pi.neg_apply, map_neg, hz y g]; rfl
  smul {p a s} ha hs := by
    filter_upwards [(X.regAt_𝒪.mp ha).eventually, hs] with z hz gz y g
    change F.gen g (a z • _) = _
    rw [LinearMap.map_smulₛₗ, hz.generizationOs, gz y g]; rfl

def sheaf (F : Bundle X) [Framed F] : ModSh X.𝒪 := F.germData.modSh

attribute [local implicit_reducible] sheaf

lemma regAt_iff (F : Bundle X) [Framed F] {s : F.Raw} :
    F.sheaf.RegAt x s ↔ F.RegAt x s :=
  F.germData.regAt_modSh

variable [Framed F] [Framed G]

def Hom.sheaf (u : F.Hom G) : F.sheaf.Hom G.sheaf :=
  ModSh.HomRegOn.hom (f := fun x => u.app (X.ptOs x)) (by
    intro x _ t ht
    apply G.regAt_iff.mpr
    filter_upwards [F.regAt_iff.mp ht] with z hz y g
    change G.gen g (u.app _ _) = u.app _ _
    rw [← hz y g]
    exact (u.natural _ (X.ptOs_map_generizationOs g) _).symm)

omit [Framed F] [IsLocallyNoetherian X] in
lemma map_congr {x : X.pt R} {y : X.pt S} {φ ψ : R →+* S}
    {h : x.map φ = y} {g : x.map ψ = y} (e : φ = ψ) (v : F.fiber x) :
    F.map φ h v = F.map ψ g v := by cases e; rfl

def pullSheaf [IsLocallyNoetherian Y] (F : Bundle X) [Framed F] (f : Y ⟶ X) :
    ModSh.Map f.map𝒪 F.sheaf (F.pull f).sheaf where
  stalk y := F.map (f.mapOs y) (Scheme.pt_ptOs f y).symm
  good := Sheets.map_pull_iff.mpr (by
    intro y s hs
    apply (F.pull f).regAt_iff.mpr
    filter_upwards [(f.continuous.tendsto y).eventually (F.regAt_iff.mp hs)] with z hz w g
    change F.map _ _ (F.map _ _ (s (f z))) = F.map _ _ (s (f w))
    rw [← hz _ (g.map f.continuous)]
    unfold gen
    rw [map_map, map_map]
    exact map_congr (f.mapOs_comp_gen g).symm _)

def unitHom (X : Scheme.{0}) [IsLocallyNoetherian X] : (unit X).sheaf.Hom X.𝒪.self :=
  ModSh.HomRegOn.hom (f := fun _ => LinearMap.id) (fun _ _ _ hs =>
    X.regAt_𝒪.mpr (X.regAt_of_gen _ _ ((unit X).regAt_iff.mp hs)))

def eval (s : F.sheaf.Sections) (x : X.pt R) : F.fiber x :=
  F.map x.evalOs x.ptOs_map_evalOs (s _ ())

lemma map_eval (s : F.sheaf.Sections) {x : X.pt R} {y : X.pt S}
    (φ : R →+* S) (e : x.map φ = y) :
    F.map φ e (eval s x) = eval s y := by
  have g : y.support ⤳ x.support := by subst y; exact x.specializes_support_map φ
  unfold eval
  rw [← (F.regAt_iff.mp (s.isGlobal.regAt x.support)).gen g]
  unfold gen
  rw [map_map, map_map]
  exact map_congr (Scheme.pt.evalOs_comp_gen φ e g).symm _

lemma eval_ptOs (s : F.sheaf.Sections) (z : X) :
    eval s (X.ptOs z) = s z () := by
  have g : z ⤳ (X.ptOs z).support := by rw [Scheme.pt.support_ptOs]
  refine Eq.trans ?_ ((F.regAt_iff.mp (s.isGlobal.regAt _)).gen g)
  unfold eval gen
  apply map_congr
  apply Scheme.ptOs_map_injective
  rw [Scheme.pt.ptOs_map_evalOs, Scheme.ptOs_map_generizationOs]

lemma exists_section
    (v : ∀ {R : Type} [CommRing R] [IsLocalRing R] (x : X.pt R), F.fiber x)
    (nat : ∀ {R S : Type} [CommRing R] [IsLocalRing R] [CommRing S] [IsLocalRing S]
      {x : X.pt R} {y : X.pt S} (φ : R →+* S) (e : x.map φ = y),
      F.map φ e (v x) = v y) :
    ∃ s : F.sheaf.Sections, ∀ {R : Type} [CommRing R] [IsLocalRing R] (x : X.pt R),
      eval s x = v x := by
  have h : F.sheaf.sheets.Global (fun z => v (X.ptOs z)) :=
    Sheets.global_of_regAt (fun z => F.regAt_iff.mpr (Eventually.of_forall fun w y g =>
      nat _ (X.ptOs_map_generizationOs g)))
  exact ⟨Sheets.mkGlobal _ _ h, fun x => nat _ x.ptOs_map_evalOs⟩

def unitEquiv (X : Scheme.{0}) [IsLocallyNoetherian X] :
    (unit X).sheaf.Equiv X.𝒪.self :=
  ModSh.Equiv.ofBijective (unitHom X) (fun _ => bijective_id)

lemma Hom.eval (u : F.Hom G) (s : F.sheaf.Sections) (x : X.pt R) :
    Bundle.eval (u.sheaf.sections s) x = u.app x (Bundle.eval s x) :=
  (u.natural _ x.ptOs_map_evalOs _).symm

end Bundle

end OAI.AlgebraicGeometry.FunctionFieldBSD.Lift
