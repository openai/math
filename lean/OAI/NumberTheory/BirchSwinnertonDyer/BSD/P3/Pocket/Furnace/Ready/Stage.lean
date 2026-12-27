module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket.Furnace.Ready.Rows

/-!
# Pocket: solution readings and the state filtration

A stage D of the cell system. On a face:

* `pool` solutions (FM-level).
* `tone`: reading a solution into a cell or overlap.
* `chord`: the state filtration, ready by solution extension
  and uniqueness of overlap given earlier states' readings.
* This makes the image of the readings representable by an object,
  even with filtration in that category. Moreover these objects form
  a diagram D over the simplex: a solution on one face also serves
  on a larger face, compatibly with vanishing.
  We thus get `scene`: D with its presentation by the solutions,
  with `see` the resulting map.
* `measure` from ambient. Transport collar and marker properties.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket.Furnace.Ready
open _root_.CategoryTheory CategoryTheory Limits SharedCat SharedCat.FM

variable {C : Type*} [Category* C] [Abelian C] [PartialLength C]
  {I P κ : Type*} [LinearOrder I] [Preorder P] [LinearOrder κ]
  {V : Finset ℝ} {E : Faces V ⥤ C}
  {S : Type*} [AddCommGroup S] [Module (R C) S]
  {k : Kit I P} {r : Rack I P κ}
  {F : Furnace E S k r} (h : F.Ready) {m : Finset ℝ}

section Solutions

variable (p : k.Stage m) {s t : Faces V}

variable (F) in
open Classical in
/-- The solutions, padded by zero. -/
def pool (s : Faces V) : Submodule (R C) S :=
  if m ⊆ s.val then F.sol p s else ⊥

section
variable (s)

/-- Reading of one solution coordinate at a state. -/
def tone (a : I) (o : Bool) :=
  (h.view p a o s).comp (F.atCell a s)

lemma tone_zero (a o x) :
    h.tone p s a o x = 0 ↔ (m ⊆ s.val → F.atCell a s x ∈ F.veil p a s o) :=
  h.view_zero ..

lemma tone_trim (a x) :
    ap ((h.trim p a).app s) (h.tone p s a false x) = h.tone p s a true x :=
  h.view_trim ..
end

include h in
lemma stocked (hs : m ⊆ s.val) : F.Solves p s := h.solves _ _ p.prop _ hs

lemma ancestor (a) {x} (hx : x ∈ pool F p s)
    (hb : ∀ b < a, F.pack b ⊆ F.pack a → h.tone p s b false x = 0) :
    h.tone p s a true x = 0 := by
  rw [tone_zero]
  intro hs
  rw [pool,_root_.ite_eq_left hs] at hx
  exact (h.stocked p hs).ancestor a x hx
    (fun b l sub => (h.tone_zero ..).mp (hb b l sub) hs)

lemma give (a) (y) (hy : h.view p a true s y = 0) :
    ∃ x ∈ pool F p s, (∀ b < a, h.tone p s b false x = 0) ∧
      h.tone p s a false x = h.view p a false s y := by
  by_cases hs : m ⊆ s.val
  · rw [pool,_root_.ite_eq_left hs]
    obtain ⟨x,hx,hb,e⟩ := (h.stocked p hs).onto a y ((h.view_zero ..).mp hy hs)
    exact ⟨x,hx,(fun b l => (h.tone_zero ..).mpr fun _ => hb b l),
      sub_eq_zero.mp (by
        change h.view p a false s _ - _ = 0
        rw [← map_sub]
        exact (h.view_zero ..).mpr fun _ => e)⟩
  · exact ⟨0,Submodule.zero_mem _,fun _ _ => map_zero _, by rw [map_zero,eq_comm,view_zero]; tauto⟩

lemma tone_edge {a} (f : s ⟶ t) (hs : On F m a s) {x} (hx : x ∈ pool F p s) :
    ap ((h.row p a false).map f) (h.tone p s a false x) = h.tone p t a false x := by
  simp only [tone,LinearMap.comp_apply]
  rw [h.view_edge p a _ f hs, ← sub_eq_zero, ← map_sub,view_zero]
  rw [pool,_root_.ite_eq_left hs.1] at hx
  exact fun _ => (h.stocked p hs.1).outside f x hx a hs.2

include h in
lemma upward (f : s ⟶ t) : pool F p s ≤ pool F p t := by
  unfold pool
  split
  · rename_i hs
    rw [_root_.ite_eq_left (hs.trans f.le)]
    exact (h.stocked p hs).upward t f.le
  · exact bot_le

section
variable {p} {q : k.Stage m}

lemma tone_drop (le : p ≤ q) (a o) (s x) :
    ap ((h.rowDrop le a o).app s) (h.tone q s a o x) = h.tone p s a o x :=
  h.view_drop ..

include h in
lemma smaller (le : p ≤ q) (s) : pool F q s ≤ pool F p s := by
  unfold pool
  split
  · exact (h.moves le s ‹_›).sol_le
  · exact bot_le

end

/-- The state filtration for the term on a face. -/
def chord (s : Faces V) : Ribbon C (pool F p s) I where
  tooth a := {
    live := True
    Q := (h.row p a false).obj s
    K := (h.L p a).obj s
    ι := (h.inc p a).app s
    peek := (h.tone p s a false).comp (pool F p s).subtype
  }

variable [Fintype I]

lemma chord_ready (s) : (h.chord p s).Ready Finset.univ := by
  intro a _ _
  have e := (h.row_ses p a).app s
  refine ⟨e.mono,fun x hb => ?_,fun y => ?_⟩
  · apply (e.el (h.tone p s a false x.val)).mp
    rw [tone_trim]
    exact h.ancestor p a x.prop fun b l _ => hb b (Finset.mem_univ _) l trivial
  · obtain ⟨z,hz⟩ := h.view_onto p a false s (ap ((h.inc p a).app s) y)
    obtain ⟨x,hx,hb,r⟩ := h.give p a z (by
      rw [← view_trim,hz,← ap_comp,e.zero,ap_zero])
    exact ⟨⟨x,hx⟩, fun b _ l _ => hb b l,r.trans hz⟩

lemma chord_blank (s) (x) :
    (h.chord p s).Blank Finset.univ x ↔ ∀ a, h.tone p s a false x.val = 0 :=
  ⟨fun hx a => hx a (Finset.mem_univ _) trivial,fun hx a _ _ => hx a⟩

lemma has_scene :
    ∃ R : Screen C (fun s => ↥(pool F p s)),
      (∀ s x, R.read s x = 0 ↔ (h.chord p s).Blank Finset.univ x) ∧
      R.Acts (fun f => Submodule.inclusion (h.upward p f)) := by
  refine Screen.descend _ (fun s => (h.chord_ready p s).lens)
    (fun f => Submodule.inclusion (h.upward p f)) ?_ ?_ (fun _ _ _ => rfl)
  · intro s t f x hb
    rw [chord_blank] at hb ⊢
    intro a
    change h.tone p t a false x.val = 0
    have hx := x.prop
    by_cases hs : m ⊆ s.val
    · have hx' : x.val ∈ F.sol p s := (show pool F p s ≤ _ from le_of_eq (_root_.ite_eq_left hs)) hx
      rw [tone_zero]
      exact fun _ => (h.stocked p hs).transfers t f.le x.val hx'
        (fun b => (h.tone_zero ..).mp (hb b) hs) a
    · have hx' : x.val = 0 :=
        (show pool F p s ≤ ⊥ from le_of_eq (_root_.ite_eq_right hs)) hx
      rw [hx',map_zero]
  · intro s x
    rw [chord_blank]
    exact fun a => show h.tone p s a false (x.val - x.val) = 0 by rw [sub_self,map_zero]

/-- Solution readings represent a diagram. -/
def scene := (h.has_scene p).choose

abbrev D := (h.scene p).D
abbrev see := (h.scene p).read

lemma see_test (s x) : h.see p s x = 0 ↔ (h.chord p s).Blank Finset.univ x :=
  (h.has_scene p).choose_spec.1 ..

lemma see_zero (s x) : h.see p s x = 0 ↔ ∀ a, h.tone p s a false x.val = 0 := by
  rw [see_test,chord_blank]

lemma see_eq (s x y) :
    h.see p s x = h.see p s y ↔ ∀ a, h.tone p s a false x.val = h.tone p s a false y.val := by
  rw [← sub_eq_zero,← map_sub,see_zero]
  simp [sub_eq_zero]

lemma see_acts : (h.scene p).Acts (fun f => Submodule.inclusion (h.upward p f)) :=
  (h.has_scene p).choose_spec.2

lemma see_map (f : s ⟶ t) (x) :
    ap ((h.D p).map f) (h.see p s x) = h.see p t ⟨x.val,h.upward p f x.prop⟩ :=
  h.see_acts p f x

lemma see_onto (s) : Function.Surjective (h.see p s) := (h.scene p).onto s

variable {p} {q : k.Stage m}

lemma has_drop (le : p ≤ q) :
    ∃ d : h.D q ⟶ h.D p, ∀ s x,
      ap (d.app s) (h.see q s x) = h.see p s (Submodule.inclusion (h.smaller le s) x) := by
  refine Screen.Acts.compare (h.see_acts q) (h.see_acts p)
    (fun _ => Submodule.inclusion _) ?_ (fun _ _ => rfl)
  intro s x hx
  refine (h.see_zero ..).mpr fun a => ?_
  change h.tone p s a false x.val = _
  rw [← h.tone_drop le,(h.see_zero ..).mp hx a,map_zero]

/-- Stage comparison. -/
def drop (le : p ≤ q) : h.D q ⟶ h.D p := (h.has_drop le).choose

lemma see_drop (le : p ≤ q) (s x) :
    ap ((h.drop le).app s) (h.see q s x) =
      h.see p s ⟨x.val,h.smaller le s x.prop⟩ :=
  (h.has_drop le).choose_spec ..

lemma D_ext {B} {f g : h.D p ⟶ B}
    (e : ∀ s x, ap (f.app s) (h.see p s x) = ap (g.app s) (h.see p s x)) :
    f = g := (h.scene p).ext e

lemma drop_self (p : k.Stage m) : h.drop (le_refl p) = 𝟙 _ :=
  h.D_ext (by simp [see_drop])

lemma drop_trans {p q t : k.Stage m} (l : p ≤ q) (l' : q ≤ t) :
    h.drop (l.trans l') = h.drop l' ≫ h.drop l :=
  h.D_ext (by simp [see_drop])

end Solutions

variable [Fintype I]

lemma asleep_D (p : k.Stage m) (hp : k.asleep m p) : IsZero (h.D p) := by
  rw [Functor.isZero_iff]
  intro s
  rw [FM.isZero_iff]
  refine (h.see_onto p s).forall.mpr fun x => (h.see_zero ..).mpr fun a => ?_
  rw [tone_zero]
  intro hs
  rw [h.asleep _ _ p.prop hp s hs a]
  exact Submodule.mem_top

/-- Marking at the *same* knob leaves supported readings unchanged. -/
lemma marker (p : k.Stage m) (hq : k.ok ∅ p) :
    (∀ s : Faces V, ¬m ⊆ s.val → IsZero ((h.D p).obj s)) ∧
    ∃ f : h.D p ⟶ h.D ⟨p.1,hq⟩, ∀ s : Faces V, m ⊆ s.val → IsIso (f.app s) := by
  constructor
  · intro s off
    rw [FM.isZero_iff]
    exact (h.see_onto p s).forall.mpr fun x =>
      (h.see_zero ..).mpr fun a => (h.tone_zero ..).mpr fun hs => (off hs).elim
  let q : k.Stage ∅ := ⟨p.1,hq⟩
  have sub s : pool F p s ≤ pool F q s := by
    unfold pool
    rw [_root_.ite_eq_left (Finset.empty_subset _)]
    split
    · exact le_rfl
    · exact bot_le
  let incl s := Submodule.inclusion (sub s)
  have eq s x : h.see p s x = 0 ↔ h.see q s (incl s x) = 0 := by
    by_cases hs : m ⊆ s.val
    · simp only [see_zero,tone_zero,hs,Finset.empty_subset,true_implies]
      rfl
    · have : x = 0 := Subtype.ext ((show pool F p s ≤ ⊥ from le_of_eq (_root_.ite_eq_right hs)) x.prop)
      simp [this]
  obtain ⟨f,hf⟩ := Screen.Acts.compare (h.see_acts p) (h.see_acts q) incl
    (fun s x => (eq s x).mp) (fun _ _ => rfl)
  refine ⟨f,fun s hs => ?_⟩
  change ∀ s x, ap (f.app s) (h.see p s x) = h.see q s (incl s x) at hf
  have mono : Mono (f.app s) := by
    rw [FM.mono_iff_injective,injective_iff_map_eq_zero]
    exact (h.see_onto p s).forall.mpr fun x => by rw [hf,eq]; exact id
  have epi : Epi (f.app s) := by
    have le : pool F q s ≤ pool F p s := by simp [pool,hs,q]
    rw [FM.epi_iff_surjective]
    intro y
    obtain ⟨x,rfl⟩ := h.see_onto q s y
    exact ⟨_,hf s ⟨_, le x.prop⟩⟩
  exact isIso_of_mono_of_epi _

/-- Representatives for diagonal readings. -/
def voice (p : k.Stage ∅) (s : Faces V) :
    El (E.obj s) →ₗ[R C] pool F p s :=
  (F.diag s).codRestrict _ (fun x => by
    rw [pool,_root_.ite_eq_left (Finset.empty_subset _)]
    exact (h.stocked p (Finset.empty_subset _)).diag_mem x)

omit [Fintype I] in
include h in
lemma diag (a s x) :
    F.atCell a s (F.diag s x) = x := by
  rw [h.diag_at a (𝟙 s) x,E.map_id,ap_id]

lemma measurement (p : k.Stage ∅) :
    ∃ f : E ⟶ h.D p, ∀ s x, ap (f.app s) x = h.see p s (h.voice p s x) := by
  let leg s : E.obj s ⟶ (h.D p).obj s := ofEl ((h.see p s).comp (h.voice p s))
  have eq s x : ap (leg s) x = h.see p s (h.voice p s x) := by
    unfold leg
    rw [ap_ofEl,LinearMap.comp_apply]
  refine ⟨⟨leg,?_⟩,eq⟩
  intro s t f
  apply ap_ext
  intro x
  rw [ap_comp,ap_comp,eq,eq,see_map,see_eq]
  intro a
  change h.view p a false t (F.atCell a t (F.diag t _)) =
    h.view p a false t (F.atCell a t (F.diag s x))
  rw [h.diag,h.diag_at a f]

/-- Diagonal measurement of ambient sections. -/
def measure (p : k.Stage ∅) : E ⟶ h.D p := (h.measurement p).choose

lemma measure_app (p : k.Stage ∅) (s x) :
    ap ((h.measure p).app s) x = h.see p s (h.voice p s x) :=
  (h.measurement p).choose_spec ..

lemma measure_drop {p q : k.Stage ∅} (le : p ≤ q) :
    h.measure q ≫ h.drop le = h.measure p := by
  ext s
  rw [NatTrans.comp_app]
  apply ap_ext
  intro x
  rw [ap_comp,measure_app]
  exact (h.see_drop le s (h.voice _ _ x)).trans (h.measure_app p _ x).symm

lemma detect_measure (g : k.Legal) (s x)
    (hx : ∀ n, ap ((h.measure (g.narrow n)).app s) x = 0) : x = 0 := by
  apply h.detect
  intro n a
  have hz := hx n
  rw [measure_app,see_zero] at hz
  have hy := (h.tone_zero ..).mp (hz a) (Finset.empty_subset _)
  change F.atCell a s (F.diag s x) ∈ _ at hy
  rw [h.diag] at hy
  exact hy

lemma collar_measure (g : k.Legal) (s) (x : ∀ n, El ((h.D (g.wide n)).obj s))
    (hx : ∀ i j (l : i ≤ j), ap ((h.drop (g.wide_mono l)).app s) (x j) = x i) :
    ∃ y, ∀ i, ap ((h.measure (g.narrow i)).app s) y =
      ap ((h.drop (g.widen i)).app s) (x i) := by
  choose z hz using fun i => h.see_onto _ _ (x i)
  have sub i : pool F (g.wide i) s ≤ F.sol (k.wide i) s :=
    le_of_eq (_root_.ite_eq_left (Finset.empty_subset _))
  obtain ⟨y,hy⟩ := h.collar s (fun i => (z i).val) (fun i => sub i (z i).prop) fun i j l a => by
    have e := hx i j l
    rw [← hz j,← hz i,see_drop,see_eq] at e
    exact (h.tone_zero (g.wide i) s a false _).mp
      (by rw [map_sub,sub_eq_zero]; exact e a) (Finset.empty_subset _)
  refine ⟨y,fun i => ?_⟩
  symm
  rw [← hz,measure_app,see_drop,see_eq]
  intro a
  change h.view _ _ _ _ (F.atCell _ _ (z i).val) =
    h.view _ _ _ _ (F.atCell _ _ (F.diag s y))
  rw [h.diag,← sub_eq_zero, ← map_sub,view_zero]
  exact fun _ => hy i a

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket.Furnace.Ready
