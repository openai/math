module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Descend

/-!
# Compatible tower maps

Like `TowerEnd`, but allow fee and distinct source and target. Compose
levelwise, then descend (on a live slot the intermediate object may
lack the corresponding liveness hypothesis).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory CategoryTheory.Limits

namespace BSD.SharedCat

variable {T C : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable [Category* C] [Preadditive C] [HasCokernels C]
variable {F G H : T ⥤ C} {d e : T} {ps qs rs : List (Cut T)}

open QSlot

theorem QSlot.Live.exists_common_level (p : Live F ps qs) (q : Live G ps rs) :
    ∃ n, Restr F (QSlot.level ps n) qs ∧ Restr G (QSlot.level ps n) rs := by
  obtain ⟨n,hn⟩ := p.exists_level
  obtain ⟨m,hm⟩ := q.exists_level
  exact ⟨max n m, (.trans (.level F ps (le_max_left ..)) hn),
    (.trans (.level G ps (le_max_right ..)) hm)⟩

/-- Compatible system of maps on live slots. -/
structure TowerSat (F G : T ⥤ C) (ps : List (Cut T)) (d : T) where
  slot {qs : _} : Live F ps qs → Live G ps qs → Sat (QSlot F qs) (QSlot G qs) d
  descend {qs rs : _} (p q) (hp : Restr F qs rs) (hq : Restr G qs rs) :
    (slot p q).descend hp hq = slot (p.res hp) (q.res hq)

namespace TowerSat

variable (f g : TowerSat F G ps d)
variable (p : Live F ps qs) (q : Live G ps qs)

@[reassoc] lemma res_slot (hp : Restr F qs rs) (hq : Restr G qs rs) (x y h) :
    (QSlot.res F _ _ hp).app x ≫ (f.slot (p.res hp) (q.res hq)).app x y h =
      (f.slot p q).app x y h ≫ (QSlot.res G _ _ hq).app y :=
  (Sat.descend_eq_iff ..).mp (f.descend p q hp hq) ..

abbrev atLevel (f : TowerSat F G ps d) (n : ℕ) :
    Sat (QSlot F (level ps n)) (QSlot G (level ps n)) d :=
  f.slot (.level F ps n) (.level G ps n)

theorem slot_injective : Function.Injective (fun f : TowerSat F G ps d => @f.slot) := by
  rintro ⟨f,hf⟩ ⟨g,hg⟩ (e : @f = @g)
  subst g
  rfl

@[ext] lemma ext {f g : TowerSat F G ps d}
    (h : ∀ n, f.atLevel n = g.atLevel n) : f = g := by
  apply slot_injective
  funext qs p q
  obtain ⟨n,hp,hq⟩ := p.exists_common_level q
  change f.slot p q = g.slot p q
  rw [← f.descend (.level F ps n) (.level G ps n) hp hq,
    ← g.descend (.level F ps n) (.level G ps n) hp hq]
  exact congrArg (fun k => k.descend hp hq) (h n)


instance : Zero (TowerSat F G ps d) :=
  ⟨⟨fun _ _ => 0, by intros; simp⟩⟩
instance : Add (TowerSat F G ps d) :=
  ⟨fun f g => ⟨fun p q => f.slot p q + g.slot p q, by intros; simp [descend]⟩⟩
instance : Neg (TowerSat F G ps d) :=
  ⟨fun f => ⟨fun p q => -f.slot p q, by intros; simp [descend]⟩⟩
instance : Sub (TowerSat F G ps d) :=
  ⟨fun f g => ⟨fun p q => f.slot p q - g.slot p q, by intros; simp [descend]⟩⟩
instance : SMul ℕ (TowerSat F G ps d) :=
  ⟨fun n f => ⟨fun p q => n • f.slot p q, by intros; simp [descend]⟩⟩
instance : SMul ℤ (TowerSat F G ps d) :=
  ⟨fun n f => ⟨fun p q => n • f.slot p q, by intros; simp [descend]⟩⟩

theorem atLevel_injective : Function.Injective (fun f : TowerSat F G ps d => f.atLevel) :=
  fun _ _ e => ext (congrFun e)

instance : AddCommGroup (TowerSat F G ps d) :=
  atLevel_injective.addCommGroup _ rfl (fun _ _ => rfl) (fun _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

@[simp] lemma slot_zero :
    (0 : TowerSat F G ps d).slot p q = 0 := rfl
@[simp] lemma slot_add :
    (f + g).slot p q = f.slot p q + g.slot p q := rfl
@[simp] lemma slot_neg :
    (-f).slot p q = -f.slot p q := rfl
@[simp] lemma slot_sub :
    (f - g).slot p q = f.slot p q - g.slot p q := rfl
@[simp] lemma slot_nsmul (n : ℕ) :
    (n • f).slot p q = n • f.slot p q := rfl
@[simp] lemma slot_zsmul (n : ℤ) :
    (n • f).slot p q = n • f.slot p q := rfl

def slotHom (p : Live F ps qs) (q : Live G ps qs) :
    TowerSat F G ps d →+ Sat (QSlot F qs) (QSlot G qs) d :=
  ⟨⟨fun f => f.slot p q, rfl⟩, fun _ _ => rfl⟩

lemma slot_sum {ι : Type*} (s : Finset ι) (f : ι → TowerSat F G ps d) :
    (∑ i ∈ s, f i).slot p q = ∑ i ∈ s, (f i).slot p q :=
  map_sum (slotHom p q) f s

def ofSat (ps : List (Cut T)) (f : Sat F G d) : TowerSat F G ps d :=
  ⟨fun {_} _ _ => f.qslot _, fun _ _ _ _ => by simp⟩

@[simp] lemma slot_ofSat (f : Sat F G d) : (ofSat ps f).slot p q = f.qslot qs := rfl

def id (F : T ⥤ C) (ps : List (Cut T)) : TowerSat F F ps 0 :=
  ⟨fun _ _ => Sat.id _, fun _ _ _ _ => by simp⟩

@[simp] lemma slot_id : (id F ps).slot p p = Sat.id _ := rfl

def relax (f : TowerSat F G ps d) (h : d ≤ e) : TowerSat F G ps e :=
  ⟨fun p q => (f.slot p q).relax h, fun _ _ _ _ => by simp [descend]⟩

@[simp] lemma slot_relax (h : d ≤ e) :
    (f.relax h).slot p q = (f.slot p q).relax h := rfl

def widen (f : TowerSat F G ps d) (h : ps ⊆ qs) : TowerSat F G qs d :=
  ⟨fun p q => f.slot (p.subset h) (q.subset h), fun _ _ _ _ => f.descend ..⟩

@[simp] lemma slot_widen (h : ps ⊆ rs) (pr : Live F rs qs) (qr : Live G rs qs) :
    (f.widen h).slot pr qr = f.slot (pr.subset h) (qr.subset h) := rfl

def ofEnd (a : TowerEnd F ps) : TowerSat F F ps 0 :=
  ⟨fun p _ => Sat.ofNat (TowerEnd.slot _ p a), by
    intro qs rs p _ h _
    apply Function.LeftInverse.injective Sat.ofNat_nat
    rw [Sat.nat_descend, Sat.nat_ofNat, Sat.nat_ofNat, TowerEnd.descend_slot]⟩

@[simp] lemma slot_ofEnd (a : TowerEnd F ps) :
    (ofEnd a).slot p p = Sat.ofNat (TowerEnd.slot qs p a) := rfl

section

variable (l : ∀ n : ℕ, Sat (QSlot F (level ps n)) (QSlot G (level ps n)) d)
variable (hl : ∀ {n m} (h : n ≤ m), (l m).descend (.level F ps h) (.level G ps h) = l n)

include hl in
theorem exists_levels : ∃ f : TowerSat F G ps d, ∀ n, f.atLevel n = l n := by
  have h {qs} (p : Live F ps qs) (q : Live G ps qs) :
      ∃ a : Sat (QSlot F qs) (QSlot G qs) d, ∀ n hp hq, (l n).descend hp hq = a := by
    obtain ⟨n,hp,hq⟩ := p.exists_common_level q
    exact ⟨_, fun m p' q' => show _ = (l n).descend hp hq by
      rw [← hl (le_max_left m n), ← hl (le_max_right m n)]
      simp⟩
  choose a ha using @h
  have hr {qs rs} (p q) (hp : Restr F qs rs) (hq : Restr G qs rs) :
      (a p q).descend hp hq = a (p.res hp) (q.res hq) := by
    obtain ⟨n,hp',hq'⟩ := p.exists_common_level q
    rw [← ha p q n hp' hq', Sat.descend_descend]
    apply ha
  refine ⟨⟨a,@hr⟩, fun n => ?_⟩
  change a _ _ = _
  rw [← ha (.level _ _ _) (.level _ _ _) n (.refl _ _) (.refl _ _), Sat.descend_self]

/-- From compatible maps on the level slots. -/
def ofLevels : TowerSat F G ps d := (exists_levels l hl).choose

@[simp] theorem atLevel_ofLevels (n : ℕ) : (ofLevels l hl).atLevel n = l n :=
  (exists_levels l hl).choose_spec n

end

/-- Composition, by levels. -/
def comp (f : TowerSat F G ps d) (g : TowerSat G H ps e) : TowerSat F H ps (d+e) :=
  ofLevels (fun n => (f.atLevel n).comp (g.atLevel n)) fun h => by
    rw [Sat.descend_comp _ _ _ (.level G ps h)]
    simp [atLevel,descend]

@[simp] lemma atLevel_comp (f : TowerSat F G ps d) (g : TowerSat G H ps e) (n : ℕ) :
    (f.comp g).atLevel n = (f.atLevel n).comp (g.atLevel n) :=
  atLevel_ofLevels ..

lemma slot_comp (f : TowerSat F G ps d) (g : TowerSat G H ps e)
    (p : Live F ps qs) (q : Live G ps qs) (r : Live H ps qs) :
    (f.comp g).slot p r = (f.slot p q).comp (g.slot q r) := by
  obtain ⟨n,hp,hq⟩ := p.exists_common_level q
  obtain ⟨m,hr⟩ := r.exists_level
  have e := congrArg (fun w => w.descend ((Restr.level F ps (le_max_left n m)).trans hp)
    ((Restr.level H ps (le_max_right n m)).trans hr)) (atLevel_comp f g (max n m))
  rw [Sat.descend_comp _ _ _ ((Restr.level G ps (le_max_left n m)).trans hq)] at e
  simpa only [atLevel,descend] using e

end TowerSat
end BSD.SharedCat

end OAI.NumberTheory.BirchSwinnertonDyer
