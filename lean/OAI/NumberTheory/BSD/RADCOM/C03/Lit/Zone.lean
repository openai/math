module
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.Bill

/-! # Zones

A zone at a rational place is a finite union of sectors.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM

open Filter

structure Zone (r : RP) where
  carrier : Set (Abs r)
  field : ∃ F : NF, ∀ ⦃v w : Abs r⦄, v.restr F = w.restr F → (v ∈ carrier ↔ w ∈ carrier)

variable {r : RP} {F : NF} {g h : Ground}

namespace Zone

instance : SetLike (Zone r) (Abs r) :=
  ⟨carrier, by rintro ⟨⟩ ⟨⟩ e; cases e; rfl⟩

instance : PartialOrder (Zone r) := .lift _ SetLike.coe_injective

instance : IsConcreteLE (Zone r) (Abs r) := ⟨Iff.rfl⟩

variable {S T : Zone r}

@[ext] lemma ext (h : ∀ v : Abs r, v ∈ S ↔ v ∈ T) : S = T := SetLike.ext h

def Over (S : Zone r) (g : Ground) : Prop :=
  ∀ ⦃v w : Abs r⦄, g.Same v w → (v ∈ S ↔ w ∈ S)

lemma exists_over (S : Zone r) : ∃ F : NF, S.Over F := S.field

@[simp] lemma over_all (S : Zone r) : S.Over ⊤ := by simp [Over]

lemma Over.mono (hS : S.Over g) (le : g ≤ h) : S.Over h :=
  fun _ _ p => hS (p.mono le)

lemma Over.eventually (hS : S.Over g) : ∀ᶠ (F : NF) in g.viaNF, S.Over F := by
  cases g with
  | top =>
    obtain ⟨F,hF⟩ := S.exists_over
    exact (eventually_ge_atTop F).mono fun _ h => hF.mono (WithTop.coe_le_coe.mpr h)
  | coe => simpa using hS

lemma eventually_over (S : Zone r) : ∀ᶠ (F : NF) in atTop, S.Over F :=
  S.over_all.eventually

lemma Over.restr (hS : S.Over F) {v w : Abs r} (e : v.restr F = w.restr F) :
    v ∈ S ↔ w ∈ S := hS e

lemma Over.lift (hS : S.Over F) (v : Abs r) : (v.restr F).lift ∈ S ↔ v ∈ S :=
  hS.restr (by simp)

def zip (f : Prop → Prop → Prop) (S T : Zone r) : Zone r where
  carrier := {v | f (v ∈ S) (v ∈ T)}
  field := by
    obtain ⟨F,h,k⟩ := (S.eventually_over.and T.eventually_over).exists
    exact ⟨F, fun _ _ e => iff_of_eq (congrArg₂ f (propext (h e)) (propext (k e)))⟩

instance : Top (Zone r) := ⟨⟨Set.univ, ⊥, fun _ _ _ => Iff.rfl⟩⟩
instance : Bot (Zone r) := ⟨⟨∅, ⊥, fun _ _ _ => Iff.rfl⟩⟩
instance : Max (Zone r) := ⟨zip Or⟩
instance : Min (Zone r) := ⟨zip And⟩

instance : Compl (Zone r) := ⟨zip (fun _ b => ¬b) ⊥⟩
instance : SDiff (Zone r) := ⟨zip (fun a b => a ∧ ¬b)⟩
instance : HImp (Zone r) := ⟨zip (fun a b => a → b)⟩

instance : BooleanAlgebra (Zone r) :=
  SetLike.coe_injective.booleanAlgebra _ Iff.rfl Iff.rfl
    (fun _ _ => rfl) (fun _ _ => rfl) rfl rfl (fun _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl)

variable {v : Abs r}

@[simp] lemma mem_top (v : Abs r) : v ∈ (⊤ : Zone r) := trivial
@[simp] lemma notMem_bot (v : Abs r) : v ∉ (⊥ : Zone r) := id
@[simp] lemma mem_sup : v ∈ S ⊔ T ↔ v ∈ S ∨ v ∈ T := Iff.rfl
@[simp] lemma mem_inf : v ∈ S ⊓ T ↔ v ∈ S ∧ v ∈ T := Iff.rfl
@[simp] lemma mem_compl : v ∈ Sᶜ ↔ v ∉ S := Iff.rfl
@[simp] lemma mem_sdiff : v ∈ S \ T ↔ v ∈ S ∧ v ∉ T := Iff.rfl

@[simp] lemma over_top : (⊤ : Zone r).Over g := fun _ _ _ => Iff.rfl
@[simp] lemma over_bot : (⊥ : Zone r).Over g := fun _ _ _ => Iff.rfl

lemma Over.sup (hS : S.Over g) (hT : T.Over g) : (S ⊔ T).Over g :=
  fun _ _ e => or_congr (hS e) (hT e)

lemma Over.inf (hS : S.Over g) (hT : T.Over g) : (S ⊓ T).Over g :=
  fun _ _ e => and_congr (hS e) (hT e)

lemma Over.compl (hS : S.Over g) : (Sᶜ).Over g :=
  fun _ _ e => not_congr (hS e)

lemma Over.sdiff (hS : S.Over g) (hT : T.Over g) : (S \ T).Over g :=
  hS.inf hT.compl

lemma disjoint_iff : Disjoint S T ↔ ∀ ⦃v : Abs r⦄, v ∈ S → v ∉ T := by
  rw [disjoint_iff_inf_le]
  exact ⟨fun h _ a b => h ⟨a,b⟩, fun h _ p => h p.1 p.2⟩

@[simp] lemma mem_finset_sup {ι : Type*} (s : Finset ι) (f : ι → Zone r) (v : Abs r) :
    v ∈ s.sup f ↔ ∃ i ∈ s, v ∈ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s h ih => simp [ih]

/-- Global predicate on all abs values. -/
def Has (S : Zone r) {q : RP} (v : Abs q) : Prop :=
  ∃ e : q = r, (e ▸ v : Abs r) ∈ S

@[simp] lemma has_iff : S.Has v ↔ v ∈ S := by simp [Has]

variable {q : RP}
lemma Has.eq {u : Abs q} (h : S.Has u) : q = r := h.choose

lemma Over.has_iff (hS : S.Over g) {u u' : Abs q} (h : g.Same u u') :
    S.Has u ↔ S.Has u' := by
  by_cases eq : q = r
  · subst q
    simpa using hS h
  simp [Has,eq]

open Classical in
/-- Indicator of a zone as a bill. -/
def bill (S : Zone r) : Bill where
  fn _ u := if S.Has u then 1 else 0
  cofinite := by
    filter_upwards [eventually_cofinite_ne r] with q h u
    exact ite_eq_right (fun p => h p.eq)
  field := by
    obtain ⟨F,hF⟩ := S.exists_over
    exact ⟨F, fun _ _ _ e => if_congr (hF.has_iff e) rfl rfl⟩

open Classical in
lemma bill_apply (S : Zone r) (u : Abs q) : S.bill u = if S.Has u then 1 else 0 := rfl

open Classical in
lemma bill_here (S : Zone r) (v : Abs r) : S.bill v = if v ∈ S then 1 else 0 := by
  simp [bill_apply]

lemma bill_away (S : Zone r) (u : Abs q) (h : q ≠ r) : S.bill u = 0 := by
  simp [bill_apply,Has,h]

lemma bill_mem (h : v ∈ S) : S.bill v = 1 := by simp [bill_here,h]
lemma bill_notMem (h : v ∉ S) : S.bill v = 0 := by simp [bill_here,h]

lemma Over.bill (hS : S.Over g) : S.bill.Over g := by
  intro q u u' h
  classical
  exact if_congr (hS.has_iff h) rfl rfl

@[simp] lemma bill_bot : (⊥ : Zone r).bill = 0 := by
  ext q u
  simp [bill_apply,Has]

@[simp] lemma bill_top : (⊤ : Zone r).bill = Bill.atRP r := by
  ext q u
  simp [bill_apply,Has,Bill.atRP_apply]

@[simp] lemma bill_sup (S T : Zone r) : (S ⊔ T).bill = S.bill ⊔ T.bill := by
  ext q u
  by_cases h : q = r
  · subst q
    by_cases hs : u ∈ S <;> by_cases ht : u ∈ T <;> simp [bill_here,hs,ht]
  simp [bill_away _ _ h]

@[simp] lemma bill_inf (S T : Zone r) : (S ⊓ T).bill = S.bill ⊓ T.bill := by
  ext q u
  by_cases h : q = r
  · subst q
    by_cases hs : u ∈ S <;> by_cases ht : u ∈ T <;> simp [bill_here,hs,ht]
  simp [bill_away _ _ h]

lemma bill_mono : Monotone (bill (r := r)) :=
  fun _ _ h => sup_eq_right.mp (by rw [← bill_sup, sup_eq_right.mpr h])

@[simp] lemma bill_le_bill : S.bill ≤ T.bill ↔ S ≤ T := by
  refine ⟨fun h v hv => ?_, fun h => bill_mono h⟩
  by_contra n
  have := h v
  rw [bill_mem hv, bill_notMem n] at this
  exact one_pos.not_ge this

lemma bill_nonneg (S : Zone r) : 0 ≤ S.bill := by
  simpa using bill_mono (show (⊥ : Zone r) ≤ S from bot_le)

lemma bill_sup_disjoint (h : Disjoint S T) : (S ⊔ T).bill = S.bill + T.bill := by
  ext q u
  by_cases e : q = r
  · subst q
    by_cases hs : u ∈ S
    · simp [bill_here,hs,disjoint_iff.mp h hs]
    · by_cases ht : u ∈ T <;> simp [bill_here,hs,ht]
  simp only [Bill.add_apply, bill_away _ _ e, add_zero]

def weight (S : Zone r) : ℝ := S.bill.deg

@[simp] lemma deg_bill (S : Zone r) : S.bill.deg = S.weight := rfl
@[simp] lemma weight_bot : (⊥ : Zone r).weight = 0 := by simp [weight]
@[simp] lemma weight_top : (⊤ : Zone r).weight = 1 := by simp [weight]

lemma weight_strictMono : StrictMono (weight (r := r)) := by
  intro S T h
  exact Bill.deg_strictMono (lt_of_le_not_ge (bill_mono h.le)
    (fun h' => h.not_ge (bill_le_bill.mp h')))

lemma weight_nonneg (S : Zone r) : 0 ≤ S.weight :=
  Bill.deg_nonneg (bill_nonneg S)

lemma weight_pos (h : S ≠ ⊥) : 0 < S.weight :=
  weight_bot (r := r) ▸ weight_strictMono (bot_lt_iff_ne_bot.mpr h)

lemma weight_le_one (S : Zone r) : S.weight ≤ 1 := by
  simpa using weight_strictMono.monotone (show S ≤ ⊤ from le_top)

end Zone

namespace AV

/-- The zone given by one sector. -/
def zone (s : Sector F r) : Zone r where
  carrier := {v | v.restr F = s}
  field := ⟨F, by simp +contextual⟩

@[simp] lemma mem_zone {s : Sector F r} {v : Abs r} : v ∈ s.zone ↔ v.restr F = s := Iff.rfl

lemma over_zone (s : Sector F r) : s.zone.Over F := by
  simp [Zone.Over]
  intros
  simp_all

lemma zone_disjoint : Pairwise fun s t : Sector F r => Disjoint s.zone t.zone :=
  fun _ _ h => Zone.disjoint_iff.mpr fun _ hs ht =>
    h ((mem_zone.mp hs).symm.trans (mem_zone.mp ht))

@[simp] lemma sup_zone : (Finset.univ : Finset (Sector F r)).sup zone = ⊤ := by
  ext; simp

@[simp] lemma weight_zone (s : Sector F r) : s.zone.weight = s.weight := by
  classical
  unfold Zone.weight Bill.deg
  rw [tsum_eq_single r, s.over_zone.bill.localDeg_eq]
  · simp [Zone.bill_here]
  · exact fun q h => Bill.localDeg_const fun u => Zone.bill_away _ _ h

end AV

namespace Zone

variable {S : Zone r}

lemma Over.le_of_mem (hS : S.Over F) {v : Abs r} (hv : v ∈ S) :
    (v.restr F).zone ≤ S :=
  fun _ hw => (hS.restr (AV.mem_zone.mp hw)).mpr hv

lemma Over.eq_sup (hS : S.Over F) :
    ∃ s : Finset (Sector F r), S = s.sup AV.zone := by
  classical
  refine ⟨Finset.univ.filter (fun t => t.zone ≤ S), le_antisymm ?_ ?_⟩
  · intro v hv
    exact mem_finset_sup .. |>.mpr
      ⟨v.restr F, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS.le_of_mem hv⟩, AV.mem_zone.mpr rfl⟩
  · exact Finset.sup_le fun _ h => (Finset.mem_filter.mp h).2

end Zone
end OAI.NumberTheory.BSD.RADCOM
