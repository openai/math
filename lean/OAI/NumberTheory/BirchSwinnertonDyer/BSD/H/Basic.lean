module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.CapPrice

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H
open Filter
open scoped Topology NNReal

variable {F : Type} [Field F] [NumberField F] [Places F]
variable {Λ Λ' Λ'' A : Type}

namespace Pose

lemma Interp.refl (t : ℝ) (p : Pose) : Interp t p p p := by
  obtain ⟨P,⟨x,h⟩,_⟩ := Pages.two p.center p.center
  exact ⟨⟨P,x,x,h.symm,h.symm,by rw [← add_smul,sub_add_cancel,one_smul,h]⟩, by ring⟩

@[simp] lemma atBase_zero (p : Pose) : p.atBase 0 = p.center := by
  simp [atBase,show Space.map (fun x => x) p.center = _ from Space.map_id _]

@[simp] lemma atBase_shift (p : Pose) (x d : Base) :
    (p.shift x).atBase d = Space.map (· + x) (p.atBase d) :=
  Space.ext (add_right_comm ..) rfl

@[simp] lemma shift_zero (p : Pose) : p.shift 0 = p := by
  ext <;> simp [shift]

lemma shift_add (p : Pose) (x y : Base) : p.shift (x+y) = (p.shift x).shift y := by
  ext <;> simp [shift,add_assoc]

end Pose

namespace Obs

lemma Interp.refl (t : ℝ) (o : Obs F Λ) : Interp t o o o :=
  ⟨rfl,rfl,.refl ..⟩

@[simp] lemma pull_record (p : Λ' → Λ) (f : Λ → A) (x : Point) :
    pull p (record x f) = (record x (f ∘ p) : Obs F Λ') := rfl

@[simp] lemma pull_id (o : Obs F Λ) : pull id o = o := rfl

@[simp] lemma pull_pull (o : Obs F Λ) (p : Λ' → Λ) (q : Λ'' → Λ') :
    pull q (pull p o) = pull (p ∘ q) o := rfl

lemma pull_shift (o : Obs F Λ) (p : Λ' → Λ) (x : Base) :
    pull p (o.shift x) = (pull p o).shift x := rfl

@[simp] lemma shift_record (x : Base) (y : Point) (f : Λ → A) :
    shift x (record y f) = (record (Space.map (· + x) y) f : Obs F Λ) := rfl

@[simp] lemma shift_zero (o : Obs F Λ) : shift 0 o = o := by simp [shift]

lemma shift_add (o : Obs F Λ) (x y : Base) : o.shift (x+y) = (o.shift x).shift y := by
  simp [shift, Pose.shift_add]

lemma shift_change (o : Obs F Λ) (x : Base) (k : Scheme F o.1.A) :
    (o.change k).shift x = (o.shift x).change k := rfl

end Obs

@[simp] lemma Look.recorded_pull (k : Look F Λ) (p : Λ' → Λ) :
    (k.pull p).recorded ↔ k.recorded := by
  rcases k with ⟨_,_,_|_⟩ <;> exact Iff.rfl

namespace Config

lemma pull_def (p : Λ' → Λ) (W : Config F Λ) : pull p W = W.map (Obs.pull p) := rfl

@[simp] lemma pull_zero (p : Λ' → Λ) : pull p (0 : Config F Λ) = 0 := rfl

@[simp] lemma pull_cons (p : Λ' → Λ) (o : Obs F Λ) (W : Config F Λ) :
    pull p (o ::ₘ W) = o.pull p ::ₘ pull p W := Multiset.map_cons ..

@[simp] lemma pull_singleton (p : Λ' → Λ) (o : Obs F Λ) :
    pull p {o} = {o.pull p} := rfl

@[simp] lemma pull_add_config (p : Λ' → Λ) (W V : Config F Λ) :
    pull p (W + V) = pull p W + pull p V := Multiset.map_add ..

lemma pull_sum {ι : Type*} (p : Λ' → Λ) (s : Finset ι) (f : ι → Config F Λ) :
    pull p (∑ i ∈ s, f i) = ∑ i ∈ s, pull p (f i) := by
  classical
  induction s using Finset.induction_on <;> simp [*]

@[simp] lemma shift_zero_config (x : Base) : shift x (0 : Config F Λ) = 0 := rfl

@[simp] lemma shift_cons (x : Base) (o : Obs F Λ) (W : Config F Λ) :
    shift x (o ::ₘ W) = o.shift x ::ₘ shift x W := Multiset.map_cons ..

@[simp] lemma shift_singleton (x : Base) (o : Obs F Λ) :
    shift x {o} = {o.shift x} := rfl

@[simp] lemma shift_add_config (x : Base) (W V : Config F Λ) :
    shift x (W + V) = shift x W + shift x V := Multiset.map_add ..

lemma shift_sum {ι : Type*} (x : Base) (s : Finset ι) (f : ι → Config F Λ) :
    shift x (∑ i ∈ s, f i) = ∑ i ∈ s, shift x (f i) := by
  classical
  induction s using Finset.induction_on <;> simp [*]

@[simp] lemma pull_id (W : Config F Λ) : W.pull id = W := by
  induction W using Multiset.induction_on <;> simp [*]

@[simp] lemma pull_pull (W : Config F Λ) (p : Λ' → Λ) (q : Λ'' → Λ') :
    (W.pull p).pull q = W.pull (p ∘ q) := by
  induction W using Multiset.induction_on <;> simp [*]

lemma pull_shift (W : Config F Λ) (p : Λ' → Λ) (x : Base) :
    (W.shift x).pull p = (W.pull p).shift x := by
  induction W using Multiset.induction_on <;> simp [*, Obs.pull_shift]

@[simp] lemma shift_zero (W : Config F Λ) : W.shift 0 = W := by
  induction W using Multiset.induction_on <;> simp [*]

lemma shift_add (W : Config F Λ) (x y : Base) : W.shift (x+y) = (W.shift x).shift y := by
  induction W using Multiset.induction_on <;> simp [*, Obs.shift_add]

variable {W V : Config F Λ} {x : Point} {f : Λ → A}

lemma Holds.subset (h : W.Holds x f) (e : W ⊆ V) : V.Holds x f :=
  fun _ _ hh => h _ _ fun o bit => hh o (e bit)

lemma Holds.mono (h : W.Holds x f) (e : W ≤ V) : V.Holds x f :=
  h.subset (Multiset.subset_of_le e)

lemma Holds.cons (h : W.Holds x f) (o : Obs F Λ) : Holds (o ::ₘ W) x f :=
  h.mono (Multiset.le_cons_self ..)

lemma holds_of_mem {o : Obs F Λ} (ho : o ∈ W) (hr : o.1.recorded) :
    W.Holds o.2.center o.1.sym :=
  fun _ _ h => h o ho hr rfl

lemma holds_record (ho : Obs.record x f ∈ W) : W.Holds x f :=
  holds_of_mem ho trivial

lemma Holds.pull (h : W.Holds x f) (p : Λ' → Λ) : (W.pull p).Holds x (f ∘ p) :=
  fun _ _ g => h _ _ fun o ho hr e =>
    g (o.pull p) (Multiset.mem_map.mpr ⟨o,ho,rfl⟩) ((o.1.recorded_pull p).mpr hr) e

lemma Holds.shift (h : W.Holds x f) (b : Base) :
    (W.shift b).Holds (Space.map (· + b) x) f :=
  fun _ _ g => h _ _ fun o ho hr e =>
    g (o.shift b) (Multiset.mem_map.mpr ⟨o,ho,rfl⟩) hr (congrArg (Space.map (· + b)) e)

end Config

@[simp] lemma Sensor.factor_bare (p : Pose) (f : Λ → A) (t : Temp) :
    Sensor.factor (F:=F) .bare f p t = Factor.record p.center f := by
  have : IsEmpty (Sensor.bare : Sensor F A).I := inferInstanceAs (IsEmpty Empty)
  simp [Sensor.factor]

lemma Obs.factor_bare (p : Pose) (f : Λ → A) (t : Temp) :
    Obs.factor (F:=F) (.record f,p) t = Factor.record p.center f := Sensor.factor_bare ..

@[simp] lemma Obs.factor_record (x : Point) (f : Λ → A) (t : Temp) :
    Obs.factor (F:=F) (.record x f) t = Factor.record x f := Obs.factor_bare ..

lemma Obs.factor_pull (o : Obs F Λ) (f : Λ' → Λ) (t : Temp) :
    (o.pull f).factor t = Factor.pull f (o.factor t) := by
  rcases o with ⟨⟨A,g,_|_⟩,p⟩ <;>
    simp [factor,pull,Look.pull,Scheme.factor,Sensor.factor,Band.factor,Table.Device.factor,
      Function.comp_def]

lemma Obs.factor_shift (o : Obs F Λ) (x : Base) (t : Temp) :
    (o.shift x).factor t = Factor.map (Space.map (· + x)) (o.factor t) := by
  have size (p : Pose) : (p.shift x).size = p.size := rfl
  have center (p : Pose) : (p.shift x).center = Space.map (· + x) p.center := rfl
  rcases o with ⟨⟨A,g,_|_⟩,p⟩ <;>
    simp [factor, shift, Scheme.factor, Sensor.factor, Band.factor, Table.Device.factor,
      Band.layout, Table.Device.layout, size, center]

lemma Obs.holds (o : Obs F Λ) (h : o.1.recorded) (t : Temp) :
    (o.factor t).Holds o.2.center o.1.sym := by
  rcases o with ⟨⟨A,g,_|_⟩,p⟩
  · exact (Factor.holds_record p.center g).mul _
  · cases h

namespace Config

variable (W V : Config F Λ)

@[simp] lemma factor_zero (t : Temp) : factor (0 : Config F Λ) t = 1 := by simp [factor]

@[simp] lemma factor_cons (o : Obs F Λ) (t : Temp) :
    factor (o ::ₘ W) t = o.factor t * W.factor t := by simp [factor]

@[simp] lemma factor_singleton (o : Obs F Λ) (t : Temp) :
    factor {o} t = o.factor t := by simp [factor]

@[simp] lemma factor_add (t : Temp) :
    factor (W + V) t = W.factor t * V.factor t := by simp [factor]

lemma factor_pull (p : Λ' → Λ) (t : Temp) :
    (W.pull p).factor t = Factor.pull p (W.factor t) := by
  induction W using Multiset.induction_on <;> simp [*, Obs.factor_pull]

lemma factor_shift (x : Base) (t : Temp) :
    (W.shift x).factor t = Factor.map (Space.map (· + x)) (W.factor t) := by
  induction W using Multiset.induction_on <;> simp [*, Obs.factor_shift]

lemma loc_pull (p : Λ' → Λ) (v : FPlace F) (t : Temp) :
    (W.pull p).loc v t = Factor.pull p (W.loc v t) := by
  simp [loc,factor_pull,Factor.mapCoeff_pull]

lemma loc_shift (x : Base) (v : FPlace F) (t : Temp) :
    (W.shift x).loc v t = Factor.map (Space.map (· + x)) (W.loc v t) := by
  simp [loc,factor_shift,Factor.mapCoeff_map]

variable {W V}

lemma factor_dvd (h : W ≤ V) (t : Temp) : W.factor t ∣ V.factor t := by
  obtain ⟨Z,rfl⟩ := exists_add_of_le h
  simp

lemma loc_dvd (h : W ≤ V) (v : FPlace F) (t : Temp) : W.loc v t ∣ V.loc v t :=
  map_dvd _ (factor_dvd h t)

lemma Holds.factor {x : Point} {f : Λ → A} (h : W.Holds x f) (t : Temp) :
    (W.factor t).Holds x f := by
  intro l l' b
  refine h _ _ fun o ho hr e => ?_
  subst x
  have : o.factor t ∣ W.factor t := by
    obtain ⟨_,rfl⟩ := Multiset.exists_cons_of_mem ho
    simp
  exact ((o.holds hr t).dvd this) b

lemma Holds.loc {x : Point} {f : Λ → A} (h : W.Holds x f) (v : FPlace F) (t : Temp) :
    (W.loc v t).Holds x f :=
  (h.factor t).mapCoeff _

end Config

section markSum

variable {α β γ : Type*} [AddCommMonoid β]

lemma markSum_eq [DecidableEq α] (s : Multiset α) (f : α → Multiset α → β) :
    markSum s f = (s.map fun a => f a (s.erase a)).sum := by
  classical
  unfold markSum
  congr!

@[simp] lemma markSum_zero (f : α → Multiset α → β) : markSum 0 f = 0 := by simp [markSum]

lemma markSum_congr (s : Multiset α) {f g : α → Multiset α → β}
    (h : ∀ a t, a ::ₘ t = s → f a t = g a t) :
    markSum s f = markSum s g := by
  classical
  unfold markSum
  exact congrArg Multiset.sum (Multiset.map_congr rfl fun a ha => h a _ (Multiset.cons_erase ha))

lemma markSum_add (s u : Multiset α) (f : α → Multiset α → β) :
    markSum (s + u) f = markSum s (fun a t => f a (t + u)) +
      markSum u (fun a t => f a (s + t)) := by
  classical
  unfold markSum
  rw [Multiset.map_add,Multiset.sum_add]
  congr 1 <;> exact congrArg Multiset.sum (Multiset.map_congr rfl fun a ha => by
    obtain ⟨_,rfl⟩ := Multiset.exists_cons_of_mem ha
    simp)

@[simp] lemma markSum_singleton (a : α) (f : α → Multiset α → β) :
    markSum {a} f = f a 0 := by simp [markSum]

lemma markSum_cons (a : α) (s : Multiset α) (f : α → Multiset α → β) :
    markSum (a ::ₘ s) f = f a s + markSum s (fun b t => f b (a ::ₘ t)) := by
  simpa using markSum_add ({a} : Multiset α) s f

lemma markSum_map (s : Multiset α) (p : α → γ) (f : γ → Multiset γ → β) :
    markSum (s.map p) f = markSum s (fun a t => f (p a) (t.map p)) := by
  induction s using Multiset.induction_on generalizing f <;>
    simp [markSum_cons, *]

end markSum
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H
