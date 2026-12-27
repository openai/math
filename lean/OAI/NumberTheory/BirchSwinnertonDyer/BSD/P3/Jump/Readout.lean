module

public import OAI.NumberTheory.BirchSwinnertonDyer.Act
public import OAI.NumberTheory.BirchSwinnertonDyer.DirectSum

/-! # Interpolation by finite endomorphism rows

When independent readings from a source land in targets with lengths summing
to the source length, we have a bijection onto the sum/prod of targets.
Restricting the source imposes a restriction on desired readings,
of cost at most the length cost on the source.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Filter Set _root_.CategoryTheory CategoryTheory

namespace BSD.P3.Jump
open SharedCat

open CategoryTheory.Limits FM

variable {C : Type*} [Category* C] [Abelian C] {X Y : C}
    {ι κ : Type} [Fintype ι] [Fintype κ]

abbrev Rows (ι : Type) [Fintype ι] (X : C) := ⨁ (fun _ : ι => X)

namespace Rows

/-- Component. -/
def entry (x : El (Rows ι X)) (i : ι) := ap (biproduct.π (fun _ => X) i) x

def code (S : ι → Subobject X) : Subobject (Rows ι X) := Subobject.directSum S

lemma mem {S : ι → Subobject X} {x : El (Rows ι X)} : x ∈ code S ↔ ∀ i, entry x i ∈ S i :=
  Subobject.mem_directSum ..

lemma ext {x y : El (Rows ι X)} (h : ∀ i, entry x i = entry y i) : x = y :=
  biproduct_ext h


def row (a : κ → End X) : Rows κ X ⟶ X := biproduct.desc (fun i => (a i).coeHom)

lemma ap_row (a : κ → End X) (x : El (Rows κ X)) :
    ap (row a) x = ∑ i, a i ❯ entry x i := ap_biproduct_desc ..

def lift (a : ι → (Y ⟶ X)) : Y ⟶ Rows ι X := biproduct.lift a

lemma ap_lift (a : ι → (Y ⟶ X)) (y) (i) : entry (ap (lift a) y) i = ap (a i) y := by
  rw [entry,lift, ← ap_comp,biproduct.lift_π]

variable [Length C]

lemma size_code (S : ι → Subobject X) :
    size (code S) = ∑ i, size (S i) :=
  size_directSum S

lemma defect_code (S T : ι → Subobject X) :
    dirDist (code S) (code T) = ∑ i, dirDist (S i) (T i) := by
  simp [dirDist,code, ← Subobject.directSum_inf,size_directSum,Finset.sum_sub_distrib]

end Rows

/-- Endomorphism readings on a source. -/
structure Readout (ι : Type) (X : C) where
  source : Subobject X
  read : ι → End X

namespace Readout

variable (s : Readout ι X)

def send : X ⟶ Rows ι X := Rows.lift fun i => (s.read i).coeHom

lemma ap_send (x i) : Rows.entry (ap s.send x) i = s.read i ❯ x := Rows.ap_lift ..


def range : Subobject (Rows ι X) := s.source.push s.send

def admits (a : ι → (Y ⟶ X)) : Subobject Y := s.range.pull (Rows.lift a)

lemma mem_range {x} :
    x ∈ s.range ↔ ∃ y ∈ s.source, ∀ i, s.read i ❯ y = Rows.entry x i := by
  rw [range,mem_push]
  exact exists_congr fun y => and_congr_right fun _ => ⟨fun h i => by rw [← h,ap_send],
    fun h => Rows.ext fun i => by rw [ap_send,h]⟩

lemma mem_admits (a : ι → (Y ⟶ X)) (y : El Y) :
    y ∈ s.admits a ↔ ∃ x ∈ s.source, ∀ i, s.read i ❯ x = ap (a i) y := by
  rw [admits,mem_pull,mem_range]
  simp only [Rows.ap_lift]

def Detect : Prop :=
  ∀ x ∈ s.source, (∀ i, s.read i ❯ x = 0) → x = 0

omit [Fintype ι] in
lemma Detect.unique {s : Readout ι X} (h : s.Detect) {x y}
    (hx : x ∈ s.source) (hy : y ∈ s.source)
    (e : ∀ i, s.read i ❯ x = s.read i ❯ y) : x = y :=
  sub_eq_zero.mp (h _ (s.source.sub_mem hx hy) fun i => by rw [map_sub,e,sub_self])

lemma range_le {T : ι → Subobject X} (h : ∀ i, Sends (s.read i) s.source (T i)) :
    s.range ≤ Rows.code T :=
  FM.le_iff.mpr fun {_} hx =>
    let ⟨_,hy,he⟩ := s.mem_range.mp hx
    Rows.mem.mpr fun i => by rw [← he]; exact h i hy


variable [Length C]

lemma size_range (h : s.Detect) : size s.range = size s.source := by
  have e : s.source ⊓ kernelSubobject s.send = ⊥ := by
    refine bot_unique (FM.le_iff.mpr fun {x} hx => ?_)
    rw [mem_inf, mem_kernelSubobject] at hx
    exact (FM.mem_bot _).mpr (h x hx.1 fun i => by rw [← ap_send,hx.2]; exact map_zero _)
  simp [range,size_push_eq_dirDist,dirDist,e]

/-- Bijection onto the product of targets. -/
structure Fits (T : ι → Subobject X) : Prop where
  detect : s.Detect
  eqn : s.range = Rows.code T

lemma fits (h : s.Detect) {T : ι → Subobject X}
    (hs : ∀ i, Sends (s.read i) s.source (T i))
    (he : size s.source = ∑ i, size (T i)) : s.Fits T :=
  ⟨h, eq_of_le_of_size_le (s.range_le hs) (by rw [Rows.size_code,s.size_range h, he])⟩

omit [Fintype ι] [Length C] in
def limitTo (A : Subobject X) : Readout ι X := ⟨s.source ⊓ A, s.read⟩

omit [Fintype ι] [Length C] in
lemma Detect.limitTo {s : Readout ι X} (h : s.Detect) (A) : (s.limitTo A).Detect :=
  fun x hx => h x (mem_of_le inf_le_left hx)

variable {s} {T : ι → Subobject X}

omit [Length C] in
lemma Fits.solve (h : s.Fits T) (x : ι → El X) (hx : ∀ i, x i ∈ T i) :
    ∃ y ∈ s.source, ∀ i, s.read i ❯ y = x i := by
  have ht : tuple (fun _ => X) x ∈ s.range := by
    rw [h.eqn, Rows.mem]
    simpa [Rows.entry]
  simpa [Rows.entry] using s.mem_range.mp ht

lemma Detect.restrict (h : s.Detect) {a : ι → (Y ⟶ X)} {U : Subobject Y}
    (ha : U ≤ s.admits a) (A) :
    dirDist U ((s.limitTo A).admits a) ≤ dirDist s.source A := by
  rw [admits, ← dirDist_push]
  have le : U.push (Rows.lift a) ≤ s.range := Subobject.push_le_iff_le_pull.mpr ha
  refine (dirDist_mono le le_rfl).trans ?_
  have sub : (s.limitTo A).range ≤ s.range := Subobject.push_mono _ inf_le_left
  rw [dirDist, inf_eq_right.mpr sub, s.size_range h, size_range _ (h.limitTo A)]
  exact le_rfl

omit [Fintype ι] [Length C] in
def solve (s : Readout ι X) (a : ι → End X) : End X :=
  Classical.epsilon fun z =>
    ∀ x, z ❯ x ∈ s.source ∧ ∀ i, s.read i ❯ z ❯ x = a i ❯ x

omit [Length C] in
lemma Fits.solve_spec (h : s.Fits T)
    (a : ι → End X) (ha : ∀ x i, a i ❯ x ∈ T i) :
    ∀ x, s.solve a ❯ x ∈ s.source ∧ ∀ i, s.read i ❯ s.solve a ❯ x = a i ❯ x := by
  let r x y := y ∈ s.source ∧ ∀ i, s.read i ❯ y = a i ❯ x
  apply Classical.epsilon_spec (p := fun z => ∀ x, r x (z ❯ x))
  refine exists_end r ?_ ?_ ?_
  · intro x
    obtain ⟨y,hy,e⟩ := h.solve (fun i => a i ❯ x) (ha x)
    exact ⟨y,⟨hy,e⟩,fun _ hz => h.detect.unique hz.1 hy (fun i => (hz.2 i).trans (e i).symm)⟩
  · exact fun hy hz => ⟨s.source.add_mem hy.1 hz.1,
      fun i => by rw [map_add,hy.2,hz.2,map_add]⟩
  · exact fun hy z => ⟨s.source.smul_mem z hy.1,fun i => by rw [map_smul,hy.2,map_smul]⟩

end Readout


/-! Some closure and intersection principles useful with readings. -/

/-- Combine finitely many admissibility losses. -/
lemma defect_all [Length C] {S T : Subobject X} (A : ι → Subobject X)
    (h : ∀ x ∈ S, (∀ i, x ∈ A i) → x ∈ T) :
    dirDist S T ≤ ∑ i, dirDist S (A i) := by
  have ht : S ⊓ Finset.univ.inf A ≤ T := FM.le_iff.mpr fun {x} hx => by
    rw [mem_inf,FM.mem_finset_inf] at hx
    exact h x hx.1 (fun i => hx.2 i (Finset.mem_univ _))
  refine (dirDist_mono le_rfl ht).trans ?_
  have he := dirDist_finset_inf_le Finset.univ (fun _ => S) A
  simp only [dirDist, ← inf_assoc, inf_idem]
  exact (dirDist_mono (Finset.le_inf fun _ _ => le_rfl) le_rfl).trans he


variable [SubobjectComplete C]

namespace Sends

variable {α : Sort*} {a : End X}

lemma iSup {S : α → Subobject X} {T} (h : ∀ i, Sends a (S i) T) :
    Sends a (⨆ i, S i) T :=
  sends_pull.mpr (iSup_le fun i => sends_pull.mp (h i))

lemma iInf {T : α → Subobject X} {S} (h : ∀ i, Sends a S (T i)) :
    Sends a S (⨅ i, T i) :=
  sends_push.mpr (le_iInf fun i => sends_push.mp (h i))

lemma pres_sup {S : α → Subobject X} (h : ∀ i, Pres a (S i)) :
    Pres a (⨆ i, S i) :=
  iSup fun i => (h i).mono le_rfl (le_iSup _ _)

lemma pres_inf {S : α → Subobject X} (h : ∀ i, Pres a (S i)) :
    Pres a (⨅ i, S i) :=
  iInf fun i => (h i).mono (iInf_le _ _) le_rfl

end Sends

/-- Saturate a space by a ring of operators. -/
def closeBy (R : Subring (End X)) (S : Subobject X) :=
  ⨆ a : R, S.push a.val.coeHom

variable (R : Subring (End X)) (S : Subobject X)

lemma closeBy_le (T) : closeBy R S ≤ T ↔ ∀ a ∈ R, Sends a S T := by
  simp [closeBy,sends_push]


lemma sends_closeBy {a} (ha : a ∈ R) : Sends a S (closeBy R S) :=
  (closeBy_le ..).mp le_rfl _ ha

lemma le_closeBy : S ≤ closeBy R S :=
  FM.le_iff.mpr fun {_} hx => by simpa only [one_act] using sends_closeBy R S R.one_mem hx

lemma closeBy_test {a : End X} {T}
    (h : ∀ b ∈ R, Sends (a*b) S T) :
    Sends a (closeBy R S) T :=
  sends_pull.mpr ((closeBy_le ..).mpr fun b hb _ hx =>
    (mem_pull ..).mpr (by simpa only [mul_act] using! h b hb hx))

lemma closeBy_stable : R ≤ stabilizer (closeBy R S) :=
  fun _ ha => closeBy_test R S fun _ hb => sends_closeBy R S (R.mul_mem ha hb)

lemma closeBy_transfer {a : End X} (hc : ∀ b ∈ R, Commute a b)
    {T} (ht : R ≤ stabilizer T)
    (hs : Sends a S T) : Sends a (closeBy R S) T :=
  closeBy_test R S fun b hb => (hc b hb).eq.symm ▸ Sends.mul (ht hb) hs

lemma pres_closeBy {a : End X} (hc : ∀ b ∈ R, Commute a b)
    (hs : Pres a S) : Pres a (closeBy R S) :=
  closeBy_transfer R S hc (closeBy_stable ..) (hs.mono le_rfl (le_closeBy ..))

end BSD.P3.Jump

end OAI.NumberTheory.BirchSwinnertonDyer
