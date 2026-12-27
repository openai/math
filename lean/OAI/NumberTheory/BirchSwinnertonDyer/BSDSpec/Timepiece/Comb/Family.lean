module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Spin
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Events.Law

/-!
# Joint readings and reconstruction from finite compatibility
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb

open OAI.NumberTheory.BirchSwinnertonDyer
open BSD.SharedCat
open _root_.CategoryTheory CategoryTheory Limits Filter Topology
attribute [-simp] End.one_def End.mul_def
open scoped RankMetric

variable {C : Type*} [Category* C] [Abelian C] [Length C] {X Y : C}

variable {p : Nat.Primes} {ι : Type*} {z : ι → End X} {B : ι → Bool → Set (Phase p)}

/-- The probes indexed in s separate all phases. -/
def Separating (B : ι → Bool → Set (Phase p)) (s : Set ι) : Prop :=
  ∀ q q' : Phase p, q ≠ q' → ∃ i ∈ s, ∃ b, q ∈ B i b ∧ q' ∈ B i (!b)

lemma Separating.mono {s t : Set ι} (h : Separating B s) (hst : s ⊆ t) : Separating B t := by
  intro q q' ne
  obtain ⟨i,hi,hb⟩ := h q q' ne
  exact ⟨i,hst hi,hb⟩

variable [Length.Complete C]

theorem Spin.intertwines {S : Spin len p X} {T : Spin len p Y} {w : ι → End Y}
    {s : Set ι} {f : X ⟶ Y}
    (sep : Separating B s) (ho : ∀ i ∈ s, ∀ b, IsOpen (B i b))
    (hs : ∀ i ∈ s, S.Reads (z i) (B i)) (ht : ∀ i ∈ s, T.Reads (w i) (B i))
    (hf : ∀ i ∈ s, (z i).coeHom ≫ f = f ≫ (w i).coeHom) :
    S.toEvents.Intertwines T.toEvents f :=
  determinacy p S T f fun q q' ne => by
    obtain ⟨i,hi,h⟩ := sep q q' ne
    exact ⟨_, ho i hi, h, _, _,hs i hi, ht i hi,hf i hi⟩

theorem Spin.central {S : Spin len p X} {s : Set ι} {x : End X}
    (sep : Separating B s) (ho : ∀ i ∈ s, ∀ b, IsOpen (B i b))
    (hs : ∀ i ∈ s, S.Reads (z i) (B i)) (hx : ∀ i ∈ s, Commute x (z i)) :
    S.toEvents.CommutesWith x := by
  rw [← Events.intertwines_iff_commutesWith]
  exact intertwines sep ho hs hs hx

theorem Spin.unique {S T : Spin len p X} {s : Set ι}
    (sep : Separating B s) (ho : ∀ i ∈ s, ∀ b, IsOpen (B i b))
    (hs : ∀ i ∈ s, S.Reads (z i) (B i)) (ht : ∀ i ∈ s, T.Reads (z i) (B i)) :
    S = T := by
  ext t
  have h := intertwines (f := 𝟙 X) sep ho hs ht (by simp) t
  rw [Category.comp_id, Category.id_comp] at h
  exact h

/-- The finite compatibility requirement on a set of probes. -/
def Compatible (z : ι → End X) (B : ι → Bool → Set (Phase p)) (s : Set ι) : Prop :=
  ∀ l : List (s × Bool),
    stableRank (l.map (fun i => reject i.2 (z i.1))).prod ≠ 0 →
    ∃ q, ∀ i ∈ l, q ∉ B i.1 i.2

omit [Length.Complete C] in
private lemma compatible_of_finite {s : Set ι}
    (h : ∀ t ⊆ s, t.Finite → Compatible z B t) : Compatible z B s := by
  intro l hl
  let t := (fun i : s × Bool ↦ i.1.val) '' {i : s × Bool | i ∈ l}
  have hts : t ⊆ s := by rintro _ ⟨i,_,rfl⟩; exact i.1.property
  have ht : t.Finite := (List.finite_toSet _).image _
  let e (i : {i // i ∈ l}) : t × Bool := (⟨i.val.1, _, i.property, rfl⟩, i.val.2)
  obtain ⟨q,hq⟩ := h t hts ht (l.attach.map e) (by
    rw [← List.attach_map_val (l := l)] at hl
    rw [List.map_map]
    exact hl)
  refine ⟨q,fun i hi ↦ ?_⟩
  exact hq (e ⟨i,hi⟩) (List.mem_map_of_mem (List.mem_attach _ _))

theorem Compatible.exists_spin {s : Set ι} (h : Compatible z B s)
    (hs : s.Countable) (sep : Separating B s)
    (ho : ∀ i ∈ s, ∀ b, IsOpen (B i b))
    (hc : ∀ i ∈ s, ∀ j ∈ s, Commute (z i) (z j)) :
    ∃ S : Spin len p X, ∀ i ∈ s, S.Reads (z i) (B i) := by
  let := hs.to_subtype
  let u (i : s × Bool) := B i.1 i.2
  let w (i : s × Bool) := reject i.2 (z i.1)
  have hu (i) : IsOpen (u i) := ho _ i.1.property _
  obtain ⟨E,hE,he⟩ := Events.exists_screens (z := w) hu (fun q q' ne ↦ by
      obtain ⟨i,hi,b,hq,hq'⟩ := sep q q' ne
      exact ⟨(⟨i,hi⟩,b),(⟨i,hi⟩,!b),hq,hq',reject_not ..⟩)
    (fun i j ↦ commute_reject _ (commute_reject _ (hc _ j.1.property _ i.1.property)).symm) h
  let S := Spin.ofEvents E hE
  refine ⟨S,fun i hi ↦ ?_⟩
  rw [S.reads_iff]
  refine ⟨?_,fun b ↦ ((Events.screens_iff (ho _ hi b).measurableSet _).mp (he (⟨i,hi⟩,b))).1⟩
  suffices E.Intertwines E (z i).coeHom from this
  apply Events.intertwines_of_screens hE hE
  intro q q' ne
  obtain ⟨j,hj,b,hq,hq'⟩ := sep q q' ne
  refine ⟨_,_,reject b (z j), reject b (z j), ho j hj _, hq,
    ho j hj _, hq', he (⟨j,hj⟩,b), ?_, (commute_reject _ (hc j hj i hi)).symm.eq⟩
  rw [← reject_not]
  exact he (⟨j,hj⟩,!b)

/-- Independence regime. Given finite compatibility for pairwise apart probes,
we can read all probes if we can arrange a countable separating sequence of pairwise
apart probes that remains separating after avoiding interference with any one probe. -/
theorem Spin.exists_all (Apart : ι → ι → Prop)
    (compat : ∀ s : Set ι, s.Finite → s.Pairwise Apart → Compatible z B s)
    (ho : ∀ i b, IsOpen (B i b))
    (hc : ∀ i j, Apart i j → Commute (z i) (z j))
    {s : Set ι} (hs : s.Countable) (hw : s.Pairwise Apart)
    (sep : Separating B s)
    (fresh : ∀ i, Separating B {j ∈ s | Apart i j ∧ Apart j i}) :
    ∃ S : Spin len p X, ∀ i, S.Reads (z i) (B i) := by
  have localEx (t : Set ι) (ht : t.Countable) (wt : t.Pairwise Apart)
      (sp : Separating B t) :
      ∃ S : Spin len p X, ∀ i ∈ t, S.Reads (z i) (B i) := by
    have h : Compatible z B t :=
      compatible_of_finite fun u hu fu => compat u fu (wt.mono hu)
    refine h.exists_spin ht sp (fun i _ ↦ ho i) (fun i hi j hj ↦ ?_)
    obtain rfl | ne := eq_or_ne i j
    · exact Commute.refl _
    · exact hc _ _ (wt hi hj ne)
  obtain ⟨S,hS⟩ := localEx s hs hw sep
  refine ⟨S,fun i ↦ ?_⟩
  let t := {j ∈ s | Apart i j ∧ Apart j i}
  have ht : t ⊆ s := fun _ h ↦ h.1
  have w : (insert i t).Pairwise Apart := by
    rintro j (rfl | hj) k (rfl | hk) ne
    · contradiction
    · exact hk.2.1
    · exact hj.2.2
    · exact hw (ht hj) (ht hk) ne
  have u : t ⊆ insert i t := Set.subset_insert _ _
  obtain ⟨T,hT⟩ := localEx _ ((hs.mono ht).insert i) w ((fresh i).mono u)
  rw [unique (T := T) (fresh i) (fun j _ ↦ ho j)
    (fun j hj ↦ hS j (ht hj)) (fun j hj ↦ hT j (u hj))]
  exact hT i (Set.mem_insert ..)

theorem Compatible.lift {s : Set ι} (h : Compatible z B s)
    {w : ι → End Y} {f : Y ⟶ X}
    (hf : ∀ e : End Y, e * e = e → e.coeHom ≫ f = 0 → e = 0)
    (sq : ∀ i ∈ s, (w i).coeHom ≫ f = f ≫ (z i).coeHom) :
    Compatible w B s := by
  intro l hl
  apply h
  let wz (i : s × Bool) := reject i.2 (z i.1)
  let ww (i : s × Bool) := reject i.2 (w i.1)
  have sq' (l : List (s × Bool)) :
      (l.map ww).prod.coeHom ≫ f = f ≫ (l.map wz).prod.coeHom := by
    induction l with
    | nil => simp
    | cons i l ih =>
      have e : (ww i).coeHom ≫ f = f ≫ (wz i).coeHom := reject_square _ (sq _ i.1.property)
      simp only [List.map_cons, List.prod_cons, End.coeHom_mul]
      rw [Category.assoc, e, ← Category.assoc, ih, Category.assoc]
  rw [Ne, ← live_eq_zero] at hl ⊢
  intro g
  apply hl
  refine hf _ (live_idempotent _) ?_
  change live (l.map wz).prod = 0 at g
  exact (live_square (sq' l)).trans (by simp [g])

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb
