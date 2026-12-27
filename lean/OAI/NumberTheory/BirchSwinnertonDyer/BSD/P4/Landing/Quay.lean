module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Landing.Dock
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SumFrame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.BinSum.BinSum
import OAI.NumberTheory.BirchSwinnertonDyer.FMExact

/-!
# Landing in the vertical lattice
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Landing

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Category
open SharedCat FM Local
open Subobject _root_.CochainComplex CochainComplex

variable {C : Type*} [Category* C] [Abelian C]

namespace Frame
variable {A B T : C} (s : SumFrame A B T)

def pair (x : El A) (y : El B) : El T :=
  ap s.inl x + ap s.inr y

lemma fst (x y) : ap s.fst (pair s x y) = x := by simp [pair, ← ap_comp]

lemma snd (x y) : ap s.snd (pair s x y) = y := by simp [pair, ← ap_comp]

lemma eta (t) : pair s (ap s.fst t) (ap s.snd t) = t := by
  simpa only [pair, ap_add, ap_comp, ap_id] using ap_congr s.total t

lemma split (t) : ∃ x y, pair s x y = t :=
  ⟨_, _, eta s t⟩

lemma zero (x y) : pair s x y = 0 ↔ x = 0 ∧ y = 0 := by
  constructor
  · intro h
    exact ⟨by rw [← fst s x y, h, map_zero], by rw [← snd s x y, h, map_zero]⟩
  · rintro ⟨rfl, rfl⟩; simp [pair]

lemma mem {x y} {U : Subobject A} {V : Subobject B} :
    pair s x y ∈ s.bin.subobj U V ↔ x ∈ U ∧ y ∈ V := by
  rw [BinSum.subobj_eq_pull, mem_inf, mem_pull, mem_pull]
  change ap s.fst _ ∈ _ ∧ ap s.snd _ ∈ _ ↔ _
  rw [fst, snd]

end Frame

section

variable {A B D P T M : C}

lemma lowLoad
    (pa : Subobject P) (r : Subobject M)
    (seg : SumFrame A (pa : C) B)
    (rep : SumFrame P M T)
    (f : A ⟶ (r : C)) (p : B ⟶ T)
    (h : seg.inl ≫ p = -(f ≫ r.arrow ≫ rep.inr))
    (k : seg.inr ≫ p = pa.arrow ≫ rep.inl) :
    Loadout seg.inl f p (r.arrow ≫ rep.inr) (rep.bin.subobj pa r) := by
  have calcLow a b u : ap p (Frame.pair seg a b) + ap (r.arrow ≫ rep.inr) u =
      Frame.pair rep (ap pa.arrow b) (ap r.arrow (u - ap f a)) := by
    rw [Frame.pair, map_add, ← ap_comp, ← ap_comp, h, k]
    simp only [Frame.pair, ap_neg, ap_comp, map_sub]
    abel
  constructor
  · rw [h, neg_add_cancel]
  · intro a e _
    simpa [← ap_comp] using congrArg (ap seg.fst) e
  · intro d u eu
    obtain ⟨a, b, rfl⟩ := Frame.split seg d
    rw [calcLow, Frame.zero] at eu
    have eb : b = 0 := injective_ap pa.arrow (by rw [map_zero, eu.1])
    have ea : u - ap f a = 0 := injective_ap r.arrow (by rw [map_zero, eu.2])
    exact ⟨a, by simp [eb, Frame.pair], (sub_eq_zero.mp ea).symm⟩

  · intro t
    constructor
    · rintro ⟨d, u, rfl⟩
      obtain ⟨a, b, rfl⟩ := Frame.split seg d
      rw [calcLow, Frame.mem]
      exact ⟨arrow_mem .., arrow_mem ..⟩
    · obtain ⟨p, m, rfl⟩ := Frame.split rep t
      rw [Frame.mem, mem_iff, mem_iff]
      rintro ⟨⟨b, rfl⟩, ⟨u, rfl⟩⟩
      exact ⟨Frame.pair seg 0 b, u, by rw [calcLow, map_zero, sub_zero]⟩

end

variable [HasLimitsOfShape ℕᵒᵖ C] {p : Nat.Primes}
  {H G G' B R : CochainComplex C ℤ}
  {U : ∀ i, Slot p (H.X i)}
  {c t : ℝ} (s : Seal H U R c t)
  (g : G ⟶ H) (j : G ⟶ B)

structure Quay (Y : CochainComplex C ℤ) where
  covers : s.Covers g
  lat (i : ℤ) : Subobject (Y.X i)
  qB : B ⟶ Y
  qM : s.MC ⟶ Y
  load (i : ℤ) : Loadout ((s.iX g j).f i) ((s.toM g).f i) (qB.f i) (qM.f i) (lat i)

namespace Quay
variable {s g j} {Y : CochainComplex C ℤ} (q : Quay s g j Y) (i : ℤ)

lemma stable : Y.IsSub q.lat := by
  intro i j
  refine FM.le_iff.mpr ?_
  intro y hy
  obtain ⟨x, hx, rfl⟩ := (mem_push ..).mp hy
  obtain ⟨b, n, rfl⟩ := ((q.load _).range _).mpr hx
  rw [map_add, ← ap_comp, ← ap_comp, q.qB.comm, q.qM.comm, ap_comp, ap_comp]
  exact ((q.load _).range ..).mp ⟨_, _, rfl⟩

abbrev lattice := q.stable.complex

def putB : B ⟶ q.lattice :=
  q.stable.lift q.qB (fun i => (FM.factors_iff ..).mpr (fun x =>
    ((q.load _).range ..).mp ⟨x, 0, by simp⟩))

def putM : s.MC ⟶ q.lattice :=
  q.stable.lift q.qM (fun i => (FM.factors_iff ..).mpr (fun x =>
    ((q.load _).range ..).mp ⟨0, x, by simp⟩))

@[reassoc] lemma putB_ι : q.putB ≫ q.stable.ι = q.qB := q.stable.lift_ι ..
@[reassoc] lemma putM_ι : q.putM ≫ q.stable.ι = q.qM := q.stable.lift_ι ..

def unload : down.obj B ⊞ down.obj s.MC ⟶ down.obj q.lattice :=
  biprod.desc (down.map q.putB) (down.map q.putM)

open _root_.HomologicalComplex HomologicalComplex

lemma put_sum (b n) :
    ap (q.lat i).arrow (ap (q.putB.f i) b + ap (q.putM.f i) n) =
      ap (q.qB.f i) b + ap (q.qM.f i) n := by
  rw [← q.putB_ι, ← q.putM_ι, map_add, comp_f, comp_f, ap_comp, ap_comp]
  rfl

variable (s) in
def room (B : CochainComplex C ℤ) (i : ℤ) :
    SumFrame (B.X (i+1)) (s.MC.X (i+1)) ((down.obj B ⊞ down.obj s.MC).X i) :=
  (BinSum.std (down.obj B) (down.obj s.MC)).fixed.image (eval _ _ i)

lemma ap_unload (b n) :
    ap (q.unload.f i) (Frame.pair (room s B i) b n) =
      ap (q.putB.f (i+1)) b + ap (q.putM.f (i+1)) n := by
  rw [Frame.pair, map_add, ← ap_comp, ← ap_comp]
  have l : biprod.inl ≫ q.unload = down.map q.putB := biprod.inl_desc ..
  have r : biprod.inr ≫ q.unload = down.map q.putM := biprod.inr_desc ..
  exact congrArg₂ (· + ·) (ap_congr (congr_hom l i) b) (ap_congr (congr_hom r i) n)

variable (s g j) in
lemma entry_fst (z) :
    ap (room s B i).fst (ap ((s.entry g j).f i) z) =
      ap ((s.iX g j).f (i+1)) z := by
  rw [← ap_comp]
  exact ap_congr (congr_hom (s.entry_fst g j) i) z

variable (s g j) in
lemma entry_snd (z) :
    ap (room s B i).snd (ap ((s.entry g j).f i) z) =
      ap ((s.toM g).f (i+1)) z := by
  rw [← ap_comp]
  exact ap_congr (congr_hom (s.entry_snd g j) i) z

include q in
lemma entry_injective : Function.Injective (ap ((s.entry g j).f i)) := by
  intro y z e
  rw [← sub_eq_zero]
  replace e' := sub_eq_zero.mpr e
  rw [← map_sub] at e'
  exact (q.load _).inj (by rw [← entry_fst, e', map_zero])
    (by rw [← entry_snd (j := j), e', map_zero])

lemma exact_unload : Function.Exact (ap ((s.entry g j).f i)) (ap (q.unload.f i)) := by
  intro v
  obtain ⟨b, n, rfl⟩ := Frame.split (room s B i) v
  erw [ap_unload, ← (injective_ap (q.lat (i+1)).arrow).eq_iff, map_zero,
    q.put_sum, (q.load _).exact_pair, Set.mem_range]
  constructor
  · rintro ⟨z, rfl, rfl⟩
    refine ⟨z, ?_⟩
    rw [← entry_fst, ← entry_snd (j := j), Frame.eta]
  · rintro ⟨z, hz⟩
    exact ⟨z, by rw [← entry_fst, hz, Frame.fst],
      by rw [← entry_snd (j := j), hz, Frame.snd]⟩

lemma surjective_unload : Function.Surjective (ap (q.unload.f i)) := by
  intro z
  obtain ⟨b, n, e⟩ := ((q.load _).range _).mpr (arrow_mem _ z)
  refine ⟨Frame.pair (room s B i) b n, injective_ap (q.lat (i+1)).arrow ?_⟩
  erw [q.ap_unload, q.put_sum, e]

lemma ses : IsSES (s.entry g j) q.unload :=
  .of_f fun i => (ses_iff_ap ..).mpr
    ⟨q.entry_injective i, q.exact_unload i, q.surjective_unload i⟩

/-- Landing on the vertical lattice. -/
abbrev land : s.KX g j ⟶ q.lattice :=
  mappingFiber.project _ _ q.ses.zero

lemma quasiIso_land : QuasiIso q.land :=
  mappingFiber.quasiIso_project _ _ q.ses

end Quay
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Landing
