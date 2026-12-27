module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Glaze.Wedge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Splice.Press
public import OAI.NumberTheory.BirchSwinnertonDyer.Limits
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Parts.PartsMore
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.FM.Product

/-!
# Curtains

The excision part of the flag for local conditions. The finite strip
product is the quotient of the global complex by the compact
restrictions (before imposing the residue condition).

The slight excess of coordinates in the five-target presentation
is for writing down lifts. At v itself, the lift can be prescribed
in the head (open modulo compact), while a tautological extra
coordinate sends a local section of the open condition into the
local complex, also testing compatibility with globals.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Glaze
open _root_.CategoryTheory CategoryTheory Limits Category Preadditive
open _root_.CochainComplex CochainComplex _root_.HomologicalComplex HomologicalComplex
open P3.Paired Splice SharedCat FM
set_option maxHeartbeats 30000

variable {C : Type*} [Category* C] [Abelian C]

section
variable {H G : Pair C ℤ} (n : ℤ)

abbrev aelem (H : Pair C ℤ) (n : ℤ) := El (((air C).obj H).X n)

/-- The ordinary-complex element corresponding to a pair. -/
def twin (x : El (H.R (n+1-1))) (y : El (H.R (n+1))) : aelem H n :=
  biPair x y

lemma exists_twin (x : aelem H n) : ∃ u v, twin n u v = x :=
  biPair_surjective _

lemma twin_sub (x y z w) :
    twin (H := H) n x y - twin n z w = twin n (x-z) (y-w) := by
  change biPair x y - biPair z w = biPair (x-z) (y-w)
  apply biprod_ext <;> simp

lemma twin_ap (f : H ⟶ G) (u v) :
    ap (((air C).map f).f n) (twin n u v) =
      twin n (ap (f.f _) u) (ap (f.f _) v) := by
  rw [air_map]
  unfold airFrame std
  erw [BinSum.std_map]
  exact ap_biprod_map_biPair ..

lemma twin_mem (u v) (L : ∀ i, Subobject (H.R i)) :
    twin n u v ∈ H.totals L (n+1) ↔ u ∈ L (n+1-1) ∧ v ∈ L (n+1) := by
  erw [Pair.totals, Sums.total, BinSum.subobj_eq_pull, mem_inf, mem_pull, mem_pull]
  unfold twin std
  erw [BinSum.std_fst, BinSum.std_snd, ap_fst_biPair, ap_snd_biPair]

end

variable {I : Type} [Finite I] {v : I} {A : Lines I C}

/-- Away conditions, termwise characterization. -/
lemma in_press (p : Press A v) (n : ℤ) (x : aelem A.G n) :
    (∃ z, ap (((air C).map p.emb).f n) z = x) ↔
    ∀ q ≠ v, ap (((air C).map (A.fin q)).f n) x ∈ (A.L q).totals (p.U q) (n+1) := by
  constructor
  · rintro ⟨z, rfl⟩ q h
    obtain ⟨u, w, rfl⟩ := exists_twin n z
    rw [twin_ap, twin_ap, twin_mem]
    exact ⟨p.ap_mem _ u q h, p.ap_mem _ w q h⟩
  · obtain ⟨u, w, rfl⟩ := exists_twin n x
    simp only [twin_ap, twin_mem]
    intro h
    obtain ⟨u, rfl⟩ := (p.ap_emb _ u).mpr fun q hq => (h q hq).1
    obtain ⟨w, rfl⟩ := (p.ap_emb _ w).mpr fun q hq => (h q hq).2
    exact ⟨twin n u w, twin_ap ..⟩

lemma ap_ses {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} (h : IsSES f g) (y : El Y) :
    ap g y = 0 ↔ ∃ x, ap f x = y :=
  (exact_iff_function_exact _).mp h.exact y

lemma ses_of_ap {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) [Mono f] [Epi g]
    (h : ∀ y, ap g y = 0 ↔ ∃ x, ap f x = y) : IsSES f g := by
  have z : f ≫ g = 0 := ap_ext fun x => by rw [ap_comp, ap_zero, h]; exact ⟨x, rfl⟩
  exact ⟨⟨z, (exact_iff_function_exact _).mpr h⟩, inferInstance, inferInstance⟩

namespace Wedge
variable (Y : Wedge v A)

def corner (q : I) : A.plumb.G ⟶ Y.strip q :=
  A.plumb.fin q ≫ Y.width q

def roll : A.plumb.G ⟶ ∏ᶜ Y.strip :=
  Pi.lift Y.corner

lemma ap_width (n : ℤ) (q : I) (x) :
    ap ((Y.width q).f n) x = 0 ↔ x ∈ (A.L q).totals (Y.c q).lan (n+1) :=
  (ap_ses ((Y.strip_ses q).f n) x).trans mem_iff.symm

lemma ap_roll_eq (n : ℤ) (x) (r) :
    ap (Y.roll.f n) x = r ↔
    ∀ q, ap ((Y.width q).f n) (ap ((A.plumb.fin q).f n) x) =
      ap ((Pi.π Y.strip q).f n) r := by
  simp only [← ap_comp, ← comp_f]
  constructor
  · rintro rfl q; rw [← ap_comp, ← comp_f, roll, Pi.lift_comp_π, corner]
  · intro h
    refine parts_ext ((Parts.pi Y.strip).map (eval _ _ n)) fun q => ?_
    change ap ((Pi.π Y.strip q).f n) _ = _
    rw [← ap_comp, ← comp_f, roll, Pi.lift_comp_π, corner]
    exact h q

lemma ap_roll (n : ℤ) (x) :
    ap (Y.roll.f n) x = 0 ↔
    ∀ q, ap ((A.plumb.fin q).f n) x ∈ (A.L q).totals (Y.c q).lan (n+1) := by
  rw [ap_roll_eq]
  simp only [map_zero, ap_width]

instance : Epi Y.roll := by
  refine epi_of_epi_f _ fun n => (FM.epi_iff_surjective _).mpr fun r => ?_
  choose y hy using fun q => surjective_ap ((Y.width q).f n) (ap ((Pi.π Y.strip q).f n) r)
  choose u w e using fun q => exists_twin n (y q)
  obtain ⟨a, ha⟩ := ferries_iff.mp (Y.fill _) u
  obtain ⟨b, hb⟩ := ferries_iff.mp (Y.fill _) w
  refine ⟨twin n a b, (Y.ap_roll_eq ..).mpr fun q => ?_⟩
  rw [← hy, ← e, eq_comm, ← sub_eq_zero, ← map_sub, ap_width]
  erw [twin_ap, twin_sub, twin_mem]
  exact ⟨ha q, hb q⟩

lemma ap_roll_π (q : I) (x) :
    ap (Pi.π _ q) (ap Y.roll x) = ap (Y.corner q) x := by
  rw [← ap_comp, roll, Pi.lift_comp_π]

lemma ap_fill (s : ∀ q, El (Y.strip q)) : ∃ x, ∀ q, ap (Y.corner q) x = s q := by
  obtain ⟨z, hz⟩ := pi_exists s
  obtain ⟨x, rfl⟩ := surjective_ap Y.roll z
  exact ⟨x, fun q => by rw [← ap_roll_π, hz]⟩

lemma ap_roll_zero (x) :
    ap Y.roll x = 0 ↔ ∀ q, ap (Y.corner q) x = 0 := by
  constructor
  · intro h q
    rw [← ap_roll_π, h, map_zero]
  · exact fun h => pi_ext fun q => by rw [ap_roll_π, h, map_zero]

abbrev T := (Y.o v).cx
abbrev N := ∏ᶜ Y.head
abbrev Away (v : I) := { q : I // q ≠ v }
abbrev Other := ∏ᶜ (fun q : Away v => Y.strip q)
abbrev J := A.plumb.L v ⊞ (Y.head v ⊞ Y.Other)

/-- Flags use these extra target coordinates (besides Betti and residue):
locate the open section in H, print it in the head, and take the global
section to each of the away strips. -/
def g : A.plumb.G ⊞ Y.T ⟶ Y.J :=
  biprod.lift ((biprod.fst ≫ A.plumb.fin v) - (biprod.snd ≫ (Y.o v).emb))
    (biprod.lift (biprod.snd ≫ Y.printHead v)
      (Pi.lift fun q => biprod.fst ≫ Y.corner q))

/-- Only read the heads. -/
def n : Y.N ⟶ Y.J :=
  biprod.lift 0 (biprod.lift (Pi.π _ v) (Pi.lift fun q => Pi.π Y.head q ≫ Y.view q))

instance : Mono Y.n where
  right_cancellation {Z} f g h := by
    refine Pi.hom_ext _ _ fun q => ?_
    by_cases e : q = v
    · subst q
      simpa [n] using h =≫ biprod.snd ≫ biprod.fst
    · rw [← cancel_mono (Y.view q)]
      simpa [n, Pi.lift_comp_π] using h =≫ biprod.snd ≫ biprod.snd ≫ Pi.π _ ⟨q,e⟩

private lemma ap_g (x t y) :
    ap Y.g (biPair x t) = y ↔
    ap (A.plumb.fin v) x - ap (Y.o v).emb t = ap biprod.fst y ∧
    ap (Y.printHead v) t = ap biprod.fst (ap biprod.snd y) ∧
    ∀ q : Away v, ap (Y.corner q) x =
      ap (Pi.π _ q) (ap biprod.snd (ap biprod.snd y)) := by
  constructor
  · rintro rfl
    simp [g, J]
    intro _ _
    rw [← ap_comp, Pi.lift_comp_π, ap_comp, ap_fst_biPair]
  · rintro ⟨a,b,c⟩
    refine biprod_ext ?_ (biprod_ext ?_ (pi_ext fun q => ?_))
    · simpa [g, J] using a
    · simpa [g, J] using b
    · rw [← c q]
      simp [g, J]
      rw [← ap_comp, Pi.lift_comp_π, ap_comp, ap_fst_biPair]

private lemma ap_fill' (p : El (Y.strip v)) (y : ∀ q : Away v, El (Y.strip q)) :
    ∃ x, ap (Y.corner v) x = p ∧ ∀ q : Away v, ap (Y.corner q) x = y q := by
  classical
  obtain ⟨x,h⟩ := Y.ap_fill (fun q => if e : q = v then e.symm ▸ p else y ⟨q,e⟩)
  exact ⟨x, by rw [h, _root_.dite_eq_left rfl], fun q => by rw [h, _root_.dite_eq_right q.property]⟩

instance : Epi Y.g := by
  rw [FM.epi_iff_surjective]
  intro y
  let z := ap biprod.fst y
  obtain ⟨t, ht⟩ := surjective_ap (Y.printHead v) (ap biprod.fst (ap biprod.snd y))
  obtain ⟨x, hx, xx⟩ := Y.ap_fill' (ap (Y.width v) (z + ap (Y.o v).emb t))
    (fun q => ap (Pi.π _ q) (ap biprod.snd (ap biprod.snd y)))
  rw [corner, ap_comp, ← sub_eq_zero, ← map_sub, width, FM.cokernel_iff] at hx
  obtain ⟨a, ha⟩ := hx
  refine ⟨biPair x (t + ap (Y.inc v) a), (Y.ap_g ..).mpr ⟨?_, ?_, xx⟩⟩
  · rw [map_add, ← ap_comp, inc, Cove.inc_emb, ha]
    dsimp [z]
    abel
  · rw [map_add, ht, printHead, ap_cokernel_π, add_zero]

private lemma ap_g_zero (x t) :
    ap Y.g (biPair x t) = 0 ↔ ap Y.roll x = 0 ∧
        ap (A.plumb.fin v) x = ap (Y.o v).emb t := by
  rw [ap_g, ap_roll_zero]
  simp only [map_zero, sub_eq_zero]
  have e (h : ap (A.plumb.fin v) x = ap (Y.o v).emb t) :
      ap (Y.corner v) x = ap (Y.view v) (ap (Y.printHead v) t) := by
    rw [corner, ap_comp, h, ← ap_comp, ← ap_comp, printHead_view]
  constructor
  · rintro ⟨a,b,c⟩
    refine ⟨fun q => ?_, a⟩
    by_cases h : q = v
    · subst q; rw [e a, b, map_zero]
    · exact c ⟨q,h⟩
  · rintro ⟨c,a⟩
    exact ⟨a, injective_ap (Y.view v) (by rw [← e a, c, map_zero]), fun q => c q⟩

lemma ses_g {Z : CochainComplex C ℤ} (u : Z ⟶ A.plumb.G) (b : Z ⟶ Y.T)
    (h : IsSES u Y.roll) (e : u ≫ A.plumb.fin v = b ≫ (Y.o v).emb) :
    IsSES (biprod.lift u b) Y.g := by
  have := h.mono
  have : Mono (biprod.lift u b) := mono_of_mono_fac (biprod.lift_fst ..)
  refine ses_of_ap _ _ fun y => ?_
  constructor
  · obtain ⟨x, t, rfl⟩ := biPair_surjective y
    rw [ap_g_zero, ap_ses h]
    rintro ⟨⟨z, rfl⟩, eq⟩
    refine ⟨z, ?_⟩
    rw [← ap_comp, e, ap_comp] at eq
    rw [ap_biprod_lift, injective_ap _ eq]
  · rintro ⟨z, rfl⟩
    rw [ap_biprod_lift, ap_g_zero, ap_ses h]
    exact ⟨⟨_, rfl⟩, by rw [← ap_comp, e, ap_comp]⟩

end Wedge
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Glaze
