module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Libra.Waves
import OAI.NumberTheory.BirchSwinnertonDyer.Tape
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Libra.Antenna.Sector

/-!
# Existence and pulse effect of passing tapers
-/

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Libra

open _root_.CategoryTheory CategoryTheory Log P4 P4.Spec P3.Spec BSDSpec.Libra BSDSpec.Ports

theorem match_color {P : BSDSpec.Laurent.Plaza} {L : BSDSpec.Laurent.Alphabet P}
    {D : Board L ℝ} {X Y M : Grain D}
    (f : X.Map Y) (a : X.Map M) (b : Y.Map M) (s : M.Map M)
    (p) (r : Prop) [Decidable r] :
    (∀ n, f.red p n ≫ b.red p n = if r then a.red p n ≫ s.red p n else 0) ↔
    f.arch ≫ b.arch = if r then a.arch ≫ s.arch else 0 := by
  have ask (g : X.Map M) :
      (∀ n, (f.chain b).red p n = g.red p n) ↔
      (f.chain b).arch = g.arch :=
    ⟨fun h => by rw [Grain.Map.red_ext p h],
      fun h _ => by rw [Grain.Map.arch_ext h]⟩
  split
  · exact ask (a.chain s)
  · exact ask 0


open TopologicalSpace

noncomputable def slot (U : Patch) : Clopens ArchSector :=
  ⟨_, (Globe.area U).isClopen.preimage ArchSector.toPlace.continuous⟩

lemma slot_asPlace (U : Patch) : ArchPiece.asPlace (slot U) = Globe.area U := by
  ext x
  change ArchSector.toPlace (ArchSector.toPlace.symm x) ∈ Globe.area U ↔ _
  rw [Homeomorph.apply_symm_apply]
  rfl

open scoped Classical in
lemma slot_flag (U : Patch) (γ) :
    slat U γ = if γ ∈ slot U then 1 else 0 := by
  rw [slat_apply, ← ArchSector.toPlace_ofRep, ArchSector.ofRep_inv_gal]
  rfl

variable {C : Context} {B : Bead C} {m : ℕ}

local notation "u" => antenna B m

lemma slot_read (U : Patch)
    (i : Set.Ici m) (p : Nat.Primes) (n : ℕ) :
    Chroma.screen C (sill B).scene (Globe.area U) i.val p n =
      (dust C (((u).screen (slat U)).raw i)).red p n := by
  rw [← slot_asPlace]
  unfold Chroma.screen
  rw [Iso.inv_comp_eq]
  exact (u).shade_screen (slot U) (slat U) (slot_flag U) i p n

variable {Y : Primary}
variable {j : Y.obj.ι} {U : Patch} {test : ArchTest (staff B double) (staff B Y)}

lemma passes_iff (h : Accurate B Y j U test)
    (hx : Late B m double) (hy : Late B m Y)
    (i : Set.Ici m) (f) :
    test i.val (hx i) (hy i) f ↔ Broadcast hx hy () j (slat U) i f := by
  rw [h]
  unfold colored Broadcast
  rw [forall_comm]
  refine forall_congr' fun t => ?_
  simp only [slot_read (B := B) (m := m)]
  exact match_color f (dust C ((u).pulse (tall hx) () i))
    (dust C ((u).pulse (tall hy) t i))
    (dust C (((u).screen (slat U)).raw i))
    ⟨2,Nat.prime_two⟩ (t = j)


lemma occupied_aux (h : Accurate B Y j U test)
    (kind : Y = double ∨ Y.Low)
    (hx : Late B m double) (hy : Late B m Y) :
    Nonempty (Taper test) := by
  have hi : ∃ e : (u).page (tall hx) ⟶ (u).page (tall hy), ∀ i t,
      e.raw i ≫ (u).pulse (tall hy) t i =
      if t = j then (u).pulse (tall hx) () i ≫
        ((u).screen (slat U)).raw i else 0 := by
    exact (u).insert kind (tall hx) (tall hy) (roomy hy) j (slat U)
  obtain ⟨e,he⟩ := hi
  refine ⟨m, hx, hy, fun i => dust C (e.raw i), fun i => ?_, cheap hx hy e⟩
  rw [passes_iff h hx hy i]
  intro t
  let F := Raw.baseChange C.R.W.aAQ ⋙ Raw.baseChange C.R.W.archAQ ⋙ WX.Radio.ear C
  refine Eq.trans (F.map_comp (e.raw i) ((u).pulse (tall hy) t i)).symm ?_
  rw [he]
  split
  · exact F.map_comp ..
  · exact F.map_zero ..

public lemma occupied (h : Accurate B Y j U test) (kind : Y = double ∨ Y.Low) :
    Nonempty (Taper test) := by
  let a := (staff B double).N
  let b := (staff B Y).N
  have k (i : Set.Ici (max a b)) : max a b ≤ 2 * i.val := by
    have : max a b ≤ i.val := i.prop
    omega
  exact occupied_aux h kind (fun i => (le_max_left ..).trans (k i))
    (fun i => (le_max_right ..).trans (k i))

public lemma aimed (h : Accurate B Y j U test) (t : Taper test) : Aimed t j U :=
  fun i => (passes_iff h t.hx t.hy i _).mp (t.passes i)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Libra
