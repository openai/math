module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Sound

/-!
# Invisible increments on slots
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits Filter

namespace BSD.P2
open SharedCat
attribute [local instance] Abelian.hasFiniteBiproducts
open scoped List
variable {T C : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable [Category* C] [Abelian C]
variable {ps qs : List (Cut T)} {d : T} {b : ℤ} {R S : ChDiagram T C}
variable {p q : Cut T}

private def upCut (p : Cut T) (d : T) : d ⟶ d + p.val :=
  homOfLE (le_add_of_nonneg_right p.property)

namespace SlotAcyclic

lemma of_quasiIso (h : ∀ d, QuasiIso ((KSlot R ps).map
    (homOfLE (show d ≤ d + p.val from le_add_of_nonneg_right p.2)))) :
    SlotAcyclic R (p::ps) := by
  intro d
  apply (KSlot.acyclic_cons_iff p).mpr
  suffices ∀ (x y : T), y = x + p.val → ∀ f : x ⟶ y, QuasiIso ((KSlot R ps).map f) from
    this _ _ (sub_add_cancel ..).symm _
  rintro x _ rfl f
  rw [Subsingleton.elim f (upCut p x)]
  exact h x

lemma zero : SlotAcyclic R (0::ps) := by
  apply of_quasiIso
  intro d
  have hh : ∀ y, d = y → ∀ f : d ⟶ y, QuasiIso ((KSlot R ps).map f) := by
    rintro _ rfl f; rw [Subsingleton.elim f (𝟙 d),CategoryTheory.Functor.map_id]; infer_instance
  exact hh _ (by simp) _

lemma add (hp : SlotAcyclic R (p::ps)) (hq : SlotAcyclic R (q::ps)) :
    SlotAcyclic R ((p+q)::ps) := by
  apply of_quasiIso
  intro d
  have he : d + p.val + q.val = d + (p+q).val := add_assoc ..
  let g := (upCut q (d+p.val)) ≫ eqToHom he
  have := KSlot.cons_quasiIso hp rfl (upCut p d)
  have := KSlot.cons_quasiIso hq he g
  change QuasiIso ((KSlot R ps).map (upCut (p+q) d))
  rw [Subsingleton.elim (upCut (p+q) d) (upCut p d ≫ g),Functor.map_comp]
  infer_instance

lemma iso (hp : SlotAcyclic R (p::ps)) {x y : T} (e : x + p.val = y)
    (f : x ⟶ y) (n : ℤ) : IsIso ((cohom (KSlot R ps) n).map f) := by
  have := KSlot.cons_quasiIso hp e f
  exact inferInstanceAs (IsIso (HomologicalComplex.homologyMap ((KSlot R ps).map f) n))

lemma mono (hp : SlotAcyclic R (p::ps)) {x y : T} (e : y ≤ x + p.val)
    (f : x ⟶ y) (n : ℤ) : Mono ((cohom (KSlot R ps) n).map f) := by
  let F := cohom (KSlot R ps) n
  have : Mono (F.map f ≫ F.map (homOfLE e)) := by
    rw [← F.map_comp]
    have := hp.iso rfl (f ≫ homOfLE e) n
    unfold F; infer_instance
  exact mono_of_mono (F.map f) (F.map (homOfLE e))

lemma epi (hp : SlotAcyclic R (p::ps)) {x y : T} (e : y ≤ x + p.val)
    (f : x ⟶ y) (n : ℤ) : Epi ((cohom (KSlot R ps) n).map f) := by
  let F := cohom (KSlot R ps) n
  let g := homOfLE (sub_le_iff_le_add.mpr e)
  have : Epi (F.map g ≫ F.map f) := by
    rw [← F.map_comp]
    have := hp.iso (sub_add_cancel ..) (g ≫ f) n
    unfold F; infer_instance
  exact epi_of_epi (F.map g) (F.map f)

lemma quasiIso (hp : SlotAcyclic R (p::ps)) {x y : T} (e : y ≤ x + p.val)
    (f : x ⟶ y) : QuasiIso ((KSlot R ps).map f) := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have := hp.mono e f n
  have := hp.epi e f n
  exact isIso_of_mono_of_epi ((cohom (KSlot R ps) n).map f)

lemma of_le (hp : SlotAcyclic R (p::ps)) (hl : q ≤ p) : SlotAcyclic R (q::ps) :=
  of_quasiIso fun d => hp.quasiIso (add_le_add_right (show q.val ≤ p.val from hl) d) _

lemma perm (h : SlotAcyclic R ps) (e : ps ~ qs) : SlotAcyclic R qs :=
  h.subperm e.subperm

lemma cons_subperm (h : SlotAcyclic R (p::ps)) (hp : ps <+~ qs) :
    SlotAcyclic R (p::qs) :=
  h.subperm ((List.subperm_cons _).mpr hp)

lemma of_le_right (h : SlotAcyclic R (ps ++ p::qs)) (hl : q ≤ p) :
    SlotAcyclic R (ps ++ q::qs) :=
  ((h.perm List.perm_middle).of_le hl).perm List.perm_middle.symm

lemma add_iff : SlotAcyclic R ((p+q)::ps) ↔ SlotAcyclic R (p::ps) ∧ SlotAcyclic R (q::ps) :=
  ⟨fun h => ⟨h.of_le (show p.val ≤ p.val + q.val from le_add_of_nonneg_right q.2),
    h.of_le (show q.val ≤ p.val + q.val from le_add_of_nonneg_left p.2)⟩,
    fun h => h.1.add h.2⟩

lemma list_sum_iff : SlotAcyclic R (qs.sum :: ps) ↔ ∀ p ∈ qs, SlotAcyclic R (p::ps) := by
  induction qs with
  | nil => simp [zero]
  | cons _ _ ih => simp [add_iff,ih]

lemma sum {ι : Type*} (t : Finset ι) (f : ι → Cut T)
    (h : ∀ i ∈ t, SlotAcyclic R (f i :: ps)) :
    SlotAcyclic R ((∑ i ∈ t, f i) :: ps) :=
  Finset.sum_induction f (fun p => SlotAcyclic R (p::ps)) (fun _ _ => add) zero h

lemma antitone (hl : List.Forall₂ (· ≤ ·) qs ps) (h : SlotAcyclic R ps) :
    SlotAcyclic R qs := by
  suffices ∀ l, SlotAcyclic R (l ++ ps) → SlotAcyclic R (l ++ qs) from this [] h
  clear h
  induction hl with
  | nil => exact fun _ h => h
  | @cons a b _ _ e _ ih =>
    intro l h
    have h' := h.of_le_right e
    simpa using ih (l ++ [a]) (by simpa using h')

lemma of_mem (h : SlotAcyclic R [p,q]) (hq : q ∈ qs) :
    SlotAcyclic R (p::qs) :=
  h.cons_subperm (List.singleton_subperm_iff.mpr hq)

end SlotAcyclic

/-- A guard can be weakened modulo invisible increments. -/
lemma IsGuard.mono_add (h : IsGuard R ps p) {u : Cut T}
    (hu : SlotAcyclic R (u::ps)) (hle : p ≤ q + u) :
    IsGuard R ps q := by
  intro d n
  let f := upCut q d
  let g := upCut u (d + q.val)
  have := hu.iso rfl g n
  change (cohom (KSlot R ps) n).map f = 0
  rw [← cancel_mono ((cohom (KSlot R ps) n).map g), ← Functor.map_comp,zero_comp]
  apply h.map_eq_zero
  rw [add_assoc]
  exact add_le_add_right (show p.val ≤ q.val + u.val from hle) _

end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer
