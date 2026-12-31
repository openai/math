module

public import OAI.NumberTheory.Langlands.LocalBounded
import Mathlib.Tactic.Linarith

/-!
# Modifications of a formal bundle

Each bounded lattice on a formal bundle itself defines a formal bundle.
Explicit changes of reference identify the tubes by a bounded isomorphism,
thus also the bounded lattices. The constructions in this file are used
to compare the bounded lattice description to that by generic arrows.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BL

open scoped Ac

variable {C : Ac} [Abel C] [Tau C] {B : FB C}
variable {d e : ℝ}

namespace Model

variable (L : BL B)

def R (t : ℝ) := layer L (L.move (-t))

def π (h : d ≤ e) : Mor (R L e).obj (R L d).obj :=
  (R L e).map (R L d) (Tube.bounded_id B) (fun _ hx => hx)
    (fun _ _ hx => move_mono le_rfl (neg_le_neg h) hx)

theorem π_cl (h : d ≤ e) {x} (hx : x ∈ L) :
    π L h ((R L e).cl x) = (R L d).cl x :=
  Layer.map_cl _ _ _ _ _ x hx

theorem exact_π (h : d ≤ e) : ExactA (tau d _) (π L h) := by
  intro a
  obtain ⟨x, hx, rfl⟩ := (R L e).onto a
  rcases le_total d 0 with hd|hd
  · have le : L ≤ L.move (-d) := by simpa using move_mono (le_refl L) (neg_nonneg.mpr hd)
    rw [tau_nonpos hd, π_cl L h hx, (R L d).ker hx]
    exact ⟨fun _ => ⟨_, Mor.aid_apply _⟩, fun _ => le hx⟩
  constructor
  · rw [π_cl L h hx, (R L d).ker hx, mem_move, neg_neg]
    intro hx'
    exact ⟨_, ((R L e).tau_cl hd hx').trans (by simp)⟩
  · rintro ⟨b, hb⟩
    obtain ⟨y, hy, rfl⟩ := (R L e).onto b
    have hy' := mem_move_nonpos (neg_nonpos.mpr hd) hy
    rw [← hb, (R L e).tau_cl hd hy, π_cl L h hy', (R L d).ker hy', move_mem_move]
    exact hy

theorem prefix_π (h : d ≤ e) :
    ∃ g, π L h ≫ₐ g = tau (e-d) _ ∧ g.Monic := by
  have he := sub_nonneg.mpr h
  have hL (x) (hx : x ∈ L) := mem_move_nonpos (neg_nonpos.mpr he) hx
  have test (x) : Tube.move (-(e-d)) x ∈ L.move (-e) ↔ x ∈ L.move (-d) := by
    rw [mem_move, mem_move, Tube.move_move, show - -e + -(e-d) = - -d by linarith]
  obtain ⟨g, hg⟩ := (R L d).exists_map (R L e) (Tube.bounded_move B _) hL
    (fun x _ hx => (test x).mpr hx)
  refine ⟨g, (R L e).hom_ext (fun x hx => ?_), ?_⟩
  · rw [Mor.seq_apply, π_cl L h hx, hg x hx, (R L e).tau_cl he hx]
  · intro a b
    obtain ⟨x, hx, rfl⟩ := (R L d).onto a
    obtain ⟨y, hy, rfl⟩ := (R L d).onto b
    rw [hg x hx, hg y hy, Layer.eq_iff _ (hL x hx) (hL y hy), Layer.eq_iff _ hx hy, ← map_sub,
      test]
    exact id

end Model
open Model

def model (L : BL B) : FB C :=
  FB.Tower.toFB {
    obj t := (R L t).obj
    down := π L
    trans {_ _ c} h k := (R L c).hom_ext fun _ hx => by
      rw [Mor.seq_apply, π_cl L k hx, π_cl L h hx, π_cl L (h.trans k) hx]
    epic {a b} h x := by
      obtain ⟨y, hy, rfl⟩ := (R L a).onto x
      exact ⟨_, π_cl L h hy⟩
    exact := exact_π L
    prefix_exists := prefix_π L
  }

def classAt (L : BL B) (t : ℝ) (x : Tube B) : El (win t L.model) :=
  (R L t).cl x

variable {L : BL B}

theorem exists_classAt (a : El (win d L.model)) : ∃ x ∈ L, L.classAt d x = a :=
  (R L d).onto a

theorem classAt_zero {x : Tube B} (hx : x ∈ L) :
    L.classAt d x = 0 ↔ x ∈ L.move (-d) :=
  (R L d).ker hx

theorem down_classAt (h : d ≤ e) {x} (hx : x ∈ L) :
    down L.model h (L.classAt e x) = L.classAt d x :=
  π_cl L h hx

theorem tau_classAt (t : ℝ) (hd : 0 ≤ d) {x} (hx : x ∈ L) :
    tau d (win t L.model) (L.classAt t x) = L.classAt t (Tube.move (-d) x) :=
  (R L t).tau_cl hd hx

theorem tau_residue (t : ℝ) (hd : 0 ≤ d) {x} (hx : x ∈ base B) :
    tau d (win t B) (residue t x) = residue t (Tube.move (-d) x) :=
  (baseLayer B t).tau_cl hd hx

namespace Model

theorem toModel (h : ∀ x ∈ base B, Tube.move (-d) x ∈ L) :
    ∃ u : Mor B L.model, ∀ t x, x ∈ base B →
      (win t).map u (residue t x) = L.classAt t (Tube.move (-d) x) := by
  have hf := Tube.bounded_move B (-d)
  have : ∀ t, ∃ v : Mor (win t B) (win t L.model), ∀ x ∈ base B,
      v (residue t x) = L.classAt t (Tube.move (-d) x) :=
    fun t => (baseLayer B t).exists_map (R L t) hf h
      (fun x _ hx => hf.sends_move h (-t) x hx)
  choose v hv using this
  refine ⟨FB.mkMor v ?_, hv⟩
  intro s t hst
  refine Mor.ext fun y => ?_
  obtain ⟨x, hx, rfl⟩ := exists_residue y
  rw [Mor.seq_apply, Mor.seq_apply, hv t x hx, down_residue hst hx, hv s x hx,
    down_classAt hst (h x hx)]

theorem ofModel (h : ∀ x ∈ L, Tube.move (-d) x ∈ base B) :
    ∃ u : Mor L.model B, ∀ t x, x ∈ L →
      (win t).map u (L.classAt t x) = residue t (Tube.move (-d) x) := by
  have hf := Tube.bounded_move B (-d)
  have : ∀ t, ∃ v : Mor (win t L.model) (win t B), ∀ x ∈ L,
      v (L.classAt t x) = residue t (Tube.move (-d) x) :=
    fun t => (R L t).exists_map (baseLayer B t) hf h
      (fun x _ hx => hf.sends_move h (-t) x hx)
  choose v hv using this
  refine ⟨FB.mkMor v ?_, hv⟩
  intro s t hst
  refine Mor.ext fun y => ?_
  obtain ⟨x, hx, rfl⟩ := exists_classAt y
  rw [Mor.seq_apply, Mor.seq_apply, hv t x hx, down_classAt hst hx, hv s x hx,
    down_residue hst (h x hx)]

end Model

theorem sandwich (L : BL B) : ∃ d ≥ (0 : ℝ),
    (∀ x ∈ base B, Tube.move (-d) x ∈ L) ∧
    (∀ x ∈ L, Tube.move (-d) x ∈ base B) := by
  obtain ⟨a, ha⟩ := (base B).exists_le_move L
  obtain ⟨b, hb⟩ := L.exists_upper
  let d := max (max a b) 0
  have h : base B ≤ L.move d :=
    ha.trans (move_mono le_rfl (le_max_of_le_left (le_max_left ..)))
  have k : L ≤ (base B).move d :=
    hb.trans (move_mono le_rfl (le_max_of_le_left (le_max_right ..)))
  exact ⟨d, le_max_right .., fun _ hx => h hx, fun _ hx => k hx⟩

theorem exists_rebase (L : BL B) :
    ∃ E : Tube.Iso B L.model, ∀ x ∈ L, ∀ t,
      Tube.eval t (E x) = Pole.incl L.model t (L.classAt t x) := by
  obtain ⟨a, ha, h, k⟩ := L.sandwich
  obtain ⟨u, hu⟩ := toModel h
  obtain ⟨v, hv⟩ := ofModel k
  have hb := add_nonneg ha ha
  have h₁ : u ≫ₐ v = tau (a+a) B := by
    refine FB.ext fun t => Mor.ext fun y => ?_
    obtain ⟨x, hx, rfl⟩ := exists_residue y
    rw [FB.win_tau, AF.map_seq, Mor.seq_apply, hu t x hx, hv t _ (h x hx), tau_residue t hb hx,
      Tube.move_move, neg_add]
  have h₂ : v ≫ₐ u = tau (a+a) L.model := by
    refine FB.ext fun t => Mor.ext fun y => ?_
    obtain ⟨x, hx, rfl⟩ := exists_classAt y
    rw [FB.win_tau, AF.map_seq, Mor.seq_apply, hv t x hx, hu t _ (k x hx), tau_classAt t hb hx,
      Tube.move_move, neg_add]
  refine ⟨Tube.Iso.ofMutual u v hb h₁ h₂, fun x hx t => ?_⟩
  let s := t + (a+a)
  have hts : t ≤ s := le_add_of_nonneg_right hb
  change Tube.eval t (Tube.move a (Tube.map u x)) = _
  rw [Tube.eval_move, Tube.eval_map, show t+a = s + -a by dsimp [s]; linarith,
    ← Tube.eval_move, ← incl_residue _ (k x hx), Pole.map_incl, hu s _ (k x hx),
    Tube.move_move, ← neg_add, ← tau_classAt s hb hx, ← Pole.lower_incl]
  rw [show a+a = s-t by dsimp [s]; linarith, Pole.lower_sub_incl hts, down_classAt hts hx]

def rebase (L : BL B) : Tube.Iso B L.model :=
  L.exists_rebase.choose

theorem eval_rebase {x} (hx : x ∈ L) (t) :
    Tube.eval t (L.rebase x) = Pole.incl L.model t (L.classAt t x) :=
  L.exists_rebase.choose_spec x hx t

theorem exists_move_mem (L : BL B) (x : Tube B) : ∃ t, Tube.move t x ∈ L := by
  obtain ⟨t, h⟩ := Tube.exists_move_mem_base x
  obtain ⟨s, k⟩ := (base B).exists_le_move L
  exact ⟨-s+t, by rw [← Tube.move_move]; exact k h⟩

@[simp]
theorem rebase_mem_base (L : BL B) (x) : L.rebase x ∈ base L.model ↔ x ∈ L := by
  obtain ⟨t, h⟩ := L.exists_move_mem x
  have e := eval_rebase h (-t)
  rw [Tube.Iso.move, Tube.eval_move, neg_add_cancel] at e
  rw [mem_base, e, ← map_zero (Pole.incl _ _), (Pole.incl_injective ..).eq_iff,
    classAt_zero h, neg_neg, move_mem_move]

theorem residue_rebase (t) {x} (hx : x ∈ L) :
    residue t (L.rebase x) = L.classAt t x := by
  apply Pole.incl_injective
  rw [incl_residue _ ((rebase_mem_base ..).mpr hx), eval_rebase hx]

theorem rebase_lattice (L : BL B) : L.rebase.lattice L = base L.model :=
  BL.ext fun y => by
    rw [Tube.Iso.mem_lattice, ← rebase_mem_base, Tube.Iso.apply_symm]

end OAI.NumberTheory.Langlands.BL
