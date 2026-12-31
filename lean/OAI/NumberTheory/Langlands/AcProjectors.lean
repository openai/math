module

public import OAI.NumberTheory.Langlands.Mor.Regular
public import OAI.NumberTheory.Langlands.AbelSbBasic
public import Mathlib.Order.Disjoint

/-!
# Projectors

Idempotents and splittings. We use the range and kernel,
a complementary pair of subobjects.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac

variable {C : Ac} {X Y : C}

namespace Mor.Idem

variable {e e' : Mor X X} {d : Mor Y Y}

theorem eq (h : e.Idem) : e ≫ₐ e = e := h

theorem compl (h : e.Idem) : (aid _ - e).Idem := by
  unfold Idem
  rw [seq_sub, seq_aid, sub_seq, aid_seq, h.eq, sub_self, sub_zero]

theorem seq (h : e.Idem) (h' : e'.Idem) (hc : e ≫ₐ e' = e' ≫ₐ e) :
    (e ≫ₐ e').Idem := by
  unfold Idem
  rw [seq_assoc, ← seq_assoc e', ← hc, seq_assoc, h'.eq, ← seq_assoc, h.eq]

variable [Abel C]

theorem apply (h : e.Idem) (x) : e (e x) = e x := by rw [← seq_apply, h.eq]

theorem mem_range (h : e.Idem) {x} : x ∈ e.range ↔ e x = x :=
  ⟨by rintro ⟨y,rfl⟩; exact h.apply y, fun hx => ⟨_,hx⟩⟩

theorem ker_compl (h : e.Idem) : (aid _ - e).ker = e.range :=
  Sb.ext fun _ => by rw [h.mem_range, mem_ker, sub_apply, aid_apply, sub_eq_zero, eq_comm]

theorem range_compl (h : e.Idem) : (aid _ - e).range = e.ker := by
  rw [← h.compl.ker_compl, sub_sub_cancel]

/-- Projection onto the first summand of an internal direct sum. -/
theorem isCompl (h : e.Idem) : IsCompl e.range e.ker := by
  constructor
  · rw [disjoint_iff, ← le_bot_iff]
    intro x hx
    rw [Sb.mem_inf, h.mem_range, mem_ker] at hx
    exact hx.1.symm.trans hx.2
  · rw [codisjoint_iff, ← top_le_iff, ← h.range_compl]
    intro x _
    exact ⟨_, ⟨x,rfl⟩, _, ⟨x,rfl⟩, by simp⟩

/-- A square on idempotents iff preservation of both pieces. -/
theorem intertwiners (h : e.Idem) (k : d.Idem) {f : Mor X Y} :
    e ≫ₐ f = f ≫ₐ d ↔ f.Sends e.range d.range ∧ f.Sends e.ker d.ker := by
  constructor
  · intro he
    constructor
    · rintro _ ⟨x,rfl⟩
      rw [← seq_apply, he, seq_apply]
      exact ⟨_, rfl⟩
    · intro x hx
      rw [mem_ker] at hx ⊢
      rw [← seq_apply, ← he, seq_apply, hx, map_zero]
  · rintro ⟨h₁,h₂⟩
    refine Mor.ext fun x => ?_
    have h₃ : d (f (e x)) = f (e x) := k.mem_range.mp (h₁ ⟨_, rfl⟩)
    have h₄ := h₂ (x := x - e x) (by simp [h.apply])
    rw [mem_ker, map_sub, map_sub, h₃, sub_eq_zero] at h₄
    simpa using h₄.symm

theorem ext (h : e.Idem) (k : e'.Idem) (hr : e.range ≤ e'.range) (hk : e.ker ≤ e'.ker) :
    e = e' := by
  simpa using (h.intertwiners k).mpr ⟨sends_aid_iff.mpr hr, sends_aid_iff.mpr hk⟩

/-- Invariance of a subobject iff decomposition by the two blocks. -/
theorem invariant (h : e.Idem) {U : Sb X} :
    e.Sends U U ↔ (U ⊓ e.range) ⊔ (U ⊓ e.ker) = U := by
  constructor
  · intro hu
    refine le_antisymm (sup_le inf_le_left inf_le_left) (fun x hx =>
      ⟨e x, ⟨hu hx, ⟨_,rfl⟩⟩, x - e x, ⟨U.sub_mem hx (hu hx), ?_⟩, by simp⟩)
    simp [h.apply]
  · intro he x hx
    rw [← he] at hx
    obtain ⟨y,⟨hy,h₁⟩,z,⟨_,h₂⟩,rfl⟩ := hx
    rwa [map_add, h.mem_range.mp h₁, mem_ker.mp h₂, add_zero]

theorem push_eq (h : e.Idem) {U : Sb X} (hu : e.Sends U U) :
    e.push U = U ⊓ e.range := by
  refine le_antisymm (le_inf (sends_iff_push.mp hu) (push_le_range ..)) ?_
  exact fun _ hx => ⟨_, hx.1, h.mem_range.mp hx.2⟩

theorem range_seq (h : e.Idem) (k : e'.Idem) (hc : e ≫ₐ e' = e' ≫ₐ e) :
    (e ≫ₐ e').range = e.range ⊓ e'.range := by
  rw [Mor.range_seq, k.push_eq ((h.intertwiners h).mp hc).1]

theorem ker_seq (h : e.Idem) (_k : e'.Idem) (hc : e ≫ₐ e' = e' ≫ₐ e) :
    (e ≫ₐ e').ker = e.ker ⊔ e'.ker := by
  apply le_antisymm
  · intro x hx
    exact ⟨x - e x, by simp [h.apply], e x, by simpa using hx, sub_add_cancel ..⟩
  · refine sup_le (ker_le_seq ..) ?_
    rw [hc]
    exact ker_le_seq ..

end Mor.Idem

variable [Abel C]

namespace Sb

private theorem exists_aux {U V : Sb X} (h : IsCompl U V) :
    ∃ e : Mor X X, ∀ x y, e x = y ↔ y ∈ U ∧ x - y ∈ V := by
  let S : Sb (bip X X) := bip.snd.pull U ⊓ (bip.fst - bip.snd).pull V
  have mem (x y) : bip.pair x y ∈ S ↔ y ∈ U ∧ x - y ∈ V := by simp [S]
  have hs : S.IsGraph := by
    intro x
    obtain ⟨u,hu,v,hv,rfl⟩ : x ∈ U ⊔ V := by rw [h.sup_eq_top]; exact trivial
    refine ⟨u, (mem ..).mpr ⟨hu,by simpa⟩, fun y hy => ?_⟩
    obtain ⟨hy,hv'⟩ := (mem ..).mp hy
    have hs : u - y ∈ U ⊓ V :=
      ⟨U.sub_mem hu hy, by
        have hz := V.sub_mem hv' hv
        rwa [sub_right_comm, add_sub_cancel_right] at hz⟩
    rw [h.inf_eq_bot, mem_bot, sub_eq_zero] at hs
    exact hs.symm
  obtain ⟨e,he⟩ := hs.exists_graph
  refine ⟨e, fun x y => ?_⟩
  rw [← mem, ← he]
  simp

theorem exists_projector {U V : Sb X} (h : IsCompl U V) :
    ∃ e : Mor X X, e.Idem ∧ e.range = U ∧ e.ker = V := by
  obtain ⟨e,he⟩ := exists_aux h
  have hem (x) : e x ∈ U := ((he _ _).mp rfl).1
  have hi (x) : e x = x ↔ x ∈ U := by simp [he x x]
  have hi' : e.Idem := Mor.ext fun x => by rw [Mor.seq_apply, hi]; exact hem _
  refine ⟨e, hi', ext fun x => hi'.mem_range.trans (hi x), ?_⟩
  exact ext fun x => by rw [Mor.mem_ker, he, sub_zero, and_iff_right (zero_mem _)]

variable {U V : Sb X} (h : IsCompl U V)

/-- Project along the second piece onto the first. -/
def projector : Mor X X := (exists_projector h).choose

theorem idem_projector : (projector h).Idem := (exists_projector h).choose_spec.1

@[simp] theorem range_projector : (projector h).range = U :=
  (exists_projector h).choose_spec.2.1

@[simp] theorem ker_projector : (projector h).ker = V :=
  (exists_projector h).choose_spec.2.2

end Sb

end OAI.NumberTheory.Langlands
