module

public import OAI.NumberTheory.BSD.RADCOM.C10.PP.Basic
public import OAI.NumberTheory.BSD.RADCOM.C10.PP.Retag
import OAI.NumberTheory.BSD.RADCOM.C10.Actual.PinProducts
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Wt

/-!
# The permanent gate

Exit all displayed pins to a constant size.
Intrinsic kernel action on PP terms; behavior with respect to
reindexing, external coefficients, and desk splitting.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10
open Sheet Sheet.Arr Sheet.Ob
variable {I J : Type} [Fintype I] [Fintype J]
variable {P : Pins I} {Q : Pins J}

namespace Ctx
variable (d : Ctx P)

open scoped Classical
def mask (η : ℝ) : d.P.J → ℝ :=
  fun j => if j ∈ Set.range d.incl.pin then η else 1

variable (s : Kit)

/-- The total exit map on a desk (without external factors). -/
def gate (η : ℝ) : s.N.Arr :=
  (s.anc d.shade).id * s.pinProject d.P (pinTint d.paint) (d.mask η)

variable [s.PlugLaw]

@[wt] theorem gate_src (η : ℝ) : (d.gate s η).src = d.board s := by
  simp only [gate, Desk.board_eq, src_mul, src_id, Kit.src_pinProject]

omit [s.PlugLaw] in
theorem gate_restrict (e : PinEmb Q P) (he : Function.Surjective e.pin) (η : ℝ) :
    (d.restrict e).gate s η = d.gate s η := by
  have h : Set.range (d.restrict e).incl.pin = Set.range d.incl.pin := by
    change Set.range (d.incl.pin ∘ e.pin) = _
    rw [Set.range_comp, he.range_eq, Set.image_univ]
  have hm : (d.restrict e).mask η = d.mask η := by
    funext j
    unfold mask
    exact if_congr (by rw [h]) rfl rfl
  rw [gate, gate, hm]; rfl

theorem Iso.gate_retag {c d : Ctx P} (e : c.Iso d) (η : ℝ) :
    ∃ g : s.N.Arr, g.Iso ∧ (c.gate s η).tgt = g.src ∧
      g ⊚ c.gate s η = d.gate s η ⊚ e.retag s := by
  refine ⟨s.ancRetag c.shade (e.anc.trans d.shade) *
    s.pinWindowsRetag c.P (pinTint c.paint) (e.pin.trans (pinTint d.paint)) (c.mask η),
    by wt, by unfold gate; wt, ?_⟩
  have hm : d.mask η ∘ e.pin = c.mask η := by
    funext j
    have he : e.pin j ∈ Set.range d.incl.pin ↔ j ∈ Set.range c.incl.pin := by
      rw [← e.comm]
      change (∃ i, e.pin (c.incl.pin i) = e.pin j) ↔ _
      simp only [e.pin.injective.eq_iff]
      rfl
    exact if_congr he rfl rfl
  rwₒ [Desk.Iso.retag_eq, gate, gate, s.pinProject_surj _ _ e.toPinEmb e.pin_surj, hm,
    s.anc_surj _ _ e.anc_surj, ← comp_mul_comp, ← comp_mul_comp, Kit.retag_pinProject,
    id_comp, comp_id]

end Ctx

theorem PinSplit.Pair.gate (s : Kit) [s.PlugLaw]
    {c : Ctx (.empty I)} {d : Ctx P} {α : P.J ↪ ℕ}
    (j : (PinSplit.all P).Pair α c d) (η : ℝ) :
    d.gate s η = (c.board s).id * s.pinProject P (pinTint α) (fun _ => η) := by
  have h₁ : d.mask η ∘ j.pin = 1 := by
    funext i
    apply ite_eq_right
    rintro ⟨k,h⟩
    exact j.split.disj i k h.symm
  have h₂ : d.mask η ∘ d.incl.pin = fun _ => η := by
    funext i
    apply ite_eq_left
    exact ⟨i,rfl⟩
  have h₃ : d.incl.pin.trans (pinTint d.paint) = pinTint α := by
    rw [j.colors]; rfl
  rw [Ctx.gate, s.pinProject_split _ _ j.toPinEmb d.incl j.split,
    s.anc_surj _ _ j.anc_surj, j.trans_shade, j.trans_pinTint, h₁, h₂, h₃,
    Kit.pinProject_self, Desk.board_eq, id_mul, mul_assoc]

variable {K : Type} [Fintype K] {R : Pins K}

namespace Desk.Sum
variable {a : Ctx P} {b : Ctx Q} {d : Ctx R} {e : PinEmb P R} {f : PinEmb Q R}
    (j : Desk.Sum a.toDesk b.toDesk d.toDesk)
    (h : Split e.pin f.pin)
    (l : a.incl.trans j.left.toPinEmb = e.trans d.incl)
    (r : b.incl.trans j.right.toPinEmb = f.trans d.incl)
include h l r

private theorem mask_left (η : ℝ) : d.mask η ∘ j.left.pin = a.mask η := by
  classical
  have x (k) : d.incl.pin (e.pin k) = j.left.pin (a.incl.pin k) :=
    congrArg (fun p => p.pin k) l.symm
  have y (k) : d.incl.pin (f.pin k) = j.right.pin (b.incl.pin k) :=
    congrArg (fun p => p.pin k) r.symm
  funext i
  have hm : j.left.pin i ∈ Set.range d.incl.pin ↔ i ∈ Set.range a.incl.pin := by
    constructor
    · rintro ⟨k,hk⟩
      rcases h.cover k with ⟨m,rfl⟩|⟨m,rfl⟩
      · rw [x] at hk; exact ⟨m,j.left.pin.injective hk⟩
      · rw [y] at hk; exact (j.pin.disj _ _ hk.symm).elim
    · rintro ⟨k,rfl⟩
      exact ⟨_,x k⟩
  exact if_congr hm rfl rfl

theorem gate (s : Kit) [s.PlugLaw] (η : ℝ) :
    d.gate s η = a.gate s η * b.gate s η := by
  have hm : d.mask η ∘ j.right.pin = b.mask η := mask_left j.symm h.symm r l η
  unfold Ctx.gate
  rw [s.anc_split _ j.anc, s.pinProject_split _ _ j.left.toPinEmb j.right.toPinEmb j.pin,
    j.left.trans_shade, j.right.trans_shade, j.left.trans_pinTint, j.right.trans_pinTint,
    mask_left j h l r, hm, id_mul]
  apply Commute.mul_mul_mul_comm
  apply commute_of_apart
  · rw [src_id, Kit.src_pinProject]
    kit_apart
  · rw [tgt_id, Kit.tgt_pinProject]
    kit_apart

end Desk.Sum

def Pins.key (P : Pins I) : P.J ↪ ℕ :=
  (Fintype.equivFin _).toEmbedding.trans ⟨_, Fin.val_injective⟩

namespace Term
variable {s : Kit} {Y Z : s.N.Ob}

/-- Subterm killed by all-pin exit. -/
def erode (U : Term s P Y) (η : ℝ) : Term s P Y :=
  U.ker (.all P) P.key (s.pinProject P (pinTint P.key) (fun _ => η))

theorem erode_le (U : Term s P Y) (η : ℝ) : U.erode η ≤ U :=
  U.ker_le _ _ _

variable [s.PlugLaw] [s.PPLaw]

theorem eval_erode (U : Term s P Y) (η : ℝ) (d : Ctx P) :
    (U.erode η).eval d = U.eval d ⊓ (d.gate s η * Y.id).ker := by
  obtain ⟨c,d',⟨j⟩,⟨e⟩⟩ := (PinSplit.all P).exists_pair_iso_right P.key d
  obtain ⟨g,hg,h,he⟩ := e.symm.gate_retag s η
  rw [(U.erode η).equivariant e.symm, U.equivariant e.symm, erode,
    j.eval_ker U (s.src_pinProject ..), ← j.gate s, ← Arr.map_inf_comap]
  rwₒ [← Arr.ker_comp, ← comp_mul_comp, ← he, comp_mul_comp]
  rw [Mono.ker_comp]
  · exact (show (g * Y.id).Iso by wt).mono
  · wt

theorem erode_lift (U : Term s P Y) (η : ℝ)
    (e : PinEmb P Q) (he : Function.Surjective e.pin) :
    (U.lift e).erode η = (U.erode η).lift e := by
  apply ext; intro d
  rw [eval_erode, eval_lift, eval_lift, eval_erode, Ctx.gate_restrict _ _ _ he]

theorem erode_eq_inf_top (U : Term s P Y) (η : ℝ) :
    U.erode η = U ⊓ (⊤ : Term s P Y).erode η := by
  apply ext; intro d
  rw [eval_erode, eval_inf, eval_erode, eval_top, ← inf_assoc,
    inf_eq_left.mpr (show _ from U.eval_le d)]

theorem erode_amp [s.N.FlatRects] (U : Term s P Y) (η : ℝ) (Z : s.N.Ob) :
    (U.amp Z).erode η = (U.erode η).amp Z := by
  apply ext; intro d
  rwₒ [eval_erode, eval_amp, id_mul, ← mul_assoc, Arr.ker_mul_id,
    eval_amp, eval_erode, FlatRects.inf_mul (U.eval_le_full d) _ le_rfl]

theorem erode_map [s.N.Biexact] (U : Term s P Y) (η : ℝ)
    {f : s.N.Arr} (hf : f :ₒ Y ⟶ Z) (hm : f.Mono) :
    (U.map Z f).erode η = (U.erode η).map Z f := by
  apply ext; intro d
  have hc : d.gate s η * Z.id ⊚ ((d.board s).id * f) =
      (d.gate s η).tgt.id * f ⊚ (d.gate s η * Y.id) := by
    rwₒ [← comp_mul_comp, ← comp_mul_comp, comp_id, id_comp, comp_id, id_comp]
  rwₒ [eval_erode, eval_map, ← Arr.map_inf_comap, ← Arr.ker_comp, hc,
    Mono.ker_comp, eval_map, eval_erode]

omit [s.PlugLaw] [s.PPLaw] in
theorem erode_cast (U : Term s P Y) (η : ℝ) (h : Y = Z) :
    (U.cast h).erode η = (U.erode η).cast h := by cases h; rfl

end Term
end OAI.NumberTheory.BSD.RADCOM.C10
