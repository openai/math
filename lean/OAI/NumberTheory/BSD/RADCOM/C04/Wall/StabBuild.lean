module
public import OAI.NumberTheory.BSD.RADCOM.C04.Wall.StabCone
public import OAI.NumberTheory.BSD.RADCOM.Cat.LocLen.Objects

/-!
# Stable resolutions
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.WallRep
open Sheet Sheet.Arr Sheet.Ob Filter
namespace Stab

variable {J : Type} {C : Sheet} {W V Z : WallRep C J} {D : WallDom}
  {A B H : HMat ℕ} {p q r : Wall J} {f g : HMat ℕ → C.Arr}
  {x z : ℕ → HMat ℕ → C.Arr} {Y : HMat ℕ → C.Ob}
  {T : Tower} {P : HMat ℕ → Prop} {m : MarkMap T C}

/-- A resolution which is eventually isomorphic, stabilizing a system. -/
structure Stable (W : WallRep C J) (D : WallDom) (r : Wall J)
    (V : WallRep C J) (x : ℕ → HMat ℕ → C.Arr) : Prop extends Resolution W D r V x where
  iso {A : HMat ℕ} : D.Valid A → ∀ᶠ n in atTop, (x n A).Iso

theorem exists_stable
    (dc : D.Closed) (hr : D.Step r) (l : W.Laws D)
    (late : ∀ ⦃A⦄, D.Valid A → ∀ᶠ n in atTop, (W.d r (stage r A n)).Iso) :
    ∃ V x, Stable W D r V x := by
  have : Nonempty C.Arr := ⟨(0 : C.Ob).id⟩
  have : Nonempty C.Ob := ⟨0⟩
  choose! Y y c i using fun (A) (hA : D.Valid A) =>
    Cocone.build_eventually (d_on dc hr l.typed hA) (late hA)
  let x := fun n A => y A n
  have h : Cones W D r Y x := ⟨fun hA => c _ hA⟩
  have epi (A) (hA : D.Valid A) : ∀ᶠ n in atTop, (x n A).Epi :=
    (i A hA).mono fun _ e => e.epi
  choose! d td cd using fun (p A) (hA : D.Valid A) (hp : D.Step p) =>
    h.descend dc hr (l.dHom hp) hA (dc.step hA hp) (epi A hA)
      ((i A hA).mono fun n e => by simp [x, e.mono.ker])
  exact ⟨⟨Y,d⟩, x, {
    toCones := h
    typed := ⟨fun a => td _ _ a⟩
    comm := fun a => cd _ _ a
    dc := dc
    hr := hr
    epi := fun a => epi _ a
    iso := fun a => i _ a
  }⟩

namespace Stable

variable (h : Stable W D r V x)
include h

theorem mono (t : W.Typed D) (m : ∀ ⦃A⦄, D.Valid A → (W.d r A).Mono)
    (hA : D.Valid A) (n : ℕ) : (x n A).Mono :=
  (h.cone hA).mono (d_on h.dc h.hr t hA)
    (fun n => m (h.valid hA n)) ((h.iso hA).mono fun _ i => i.mono) n

theorem iso_step (t : W.Typed D) (hp : D.Step p) (hA : D.Valid A)
    (late : ∀ᶠ n in atTop, (W.d p (stage r A n)).Iso) :
    (V.d p A).Iso := by
  apply h.iso_of_kernel t hp hA
  filter_upwards [late, h.iso hA, h.iso (h.dc.step hA hp)] with n e ia ib
  exact ⟨e, by simp [ia.mono.ker, ib.mono.ker]⟩

theorem inverts : V.Inverts D r := by
  intro A hA
  have b := h.dc.step hA h.hr
  obtain ⟨n,i,j⟩ :=
    ((h.iso b).and ((tendsto_add_atTop_nat 1).eventually (h.iso hA))).exists
  change (x (n+1) A).Iso at j
  have := h.typed.on hA h.hr
  have := h.on hA (n+1)
  rw [← h.raise hA] at i
  have u := i.comp j.inv (by wt)
  rwₒ [comp_assoc, j.comp_inv, comp_id] at u
  exact u

private theorem initial_iso (hA : D.Valid A) (n : ℕ) (i : (x n A).Iso) :
    (x 0 (stage r A n)).Iso := by
  induction n generalizing A with
  | zero => simpa
  | succ n ih =>
    rw [stage_succ, ← stage_add]
    apply ih (h.dc.step hA h.hr)
    have := h.typed.on hA h.hr
    have := h.on hA (n+1)
    rw [← h.raise hA]
    exact (h.inverts hA).comp i (by wt)

theorem stabilize : W.Stabilize D r V (x 0) where
  toHom := h.initial
  inverts := h.inverts
  iso hA := (h.iso hA).mono fun n i => by rw [add_comm]; exact h.initial_iso hA n i

theorem marker [T.BasicLaws] (pc : D.MarkClosed P) (ml : W.MarkLaws D P m) :
    ∃ m', V.MarkLaws D P m' ∧ m.Intertwine D P m' (x 0) ∧
      (W.MarkCover D P m → V.MarkCover D P m') ∧
      (∀ [C.Linear KB], W.MarkLinear D m → V.MarkLinear D m') := by
  apply h.toResolution.mark pc ml
  intro A H s hA _ _
  filter_upwards [h.iso hA] with n i
  simp [i.mono.ker]

variable {ℓ : C.LocLen}

theorem isLocal (loc : W.IsLocal D ℓ) : V.IsLocal D ℓ := by
  intro A hA
  obtain ⟨n,e⟩ := (h.epi hA).exists
  rw [← (h.on hA n).2]
  exact ℓ.local_of_epi e ((h.on hA n).1.symm ▸ loc (h.valid hA n))

theorem len (loc : W.IsLocal D ℓ) (hA : D.Valid A) {s : ℝ}
    (late : ∀ᶠ n in atTop, ℓ.obj (W.X (stage r A n)) = s) :
    ℓ.obj (V.X A) = s := by
  obtain ⟨n,i,e⟩ := ((h.iso hA).and late).exists
  have l := ℓ.obj_of_iso i ((h.on hA n).1.symm ▸ loc (h.valid hA n))
  rw [(h.on hA n).1, (h.on hA n).2, e] at l
  exact l.symm

end Stable

variable {ℓ : C.LocLen} [ℓ.Strict]

/-- Criterion for a letter to stabilize along the given sequence. -/
theorem late_iso
    (dc : D.Closed) (hr : D.Step r) (loc : W.IsLocal D ℓ) (t : W.Typed D)
    (hp : D.Step p) (mono : ∀ ⦃A⦄, D.Valid A → (W.d p A).Mono)
    (hA : D.Valid A)
    (late : ∀ᶠ n in atTop,
      ℓ.obj (W.X (stage r A n)) = ℓ.obj (W.X (stage r (A+p.wt) n))) :
    ∀ᶠ n in atTop, (W.d p (stage r A n)).Iso := by
  filter_upwards [late] with n e
  rw [stage_add] at e
  have a := valid dc hr hA n
  exact ⟨mono a, ℓ.epi_of_le ((t.on a hp).2.symm ▸ loc (dc.step a hp))
    (by rw [ℓ.arr_of_mono (mono a) ((t.on a hp).1.symm ▸ loc a),
      (t.on a hp).1, (t.on a hp).2, e])⟩

theorem exists_of_len
    (dc : D.Closed) (hr : D.Step r) (loc : W.IsLocal D ℓ) (l : W.Laws D)
    (mono : ∀ ⦃A⦄, D.Valid A → (W.d r A).Mono)
    (late : ∀ ⦃A⦄, D.Valid A → ∃ s, ∀ᶠ n in atTop, ℓ.obj (W.X (stage r A n)) = s) :
    ∃ V x, Stable W D r V x := by
  apply exists_stable dc hr l
  intro A hA
  apply late_iso dc hr loc l.typed hr mono hA
  obtain ⟨s,e⟩ := late hA
  filter_upwards [e, (tendsto_add_atTop_nat 1).eventually e] with n en en'
  rw [en, stage_add, ← stage_succ, en']

end Stab
end OAI.NumberTheory.BSD.RADCOM.WallRep
