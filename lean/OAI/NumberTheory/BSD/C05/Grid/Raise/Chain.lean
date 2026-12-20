module

public import OAI.NumberTheory.BSD.C05.Grid.Raise.Shadow
public import OAI.NumberTheory.BSD.C05.Grid.Raise.OldPad
public import OAI.NumberTheory.BSD.C05.Grid.Calls.API
import OAI.NumberTheory.BSD.C05.Grid.Raise.Join
import OAI.NumberTheory.BSD.C05.Grid.Pad.Ops

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C05

open ShaFiniteness Stage Paints Raise

variable {M : MarkAlg} {A B : Env} {κ : Bool → Type} [∀ c, Fintype (κ c)]
    {n : ℕ} {b α β : Type} [Finite b] [Finite α] [Finite β]

private lemma filtered {Q : Shape} {C : Stage} {D : Rep Q C}
    (U : Fin (n+1) → D.Cut) (mon : Monotone U)
    (first : U 0 = ⊥) (last : U (Fin.last n) = ⊤) :
    D.LexFiltered (fun k : Fin n => (U k.castSucc).interval (U k.succ)) := by
  refine ⟨fun k => (U k).sub, fun i => ?_, ?_, fun k => ?_⟩
  · simp only [first]
    exact ⟨fun x y => Subtype.ext
      ((Obj.Cut.mem_bot.mp x.2).trans (Obj.Cut.mem_bot.mp y.2).symm)⟩
  · simp only [last]
    refine ⟨Rep.Hom.iso (⊤ : D.Cut).incl (fun i =>
      ⟨Rep.Cut.incl_injective _ i, fun x => ⟨⟨x, Obj.Cut.mem_top⟩, rfl⟩⟩)⟩
  · exact ⟨_, _, (Rep.Cut.short_cls (Fin.monotone_iff_le_succ.mp mon k)).lexact⟩

namespace Setting.Art

open Calls

section
variable {C : Stage} [C.Tensor] {G : Term.Ground M C} {S : Setting G κ}

@[expose] public section

/-- Lane capacities at lane shift; step calls and masses for a chain of PP cuts. -/
@[implicit_reducible] def profile (a : S.Art) (b : Type) [Finite b]
    (U : Fin (n+1) → S.Cut) (Z : DCols κ (DPair α β)) :
    Profile κ b α β S.Lane n where
  Z := Z
  lane i t f W := S.w i * f.cap (W + (Z.pad (t.left b α β)).gram (S.g i))
  mass k := a.r 0 (U k.succ) - a.r 0 (U k.castSucc)
  call k c q v := a.canvas.call (U k.castSucc) (U k.succ) ((Paint.pair κ).probe c q) (-v)

end

section

variable {ι : Bool → Type} [∀ c, Finite (ι c)]

private lemma filtered_cut (U : Fin (n+1) → S.Cut) (mon : Monotone U)
    (first : U 0 = ⊥) (last : U (Fin.last n) = ⊤)
    (s : S.Lot) (h : ∀ k, (U k).Here s) (Z : DCols κ ι) :
    (Rep.pi (fun i => s.diag Z ((S.bead_good i).mono s.base_le))).LexFiltered
      (fun k : Fin n => (s.cut Z (h k.castSucc)).interval (s.cut Z (h k.succ))) := by
  refine filtered (D := s.diag Z (S.carrier_good.mono s.base_le))
    (fun k => s.cut Z (h k)) (fun k l hle x => mon hle _) ?_ ?_
  · exact Rep.Cut.ext_app fun x =>
      congrArg (fun u : S.Cut => u.val (s.ap Z x)) first
  · exact Rep.Cut.ext_app fun x =>
      congrArg (fun u : S.Cut => u.val (s.ap Z x)) last

private lemma bead_vol (a : S.Art)
    (s : S.Lot) (hs : s.μ = 1) (i : S.Lane) (Z : DCols κ ι) (f W) :
    ((s.diag Z ((S.bead_good i).mono s.base_le)).cell f W).vol =
      S.w i * f.val.cap (W + Z.gram (S.g i)) := by
  have h := a.ap_bead s Z ⟨f, W⟩ i
  rw [hs, one_mul] at h
  exact h

end

section

variable {Y : Pad b C} (hp : HasOldPad G Y) (s : S.Lot) (Z : DCols κ (DPair α β))
include hp

private lemma lane_fam (i : S.Lane) :
    ∃ X : FFam M α β Y, ∀ t, X.tier t =
      s.diag (Z.pad (t.left b α β)) ((S.bead_good i).mono s.base_le) :=
  ⟨s.padFamily Z (hp _ _ _).some _, fun _ => rfl⟩

private lemma step_fam [C.TensorFlat] (l r : S.Cut) (hl : l.Here s) (hr : r.Here s) :
    ∃ X : FFam M α β Y, ∀ t, X.tier t =
      (s.cut (Z.pad (t.left b α β)) hl).interval (s.cut (Z.pad (t.left b α β)) hr) := by
  obtain ⟨p⟩ := hp s.ax α β
  exact ⟨(s.padCut Z p hl).interval (s.padCut Z p hr), fun _ => rfl⟩

end

private lemma shadow_profile {ι : Type} [Finite ι] (a : S.Art)
    (σ : Shadow a.canvas (fun c => c) ι) :
    a.profile b σ.chain (σ.profile b).Z = σ.profile b := by
  unfold profile Shadow.profile
  rw [Profile.mk.injEq]
  refine ⟨rfl, ?_, rfl, rfl⟩
  funext i t f W
  rw [← σ.pad_gram i t]
  rfl

end

public section
variable [Calls.API] {G : DSys M A.C A.scalars} {S : Setting G.d κ} (a : S.Art) {Y : Pad b A.C}

/-- Realize any finite chain of PP cuts, in the given ultralimit environment. -/
theorem realize_chain [Nonempty α] [Nonempty β] (hp : HasOldPad G.d Y) (e : A.Ext B u)
    (U : Fin (n+1) → S.Cut) (mon : Monotone U)
    (first : U 0 = ⊥) (last : U (Fin.last n) = ⊤)
    (Z : DCols κ (DPair α β)) :
    Nonempty (Realization M B (Y.post e.F) (a.profile b U Z)) := by
  obtain ⟨s, hU⟩ := Cut.exists_here_set (Set.finite_range U)
  have h (k) := hU (U k) ⟨_, rfl⟩
  have h' (j k) := (h k).ge (le_stage s j)
  choose lane hl using fun i j => lane_fam hp (stage s j) Z i
  choose step hs using fun (k : Fin n) j => step_fam hp (stage s j) Z _ _
    (h' j k.castSucc) (h' j k.succ)
  let D : Cohort M A Y u (a.profile b U Z) := {
    lane := lane
    lane_reg i j t := by
      rw [hl]
      exact Calls.API.reg G ..
    lane_vol i j t f W := by
      rw [hl]
      exact a.bead_vol _ (stage_mult s j) ..
    step := step
    step_data k t _ := by
      simp only [hs]
      exact Calls.API.realize G S a s (h k.castSucc) (h k.succ)
        (Fin.monotone_iff_le_succ.mp mon k) _
    filtered j t := by
      simp only [hl, hs]
      exact filtered_cut U mon first last (stage s j) (h' j) _
  }
  exact D.realize e u_snd

theorem realize_shadow {ι : Type} [Finite ι] [Nonempty ι]
    (hp : HasOldPad G.d Y) (e : A.Ext B u)
    (σ : Shadow a.canvas (fun c => c) ι) :
    Nonempty (Realization M B (Y.post e.F) (σ.profile b)) := by
  rw [← a.shadow_profile σ]
  exact a.realize_chain hp e σ.chain σ.mono σ.first σ.last _

end
end Setting.Art
end OAI.NumberTheory.BSD.C05
