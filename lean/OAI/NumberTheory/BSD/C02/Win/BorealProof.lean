module
public import OAI.NumberTheory.BSD.C02.Win.Boreal
public import OAI.NumberTheory.BSD.C02.Win.Laws
import OAI.NumberTheory.BSD.C02.Win.Moves

/-!
# Stability of windows through Gaussian construction

Inheritance through mobile spectators (Dup), transverse spaces (Tra),
decoration of registers, assembly with Moves.
-/

noncomputable section
open OAI.NumberTheory.HeckeWeil G

/-! ### Dup -/

namespace OAI.NumberTheory.BSD.C02.Win

namespace Mobile
open Dup Filter Web

variable {F : Frame} [Copies F] {W : Web F} {A T : F}

/-- Change parenthesization of inner payload. -/
abbrev payloadGate (I J : Slots) (A T : F) :=
  F.id (F.copy I) ⊠ᵍ F.assoc (F.copy J) A T

lemma split_fuse (I J : Slots)
    {x : W (F.copy I ▣ (F.copy J ▣ A) ▣ T)}
    {z : web W (F.copy I ▣ F.copy J ▣ A)} (h : SplitRep x z) :
    SplitRep (fuse I J (A ▣ T) ▷ᵍ payloadGate I J A T ▷ᵍ x)
      (fuse I J A ▷ᵍ z) := by
  constructor
  convert h.rep.act (fuse I J A) using 1
  unfold fuse payloadGate
  route_via

lemma split_unfuse (I J : Slots)
    {x : W (F.copy I ▣ (F.copy J ▣ A) ▣ T)}
    {z : web W (F.copy (I.prod J) ▣ A)}
    (h : SplitRep (fuse I J (A ▣ T) ▷ᵍ payloadGate I J A T ▷ᵍ x) z) :
    SplitRep x ((fuse I J A)⁻¹ᵍ ▷ᵍ z) := by
  constructor
  convert h.rep.act (fuse I J A)⁻¹ᵍ using 1
  unfold fuse payloadGate
  route_via

variable [Lat W] [Blocks W]

lemma payload_stack (I J : Slots) (x : I → W (F.copy J ▣ A ▣ T)) :
    payloadGate I J A T ▷ᵍ stack I (fun i => (F.assoc ..)⁻¹ᵍ ▷ᵍ x i) = stack I x := by
  simp [payloadGate, payload]

lemma reflect_stack (I : Slots) {z : web W (F.copy I ▣ A)}
    {u : ∀ T : F, I → W (A ▣ T)}
    (h : ∀ᶠ T in atTop, SplitRep (stack I (u T)) z) (i : I) :
    ∃ y : web W A, ∀ᶠ T in atTop, Rep (u T i) y := by
  obtain ⟨N,e⟩ := eventually_atTop.mp h
  refine ⟨Dup.read (fun T => u T i), ?_⟩
  filter_upwards [eventually_ge_atTop N] with T hT
  apply rep_read (f := fun U => u U i)
  intro U p
  have eq := (e T hT).run p
  rw [Pad.run_stack] at eq
  have hz := (e U (hT.trans (show T ≤ U from ⟨p⟩))).rep
  rw [← irreducible_rep hz hz.view, act_inv] at eq
  exact (stack_eq_iff ..).mp eq i

variable [Rich F]

def mobileLat (W : Web F) [Lat W] [Blocks W] (A : F) :
    LatTransfer (web W A) (fun T => W (A ▣ T)) where
  lim u x := ∀ᶠ T in atTop, Rep (u T) x
  lift x := ⟨_, ev x⟩
  unique h k := by
    obtain ⟨_,a,b⟩ := (h.and k).exists
    exact a.eq b rfl
  inf h k := (h.and k).mono fun _ p => p.1.inf p.2
  sup h k := (h.and k).mono fun _ p => p.1.sup p.2

def mobileTransfer (W : Web F) [Lat W] [Blocks W] (A : F) :
    WindowTransfer (web W) (fun _ : F => W) A (fun T => A ▣ T) where
  t := mobileLat W A
  c I := {
    lim u x := ∀ᶠ T in atTop, SplitRep (u T) x
    lift x := ⟨_,(ev x).mono fun _ h => h.split⟩
    unique h k := by
      obtain ⟨_,a,b⟩ := (h.and k).exists
      exact a.eq b rfl
    inf h k := (h.and k).mono fun _ p => p.1.inf p.2
    sup h k := (h.and k).mono fun _ p => p.1.sup p.2
  }
  lim_mix I g _ _ h := h.mono fun _ a => a.mix I g
  lim_perm I J e _ _ h := h.mono fun _ a => by
    simpa only [Frame.par_id] using a.act (F.perm I J e) (F.id A)
  lim_stack I _ _ h := (eventually_all.mpr h).mono fun _ a => st I a
  stack_reflect I _ _ h := reflect_stack I h
  lim_block I J _ _ h := (eventually_all.mpr h).mono fun _ a => by
    have e := split_fuse I J (st I fun i => (a i).rep)
    rw [payload_stack] at e
    exact e
  block_reflect I J u z h i := by
    obtain ⟨y,k⟩ := reflect_stack I (u := fun T i => (F.assoc ..)⁻¹ᵍ ▷ᵍ u T i)
      (z := (fuse I J A)⁻¹ᵍ ▷ᵍ z)
      (h.mono fun T a => split_unfuse I J (by rw [payload_stack]; exact a)) i
    exact ⟨y,k.mono fun _ a => ⟨a⟩⟩


end Mobile

theorem windows_dup [Box.HSP] {F : Frame} [Copies F] [Dup.Rich F]
    (W : Web F) [Lat W] [Blocks W] [Windows W] : Windows (Dup.web W) where
  axis {A} := (Mobile.mobileTransfer W A).axis
  rep {A} _ _ h := ((Mobile.mobileTransfer W A).linear h).rep
  mix_fuse {A} I J g z := by
    obtain ⟨T,x,h⟩ := Dup.one z
    refine (Mobile.split_fuse I J (h.split.mix I g)).eq
      ((Mobile.split_fuse I J h.split).mix _ _) ?_
    rw [← Windows.mix_fuse, Mobile.payloadGate, Blocks.mix_act]

end OAI.NumberTheory.BSD.C02.Win

/-! ### Tra -/

namespace OAI.NumberTheory.BSD.C02.Win

open AR Tra

variable {F : Frame} [Copies F] {W : Web F} [Lat W] [Blocks W]
variable (H : Horizon W) [H.CopyZero]

lemma reflect_tra_stack {A : F} (I : Slots)
    {u : ℝ → I → W A} {z : H.web (F.copy I ▣ A)}
    (h : Lim (fun i => stack I (u i)) z) (j : I) :
    ∃ y : H.web A, Lim (fun i => u i j) y := by
  apply Good.lim
  intro ε he
  let n : ℝ := Fintype.card I
  have hn : 0 < n := by unfold n; exact_mod_cast Fintype.card_pos (α := I)
  have hp := Real.sqrt_pos.mpr hn
  filter_upwards [h.good _ (div_pos he hp)] with s hs t ht
  specialize hs t ht
  rw [← stack_flow I (H.D_stack I A)] at hs
  refine lt_of_le_of_lt ?_ ((lt_div_iff₀ hp).mp hs)
  apply le_of_sq_le_sq _ (mul_nonneg dist_nonneg hp.le)
  rw [mul_pow, Real.sq_sqrt hn.le, mul_comm]
  exact coord_dist_sq_le I j (fun i => flow (H.D A) (u s i) (t-s)) (u t)

def traTransfer : WebTransfer H.web (fun _ : ℝ => W) where
  t _ := {
    lim := Lim
    lift x := ⟨_,x.lim_rep⟩
    unique := Lim.unique
    inf := Lim.inf
    sup := Lim.sup
  }
  lim_act g _ _ h := Lim.gact H h g
  lim_mix I g _ _ h := Lim.gmix H I g h
  lim_stack I _ _ h := H.lim_stack I h
  stack_reflect := reflect_tra_stack H

theorem windows_tra [Box.HSP] [Windows W] : Windows H.web :=
  (traTransfer H).windows

end OAI.NumberTheory.BSD.C02.Win

/-! ### Decor -/

namespace OAI.NumberTheory.BSD.C02.Win

theorem windows_decor {F : Frame} [Copies F] (W : Web F)
    [Lat W] [Blocks W] [Windows W] (D : Decor F) : Windows (W.decor D) where
  axis {A} := Windows.axis (W := W) (A := A.1)
  rep {A} := Windows.rep (W := W) (A := A.1)
  mix_fuse {A} := Windows.mix_fuse (W := W) (A := A.1)

theorem windowed_decor {P : Type} {ν : P → ℝ} (S : Bare ν) [Windowed S]
    (D : Decor S.F) : Windowed (S.decor D) where
  generic := windows_decor S.X D
  loc v := windows_decor (S.Y v) D

end OAI.NumberTheory.BSD.C02.Win

/-! ### BorealProof -/

namespace OAI.NumberTheory.BSD.C02.Win
open HeckeWeil G AR

variable [Box.HSP]

private lemma windowed_focus {P : Type} {ν : P → ℝ} {S : Stage ν}
    [TransverseAPI.{1}] [Windowed S.toBare]
    (f : Focus S) (hd : S.Trimmed) :
    Windowed (f.bare hd) where
  generic := windows_tra f.gx
  loc v := windows_tra (f.ly v)

public theorem boreal : WindowBoreal where
  stable := {
    trim := fun {_} _ => windowed_trim
    scale := fun {_ S c} _ _ => windowed_scaled S.toBare c
    ultra := fun {_ _} U {_ S} _ => windowed_ultra_bare U (fun i => (S i).toBare)
    dup := fun {S _} _ => {
      generic := windows_dup S.X
      loc v := windows_dup (S.Y v)
    }
    rebase := fun {_ _ S} _ hd =>
      letI : Windowed S.pinned.toBare := windowed_decor S.toBare S.pins
      windowed_focus S.universal hd.pinned
  }

end OAI.NumberTheory.BSD.C02.Win
