module

public import OAI.NumberTheory.BSD.C14.Advance
public import OAI.NumberTheory.BSD.C14.Second.Spec
public import OAI.NumberTheory.BSD.C14.Detect.Spec
public import OAI.NumberTheory.BSD.C14.Many.Spec
public import OAI.NumberTheory.BSD.C14.Signed.Spec
public import OAI.NumberTheory.BSD.C14.Signed.Available
public import OAI.NumberTheory.BSD.C14.Separate.Spec
public import OAI.NumberTheory.BSD.C14.Register.Gap
public import OAI.NumberTheory.BSD.C14.Cost.Link
public import OAI.NumberTheory.BSD.C13.Change.Tab
public import OAI.NumberTheory.BSD.C04.LocalEval.Defs
import OAI.NumberTheory.BSD.C14.Sectors
import OAI.NumberTheory.BSD.C14.Unary

namespace OAI.NumberTheory.BSD.C14
open ShaFiniteness Filter HeckeWeil.AR
open scoped HeckeWeil.AR.DualLen

private theorem exists_frame {A : AC} [A.Tensor] {w : Word A} (F : Frames w)
    (B : A.Bundle) (h : B.Neutral) (k : 0 < B.rank) :
    ∃ Z, Nonempty (F.Frame B Z) ∧ ∀ I, Disjoint (bits I) Z :=
  ⟨_, ⟨F.slot ⟨B,h,k⟩ 0⟩, by simp⟩

private theorem exists_probe (a : Sizes) (I : Finset ℕ) :
    ∃ b : Reg (Fin a.m), Disjoint b.bits I := by
  obtain ⟨n, hn⟩ := a.pow_two
  exact Reg.exists_disjoint ((Nat.card_fin _).trans hn) I

variable [_root_.OAI.NumberTheory.BSD.AC.BarePlace.EvalGap]
  [_root_.OAI.NumberTheory.BSD.C13.TabAPI] [_root_.OAI.NumberTheory.BSD.C14.Frames.Gap]
  [_root_.OAI.NumberTheory.BSD.C14.LiftTheorem] [_root_.OAI.NumberTheory.BSD.C14.Gauge.Theorem]
  [_root_.OAI.NumberTheory.BSD.C14.Separate.Theorem]
  [_root_.OAI.NumberTheory.BSD.C14.Many.Theorem] [_root_.OAI.NumberTheory.BSD.C14.Signed.Theorem]
  [_root_.OAI.NumberTheory.BSD.C14.Detect.Theorem]

private theorem returns {X : Case} {S : ArithSys} (M : Mixed.Bank X S)
    (tests : S.Tests) (C : ℝ) (hC : 0 < C) (supply : C13.Supply M C)
    (p : Nat.Primes) (hp : X.E.Good p) (R₀ : ℝ) :
    ∃ R W, 0 < R ∧ R₀ ≤ R ∧ 1 ≤ W ∧
      ∀ i, ∃ c : ℤ, R ≤ |(c : ℝ)| ∧ Return M p R W i c := by
  obtain ⟨a, hsep⟩ := Separate.Theorem.obtain_separator S X.E
  obtain ⟨W,hdet,hW⟩ := ((Detect.Theorem.detect M p a).and (eventually_ge_atTop 1)).exists
  have wp : 0 < (W : ℝ) := Rat.cast_pos.mpr (one_pos.trans_le hW)
  obtain ⟨u,sep,detect,many,large,big⟩ := (hsep.and (hdet.and
    ((Many.Theorem.simultaneous M C hC supply p hp).and
      ((Param.tendsto_L.eventually_ge_atTop a.m).and
        (Param.tendsto_T.eventually_ge_atTop (R₀ * W)))))).exists
  let R := u.T / W
  obtain ⟨w,hw⟩ := Gauge.Theorem.available tests.binary
  obtain ⟨F⟩ := Frames.Gap.frames w
  obtain ⟨G⟩ := hw F
  obtain ⟨s,hs⟩ := sep w F G
  obtain ⟨q,hq⟩ := LiftTheorem.exists_lifted F _ (S.n_place p) _ u.T_pos
  obtain ⟨probe,dprobe⟩ := exists_probe a s.I
  refine ⟨R, W, div_pos u.T_pos wp, (le_div_iff₀ wp).mpr big, hW, fun i => ?_⟩
  obtain ⟨r, rfl, hr⟩ := Row.exists_spaced X u i R
  obtain ⟨b, tab, good, span⟩ := r.sectors M
  obtain ⟨Z, ⟨f⟩, dz⟩ := exists_frame F _ (r.neutral_Z M) (r.rank_pos_Z M)
  obtain ⟨scale,nn,bd,sim⟩ :=
    many r f b hs.cheap hs.many (dz _) tab good (span p hp) hq
  obtain ⟨e,he,price⟩ := Signed.Theorem.signed s Z q (f.sendBlocks b) scale G probe
    sim nn bd hs.absorbs hq.sound
    (hq.sector f b _ (span p hp _ u.T_pos) (fun _ => rfl))
    (dz _) a.eight_le_m large dprobe (dz _)
  obtain ⟨c,hc,far⟩ := hr e he a.M a.M_pos
  refine ⟨c, far, ?_⟩
  rw [hc]
  exact detect r b f probe e tab (span p hp _ u.T_pos) hq hs.cheap hs.detects
    (hs.small.copy (M.vp_copies _ _ a.f_pos _ _))
    dprobe.symm (dz _).symm he price

public theorem advance [Second.Theorem] : Advance where
  step X := by
    rintro ⟨S,M,C,tests,hC,supply⟩
    obtain ⟨T,comp⟩ := Second.Theorem.step M hC supply
    obtain ⟨p,hp⟩ : ∃ p, X.E.Good p := Eventually.exists (goodPrimes_cofinite X.E)
    refine ⟨S,M, fun R₀ => ?_⟩
    obtain ⟨R,W,pos,hR,hW,h⟩ := returns M tests C hC supply p hp (max T R₀)
    obtain ⟨gt,gr⟩ := max_le_iff.mp hR
    refine ⟨p,R,W,hp,pos,gr,hW, fun i => ?_⟩
    obtain ⟨c,hc,ret⟩ := h i
    exact ⟨c,hc,ret,comp R gt p hp _ _⟩

end OAI.NumberTheory.BSD.C14
