module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Patent
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Warrant.Shear
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Warrant.Packet
import OAI.NumberTheory.Langlands.PlacesRational
import OAI.NumberTheory.Langlands.FinPlace.Relative

/-!
# Celluloid shear

The film law takes bases whose rows admit individual Lines credentials.
Here, following the MS short pulses argument in spirit, we enlarge with
a conjugate block to obtain a shear. We only plan for a finite set of
places at once, so a scalar can be chosen to clear denominators after
transport by all conjugates while remaining a unit at the desired places.
The shear rows get Lines (the auxiliary columns distinguish their conjugates
since the places are unramified). To recover the matrix paths on the X lanes
as a block, the auxiliary block gets powers as deep as needed. Thus when
the shear clears to block-diagonal it stays integral even conjugated by
the powers. This supplies a literal splitting up to SubAt equivalence.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Warrant

open Pulse LatticeModifications Fr Digit FieldSetup

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {P : PlaceTower} {E : GField} {p : Nat.Primes} {v : AbovePrime E p}
  (l : P.Lens E v)
  (F : Celluloid ι E) (Λ : Period (ι ⊕ κ))
  (f : GL ι E → Layer ι κ E)

private def X : Packet ι E := ⟨F.C,F.power⟩

private def deep (a : ι → ℕ) : κ → ℕ :=
  fun _ => Finset.univ.sup a

private def Y : Packet κ E := ⟨fun _ => 1,fun u => deep (F.power u)⟩

private def Z : Packet (ι ⊕ κ) E :=
  ⟨fun u => (f (F.C u)).D, ((X F).sum (Y F)).power⟩

private def film : FilmStrip (ι ⊕ κ) E :=
  ⟨Λ,F.lo,F.hi,fun u => (f (F.C u)).lines,(Z F f).C,(Z F f).power⟩

variable {F Λ f}


private lemma valid (h : F.Valid)
    (valid : ∀ u ∈ F.strip, (f (F.C u)).Valid (F.C u)) : (film F Λ f).Valid := {
  lines_step := h.C_step.map (fun C => (f C).lines)
  C_step := h.C_step.map (fun C => (f C).D)
  power_step := h.power_step.map (fun a => Sum.elim a (deep a))
  row u hu := (valid u hu).row
}

omit [Fintype κ] in
private lemma spare {A : Matrix (ι ⊕ κ) (ι ⊕ κ) E} (r : Rear A) (a : ι → ℕ)
    (i j : ι ⊕ κ) (h : A i j ≠ 0) :
    Sum.elim a (deep a) i ≤ Sum.elim a (deep a) j := by
  cases j with
  | inl j =>
    by_cases e : i = Sum.inl j
    · rw [e]
    · exact (h (r i j e)).elim
  | inr k =>
    cases i with
    | inl i => exact Finset.le_sup (f := a) (Finset.mem_univ i)
    | inr _ => exact le_rfl

set_option backward.isDefEq.respectTransparency.types false in
private lemma admits (h : F.Valid)
    (valid : ∀ u ∈ F.strip, (f (F.C u)).Valid (F.C u))
    (e : F.Eye P) (center : e.Centered Λ)
    (good : ∀ u ∈ F.strip, (f (F.C u)).Good e.v.val) :
    e.Admits (film F Λ f) := by

  have cx : F.path e.l = Packet.path e.l (X F) F.lo F.hi := by
    have fx (u) : F.frame e.l u = Packet.frame e.l (X F) F.lo F.hi u := by
      unfold Celluloid.frame Celluloid.strip Packet.frame
      split <;> rfl
    funext u
    simp only [Celluloid.path, Packet.path, fx]
  have cz : (film F Λ f).path e.l = Packet.path e.l (Z F f) F.lo F.hi := by
    have fz (u) : (film F Λ f).frame e.l u = Packet.frame e.l (Z F f) F.lo F.hi u := by
      dsimp only [FilmStrip.frame, FilmStrip.strip, film, Packet.frame]
      split <;> rfl
    funext u
    dsimp only [FilmStrip.path, Packet.path]
    rw [fz]; rfl
  refine ⟨?_,?_, Packet.path e.l (Y F) F.lo F.hi, ?_, ?_⟩
  · rw [cx]
    exact Packet.inside e.l (X F) F.lo F.hi h.C_step h.power_step
      (fun u hu => (same_iff ..).mp (e.good.C u hu)) e.good.lat
  · refine ⟨e.good.unram,center,e.good.span,fun u hu => (same_iff ..).mpr (good u hu).D, ?_⟩
    exact fun u hu i => (same_iff ..).mpr ((good u hu).lines i)
  · exact Packet.inside _ _ _ _ (.const _) (h.power_step.map deep)
      (fun _ _ => Sound.one _) rfl
  intro u d
  let A := (X F).sum (Y (κ := κ) F)
  let run := fun B : Packet (ι ⊕ κ) E => Packet.path e.l B F.lo F.hi u
  have fac : ∀ t ∈ F.strip, (Z F f).C t = (f (F.C t)).G * A.C t :=
    fun t ht => Units.ext (valid t ht).factor
  have sum : run A = blockGL (F.path e.l u) (Packet.path e.l (Y F) F.lo F.hi u) :=
    by rw [cx]; exact Packet.path_sum e.l (X F) F.lo F.hi _ u
  dsimp only
  rw [← sum, cz]
  change SubAt d (run (Z F f)) (run A) ∧ SubAt d (run A) (run (Z F f))
  constructor
  · refine Packet.path_le _ _ _ _ _ (fun t ht d => ?_) u d
    exact through e.l (show A.C t = (f (F.C t)).G⁻¹ * (Z F f).C t by
      rw [fac t ht, inv_mul_cancel_left]) (good t ht).G.inv _ (spare (valid t ht).back _) d
  · exact Packet.path_le _ _ _ _ _ (fun t ht d =>
      through e.l (fac t ht) (good t ht).G _ (spare (valid t ht).direct _) d) u d

private lemma unram (e : F.Eye P) : e.v.val.absRamIdx = 1 := by
  rw [← FinPlace.absRamIdx_mul (K := ℚ) rfl, FinPlace.absRamIdx_rat, one_mul, e.good.unram]

public theorem patent : Pulse.Patent where
  develop := by
    classical
    intro ι _ _ E P F h e e'
    let := Fintype.ofFinite Gal(E/ℚ)
    refine ⟨Gal(E/ℚ), inferInstance, inferInstance, fun Λ center center' => ?_⟩
    let V : Finset (FinPlace E) := {e.v.val, e'.v.val}
    have ue : ∀ v ∈ V, v.absRamIdx = 1 := by
      simpa [V] using And.intro (unram e) (unram e')
    obtain ⟨f,hf⟩ := factory ι ⟨e.v.val, by simp [V]⟩ ue
    have sound : ∀ u ∈ F.strip, ∀ v ∈ V, Sound v (F.C u) := by
      intro u hu
      simpa [V] using And.intro ((same_iff ..).mp (e.good.C u hu))
        ((same_iff ..).mp (e'.good.C u hu))
    have hv := fun u hu => (hf _ (sound u hu)).1
    refine ⟨film F Λ f,rfl,valid h hv,admits h hv e center ?_, admits h hv e' center' ?_⟩
    all_goals exact fun u hu => (hf _ (sound u hu)).2 _ (by simp [V])

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Warrant
