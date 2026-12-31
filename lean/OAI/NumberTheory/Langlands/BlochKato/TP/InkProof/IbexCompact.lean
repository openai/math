module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Budget.Gauge
public import OAI.NumberTheory.Langlands.BlochKato.TP.Epoch
import OAI.NumberTheory.Langlands.BlochKato.TP.Palette
import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Stone
import OAI.NumberTheory.Langlands.BlochKato.TP.Budget.GaugeLemmas
import OAI.NumberTheory.Langlands.BlochKato.TP.Spectrum.Algebra
import OAI.NumberTheory.Langlands.BlochKato.TP.MeasuredOps

/-!
# Both low-radius sets are compact

Here and in IbexScalar and IbexEll, we state estimates on the whole pulse space,
rather than on the boxes as modules.
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.InkProof

set_option autoImplicit false
open Budget ED Cap

variable {R U : Type} [CommRing R] [AddCommGroup U] [Lattice U] [Module ℝ U]
variable [IsOrderedAddMonoid U] [PosSMulMono ℝ U]
variable {B : Budget R U} (E : Point) [Module E.R R]
variable [B.toSpectrum.Resonates E] [B.FiniteLength E]
variable {m : ℕ} [NeZero m] {r : ℝ}

private theorem compact_ear (hc : B.Closed) (a : U) :
    E.Compact (B.ear a : Set B.Trunc) := by
  have h := B.stone E
  change E.Compact {x | x ∈ B.ear a}
  simpa only [Set.preimage, SetLike.mem_coe, ← mem_ear hc] using
    (B.stone_trunc E h).preimage h (B.equiv_val E)
      (B.family_compact E .unit (fun r => r • a))

theorem compact_bounded (hc : B.Closed) (a : U) (hr : 0 ≤ r) :
    E.Compact {x : Pulse B (ZMod m) | B.Bounded a r x} := by
  -- A table on the finite alphabet, bounded and covering all liftable residues.
  have hs (x : ZMod m) : ∃ t : ℤ, |(t : ℝ)| ≤ r ∧
      ((∃ z : ℤ, |(z : ℝ)| ≤ r ∧ (z : ZMod m) = x) → (t : ZMod m) = x) := by
    by_cases h : ∃ z : ℤ, |(z : ℝ)| ≤ r ∧ (z : ZMod m) = x
    · obtain ⟨z, h, e⟩ := h
      exact ⟨z, h, fun _ => e⟩
    · exact ⟨0, by simpa using hr, fun q => (h q).elim⟩
  choose s hlow hcast using hs
  let := Label.action E B.Trunc (ZMod m)
  let f (x : Label B.Trunc (ZMod m)) := Color.intOf B.quiet m (x.map s)
  have e : {x : Pulse B (ZMod m) | B.Bounded a r x} =
      f '' {x | Label.Meas (B.ear a) x} := Set.ext fun _ => by
    constructor
    · rintro ⟨x, hx, hx', rfl⟩
      exact ⟨_, hx.map Int.cast, congrArg (Color.of _) (LocallyConstant.ext
        fun p => hcast _ ⟨_, hx' p, rfl⟩)⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨_, Label.Meas.map hx s, fun _ => hlow _, rfl⟩
  rw [e]
  apply (Label.compact_meas (B.stone_trunc E (B.stone E)) (compact_ear E hc a) _).image
  intro g x
  simp only [f, Color.intOf_apply, ← Color.of_act, Label.act_map]
  rfl

variable [Algebra K0 R] [Quartic] [Package]

-- Same-line constraint plus a compact entry constraint.
private theorem compact_under [Label.Stage E R] (h : E.Stone R)
    (hs : ∀ (g : E.M) (a : K0), g • algebraMap K0 R a = algebraMap K0 R a)
    {L : AddSubgroup R} (hl : E.Compact (L : Set R)) :
    letI := Label.action E R (J m)
    E.Compact {x | Under L (J.tor m R x)} := by
  let := Label.action E R (J m)
  let X := Label R (J m) × Mat R
  have hmat : E.Stone (Mat R) :=
    show E.Stone (Vec → Vec → R) from .pi fun _ => .pi fun _ => h
  have prod : E.Stone X := (Label.stone h (J m)).prod hmat
  let p (x : X) := J.reference x.1
  let q (x : X) := x.2
  have e : {x | Under L (J.tor m R x)} =
      Prod.fst '' (({x | p x * q x = q x} ∩ {x | q x * p x = p x}) ∩
        ⋂ i, ⋂ j, (fun x => q x i j) ⁻¹' (L : Set R)) := by
    ext
    simp [Under, caps_iff (J.caps_reference _), In, p, q]
  change E.Compact _
  rw [e]
  have hq : E.Equivar q := fun _ _ => rfl
  have hp : E.Equivar p := by
    intro g x
    ext i j
    change J.reference (Label.act E g x.1) i j = g • J.reference x.1 i j
    simp only [J.reference_apply, Label.smul_lookup_map, hs]
  have mul {a b : X → Mat R} (ha : E.Equivar a) (hb : E.Equivar b) :
      E.Equivar (fun x => a x * b x) := by
    intro g x
    dsimp only
    rw [ha, hb]
    exact (Matrix.map_mul (f := Label.subst E R g)).symm
  exact (prod.inter (prod.inter
      (prod.equalizer hmat (mul hp hq) hq)
      (prod.equalizer hmat (mul hq hp) hp))
    (prod.iInter fun _ => prod.iInter fun _ => prod.preimage h (fun _ _ => rfl) hl)).image
    (fun _ _ => rfl)

theorem compact_gauge [SMulCommClass K0 E.R R]
    (hc : B.Closed) (a : U) (hr : 0 < r) :
    E.Compact {x : Pulse B (J m) | B.Gauge a r x} := by
  have h := B.stone E
  have ht := B.stone_trunc E h
  let d := (r / m) ^ 2
  have hd : 0 < d := by have := NeZero.pos m; unfold d; positivity
  have hl : E.Compact (B.low a d : Set B.Trunc) := by
    have hlow : (B.low a d : Set B.Trunc) =
        (B.ear a : Set B.Trunc) ∩ {x | B.cut d x.val = x.val} := Set.ext fun _ => mem_low hd
    rw [hlow]
    exact ht.inter (compact_ear E hc a) (ht.equalizer h
      (fun g x => B.equiv_cut E d g x.val) (B.equiv_val E))
  let := Label.action E B.Trunc (J m)
  have e : {x : Pulse B (J m) | B.Gauge a r x} =
      Color.of B.quiet '' ({t | Label.Meas (B.ear a) t} ∩
        {t | Under (B.low a d) (J.tor m _ t)}) := Set.ext fun _ => by
    constructor
    · rintro ⟨-, hx, t, rfl, hu⟩
      exact ⟨t, ⟨(Color.of_mem_part (quiet_le_ear hc a)).mp hx, hu⟩, rfl⟩
    · rintro ⟨t, ⟨ht, hu⟩, rfl⟩
      exact ⟨hr.le, Color.mem_part.mpr ⟨t, ht, rfl⟩, t, rfl, hu⟩
  rw [e]
  exact ((Label.stone ht _).inter (Label.compact_meas ht (compact_ear E hc a) _)
    (compact_under E ht (B.onTrunc.act_scalar E) hl)).image (Color.equivar_of E)

end OAI.NumberTheory.Langlands.BlochKato.TP.InkProof
