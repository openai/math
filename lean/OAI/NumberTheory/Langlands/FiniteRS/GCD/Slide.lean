module
import OAI.NumberTheory.Langlands.SmRep.Fixed
public import OAI.NumberTheory.Langlands.FiniteRS.GCD.Deform
import OAI.NumberTheory.Langlands.BZ.ProductList
import OAI.NumberTheory.Langlands.TwistBasic

/-!
# Slide to tempered parameters

For a list of segments slide each exponent independently by a
norm twist, parameterized so that 1 is the original module,
and on the entire imaginary axis one has a tempered module.
Make this a `Family`, and obtain Whittaker functions moving
holomorphically through any given Whittaker function at 1.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FiniteRS.GCD

open _root_.MeasureTheory Filter BZ MGL

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

def shift (s : Seg K) (z : ℂ) : ℂ := (z-1)*s.exp

def slide (z : ℂ) (s : Seg K) : Seg K :=
  s.twist (LocalChar.normPow K (shift s z))

lemma exp_slide (z : ℂ) (s : Seg K) : (slide z s).exp = z.re * s.exp := by
  simp [slide,shift]
  ring

abbrev path (l : List (Seg K)) (z : ℂ) : Irr K :=
  Irr.ofBlocks ↑(l.map (slide z))

variable {n : ℕ} {ψ : AddCharacter K}

variable [CrossingInput]

lemma slide_st (z : ℂ) (s : Seg K) : (slide z s).st = s.st.nu (shift s z) :=
  (s.twist_st _).symm

lemma slide_one (s : Seg K) : slide 1 s = s := by
  have h : (slide 1 s).st = s.st := by simp [slide_st, shift]
  simpa [Seg.blocks_st] using congrArg Irr.blocks h

lemma map_slide_one (l : List (Seg K)) : l.map (slide 1) = l := by
  rw [show slide (K:=K) 1 = id from funext slide_one]
  simp


lemma path_one (l : List (Seg K)) : path l 1 = Irr.ofBlocks ↑l := by rw [path,map_slide_one]

omit [CrossingInput] in
private lemma exp_zero (l : List (Seg K)) {z : ℂ} (hz : z.re = 0) :
    ∀ s ∈ l.map (slide z), s.exp = 0 := by
  simp [exp_slide,hz]

lemma path_tempered (l : List (Seg K)) {z : ℂ} (hz : z.re = 0) : (path l z).Tempered :=
  (Irr.tempered_ofBlocks_iff _).mpr (exp_zero l hz)

omit [CrossingInput] in
lemma descending_slide (l : List (Seg K)) {z : ℂ} (hz : z.re = 0) :
    Descending (l.map (slide z)) := by
  simp [Descending,List.pairwise_map,exp_slide,hz]
  induction l <;> simp [*]

lemma path_standard (l : List (Seg K)) {z : ℂ} (hz : z.re = 0)
    (σ : SmRep (MGL n K)) (h : HIso σ (moduleList (l.map (slide z)))) :
    Standard σ (path l z) :=
  (list_standard _ (descending_slide l hz)).hiso h.symm

lemma path_family (l : List (Seg K)) (hψ : ψ ≠ 1) :
    ∃ A : ℂ → SmRep (MGL (totalRank (l.map Seg.st)) K),
      Family ψ A ∧ ∀ z, HIso (A z) (moduleList (l.map (slide z))) := by
  induction l with
  | nil => exact ⟨_,Family.const (nil_line hψ), fun _ => .refl _⟩
  | cons s l ih =>
    obtain ⟨A,ha,ea⟩ := ih
    let B z := s.st.rep.detTwist (LocalChar.normPow K (shift s z))

    have hb : Family ψ B :=
      Family.twist (Line.of_generic s.generic_st hψ) _ (by unfold shift; fun_prop)
    refine ⟨fun z => prod (B z) (A z), ha.product hb (Nat.add_comm ..), fun z => ?_⟩
    have hz : HIso (B z) (slide z s).st.rep :=
      (HIso.of_isIso (s.st.rep_nu (shift s z)).symm).trans
        ((HIso.rep_rep ..).mpr (slide_st z s).symm)
    exact hz.prod (ea z)

private lemma family_through {π : SmRep (MGL n K)} {l : List (Seg K)}
    (hi : HIso π (moduleList l)) (hψ : ψ ≠ 1) :
    ∃ A : ℂ → SmRep (MGL n K), Family ψ A ∧ (A 1).IsIso π ∧ ∀ z, HIso (A z) (moduleList (l.map (slide z))) := by
  obtain rfl := hi.rank
  obtain ⟨A,ha,e⟩ := path_family l hψ
  have he := e 1
  rw [map_slide_one] at he
  exact ⟨A,ha,(he.trans hi.symm).same,e⟩

lemma Standard.line {π : SmRep (MGL n K)} {x} (hx : Standard π x)
    (hψ : ψ ≠ 1) : Line ψ π := by
  obtain ⟨l,_,_,hi⟩ := hx
  obtain ⟨A,⟨_,_,_,_,bas,_⟩,e,_⟩ := family_through hi hψ
  exact Line.iso ⟨_,bas 1⟩ (.of_isIso e)


structure Motion (ψ : AddCharacter K) (l : List (Seg K)) (V : ℂ → MGL n K → ℂ) : Prop where
  lc : IsLocallyConstant (fun g => fun z => V z g)
  entire (g : MGL n K) : Differentiable ℂ (fun z => V z g)
  tempered (z : ℂ) (hz : z.re = 0) :
    ∃ r : (path l z).rank = n, V z ∈ Whittaker ψ ((path l z).repAt r)

lemma motion {π : SmRep (MGL n K)} {l : List (Seg K)} (hi : HIso π (moduleList l))
    (hψ : ψ ≠ 1) {W} (hw : W ∈ Whittaker ψ π) :
    ∃ V, Motion ψ l V ∧ V 1 = W := by
  obtain ⟨A,⟨S,p,L,hp,b,e⟩,h,iso⟩ := family_through hi hψ
  rw [← h.whittaker_eq] at hw
  obtain ⟨v,rfl⟩ := basis_mem (b 1) hw
  obtain ⟨u,rfl⟩ := hp 1 v
  let F := fun x z => (L z).val (p z x)
  refine ⟨fun z g => F (S.ρ g u) z,
    ⟨(S.locallyConstant_ρ u).comp F,fun _ => e _, fun z hz => ?_⟩,?_⟩
  · have s := path_standard l hz _ (iso z)
    have he := ((s.hiso_unlinked (path_tempered l hz).generic).trans
      (.repAt _ s.rank)).same
    refine ⟨s.rank, ?_⟩
    rw [← he.whittaker_eq]
    simp only [F,SmRep.Hom.comm]
    exact whFn_mem (L z) (p z u)
  · funext g; exact congrArg _ ((p 1).comm g u)

end OAI.NumberTheory.Langlands.FiniteRS.GCD
