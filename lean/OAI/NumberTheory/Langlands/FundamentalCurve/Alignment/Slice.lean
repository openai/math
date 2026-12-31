module

public import OAI.NumberTheory.Langlands.AbelRebase

/-!
# Lifting diagrams to an exact faithful functor
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Alignment

open scoped Ac

variable {C D : Ac} [Abel C] [Abel D] {F : AF C D}

/-- A chosen lift. -/
structure Lift (F : AF C D) (X : D) where
  obj : C
  iso : IsoA (F obj) X

namespace Lift

variable {X Y Z : D} (A : Lift F X) (B : Lift F Y)

/-- Liftability of arrows. -/
def Arr (f : Mor X Y) : Prop :=
  ∃ g, F.map g ≫ₐ B.iso.hom = A.iso.hom ≫ₐ f

/-- Liftability of cuts. -/
def Sub (U : Sb X) : Prop :=
  ∃ S, F.rebase A.iso S = U

variable {A B} {K : Lift F Z}

omit [Abel C] [Abel D] in
lemma Arr.seq {f : Mor X Y} {g : Mor Y Z} (hf : A.Arr B f) (hg : B.Arr K g) :
    A.Arr K (f ≫ₐ g) := by
  obtain ⟨x, hx⟩ := hf
  obtain ⟨y, hy⟩ := hg
  exact ⟨x ≫ₐ y, by rw [F.map_seq, Mor.seq_assoc, hy, ← Mor.seq_assoc, hx, Mor.seq_assoc]⟩

variable (h : F.Exact)

include h

lemma Sub.pull {U : Sb Y} (hu : B.Sub U) {f : Mor X Y} (hf : A.Arr B f) :
    A.Sub (f.pull U) := by
  obtain ⟨V, rfl⟩ := hu
  obtain ⟨g, hg⟩ := hf
  exact ⟨g.pull V, h.rebase_pull hg V⟩

lemma subobject {i : Mor Y X} (hi : i.Monic) (hr : A.Sub i.range) :
    ∃ B : Lift F Y, B.Arr A i := by
  obtain ⟨V, hV⟩ := hr
  have hm := (h.map_monic V.incl_monic).seq A.iso.hom_monic
  have hr : (F.map V.incl ≫ₐ A.iso.hom).range = i.range := by
    rw [Mor.range_seq]; exact hV
  exact ⟨⟨V.obj, hm.iso hi hr⟩, V.incl, (hm.iso_hom hi hr).symm⟩

lemma quotient {p : Mor X Y} (hp : p.Epic) (hk : A.Sub p.ker) :
    ∃ B : Lift F Y, A.Arr B p := by
  obtain ⟨U, hU⟩ := hk
  have he := h.map_epic U.proj_epic
  have he' := A.iso.hom_epic.seq hp
  have hr : (F.map U.proj).ker = (A.iso.hom ≫ₐ p).ker := by
    rw [Mor.ker_seq, ← hU, AF.rebase, A.iso.hom_monic.pull_push, ← h.sub_ker, U.ker_proj]
  exact ⟨⟨U.quot, he.iso he' hr⟩, U.proj, he.iso_hom he' hr⟩

variable (hf : F.Faithful)

include hf

lemma of_mono {f : Mor X Y} {g : Mor Y Z} (hg : g.Monic)
    (v : B.Arr K g) (w : A.Arr K (f ≫ₐ g)) :
    A.Arr B f := by
  obtain ⟨v, hv⟩ := v
  obtain ⟨w, hw⟩ := w
  have hm : v.Monic := by
    rw [Mor.monic_iff_ker, ← le_bot_iff, ← hf.rebase_le B.iso,
      h.rebase_ker hv, hg.ker, F.rebase_bot]
  obtain ⟨u, hu⟩ := hm.exists_lift w (by
    rw [← hf.rebase_le K.iso, h.rebase_range hw, h.rebase_range hv]
    exact Mor.range_seq_le ..)
  refine ⟨u, hg.cancel.mp ?_⟩
  rw [Mor.seq_assoc, ← hv, ← Mor.seq_assoc, ← F.map_seq, hu, hw, Mor.seq_assoc]

lemma of_epi {f : Mor X Y} {g : Mor Y Z} (he : f.Epic)
    (u : A.Arr B f) (w : A.Arr K (f ≫ₐ g)) :
    B.Arr K g := by
  obtain ⟨u, hu⟩ := u
  obtain ⟨w, hw⟩ := w
  have he' : u.Epic := by
    rw [Mor.epic_iff_range, ← top_le_iff, ← hf.rebase_le B.iso,
      h.rebase_range hu, he.range, F.rebase_top]
  obtain ⟨v, hv⟩ := he'.exists_desc w (by
    rw [← hf.rebase_le A.iso, h.rebase_ker hu, h.rebase_ker hw]
    exact Mor.ker_le_seq ..)
  refine ⟨v, (h.map_epic he').cancel.mp ?_⟩
  rw [← Mor.seq_assoc, ← F.map_seq, hv, hw, ← Mor.seq_assoc, ← hu, Mor.seq_assoc]

end Lift

variable {E : Ac}

/-- A presentation as a subquotient via W. -/
structure Slice (W : AF E D) (X : D) where
  wire : E
  u : Sb (W wire)
  p : Mor u.obj X
  epic : p.Epic

namespace Slice

open bip

variable {W : AF E D} {X Y : D} (P : Slice W X) (Q : Slice W Y) (f : Mor X Y)

/-- Lower end of the subquotient. -/
def lo := P.u.incl.push P.p.ker

/-- A lift obtained from the presentation. -/
def Represents (V : Lift F (W P.wire)) (A : Lift F X) : Prop :=
  ∃ B : Lift F P.u.obj, B.Arr V P.u.incl ∧ B.Arr A P.p

lemma lift (h : F.Exact) {V : Lift F (W P.wire)} (hu : V.Sub P.u) (hl : V.Sub P.lo) :
    ∃ A : Lift F X, P.Represents V A := by
  obtain ⟨B, hi⟩ := Lift.subobject (A := V) h P.u.incl_monic (by rwa [P.u.range_incl])
  have hk := hl.pull h hi
  rw [lo, P.u.incl_monic.pull_push] at hk
  obtain ⟨A, ha⟩ := Lift.quotient h P.epic hk
  exact ⟨A, B, hi, ha⟩

/-- Direct sum inclusion on upper ends. -/
def ii : Mor (bip P.u.obj Q.u.obj) (W (bip P.wire Q.wire)) :=
  bip.map P.u.incl Q.u.incl ≫ₐ (W.bipIso ..).inv

/-- The arrow whose kernel tests the graph. -/
def diff : Mor (bip P.u.obj Q.u.obj) Y :=
  fst ≫ₐ P.p ≫ₐ f - snd ≫ₐ Q.p

/-- Pregraph on the two wires. -/
def rel : Sb (W (bip P.wire Q.wire)) :=
  (P.ii Q).push (P.diff Q f).ker

lemma ii_monic : (P.ii Q).Monic :=
  (monic_map P.u.incl_monic Q.u.incl_monic).seq (W.bipIso ..).inv_monic

lemma arr (h : F.Exact) (hf : F.Faithful)
    {A : Lift F X} {B : Lift F Y}
    {V : Lift F (W P.wire)} {Z : Lift F (W Q.wire)}
    {J : Lift F (W (bip P.wire Q.wire))}
    (hp : P.Represents V A) (hq : Q.Represents Z B)
    (hl : J.Arr V (W.map fst)) (hr : J.Arr Z (W.map snd))
    (hrel : J.Sub (P.rel Q f)) :
    A.Arr B f := by
  obtain ⟨L, hi, hp⟩ := hp
  obtain ⟨R, hj, hq⟩ := hq
  let S := (P.diff Q f).ker
  obtain ⟨D, he⟩ := Lift.subobject (A := J) h (S.incl_monic.seq (P.ii_monic Q))
    (by rw [Mor.range_seq, S.range_incl]; exact hrel)
  have hv : D.Arr L (S.incl ≫ₐ fst) := by
    refine Lift.of_mono h hf P.u.incl_monic hi ?_
    simpa only [ii, Mor.seq_assoc, AF.bipIso_inv_fst, map_fst] using he.seq hl
  have hz : D.Arr R (S.incl ≫ₐ snd) := by
    refine Lift.of_mono h hf Q.u.incl_monic hj ?_
    simpa only [ii, Mor.seq_assoc, AF.bipIso_inv_snd, map_snd] using he.seq hr
  have hepic : (S.incl ≫ₐ fst).Epic := by
    intro x
    obtain ⟨y, hy⟩ := Q.epic (f (P.p x))
    have hm : pair x y ∈ S := by simp [S, diff, hy]
    obtain ⟨s, hs⟩ := Sb.mem_iff.mp hm
    exact ⟨s, by simp [hs]⟩
  refine Lift.of_epi h hf (hepic.seq P.epic) (hv.seq hp) ?_
  convert hz.seq hq using 1
  refine Mor.ext fun x => ?_
  have hx : (P.diff Q f) (S.incl x) = 0 := S.incl_mem x
  rw [diff] at hx
  simpa [sub_eq_zero] using hx

end Slice
end OAI.NumberTheory.Langlands.FundamentalCurve.Alignment
