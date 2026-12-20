module

public import OAI.NumberTheory.BSD.C15.Correction.Correction
public import OAI.NumberTheory.BSD.C15.Correction.Positive
public import OAI.NumberTheory.BSD.AG.Marks.API
public import OAI.NumberTheory.BSD.AG.Pos.Setup
public import OAI.NumberTheory.BSD.C06.Lex.Cogen
import OAI.NumberTheory.BSD.C15.Correction.Preserves
import OAI.NumberTheory.BSD.C15.Correction.Tail
import OAI.NumberTheory.BSD.C15.Correction.Combo
import OAI.NumberTheory.BSD.Central.Arith.Scalars
import OAI.NumberTheory.BSD.C03.Slope.Joint
import OAI.NumberTheory.BSD.AG.Widths.Sq
import OAI.NumberTheory.BSD.AG.Widths.Scale

/-!
# Zero-energy correction: proof

* For PSD increments from a good shape, there is a finite family
  of bundle arrows preserving multiplier images and jointly epic on
  fibers: take sections.
* For an auxiliary square of energy zero we can reverse: take a
  pencil, combine the sections with an integral scalar to get an iso.
  Its inverse preserves multiplier images since there's also such an
  iso at the source width of a multiplier, giving a commutative
  square. To get the iso it is enough to check rank and mass
  preservation on **pure** shapes, by the linear combo lemma.
-/

noncomputable section

namespace OAI.NumberTheory.BSD.Mixed

open ShaFiniteness Stage Obj Function AC AG FMat
open scoped ComplexOrder

namespace Bank

variable {X : Case} {S : ArithSys} (F : Bank X S) {s t : Shape} {D : Width}

private def Corrects (s t : Shape) : Prop :=
  ∃ (ι : Type) (_ : Finite ι) (f : ι → (F.obj s ⟶ᵦ F.obj t)),
    JointEpi (fun i => (f i).fiber) ∧ ∀ i, F.Preserves s t (f i).fiber

private lemma Corrects.post {F : Bank X S} (h : F.Corrects s t) {u : Shape}
    (g : F.obj t ≅ᵦ F.obj u) (hg : F.Preserves t u g.fiber.hom) :
    F.Corrects s u := by
  obtain ⟨ι, _, f, epi, hf⟩ := h
  have h' := epi.postcomp (g := g.fiber.hom) g.fiber.surjective
  exact ⟨ι, ‹_›, fun i => g.hom ∘ᵦ f i, h', fun i => hg.comp (hf i)⟩

private lemma corrects_psd [LexPSD] [PureAPI] [MulAPI]
    (hs : s.Good) (ht : t.Valid) (hst : s.Same t) (hle : s.w ≤ t.w) :
    F.Corrects s t := by
  obtain ⟨z, u, W⟩ := s
  obtain ⟨V, rfl⟩ := hst.build
  obtain ⟨ι, _, _, m, hm, H⟩ := Split.inTail.witness hs.split_pos X.E ht.valid hle
  have epi := (H _ (F.moduleOn z u).over).2 fun U hU =>
    F.good ((Frame.split_pos (s := ⟨z,u,U⟩) hs.toFrame).mp hU)
  refine ⟨ι, ‹_›, fun i => F.act _ _ (m i), ?_, fun i =>
    F.preserves_act (Shape.Diff.make hs.toFrame hs.valid ht.valid) (hm i)⟩
  apply Bundle.jointEpi_fiber
  simp only [F.act_mk]
  exact epi

private lemma pure_stats [PureAPI] {m n : Width} (h : s.Pure m n) :
    (F.obj s).rank = (Horiz.obj S.coord X.E s.z m).rank ∧
    (F.obj s).mass = (Horiz.obj S.coord X.E s.z m).mass +
      (Horiz.obj S.coord X.E s.z m).rank * energy X n := by
  rw [(F.pureIso h).rank_eq, (F.pureIso h).mass_eq, Bundle.rank_tens,
    Bundle.mass_tens, (F.aux_stable h.unif_u h.nu).1,
    F.aux_rank h.unif_u h.nu]
  simp [mul_comm]

private lemma pure_invariance [PureAPI] {m n : Width} (h : s.Pure m n)
    (hD : GoodWidthIn s.u D) (he : energy X D = 0) :
    (F.obj s).rank = (F.obj (s.inc D)).rank ∧
    (F.obj s).mass = (F.obj (s.inc D)).mass := by
  have h' := h.inc_u hD
  rw [(F.pure_stats h).1, (F.pure_stats h).2, (F.pure_stats h').1,
    (F.pure_stats h').2, Shape.inc_z, map_add, he, add_zero]
  exact ⟨rfl,rfl⟩

section

variable {K : Type*} [Ring K] (k : S.A.KLin K) {x y : MarkVal}

private def combo (x y : MarkVal) (r : K) (s t : Shape) : F.obj s ⟶ᵦ F.obj t :=
  F.act s t x + k.act r (F.act s t y)

private lemma exists_bij [PureAPI] [EncodeAPI] [stage.GradeAPI]
    [stage.SetupAPI] [LexCogenAPI]
    (hk : ∃ p : ℝ → K, Pairwise fun x y => IsUnit (p x - p y))
    (hs : s.Valid) (hD : GoodWidthIn s.u D) (he : energy X D = 0)
    (hx : x ∈ marks X.E D) (hy : y ∈ marks X.E D) (hn : NoBase x y) :
    ∃ r, ∀ {a b}, s.Same a → a.Diff b D →
      Bijective (F.combo k x y r a b).obj := by
  obtain ⟨r, hr⟩ := (F.moduleOn s.z s.u).exists_combo_bijective k.C.toScalars hk
    (hD.mono s.sub_u) hx hy hn (Shape.pure_grid hs.toFrame)
    (by rintro W ⟨m,n,h⟩; exact F.pure_invariance h hD he)
  refine ⟨r, ?_⟩
  intro a b ha hb
  obtain ⟨W, rfl⟩ := ha.build
  have hb' := hb.inc_eq
  subst b
  rw [combo, Shape.inc, F.act_mk, F.act_mk]
  exact hr W

private lemma sq_combo [MulAPI] (h : s.Diff t D)
    (hx : x ∈ marks X.E D) (hy : y ∈ marks X.E D)
    (r : K) {d} (hd : GoodWidthIn s.z d) {g b} (hg : Horiz.OK X.E d g b) :
    Sq (F.mul (s.dec d) s g) (F.mul (t.dec d) t g)
      (F.combo k x y r (s.dec d) (t.dec d)).fiber (F.combo k x y r s t).fiber := by
  have m : Sq (F.mul (t.dec d) t g) (F.mul (t.dec d) t g)
      (k.G.map _ r) (k.G.map _ r) :=
    ⟨k.G.comm _ _⟩
  have my := (F.sq_mul_act_dec h hy hd hg).horiz m
  have mx := (F.sq_mul_act_dec h hx hd hg).hadd my
  exact mx

end

variable [PureAPI] [MulAPI] [EncodeAPI] [stage.GradeAPI] [stage.SetupAPI] [LexCogenAPI]

private lemma reverse_iso (hs : s.Valid) (hD : GoodWidthIn s.u D)
    (he : energy X D = 0) {x y : MarkVal}
    (hx : x ∈ marks X.E D) (hy : y ∈ marks X.E D) (hn : NoBase x y) :
    ∃ e : F.obj (s.inc D) ≅ᵦ F.obj s, F.Preserves (s.inc D) s e.fiber.hom := by
  let k : S.A.KLin S.A.C.unit.End := .ofUnit (.id _)
  obtain ⟨r, hr⟩ := F.exists_bij k S.exists_scalars hs hD he hx hy hn
  have h := Shape.Diff.inc hs (hD.mono s.sub_u)
  let e := (F.combo k x y r _ _).toIso (hr (.refl s) h)
  refine ⟨e.symm, h.right, hs, h.same.symm, ?_⟩
  intro d g b hd hg
  let e' := (F.combo k x y r _ _).toIso
    (hr (show s.Same (s.dec d) from Shape.Same.refl s)
      (h.unshift (hd.mono s.sub_z)))
  have sq : Sq _ _ e'.fiber.hom e.fiber.hom :=
    F.sq_combo k h hx hy r hd hg
  exact sq.hinv.map_range_le

variable [MarkAPI] [LexPSD]

public lemma correction : Correction where
  exists_correction {X S} F {s t} hs ht hst {v} hv {a} ha he hle := by
    rcases ha.eq_or_lt with h | h
    · subst a
      rw [zero_smul, add_zero] at hle
      exact F.corrects_psd hs ht hst hle
    obtain ⟨x, hx, y, hy, hn⟩ := exists_row_pencil X.E hv.1 h
    have hD : GoodWidthIn t.u (a • outer v) :=
      hst.2 ▸ hv.outer.qsmul hs.unif_u.2 a
    obtain ⟨e, he⟩ := F.reverse_iso ht hD he hx hy hn
    exact (F.corrects_psd hs (ht.inc_u hD) hst hle).post e he

end Bank
end OAI.NumberTheory.BSD.Mixed
