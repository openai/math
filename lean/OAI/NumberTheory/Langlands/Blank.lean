module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lightbox.Clip
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lightbox.Negative

/-!
# Packed restriction (including disjoint case)
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.AG.Op

open _root_.CategoryTheory Space

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [CycleAPI k]
  {X Y Z T U : Space k} {i : Z ⟶ Y} {f : Y ⟶ X} {u : T ⟶ X}
  {v : U ⟶ Y} {p : U ⟶ T}

private lemma vanishing [IsEmpty Y.Pt] (hf : BRep f) (x : Op f) : x = 0 := by
  apply ext
  intro _ W _ _ b _ s _
  have := hf s
  have : IsEmpty W.Pt := ⟨fun w => isEmptyElim (ptMap b w)⟩
  exact (Cy.classMap_surjective W).subsingleton.elim _ _

lemma post_cut_zero {g : U ⟶ X}
    (hi : BProper i) (hf : BRep f) (hv : BRep v) (e : v ≫ f = g)
    (d : ∀ z a, ptMap i z ≠ ptMap v a) (x : Op (i ≫ f)) (y : Op v) :
    (x.post i rfl).thenAs y e = 0 := by
  subst g
  obtain ⟨P, a, b, r⟩ := obtain_pb v i
  have : IsEmpty P.Pt :=
    ⟨fun w => d (ptMap b w) (ptMap a w) (by rw [← ptMap_comp, ← ptMap_comp, r.w])⟩
  rw [post_thenAs x y hi hf hv r rfl rfl rfl (by rw [← Category.assoc, r.w]; rfl),
    vanishing ((hv.base r).comp (hi.rep.comp hf)) (x.thenAs _ rfl), ← postₗ_apply, map_zero]

lemma post_section_zero {j : T ⟶ U}
    (hi : BProper i) (hf : BRep f)
    (sq : IsPullback v p f u)
    (hj : BRep j) (e : j ≫ p = 𝟙 T) (d : ∀ z a, ptMap i z ≠ ptMap (j ≫ v) a)
    (x : Op (i ≫ f)) (y : Op j) :
    ((x.post i rfl).base sq).thenAs y e = 0 := by
  obtain ⟨P, a, b, r⟩ := obtain_pb i v
  rw [post_base x hi hf sq r rfl (r.paste_vert sq)]
  refine post_cut_zero (hi.base r) (hf.base sq) hj e (fun w t h => d (ptMap a w) t ?_) _ _
  rw [← ptMap_comp, r.w, ptMap_comp, ptMap_comp, h]

end OAI.NumberTheory.Langlands.AG.Op

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lightbox

open _root_.CategoryTheory AG Space Shape.Center Classical

variable {R : Roster} {S : Shape R} {c : S.Center} {Y : Space R.k} {g : Y ⟶ c.carpet}

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [Good (pt R.k)]
  [TileOrientation R.p R.k R.n R.E] [MarkerOrientation R.p R.k R.n R.E]
  [ChainOrientation R.p R.k R.n R.E] [JetOrientation R.p R.k R.n R.E]

variable {s : c.Shoot g} {q : s.X ⟶ S.auxiliary} {power : Ray S c.i → A Y}
  {coeff : Ray S c.i → Op s.X.toPt}

variable (L : SlotLevel c.profile.word) {ζ} (u : s.Leaf L.range ζ)

lemma Clipped.whole (h : Clipped s q power coeff) (x : Bundle S c.i L.a) :
    let sq := pb.isPullback (mark L) (prod.lift u.port q)
    let j := sq.lift (prod.lift u.sheet q) (𝟙 s.X) rfl
    BRep (mark L) ∧ OpenImm j ∧
      ∑ e, s.period u (x e) (power e) =
        spot (s.orient.integral (((interpret L x).base sq).thenAs
          (flatOp j) (sq.lift_snd ..))) := by
  intro sq j
  let α : _ →ₗ[ℚ] A s.X :=
    (Op.thenAsₗ (sq.lift_snd ..)).flip (flatOp j)
  let r := spot ∘ₗ s.orient.integral ∘ₗ α ∘ₗ Op.baseₗ sq ∘ₗ interpret L
  obtain ⟨mf, jf, _⟩ := h.slice L u 0 (0 : Ray S c.i)
  refine ⟨mf, jf, ?_⟩
  change _ = r x
  conv_rhs => rw [← Finset.univ_sum_single x, map_sum]
  exact Finset.sum_congr rfl fun e _ => (h.slice L u (x e) e).2.2

variable [FlatBasic R.k] [CycleAPI R.k]

lemma Clipped.blank (h : Clipped s q power coeff)
    {T : Space R.k} {f : T ⟶ Packet S c.i L.a} (hf : BProper f)
    (nneg : Negative L f) (t : Op T.toPt)
    (x : Bundle S c.i L.a) (e : assemble x = t.post f rfl)
    (d : ∀ z a, ptMap f z ≠ ptMap (prod.lift u.sheet q ≫ target L) a) :
    let sq := pb.isPullback (mark L) (prod.lift u.port q)
    let j := sq.lift (prod.lift u.sheet q) (𝟙 s.X) rfl
    ((interpret L x).base sq).thenAs (flatOp j) (sq.lift_snd ..) = 0 ∧
      ∑ e, s.period u (x e) (power e) = 0 := by
  intro sq j
  obtain ⟨m, v, b⟩ := h.whole L u x
  rw [b]
  refine (and_iff_left_of_imp (fun h => by rw [h, map_zero, map_zero])).mpr ?_
  rw [(nneg.expand t x).mp e]
  let n := pb.isPullback (target L) f
  apply Op.post_section_zero (hf.base n.flip) m sq v.bsmooth.flat.rep
  intro z a bad
  apply d (ptMap (pb.snd ..) z) a
  erw [← ptMap_comp, ← n.w, ptMap_comp, ptMap_comp, bad, sq.lift_fst]

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lightbox
