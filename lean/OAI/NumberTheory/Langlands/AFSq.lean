module

public import OAI.NumberTheory.Langlands.Sq.SqSquare
public import OAI.NumberTheory.Langlands.AFBasic

/-!
# Exact functors on subquotient relations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac

variable {C : Ac} [Abel C] {X Y Z X' Y' Z' : C}

theorem Sq.rel_inj {q r : Sq X Y} : q.rel = r.rel ↔ q = r := by
  cases q; cases r; simp

theorem Sq.square_span {i : Mor X Y} {p : Mor X Z} {hi hp}
    {i' : Mor X' Y'} {p' : Mor X' Z'} {hi' hp'}
    {f : Mor Y Y'} {g : Mor Z Z'} (m : Mor X X')
    (hf : i ≫ₐ f = m ≫ₐ i') (hg : p ≫ₐ g = m ≫ₐ p') :
    (span i p hi hp).Square (span i' p' hi' hp') f g := by
  intro y z he
  obtain ⟨x, rfl, rfl⟩ := span_has.mp he
  rw [span_has, ← Mor.seq_apply, ← Mor.seq_apply p, hf, hg,
    Mor.seq_apply, Mor.seq_apply]
  exact ⟨m x, rfl, rfl⟩

variable {D E : Ac} [Abel D] [Abel E]

namespace AF.Exact

variable {F G : AF C D} (h : F.Exact)

/-- Image of a subquotient relation under an exact functor. -/
def sq (q : Sq X Y) : Sq (F X) (F Y) :=
  Sq.span (F.map q.hi.incl) (F.map q.proj)
    (h.map_monic q.hi.incl_monic) (h.map_epic q.proj_epic)

private theorem rel_span {i : Mor X Y} {p : Mor X Z} (hi hp) :
    (Sq.span (F.map i) (F.map p) (h.map_monic hi) (h.map_epic hp)).rel =
      (F.bipIso Y Z).hom.push (F.sub (Sq.span i p hi hp).rel) := by
  change (bip.lift _ _).range = (F.bipIso Y Z).hom.push (F.sub (bip.lift i p).range)
  rw [h.sub_range, ← Mor.range_seq, F.bipIso_lift]

theorem sq_rel (q : Sq X Y) :
    (h.sq q).rel = (F.bipIso X Y).hom.push (F.sub q.rel) := by
  rw [sq, rel_span h q.hi.incl_monic q.proj_epic, Sq.span_proj]

@[simp]
theorem sq_span {i : Mor X Y} {p : Mor X Z} (hi hp) :
    h.sq (Sq.span i p hi hp) =
      Sq.span (F.map i) (F.map p) (h.map_monic hi) (h.map_epic hp) := by
  rw [← Sq.rel_inj, sq_rel, rel_span h hi hp]

theorem sub_sq_pull (q : Sq X Y) (V : Sb Y) :
    F.sub (q.pull V) = (h.sq q).pull (F.sub V) := by
  rw [q.pull_eq, h.sub_push, h.sub_pull, sq, Sq.span_pull]

theorem sub_sq_push (q : Sq X Y) (U : Sb X) :
    F.sub (q.push U) = (h.sq q).push (F.sub U) := by
  rw [q.push_eq, h.sub_push, h.sub_pull, sq, Sq.span_push]

@[simp]
theorem sq_lo (q : Sq X Y) : (h.sq q).lo = F.sub q.lo := by
  simpa using (h.sub_sq_pull q ⊥).symm

@[simp]
theorem sq_hi (q : Sq X Y) : (h.sq q).hi = F.sub q.hi := by
  simpa using (h.sub_sq_pull q ⊤).symm

theorem square {q : Sq X Y} {r : Sq X' Y'} {f : Mor X X'} {g : Mor Y Y'}
    (k : q.Square r f g) : (h.sq q).Square (h.sq r) (F.map f) (F.map g) := by
  rw [Sq.square_iff, sq_rel, sq_rel, ← Mor.seq_push, ← F.bipIso_natural,
    Mor.seq_push, ← h.sub_push]
  exact Mor.push_mono _ (F.sub_mono ((Sq.square_iff ..).mp k))

theorem square_app (k : G.Exact) (α : AT F G) (q : Sq X Y) :
    (h.sq q).Square (k.sq q) (α.app X) (α.app Y) :=
  Sq.square_span (α.app q.hi.obj) (α.natural _) (α.natural _)

theorem seq_sq {H : AF D E} (k : H.Exact) (q : Sq X Y) :
    (h.seq k).sq q = k.sq (h.sq q) := by
  exact (k.sq_span (h.map_monic q.hi.incl_monic) (h.map_epic q.proj_epic)).symm

theorem id_sq (q : Sq X Y) : (AF.Exact.id C).sq q = q := q.span_proj

@[simp]
theorem sq_epi {f : Mor X Y} (hf : f.Epic) :
    h.sq (Sq.epi f hf) = Sq.epi (F.map f) (h.map_epic hf) := by
  rw [← Sq.rel_inj, sq_rel]
  exact F.sub_graph f

@[simp]
theorem sq_refl (X : C) : h.sq (Sq.refl X) = Sq.refl (F X) := by
  erw [Sq.refl, sq_epi]
  ext
  simp

@[simp]
theorem sq_mono {f : Mor X Y} (hf : f.Monic) :
    h.sq (Sq.mono f hf) = Sq.mono (F.map f) (h.map_monic hf) := by
  erw [Sq.mono, sq_span]
  ext
  simp [Sq.span_has]

theorem square_sq_prod_hom (q : Sq X Y) (r : Sq X' Y') :
    (h.sq (q.prod r)).Square ((h.sq q).prod (h.sq r))
      (F.bipIso X X').hom (F.bipIso Y Y').hom := by
  intro x y he
  rw [Sq.prod_has, ← Mor.seq_apply, ← Mor.seq_apply _ bip.fst,
    ← Mor.seq_apply _ bip.snd, ← Mor.seq_apply _ bip.snd]
  simp only [bipIso_hom_fst, bipIso_hom_snd]
  exact ⟨h.square (q.square_fst r) he, h.square (q.square_snd r) he⟩

theorem square_sq_prod_inv (q : Sq X Y) (r : Sq X' Y') :
    ((h.sq q).prod (h.sq r)).Square (h.sq (q.prod r))
      (F.bipIso X X').inv (F.bipIso Y Y').inv := by
  intro x y he
  obtain ⟨h1, h2⟩ := ((h.sq q).prod_has _).mp he
  rw [show (F.bipIso X X').inv = bip.desc (F.map bip.inl) (F.map bip.inr) from rfl,
      show (F.bipIso Y Y').inv = bip.desc (F.map bip.inl) (F.map bip.inr) from rfl,
      bip.desc_apply, bip.desc_apply]
  exact Sq.has_add _ (h.square (q.square_inl r) h1) (h.square (q.square_inr r) h2)

theorem sq_seq (q : Sq X Y) (r : Sq Y Z) :
    h.sq (q.seq r) = (h.sq q).seq (h.sq r) := by
  rw [← Sq.rel_inj, sq_rel]
  change (F.bipIso X Z).hom.push (F.sub ((q.prod (Sq.refl Z)).pull r.rel)) = _
  rw [h.sub_sq_pull, (h.square_sq_prod_hom q _).push_pull_iso (h.square_sq_prod_inv q _),
    ← h.sq_rel, h.sq_refl]
  rfl

end AF.Exact

end OAI.NumberTheory.Langlands
