module

public import OAI.NumberTheory.Langlands.AR.Hom.HomBasic
public import OAI.NumberTheory.Langlands.AF.DenseWin
public import OAI.NumberTheory.Langlands.AF.SubquotDense
import OAI.NumberTheory.Langlands.AF.SubquotDense.DensityAT

/-!
# Making cells in a saturated target

When generic is faithful in the target and generators cover the source, to make a cell
it suffices to specify the arrows on rows and check:
* they preserve generic and local subobjects from the source;
* they give a natural transformation at least along a subcategory full on objects.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.AR.Hom

open scoped Ac
open AF

variable {I : Type} {n : I → ℝ} {R S : AR n} {F G : Hom R S}

theorem natural_of_gen (hfaith : S.gen.Faithful)
    (p : ∀ X, Mor (F.row X) (G.row X)) (q : AT F.gen G.gen)
    (sq : ∀ X, q.app (R.gen X) ≫ₐ (G.genIso X).hom =
      (F.genIso X).hom ≫ₐ S.gen.map (p X))
    {X Y} (f : Mor X Y) :
    F.row.map f ≫ₐ p Y = p X ≫ₐ G.row.map f := by
  apply hfaith
  apply (F.genIso X).hom_isIso.cancel_left.mp
  rw [map_seq, map_seq, ← Mor.seq_assoc, ← F.genIso_nat, Mor.seq_assoc, ← sq,
    q.natural_seq, G.genIso_nat, ← Mor.seq_assoc, sq, Mor.seq_assoc]

@[instance_reducible]
def Cell.ofFaithful (hfaith : S.gen.Faithful)
    (p : ∀ X, Mor (F.row X) (G.row X))
    (q : AT F.gen G.gen)
    (r : ∀ v, AT (F.loc v) (G.loc v))
    (sq : ∀ X, q.app (R.gen X) ≫ₐ (G.genIso X).hom =
      (F.genIso X).hom ≫ₐ S.gen.map (p X))
    (rw' : ∀ v X a b, (r v).app (R.win v X a b) ≫ₐ (G.winIso v X a b).hom =
      (F.winIso v X a b).hom ≫ₐ ((S.win v).map (p X)).seg a b) :
    F.Cell G where
  row := ⟨p, natural_of_gen hfaith p q sq⟩
  gen := q
  loc := r
  gen_sq := sq
  loc_sq := rw'

section unbase

variable {C D : Ac} {H K : AF C D} {X Y : C} {U V U' V' : D}
  {a : IsoA (H X) U} {b : IsoA (K X) V} {c : IsoA (H Y) U'} {d : IsoA (K Y) V'}
  {p : Mor U V} {q : Mor U' V'}

private theorem square_unbase {f : Mor X Y} {f' : Mor U U'} {g' : Mor V V'}
    (hf : H.map f ≫ₐ c.hom = a.hom ≫ₐ f') (hg : K.map f ≫ₐ d.hom = b.hom ≫ₐ g')
    (sq : f' ≫ₐ q = p ≫ₐ g') :
    H.map f ≫ₐ c.hom ≫ₐ q ≫ₐ d.inv = (a.hom ≫ₐ p ≫ₐ b.inv) ≫ₐ K.map f := by
  apply d.hom_isIso.cancel_right.mp
  simp only [Mor.seq_assoc, hg, d.inv_hom, Mor.seq_aid]
  rw [← Mor.seq_assoc, hf, Mor.seq_assoc, sq, ← Mor.seq_assoc b.inv, b.inv_hom,
      Mor.aid_seq]

private theorem guard_unbase [Abel C] [Abel D]
    (hp : ∀ s, p.Sends (H.rebase a s) (K.rebase b s)) :
    Guarded (a.hom ≫ₐ p ≫ₐ b.inv) := by
  intro s
  rw [Mor.sends_iff_push, ← b.hom_monic.push_le_push, ← Mor.seq_push, Mor.seq_assoc,
    Mor.seq_assoc, b.inv_hom, Mor.seq_aid, Mor.seq_push]
  exact Mor.sends_iff_push.mp (hp s)

end unbase

structure GuardedRow (p : ∀ X, Mor (F.row X) (G.row X)) : Prop where
  gen X (s : Sb (R.gen X)) : (S.gen.map (p X)).Sends (F.genSub s) (G.genSub s)
  loc v X {a b} (s : Sb (R.win v X a b)) :
    (((S.win v).map (p X)).seg a b).Sends (F.winSub v s) (G.winSub v s)

variable {A : Ac} {p : ∀ X, Mor (F.row X) (G.row X)}

theorem GuardedRow.extend_gen (hp : GuardedRow p)
    (eF : F.gen.Exact) (eG : G.gen.Exact)
    (hd : R.gen.SubquotDense)
    (J : AF A R.C) (hJ : Function.Surjective J.obj)
    (hn : ∀ {X Y} (f : Mor X Y),
      F.row.map (J.map f) ≫ₐ p (J Y) = p (J X) ≫ₐ G.row.map (J.map f)) :
    ∃ q : AT F.gen G.gen, ∀ X, q.app (R.gen X) ≫ₐ (G.genIso X).hom =
      (F.genIso X).hom ≫ₐ S.gen.map (p X) := by
  have h : (J.seq R.gen).SubquotDense := by
    intro Y
    obtain ⟨X, hx⟩ := hd Y
    obtain ⟨x, rfl⟩ := hJ X
    exact ⟨x, hx⟩
  let a : AT ((J.seq R.gen).seq F.gen) ((J.seq R.gen).seq G.gen) :=
    { app := fun X => (F.genIso _).hom ≫ₐ S.gen.map (p (J X)) ≫ₐ (G.genIso _).inv
      natural := fun f => square_unbase (F.genIso_nat _) (G.genIso_nat _)
        (by rw [← map_seq, hn, map_seq]) }
  obtain ⟨q, hq⟩ := h.exists_at eF eG a
    (fun {X} s => guard_unbase (hp.gen (J X)) s)
  refine ⟨q, fun X => ?_⟩
  obtain ⟨x, rfl⟩ := hJ X
  change q.app ((J.seq R.gen) x) ≫ₐ _ = _
  rw [hq]
  change (_ ≫ₐ _ ≫ₐ (G.genIso (J x)).inv) ≫ₐ _ = _
  rw [Mor.seq_assoc, Mor.seq_assoc, (G.genIso _).inv_hom, Mor.seq_aid]

theorem GuardedRow.extend_loc (hp : GuardedRow p) (v : I)
    (eF : (F.loc v).Exact) (eG : (G.loc v).Exact) (hd : (R.win v).WinDense)
    (hn : ∀ {X Y} (f : Mor X Y), F.row.map f ≫ₐ p Y = p X ≫ₐ G.row.map f) :
    ∃ q : AT (F.loc v) (G.loc v), ∀ X a b,
      q.app (R.win v X a b) ≫ₐ (G.winIso v X a b).hom =
        (F.winIso v X a b).hom ≫ₐ ((S.win v).map (p X)).seg a b := by
  let e X a b := (F.winIso v X a b).hom ≫ₐ
    ((S.win v).map (p X)).seg a b ≫ₐ (G.winIso v X a b).inv
  have h : (R.win v).WinGuarded e := by
    constructor
    · intro X a b
      exact guard_unbase (hp.loc v X)
    · intro X Y f a b
      apply square_unbase (F.winIso_nat v a b f) (G.winIso_nat v a b f)
      rw [← Mor.seg_seq, ← map_seq, hn, map_seq, Mor.seg_seq]
    · intro X _ _ _ _ ha hb
      exact square_unbase (F.winIso_ch v X ha hb) (G.winIso_ch v X ha hb)
        (Mor.seg_nat _ ha hb)
  obtain ⟨q, hq⟩ := h.exists_at eF eG (fun X => (R.win_law v X).toExact) hd
  refine ⟨q, fun X a b => ?_⟩
  rw [hq]
  dsimp only [e]
  rw [Mor.seq_assoc, Mor.seq_assoc, (G.winIso v X a b).inv_hom, Mor.seq_aid]

theorem GuardedRow.exists_cell (hp : GuardedRow p)
    {r s} (hF : F.Scales r) (hG : G.Scales s)
    (hfaith : S.gen.Faithful)
    (hd : R.gen.SubquotDense) (hw : ∀ v, (R.win v).WinDense)
    (J : AF A R.C) (hJ : Function.Surjective J.obj)
    (hn : ∀ {X Y} (f : Mor X Y),
      F.row.map (J.map f) ≫ₐ p (J Y) = p (J X) ≫ₐ G.row.map (J.map f)) :
    ∃ c : F.Cell G, ∀ X, c.row.app X = p X := by
  obtain ⟨q, hq⟩ := hp.extend_gen hF.gen.exact hG.gen.exact hd J hJ hn
  choose t ht using fun v => hp.extend_loc v (hF.loc v).exact (hG.loc v).exact (hw v)
    (natural_of_gen hfaith p q hq)
  exact ⟨.ofFaithful hfaith p q t hq ht, fun _ => rfl⟩

end OAI.NumberTheory.Langlands.AR.Hom
