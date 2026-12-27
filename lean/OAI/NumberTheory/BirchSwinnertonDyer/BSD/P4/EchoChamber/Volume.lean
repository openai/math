module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.EchoChamber.Route
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.EchoChamber.Endpoint
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Support
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Lambda.Via

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.EchoChamber.Rings
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.EchoChamber.Token.Split
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.EchoChamber.Swap


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.EchoChamber

open _root_.CategoryTheory CategoryTheory Filter Lambda Log P3.Vol

set_option maxHeartbeats 30000
attribute [local irreducible] SharedCat.Adic.Hat SharedCat.Frac.functor Voice.play

private def Token.Split.path {P : Probe.{0}} [P.Saturated]
    {N : Type} [Fintype N] {X : Lat P} {q : Token N X} {Y : QForm P}
    (A : q.Split Y) : Path X.toQ Y :=
  fun v => A.iso v

/-! ## Endpoint coordinates and compatibility -/

variable {R : P2.Realization} {X Y Z : Raw R.A}
  {ι κ υ : Type} [Fintype ι] [Fintype κ] [Fintype υ]
  [Unique ι] [Unique κ] [Unique υ]

@[expose] public def singletonBasis (R : P2.Realization) (ι : Type) [Fintype ι] [Unique ι] :
    Graph.Fixture ι R.W.toQ R.W.toQ where
  col _ := 𝟙 _
  row _ := 𝟙 _
  col_row_self _ := Category.id_comp _
  col_row_ne h := (h (Subsingleton.elim ..)).elim
  total := by rw [Fintype.sum_unique, Category.id_comp]

/-- Path of a rank-one frame: W → X. -/
@[expose] public def ℓ (a : Frame X ι) : Path R.W.toQ (model X).toQ :=
  a.path (singletonBasis R ι)

public lemma ℓ_key (a : Frame X ι) : (ℓ a).key = a.key :=
  a.path_key _

@[reassoc]
private lemma ℓ_proj (a : Frame X ι) (v : Place ℚ) (i : X.shape) :
    (ℓ a v).hom ≫ (Lat.evalProj R.W.actA X i).realize v =
      note a v i := by
  rw [← Category.id_comp ((ℓ a v).hom ≫ _), ← QForm.realizeMap_id]
  cases v with
  | finite p => exact a.path_entry_finite (singletonBasis R ι) p default i
  | infinite w =>
    obtain rfl : w = default := Subsingleton.elim ..
    exact a.path_entry_arch (singletonBasis R ι) default i

private lemma proj_ext (X : Raw R.A) (v : Place ℚ)
    {f g : R.W.realize v ⟶ (model X).realize v}
    (h : ∀ i, f ≫ (Lat.evalProj R.W.actA X i).realize v =
      g ≫ (Lat.evalProj R.W.actA X i).realize v) : f = g := by
  rw [← Category.comp_id f, ← Category.comp_id g,
    ← Lat.id_realize, ← Lat.eval_total R.W.actA X, Lat.sum_realize]
  simp only [Lat.comp_realize, Preadditive.comp_sum, ← Category.assoc, h]

private lemma endpoints {a : Frame X ι} {b : Frame Y κ} {c : Frame Z υ} {e}
    {q : Token Y.shape R.W} {x : Token Y.shape (model X)}
    (A : q.Split (model Y).toQ)
    (B : x.Split (model Z).toQ)
    (tensor : Tensor a b c e)
    (hA : ∀ j, A.proj j = (Lat.evalProj R.W.actA Y j).toQ)
    (hB : ∀ i j, B.proj j ≫ (Lat.evalProj R.W.actA X i).toQ =
      (Lat.evalProj R.W.actA Z (e (i,j))).toQ)
    (tr : ∀ i, x.Tracks q (Lat.evalProj R.W.actA X i))
    (comm : ∀ v i j, note a v i ≫ q.col v j = q.col v j ≫ note a v i) :
    (ℓ a).trans B.path = (A.path.trans (ℓ b).symm).trans (ℓ c) := by
  funext v
  apply Iso.ext
  apply proj_ext Z v
  intro k
  obtain ⟨⟨i,j⟩,rfl⟩ := e.surjective k
  let α := A.path.trans (ℓ b).symm

  -- The column of q is the column of the frame b after α.
  have αb : (α v).hom ≫ note b v j = q.col v j := by
    rw [← ℓ_proj, Path.trans_hom, Category.assoc, Path.symm_hom,
      Iso.inv_hom_id_assoc, ← Lat.realizeMap_toQ, ← hA]
    exact A.iso_proj v j

  rw [Path.trans_hom, Path.trans_hom α, Category.assoc, Category.assoc]
  rw [ℓ_proj, tensor.note_tensor, ← Category.assoc (α v).hom, αb, ← comm]

  -- Compare using the compatibility of projections at Z, then Tracks.
  rw [← Lat.realizeMap_toQ, ← hB, QForm.realizeMap_comp, Lat.realizeMap_toQ]
  unfold Token.Split.path
  rw [B.iso_proj_assoc, ← (tr i).col, ℓ_proj_assoc]

/-! ## Tensoring -/

namespace Reel

variable {P : Probe.{0}} [P.Saturated] {W U J : Lat P}

private structure Ready (r : Reel W U J) (s : Voice W) : Prop where
  validU : (s.play U).Valid
  validJ : (s.play J).Valid
  validT : (s.play r.T).Valid
  validA : (s.play r.A).Valid
  validB : (s.play r.B).Valid
  ia : (s.play r.T).Tracks (s.play r.A) r.even.inl
  pa : (s.play r.A).Tracks (s.play U) r.even.snd
  ib : (s.play r.T).Tracks (s.play r.B) r.odd.inl
  pb : (s.play r.B).Tracks (s.play J) r.odd.snd
  hd : (s.play r.A).Tracks (s.play r.B) r.d
  he : (s.play r.B).Tracks (s.play r.A) r.e

private lemma ready (r : Reel W U J) : ∀ᶠ s in fresh W, r.Ready s := by
  filter_upwards [r.ringU.valid, r.ringJ.valid, r.ringT.valid, r.ringA.valid, r.ringB.valid,
    r.even_duet.inl, r.even_duet.snd, r.odd_duet.inl, r.odd_duet.snd,
    r.natD, r.natE] using fun _ ↦ Ready.mk

/-- Once endpoint splittings are specified we get a new arithmetic
diagram, with the shift given by transport at the endpoints. -/
private lemma Ready.transports {r : Reel W U J} {s : Voice W} (h : r.Ready s)
    {U' J' : QForm P} (u : (s.play U).Split U') (j : (s.play J).Split J') :
    ∃ r' : Route U' J', r'.shift = r.route.shift + u.path.shift - j.path.shift := by
  obtain ⟨-, -, ht, ha, hb, ia, pa, ib, pb, hd, he⟩ := h
  obtain ⟨T', ⟨t⟩⟩ := ht.exists_split
  obtain ⟨A', ⟨a⟩⟩ := ha.exists_split
  obtain ⟨B', ⟨b⟩⟩ := hb.exists_split
  -- Cut summands. Exactness holds on the new diagram.
  let r' : Route U' J' :=
    { T := T', A := A', B := B'
      iA := t.map a ia, pA := a.map u pa
      iB := t.map b ib, pB := b.map j pb
      sesA := t.ses_map a u ia pa r.route.sesA
      sesB := t.ses_map b j ib pb r.route.sesB
      d := a.map b hd, e := b.map a he
      de := a.exact_map b a hd he r.de
      ed := b.exact_map a b he hd r.ed }

  refine ⟨r', funext fun v ↦ ?_⟩
  -- Locally isomorphic via external columns. Transport shift.
  exact r.route.shift_iso v r'
    (u.iso v) (j.iso v) (t.iso v) (a.iso v) (b.iso v)
    (t.iso_map a v ia).symm (a.iso_map u v pa).symm
    (t.iso_map b v ib).symm (b.iso_map j v pb).symm
    (a.iso_map b v hd).symm (b.iso_map a v he).symm

end Reel

variable (r : Reel R.W R.W (model X))

/-- Conditions on a token so we can play on the diagram and track
presentation legs at the endpoint X. -/
private structure Good (r : Reel R.W R.W (model X)) (s : Voice R.W) : Prop where
  ready : r.Ready s
  self : s.play R.W = s.token
  incl (i) : (s.play R.W).Tracks (s.play (model X)) (Lat.evalIncl R.W.actA X i)
  proj (i) : (s.play (model X)).Tracks (s.play R.W) (Lat.evalProj R.W.actA X i)

private lemma good : ∀ᶠ s in fresh R.W, Good r s := by
  have hi : ∀ᶠ s in fresh R.W, ∀ i,
      (s.play R.W).Tracks (s.play (model X)) (Lat.evalIncl R.W.actA X i) :=
    eventually_all.mpr (Natural.evalIncl _ _ (fun _ _ ↦ R.W.integral_actA _))
  have hp : ∀ᶠ s in fresh R.W, ∀ i,
      (s.play (model X)).Tracks (s.play R.W) (Lat.evalProj R.W.actA X i) :=
    eventually_all.mpr (Natural.evalProj _ _ (fun _ _ ↦ R.W.integral_actA _))
  filter_upwards [r.ready, play_self _, hi, hp]
    using fun _ ↦ Good.mk

/-- Tensor displacement: for a sufficiently fresh external factor,
compare the new arithmetic path against coordinates. Its displacement
relative to them is unchanged from that of the original path,
at every place separately.

Indeed the difference of the two sides, in additive notation on
negative lines, just computes the misalignment after identifying
the arithmetic diagrams locally by external columns; by the endpoint
formula the change on coordinates is common (α) so cancels.
-/
public theorem displacement [R.World] :
    ∃ s : Set ℝ, s.Countable ∧
      ∀ {Y Z : Raw R.A}
        {ι κ υ : Type} [Fintype ι] [Fintype κ] [Fintype υ]
        [Unique ι] [Unique κ] [Unique υ]
        {a : Frame X ι} {b : Frame Y κ} {c : Frame Z υ} {e t u},
        Tensor a b c e →
        a.Support t → b.Support u → b.Mild →
        Disjoint t u → Disjoint s u →
        ∃ r' : Route (model Y).toQ (model Z).toQ,
          r'.shift + (ℓ c).shift - (ℓ b).shift =
            r.route.shift + (ℓ a).shift := by
  obtain ⟨s, cs, hs⟩ := ticket_for (Good r) (good r)
  refine ⟨s, cs, ?_⟩
  intro Y Z ι κ υ _ _ _ _ _ _ a b c e t u tensor ha hb mb dtu dsu
  -- Pick token. It works throughout and on W it has
  -- matrix Y and compatible column.
  obtain ⟨q, g, mat, comm⟩ := hs ha hb mb dtu dsu
  have he : (Voice.mk _ q).play R.W = q := g.self
  rw [← he] at mat comm

  -- Canonical splittings at endpoints.
  obtain ⟨A,hA⟩ := Token.split_unit R.W.actA Y g.ready.validU mat
  obtain ⟨B,hB⟩ := Token.split_tensor R.W.actA X Y Z e tensor.obj
    g.ready.validU g.ready.validJ mat g.incl
  obtain ⟨r', hr⟩ := g.ready.transports A B
  -- Path compatibility at endpoints gives the displacement formula.
  have h := congrArg Lambda.Path.shift (endpoints A B tensor hA hB g.proj comm)
  rw [Path.shift_trans, Path.shift_trans, Path.shift_trans, Path.shift_symm] at h
  refine ⟨r', ?_⟩
  rw [hr]
  linear_combination (norm := abel) -h

/-- The displacement identity implies key multiplication,
since shifts of Routes satisfy the arithmetic path relations. -/
public theorem key_of_displacement {a : Frame X ι} {b : Frame Y κ} {c : Frame Z υ}
    (r' : Route (model Y).toQ (model Z).toQ)
    (h : r'.shift + (ℓ c).shift - (ℓ b).shift = r.route.shift + (ℓ a).shift) :
    c.key = a.key + b.key := by
  have h' := congrArg (Key.entry (P := R.sat)) h
  rw [map_sub, map_add, map_add] at h'
  rw [← ℓ_key, ← ℓ_key a, ← ℓ_key b]
  unfold Lambda.Path.key
  linear_combination (norm := abel) h' - r'.shift_key + r.route.shift_key

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.EchoChamber
