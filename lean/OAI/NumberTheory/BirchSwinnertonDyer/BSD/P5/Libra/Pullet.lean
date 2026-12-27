module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Libra.Feather
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Libra.Compare
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Libra.Picket
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.PinCrown
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.LiftAndTrace
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Gantry
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.PortalAccessor

/-!
# Construct the finite-width test

Through the calibration in
`OAI/NumberTheory/BirchSwinnertonDyer/BSD/PinCrown.lean`
and the gantry, realize
our matrix on wide sections from the same finite operation
that we can bring to a bead.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Opposite

namespace BSD.P5.Libra

open Common P4 Pin P3.Raw SharedCat P2

namespace Feather

/-!
## Play a zero-key operation through to music on sections

Use the same approach to presentation and beat recognition as in
`OAI/NumberTheory/BirchSwinnertonDyer/BSD/PinCrown.lean`.
No band cut here. The reduction test is thereby an intertwining.
-/

section

open WX Landing

variable {C : Context}

/-- Relocating the beat at a shared spot. -/
lemma spot_pick
    {W : WX C} {i : W.α} {ps : List (Cut W.T)} {t : W.T} {x y : W.α → Wrd W.I}
    {opn : ∀ i, WOp (x i) (y i)}
    {X Y : Dress C} (r : ((W.shelf ps x).box t).Film i X)
    (s : ((W.shelf ps y).box t).Film i Y)
    (k : W.ZeroKeys opn) {p : Nat.Primes} {g}
    (tr : r.solid.TraceF s.solid g (k.tip ps p))
    {qs z} (e : Spot W i p ps t qs z) :
    ∃ f : bell p X.raw ⟶ bell p Y.raw,
      peal p f = (r.highGlass p).send (s.highGlass p) ((Γmap g).app t) ∧
      ∀ n, ((e.book r).tape n).Says ((e.book s).tape n)
        ((((k (probe W i p n)).xact (mic W i p n)).qslot qs).nat.app z)
        (rawFiMap p (op n) f) := by
  obtain ⟨f, hf, hf'⟩ := r.exists_rawPick s tr
  refine ⟨f, hf, fun n => ?_⟩
  obtain ⟨rfl, rfl⟩ := e
  rw [WOp.Keyed.qslot]
  exact hf' n

open Cabin

variable {b : Cabin C} {D : Sheet C} {a : Spokes}
    (h : b.Covers D a) (p : Nat.Primes)
    {w z : Wrd Unit} {d : Ceiling}
    (hw : D.ClearTop a w d) (hz : D.ClearTop a z d)

abbrev sung (b : Cabin C) (a : Spokes) (w : Wrd Unit) : b.W.α → Wrd b.W.I :=
  fun _ => b.timbre a.root w

-- Presentation cuts and twist are definitionally independent of word.
abbrev room (d : Ceiling) := (h.lays 1).wireBox.boxE (b.cap0 d)

abbrev stage (d : Ceiling) (w : Wrd Unit) :=
  b.W.shelf (room h d).ps (sung b a w)

include hw in
lemma film :
    ((stage h d w).box (room h d).d).Film () (((D.tune a w).wire C).dressE d) :=
  -- As in `P3.Raw.Cabin.Covers.albumE`.
  ⟨(h.lays w).records.seesE _ () hw, (h.lays w).spokes (h.lays w).valid_word⟩

open LegTwist in
lemma spot (d : Ceiling) :
    Spot b.W () p (room h d).ps (room h d).d
      (b.pitches p a) (plain (b.chord p D a d)) := by
  have e := h.addressE p 1 (b.cap0 d)
  exact ⟨congrArg Beat.cuts e, congrArg Beat.twist e⟩

variable {opn : ∀ i, WOp (sung b a w i) (sung b a z i)} (k : b.W.ZeroKeys opn)

/-- Instrument at each precision (uncut sensor operation). -/
abbrev inst (n) : b.Instrument p n a w z 0 :=
  (k (b.micProbe p n)).xact (b.radio p n)

lemma pick_music :
    ∃ f : bell p ((D.song a w).E d) ⟶ bell p ((D.song a z).E d),
      (∃ g,
        (film h hw).solid.TraceF (film h hz).solid g (k.tip (room h d).ps p) ∧
        peal p f = ((film h hw).highGlass p).send ((film h hz).highGlass p)
          ((Γmap g).app (room h d).d)) ∧
      ∀ n, Wide.Intertwines
        (h.music (b.silence a p) (inst p k n)).localMap hw hz
        (rawFiMap p (op n) f) := by
  obtain ⟨g, tr⟩ := (k.consistent (film h hw).solid (film h hz).solid p).exists
  obtain ⟨f, eq, tests⟩ := spot_pick (film h hw) (film h hz) k tr (spot h p d)
  refine ⟨f, ⟨g, tr, eq⟩, fun n => ?_⟩
  let play := concert (b.silence a p) (inst p k n)
  have test : play.liftTop h hw hz (add_zero _).le = rawFiMap p (op n) f := tests n
  rw [← test]
  exact play.intertwines h hw hz _

end

/-!
## Matrix played on actualized wide systems
-/

open scoped _root_.Matrix

/-- Matrix on raw coefficients, no equivariance needed. -/
def crystal (Y X : Coeff) (p : Nat.Primes) (n : ℕ) (v : Matrix X.ι Y.ι ℤ) :
    Y.floe p n ⟶ X.floe p n :=
  let t := (v.map (Int.castRingHom ℤ_[p])).mulVecLin.toAddMonoidHom
  ⟨ModuleCat.ofHom (ModPow.map p n t).toAddMonoidHom.toIntLinearMap⟩

lemma crystal_vector (Y X : Coeff) (p : Nat.Primes) (n : ℕ) (v : Matrix X.ι Y.ι ℤ) (x) :
    entry (Frost.vector Y p n x) (crystal Y X p n v) =
      Frost.vector X p n (v.map (Int.castRingHom _) *ᵥ x) :=
  ModPow.map_mk ..

lemma crystal_column (Y X : Coeff) (p : Nat.Primes) (n : ℕ)
    (v : Matrix X.ι Y.ι ℤ) (i : Y.ι) (j : X.ι) (one : ∀ k, k = j) :
    Frost.column Y p n i ≫ crystal Y X p n v = v j i • Frost.column X p n j := by
  apply mono_flake
  rw [entry_comp, Frost.column_one, crystal_vector, map_zsmul, Frost.column_one, ← map_zsmul]
  congr 1
  funext k
  obtain rfl := one k
  simp

open Cabin

variable {C : Context} {b : Cabin C} {D : Sheet C} {a : Spokes}
  {Y X : Primary} {c : ℝ} {p : Nat.Primes} {n : ℕ}

abbrev plays (f : b.Instrument p n a (phrase Y c) (phrase X c) 0)
    (v : Matrix X.obj.ι Y.obj.ι ℤ) : Prop :=
  (b.radio p n).Display
    (x := Keys.word Y (b.axis a.root) c)
    (y := Keys.word X (b.axis a.root) c) (ps := [])
    f (v.map (Int.castRingHom _))

/-- With target a singleton, the music takes each source chime
column to the predicted integer multiple. -/
lemma chime_music (h : b.Covers D a)
    (f : b.Instrument p n a (phrase Y c) (phrase X c) 0)
    (v : Matrix X.obj.ι Y.obj.ι ℤ) (hf : plays f v)
    (i : Y.obj.ι) (j : X.obj.ι) (one : ∀ k, k = j) :
    h.chime Y c p n i ≫ h.music (b.silence a p) f = v j i • h.chime X c p n j := by
  let s := b.silence a p
  have fee : 0 + 0 ≤ b.price p a 0 := (add_zero _).le.trans s
  have fc := ((Keys.display_col (b.radio p n) Y (b.axis a.root) c i).comp hf).relax
    (add_zero 0).le
  have eq : (v.map (Int.castRingHom (ZMod (p.val ^ n)))) * Coord.col _ i =
      v j i • Coord.col _ j := by
    ext k
    obtain rfl := one k
    simp [Coord.col, Matrix.mul_apply]
  erw [eq] at fc
  have z : ((b.ins a Y c p n i).comp f).relax (add_zero _).le =
      v j i • b.ins a X c p n j :=
    fc.unique ((Keys.display_col (b.radio p n) X (b.axis a.root) c j).zsmul _)
      (b.radio p n).bright_nil
  rw [Covers.chime, ← h.music_comp _ _ fee, ← h.music_relax fee s (add_zero _).le, z]
  exact map_zsmul (h.musicHom s) _ _

lemma gantry_music (h : b.Covers D a)
    (f : b.Instrument p n a (phrase Y c) (phrase X c) 0)
    (v : Matrix X.obj.ι Y.obj.ι ℤ) (hf : plays f v)
    (j : X.obj.ι) (one : ∀ k, k = j) :
    (h.gantry Y c p n).hom ≫ h.music (b.silence a p) f =
      D.coeff a (crystal Y.obj X.obj p n v) ≫ (h.gantry X c p n).hom := by
  refine (D.faders a Y.obj p n).ι_ext fun i => ?_
  let kl := D.house a
  have q : D.coeff a (Frost.column Y.obj p n i) ≫ D.coeff a (crystal Y.obj X.obj p n v) =
      v j i • D.coeff a (Frost.column X.obj p n j) :=
    (kl.map_comp _ _).symm.trans <|
      (congrArg kl.map (crystal_column Y.obj X.obj p n v i j one)).trans <|
        kl.map_zsmul ..
  change D.coeff a (Frost.column Y.obj p n i) ≫ _ =
    D.coeff a (Frost.column Y.obj p n i) ≫ _
  rw [h.gantry_column_assoc, chime_music h f v hf i j one, Preadditive.comp_zsmul,
    ← Category.assoc _ (D.coeff _ (crystal ..)), q, Preadditive.zsmul_comp, h.gantry_column]

end Feather

/-! ## Putting together -/

open WX Landing
open Cabin Feather Rect BSDSpec.Libra

private lemma sings_matrix {C : Context} (b : Cabin C) (a : Spokes) (Y X : Primary)
    (c : ℝ) (v : Matrix X.obj.ι Y.obj.ι ℤ)
    (k : b.W.ZeroKeys (x := sung b a (phrase Y c)) (y := sung b a (phrase X c))
      (fun _ => (WAtom.coeff _ _ v).op)) (p : Nat.Primes) (n : ℕ) :
    plays (inst p k n) v := by
  let r := k (b.micProbe p n)
  have d := r.single.display_glob (ps := []) (r.avail.ready (b.radio p n)) 1
  have m : (WAtom.coeff (sung b a (phrase Y c) ()) (sung b a (phrase X c) ()) v).op.testMat p n 1 =
      v.map (Int.castRingHom _) := by
    ext i j
    exact map_intCast (PadicInt.toZModPow _) _
  erw [m] at d
  exact d.relax r.cost

variable {C : Context} (B : Bead C) (Y : Primary) (hy : Y.obj.DRWeights 0 1)
    (p : Nat.Primes) (v : Matrix double.obj.ι Y.obj.ι ℤ)

/-- Integral arrow admitting both the cabin sensor presentation and expansion test. -/
public lemma pick_quilled
    (d : Rect.Caps)
    (sy : ((Backdrop.nominal C).wide Y B.scene B.hi).High d)
    (sx : ((Backdrop.nominal C).wide double B.scene B.hi).High d) :
    ∃ f : bell p (post B Y d).raw ⟶ bell p (post B double d).raw,
      Picket B Y hy d p v (peal p f) ∧
      Quilled C Y double B.scene B.hi d sy sx p v (liftFi C p f) := by
  let D := Sheet.base C
  let a := B.scene.uniform
  have ha : P3.Raw.Valid C a := ⟨B.here, fun _ => IsLocallyConstant.const _⟩
  obtain ⟨b, h⟩ := (Cabin.eventually_covers D ha).exists
  have my : D.ClearTop a (phrase Y B.hi) d := sy
  have mx : D.ClearTop a (phrase double B.hi) d := sx
  have k := quill Y hy v b.W (b.axis a.root) B.hi
  obtain ⟨f, ⟨g, tr, eq⟩, hf⟩ := pick_music h p my mx k
  refine ⟨f, ⟨b.W, inferInstanceAs (Subsingleton Unit), (), b.axis a.root, b.k_axis h.root,
    _, _, (film h my).solid, (film h mx).solid, _, _, g, tr, eq⟩,
    fun n => ⟨_, crystal_vector _ _ p n v, _, hf n, ?_⟩⟩
  rw [Sheet.portal_eq_gate, Sheet.portal_eq_gate, D.gate_gantry h, D.gate_gantry h]
  exact gantry_music h _ v (sings_matrix b a Y double B.hi v k p n) () (fun _ => rfl)

end BSD.P5.Libra

end OAI.NumberTheory.BirchSwinnertonDyer
