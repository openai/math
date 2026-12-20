module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.LaurentJets.MatchMark
public import OAI.AlgebraicGeometry.FunctionFieldBSD.LaurentJets.MerTilt
public import OAI.NumberTheory.Transcendence.Geo.Point.Residue

/-!
# Existence of the strict expansion system
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Panel

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Surf BFlag

variable {k : Type} [Field k] [IsAlgClosed k] {d : ℕ} (P : Panel k d) {n : ℕ}


open Jet Scheme

attribute [local instance] strictAlg

namespace MakeExpansion

variable {r : (P.D n).R0} {z : Jet k (Mark d) n}

private def Good (r : (P.D n).R0) (z : Jet k (Mark d) n) : Prop :=
  ∀ (hn : 0 < n) (s) (m), P.MarkMatch s (P.ptD hn s) r z m

private lemma unique {w} (h : Good P r z) (g : Good P r w) : z = w := by
  rcases n.eq_zero_or_pos with rfl|hn
  · exact eq_of_zero_width ..
  · exact ext_spot (fun s ↦ RectBases.unique (P.strict_rectBases hn s) (h hn s) (g hn s))

private lemma existence (r : (P.D n).R0) : ∃ z, Good P r z := by
  rcases n.eq_zero_or_pos with rfl|hn
  · exact ⟨0, fun h ↦ (lt_irrefl _ h).elim⟩
  choose v hv using fun s ↦ RectBases.exists_match
    (P.strict_rectBases hn s) ((P.ptD hn s).r0 r)
  obtain ⟨z,hz⟩ := exists_spots v
  refine ⟨z, fun _ s m ↦ ?_⟩
  rw [MarkMatch, hz]
  exact hv s m

private lemma nil (hn : 0 < n) (s) :
    (P.ptD hn s).r0 (P.xR0 n) ^ n = 0 := RectBases.nil (P.strict_rectBases hn s)

private def expr (r : (P.D n).R0) := (existence P r).choose

private lemma expr_good (r : (P.D n).R0) : Good P r (expr P r) := (existence P r).choose_spec

private lemma eq_of_good : Good P r z → expr P r = z := unique P (expr_good P r)

private def exprAlg (n : ℕ) :
    letI := (P.baseD n).algR0; (P.D n).R0 →ₐ[k] Jet k (Mark d) n :=
 letI := (P.baseD n).algR0
 {
  toFun := expr P
  map_zero' := eq_of_good P fun _ _ _ ↦ by rw [MarkMatch, map_zero, map_zero]; exact .zero
  map_one' := eq_of_good P fun _ _ _ ↦ by rw [MarkMatch, map_one, map_one]; exact .one (nil ..)
  map_add' r t := eq_of_good P fun hn s m ↦ by
    rw [MarkMatch, map_add, map_add]
    exact Matches.add (expr_good P r hn s m) (expr_good P t hn s m)
  map_mul' r t := eq_of_good P fun hn s m ↦ by
    rw [MarkMatch, map_mul, map_mul]
    exact Matches.mul (expr_good P r hn s m) (expr_good P t hn s m) (nil ..)
  commutes' c := eq_of_good P fun _ _ _ ↦ by
    rw [MarkMatch, AlgHom.commutes]
    exact Matches.algebraMap (nil ..) c
 }

private lemma expr_x : expr P (P.xR0 n) = Jet.x := by
  refine eq_of_good P fun hn s m ↦ ?_
  rw [MarkMatch, spot, reindex_x]
  exact .matches_x (nil ..)

private lemma expr_axis (b) : expr P (P.axisR0 b n) = Jet.axis b := by
  refine eq_of_good P fun hn s m ↦ ?_
  rw [MarkMatch, spot_axis]
  split_ifs with h
  · subst b
    exact .matches_t (nil ..)
  · rw [P.ptD_axisR0_other hn s b h]
    exact .sub (.one (nil ..)) (.matches_t (nil ..))

variable {q m : ℕ} (T : P.Tilt q)

private lemma rational_ext_aux {X : Scheme.{0}} (π : X ⟶ Sp k) {f g : Sp k ⟶ X}
    (hf : f ≫ π = 𝟙 _) (hg : g ≫ π = 𝟙 _)
    (e : f (IsLocalRing.closedPoint k) = g (IsLocalRing.closedPoint k)) : f = g := by
  have : (⟨f⟩ : X.pt k) = ⟨g⟩ :=
    pt.rational_ext π (pt.ext (hf.trans Sp.map_id.symm)) (pt.ext (hg.trans Sp.map_id.symm)) e
  exact congrArg pt.hom this

private lemma push_geomPt_of_eq {X Y : Scheme.{0}} (π : Y ⟶ Sp k)
    (f : Sp k ⟶ X) (g : X ⟶ Y) (s : Sp k ⟶ Y)
    (hf : (f ≫ g) ≫ π = 𝟙 _) (hs : s ≫ π = 𝟙 _)
    (e : g (f (IsLocalRing.closedPoint k)) = s (IsLocalRing.closedPoint k)) :
    (GeomPt.of f).push g = GeomPt.of s :=
  congrArg (fun u : Sp k ⟶ Y => GeomPt.of u) (rational_ext_aux π hf hs e)

private lemma push_ptD (o : T.Over) (h : m ≤ q*n)
    (hm : 0 < m) (hn : 0 < n) (s) :
    (P.ptD hm s).push (T.onD h) = P.ptD hn s := by
  have w : (P.split.σD hm s ≫ T.onD h) ≫ P.baseD n = 𝟙 _ :=
    (Category.assoc ..).trans
      ((congrArg (fun g : P.D m ⟶ Sp k => P.split.σD hm s ≫ g) (o.onD h)).trans
        (P.σD_baseD hm s))
  unfold Panel.ptD
  exact push_geomPt_of_eq (P.baseD n) _ _ _ w (P.σD_baseD hn s) (T.onD_pointD h hm hn s)

private lemma expr_tilt [NeZero q] (o : T.Over) (h : m ≤ q*n) (r) :
    expr P ((T.onD h).r0 r) = inflate q h (expr P r) := by
  refine eq_of_good P fun hm s a ↦ ?_
  have hn : 0 < n := Nat.pos_of_ne_zero (fun e ↦ by subst n; simp at h; omega)
  let p := P.ptD hm s
  let f := T.onD h
  let φ : (p.push f).O →ₐ[k] p.O := ⟨p.mapO f, by
    intro c
    change p.mapO f ((p.push f).r0 ((P.baseD n).spR0 c)) = p.r0 ((P.baseD m).spR0 c)
    rw [← eval_r0, ← Hom.comp_spR0, show f ≫ P.baseD n = P.baseD m from o.onD h]⟩
  have g := expr_good P r hn s a
  rw [← push_ptD P T o h hm] at g
  rw [MarkMatch, spot, reindex_inflate, eval_r0]
  refine Matches.mono (Matches.inflate_map g φ q h ?_ ?_ (nil ..)) (nil ..)
    (Nat.le_mul_of_pos_left a (NeZero.pos q))
  · change p.mapO f ((p.push f).r0 _) = _
    rw [← eval_r0, T.xR0_map h, map_pow]
  · change p.mapO f ((p.push f).r0 _) = _
    rw [← eval_r0, T.axisR0_map h, map_pow]

private def build : P.Expansion where
  map := exprAlg P
  spec {n} r z := P.hasExpansion_iff_markMatch.trans <| show Good P r z ↔ expr P r = z from
    ⟨eq_of_good P, by rintro rfl; exact expr_good P r⟩
  x _ := expr_x P
  axis b _ := expr_axis P b
  cut {m n} h r := by
    have := expr_tilt P (Tilt.id P) (Tilt.id_over P) (show m ≤ 1*n by simpa) r
    rw [inflate_one] at this
    exact this
  tilt T o h r := expr_tilt P T o h r

end MakeExpansion

instance expansionLaw : ExpansionLaw where
  nonempty P := ⟨MakeExpansion.build P⟩

end OAI.AlgebraicGeometry.FunctionFieldBSD.Panel
