module

public import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Etch
public import OAI.NumberTheory.Langlands.BlochKato.TP.TagSum
public import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Cushion

/-!
# Global peek test of movement

We can synthesize patch operations from ordinary tinted moves because the
latter, read on caps in peek coordinates, satisfy the crossing test.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open Studio Local ENV DC

variable {R : Type} [Ring R] {I : Type} [Fintype I]

namespace Studio.Fabric.Spokes

variable {D : Type} [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
    {F G H : Fabric R D}
    (s : F.Spokes G I)
    {S : List (ℝ →+o D)} {K L : Set D} {d t a b : D}

theorem capCol_to (k : F.CapTo S K d S L t) (z) :
    across k.map (s.capCol S K d z) =
      s.capCol S L t ((s.capTo k).map.f z) :=
  funext fun i => (s.capPr_to k i z).symm

theorem capCol_zmat {J : Type} [Fintype J] (v : F.Spokes H J) (Z : Matrix I J ℤ) (z) :
    s.capCol S K d (((s.zmat v K Z).capMap S (add_zero d).le).f z) =
      zglide Z (v.capCol S K d z) := by
  funext i
  ext r h
  rw [← across_apply,← across_apply,across_zglide,capCol_eval,capCol_eval,
    Op.capEval_map,cut_zmat,zglide,glide_int]
  exact slot_zmat ..

/-- Cap columns of two operators agree under a cap cover where they match. -/
theorem capCol_same (j : G.Covers K L) (k : F.CapTo S K t S L t)
    (i : H.CapTo S K d S L d) {u : H.Op G K a} {v : H.Op G K b}
    (h : (u.restrict j).Matches (v.restrict j)) (pa : d + a ≤ t) (pb : d + b ≤ t) (z) :
    across k.map (s.capCol S K t ((u.capMap S pa).f z)) =
      across k.map (s.capCol S K t ((v.capMap S pb).f z)) := by
  rw [capCol_to,capCol_to,← u.capMap_restrict j i,← v.capMap_restrict j i,
    h.capMap_eq S pa pb]

end Studio.Fabric.Spokes

namespace ENV.Coat

open Fabric Armor Shader
open scoped LiftChain

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
  {X : Warp R (Paint K)}
  {p : ℕ} [Fact p.Prime] [DecidableEq I]
  {ρ : AbsGal ℚ →* Matrix I I ℤ_[p]}
  {x y m : ℕ} {E : Seam K}
  {r d d' t : Paint K}
  {M : Matrix I I ((X.F m).Op (X.F m) {seam x y E} r)}
  {S : Shader p I} {T : Staff X I} {O : Coat S T}
  {ax cx ay cy l h b : ℝ}
  {g : Gleam p X (tack K)}

local notation "V" => Gleam.venue g x y E
local notation "sp" => Fabric.powSpokes (X.F m) I
local notation "L" => ({seam x y E} : Set (Paint K))
local notation "e" => timer p (tack K x)
local notation "peekY" => peekAt O y ay cy m L
local notation "dy" => due O y ay cy m

variable (O ay cy M) in
/-- The meromorphic tinted operator on patch coefficients. -/
abbrev bib : ((T.patch y ay cy).F m).Op ((X.F m).pow I) L (dy + r) :=
  ((sp).block sp M).comp peekY


local notation "raw" => bib M O ay cy

private theorem etch_piece
    (nn : 0 ≤ E) (mr : 0 ≤ r) (mM : Tinted m ρ M)
    (F : GField) (σ : F.G) (Z : Matrix I I ℤ)
    (k : ∀ z, E.piece F σ z ≠ 0 → Prints m Z (ρ (TimeGroup.gal K z)))
    (pay : d + (dy + r) ≤ t) (pk : d + dy ≤ t) (z) :
    across ((V).pieceMap nn F σ m t)
        ((sp).capCol [e] L t (((raw).capMap [e] pay).f z)) =
      across ((V).pieceMap nn F σ m t)
        (zglide Z ((sp).capCol [e] L t (((peekY).capMap [e] pk).f z))) := by
  have b := Seam.piece_nonneg nn F σ
  have c := Seam.piece_le nn F σ
  let j := edgeCover ((X.F m).pow I) x y b c
  have h : ((raw).restrict j).Matches ((((sp).zmat sp L Z).putL peekY).restrict j) := by
    rw [bib,etch_peek mr mM b c k, Op.restrict_putL _ _ j j,
      Spokes.restrict_zmat,peekAt_res]
    exact (Op.Matches.refl _).pay_left _
  refine ((sp).capCol_same j ((V).piece_capTo nn F σ m t)
    ((edgeCover _ x y b c).capTo _ _) h pay pk z).trans ?_
  rw [Op.putL,Op.capMap_pay,Op.capMap_comp _ _ _ pk (add_zero t).le,
    Hom.comp_f,LinearMap.comp_apply,Spokes.capCol_zmat]


/-- The pull test. Input decoded on the Y endpoint, output decoded via
an arbitrary Hop, output peeked by a tint. -/
theorem Cushioned.test (c : O.Cushioned ρ g)
    (hc : Continuous ρ)
    (res : ∀ z, ρ ((base p).galMap z) = S.ρ z)
    (tune : (V).Tuned l h b)
    (mr : 0 ≤ r) (mM : Tinted m ρ M)
    {H} (hop : S.Hop V ax cx ay cy (d := d) (d' := d') H)
    (hi : d' ≤ t) (pay : d + (dy + r) ≤ t)
    (q : (X.F m).CapGuard (timer p (tack K y)) [e] L) (z) :
    S.Tech ρ ax cx m ((V).capL m t)
      (across ((V).up m hi)
        (matVec (H.map (·.f m)) (O.cabin y ay cy m q d z)))
      ((sp).capCol [e] L t (((raw).capMap [e] pay).f z)) := by
  have pk : d + dy ≤ t :=
    (add_le_add le_rfl (le_add_of_nonneg_right mr)).trans pay
  let nn := tune.sash.nonneg
  have yread : S.Tech ρ ay cy m (tune.Ract m t)
      (across ((V).up m (hop.le.trans hi)) (O.cabin y ay cy m q d z))
      ((sp).capCol [e] L t (((peekY).capMap [e] pk).f z)) :=
    c.tech q pk (hop.le.trans hi) z
  obtain ⟨F,cross,pr⟩ := ((hop.global_piece tune.toPairGood nn hc hi yread res).and
    (eventually_factors_proj (locallyConstant_print m hc))).exists
  unfold Tech
  funext i
  apply tune.detect F
  intro σ
  obtain ⟨a,rfl⟩ := F.surjective_proj σ
  let Z := shot m (ρ a)
  have k : ∀ u, E.piece F (F.proj a) u ≠ 0 → Prints m Z (ρ (TimeGroup.gal K u)) :=
    fun u hu => Prints.iff_map.mpr
      ((pr (E.monoHue_piece F (F.proj a) u hu)).trans (Prints.iff_map.mp (prints_shot _ _)))
  let φ := ((V).part F (F.proj a)).capL m t
  have e₀ (v) :
      across ((V).pieceMap nn F (F.proj a) m t)
        (glide ((V).capL m t) (S.steep ρ ax m) v) =
      glide φ (S.steep ρ ax m)
        (across ((V).pieceMap nn F (F.proj a) m t) v) :=
    (glide_across _ _ _ (fun l => (Hom.ext_apply ((V).piece_left nn F _ m t l)).symm) _ _).symm
  rw [← across_apply, ← across_apply, e₀, etch_piece nn mr mM F _ Z k pay pk, ← e₀,
    cross a (prints_shot _ _)]

end ENV.Coat
end OAI.NumberTheory.Langlands.BlochKato.TP
