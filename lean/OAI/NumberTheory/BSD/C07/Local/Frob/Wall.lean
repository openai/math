module
public import OAI.NumberTheory.BSD.AG.Deck.API
import OAI.NumberTheory.BSD.AG.Metric.DyadFrob
import OAI.NumberTheory.BSD.AG.Deck.ShiftMore
public import OAI.NumberTheory.BSD.C07.Local.Frob.Padic
public import OAI.NumberTheory.BSD.C07.Local.Frob.Encode
public import OAI.NumberTheory.BSD.AG.PMark.Defs
public import OAI.NumberTheory.BSD.AG.Metric.ArithFrob
public import OAI.NumberTheory.BSD.AG.Metric.ValRing

/-!
# An integral packet multiplier

Represent the ordinary packet wall as powers of a single polynomial of
degree the period. Use the deck description: for k-torsion labels and
degree d=2k², deck translation can be written by a universal formula in
the scale unit for k. This also constructs the wall over the valuation
ring, given a point over that ring.
-/

noncomputable section
@[expose] public section

namespace OAI.NumberTheory.BSD.C07.Frob

attribute [-instance] IntermediateField.instModuleSubtypeMem
  IntermediateField.instSMulSubtypeMem Subsemiring.instModuleSubtypeMem

open AG Curve
open RankCircuits.EC (Geo Pt)

section
variable {E : Geo}

/-- Unshifted section, in the k-pull presentation. -/
def originDeck (E : Geo) (k : ℕ) : Val (Curve E) :=
  (scaleUnit E k)⁻¹.val ^ 2 * Z E ^ (2*k^2)

/-- Deck-shifted section, with natural line identification.
The argument q is the negative of the label. -/
def wall {A : LR} (k : ℕ) (q : Curve E A) : Raw E A :=
  (Hom.snd ..).val (scaleUnit E k).val ^ 2 *
    (Hom.snd .. + (test q).comp (Hom.fst ..)).val (originDeck E k)


variable {A B : LR}

lemma wall_apply (k : ℕ) (q : Curve E A) {R : LR} (x : FamilyE E A R) :
    wall k q x = (scaleUnit E k).val x.2 ^ 2 *
      originDeck E k (x.2 + (Curve E).map x.1 q) := rfl

lemma extend_wall (k : ℕ) (q : Curve E A) (f : A →+* B) :
    extend f (wall k q) = wall k ((Curve E).map f q) := by
  ext R x
  change wall k q (x.1.comp f,x.2) = _
  rw [wall_apply, wall_apply, ← Space.map_comp]

variable [CubeAPI]

/-- Identification from the k-pull line. -/
def deckIso {X : Space} (k : ℕ) (r : Hom X (Curve E)) :
    ((2:ℕ) • (θ E).pull (k • r)).Iso ((2*k^2) • (θ E).pull r) :=
  ⟨Units.map r.val.toMonoidHom (scaleUnit E k) ^ (2:ℕ), scale_pull r 2 k⟩

lemma originDeck_id {X : Space} (k : ℕ) (r : Hom X (Curve E)) :
    (deckIso k r).val * r.val (originDeck E k) = r.val (Z E) ^ (2*k^2) := by
  rw [originDeck, map_mul, map_pow, map_pow, ← mul_assoc]
  change ((r.val _)^2 * _) * _ = _
  rw [← mul_pow, ← map_mul, Units.mul_inv, map_one, one_pow, one_mul]


variable [ThetaAPI]

lemma section_originDeck {X : Space} (k : ℕ) (r : Hom X (Curve E)) :
    ((2:ℕ) • (θ E).pull (k • r)).Section (r.val (originDeck E k)) := by
  have h := (deckIso k r).symm.transport ((section_pull_Z r).pow (2*k^2))
  rwa [← originDeck_id, ← mul_assoc, mul_comm _ (deckIso _ _).val, Line.Iso.val_mul_symm, one_mul] at h

lemma on_wall {k : ℕ} {q : Curve E A} (hq : k • q = 0) :
    On (wall k q) (2*k^2) := by
  let r := Hom.snd (Spec A) (Curve E)
  let s := (test q).comp (Hom.fst (Spec A) (Curve E))
  have h : k • s = 0 := by
    ext R x
    rw [Hom.nsmul_apply]
    change k • (Curve E).map x.1 q = 0
    rw [← Space.map_nsmul, hq, Space.map_zero]
  have t := section_originDeck k (r+s)
  rw [smul_add, h, add_zero] at t
  exact (deckIso k r).transport t


section
variable [EncodeAPI] [stage.GradeAPI]

lemma pack_shift (E : Geo) (x : ℝ) (k : ℕ) (T : Axis → Pt)
    (ψ : MarkVal → MarkVal)
    (hψ :
      let L := deckLine E {tag x} k ((2:ℕ) • (tag x).sq)
      ∀ s, L.Section s →
        ψ (encode L s) = encode L ((stage.shift E ShaFiniteness.alg _ T).val s)) :
    pack x (2*k^2) (wall k (ofPtAt E ShaFiniteness.alg (T (tag x)))) =
      ψ (markZ E (tag x) ^ (2*k^2)) := by
  dsimp only at hψ
  rw [deckLine, stage.line_axis_nsmul, Line.nsmul_pull, ← Line.pull_comp, stage.coord_comp_mul,
    natCast_zsmul] at hψ
  let i := tag x
  let J : Scope := {i}
  let r := coord E J x
  let L := (2:ℕ) • (θ E).pull (k • r)
  let M := (2*k^2) • (θ E).pull r
  let e : L.Iso M := deckIso k r
  let s := r.val (originDeck E k)
  let q := ofPtAt E ShaFiniteness.alg (T i)
  let g := stage.shift E ShaFiniteness.alg J T
  have hi : i ∈ J := Finset.mem_singleton_self _
  have iso t : encode M (e.val * t) = encode L t := by
    have hz : r (stage.kOrigin E false J) = 0 :=
      stage.coord_origin (R := LR.of Kalg) (RingHom.id Kalg)
    rw [encode_iso]
    change ((scaleUnit E k).val (r (stage.kOrigin E false J)) ^ 2 : Kalg) • _ = _
    rw [hz, (scale_spec E k).rigid, one_pow, one_smul]

  have e0 : encode L s = markZ E i ^ (2*k^2) := by
    have eq : e.val * s = r.val (Z E) ^ (2*k^2) := originDeck_id k r
    rw [← iso, eq, ← encode_markZ E false hi, ← encode_pow]
    rfl
  have e1 : (single E x).val (wall k q) = e.val * g.val s := by
    ext R p
    have h : r (g p) = r p + (Curve E).map p.1 q :=
      stage.coord_shift E ShaFiniteness.alg J T hi p
    change _ = _ * originDeck E k (r (g p))
    rw [h]
    rfl
  change encode M _ = ψ (markZ E i ^ _)
  rw [e1, iso, ← e0]
  exact (hψ s (section_originDeck k r)).symm
end
end

open ShaFiniteness IsLocalRing AG.Air

variable {E : Geo} {p : Nat.Primes} {e : Pad p}

lemma phi_of_coeff {k : Type} [CommRing k] (p : Nat.Primes) [CharP k p.val]
    {z w : Patch E k} (h : ∀ i, wtCoeff i z = (wtCoeff i w)^p.val) :
    phi p z = w ^ p.val := by
  have : ExpChar k p.val := ExpChar.prime p.property
  have : ExpChar (Patch E k) p.val := ExpChar.prime p.property
  have he : z = Air.map (frobenius k p.val) w :=
    wt_ext fun i => by rw [wtCoeff_map, frobenius_def, h]
  rw [he]
  suffices (phi p).comp (Air.map (frobenius k p.val)) =
      frobenius (Patch E k) p.val from RingHom.congr_fun this w
  apply Air.hom_ext <;> simp [phi_algebraMap, phi_x, phi_y, frobenius_def]

/-- If two integral wall polynomials encode labels P, P', related by
arithmetic Frobenius σ(P')=P, their reductions are related. -/
lemma phi_wall [CoordAPI] [PtAPI] {P : Dyad} {k : ℕ}
    {z w : Patch E (valRing Kalg e)}
    (hz : Rep (wall k (ofPt E (-(dyadFrob E e P : Pt)))) (Air.map (valRing.emb _ e) z))
    (hw : Rep (wall k (ofPt E (-(P : Pt)))) (Air.map (valRing.emb _ e) w)) :
    phi p (Air.map (residue _) z) = (Air.map (residue _) w)^p.val := by
  let g := (arithFrob e).toRingHom
  have hg : (Curve E).map g (ofPt E (-P)) = ofPt E (-(dyadFrob E e P : Pt)) := by
    rw [coe_dyadFrob, ← map_neg]
    exact test_auto_ofPt ..
  have h := hw.extend g
  erw [extend_wall (B:=.of ℂ), hg] at h
  apply phi_of_coeff
  intro i
  have he := congrArg (wtCoeff i) (hz.unique h)
  simp only [wtCoeff_map] at he
  rw [wtCoeff_map, wtCoeff_map, ← map_pow, ← sub_eq_zero, ← map_sub,
    valRing.residue_zero_iff, map_sub, map_pow, he]
  exact arithFrob_congr e _ (valRing.bound _)


open Lit

lemma dyad_order (P : Dyad) : IsOfFinAddOrder (P : Pt) := by
  obtain ⟨n,hn⟩ := P.exists_mem_grid
  exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr
    ⟨_, pow_pos (by decide) _, RankCircuits.EC.mem_grid.mp hn⟩

/-- Specification of the period wall polynomial. -/
structure Wall (P : Dyad) (z : Patch E (valRing Kalg e)) : Prop where
  wt : Wt z (pmarkPeriod P)
  overC : Rep (wall (addOrderOf (P : Pt)) (ofPt E (-(P : Pt)))) (Air.map (valRing.emb _ e) z)
  form (x : ℝ) {r : ℚ} (hr : 0 ≤ r) :
    let w : ℚ := pmarkPeriod P * r
    Form x w (fun D => pmark E .E (tag x).row P (powerNat w D)) (power z r)

lemma orderFrob (E : Geo) (e : Pad p) (P : Dyad) :
    addOrderOf (dyadFrob E e P : Pt) = addOrderOf (P : Pt) :=
  addOrderOf_injective (E.auto (arithFrob e)).toAddMonoidHom (E.auto _).injective (P : Pt)


lemma periodFrob (E : Geo) (e : Pad p) (P : Dyad) :
    pmarkPeriod (dyadFrob E e P) = pmarkPeriod P := by
  rw [pmarkPeriod, pmarkPeriod, orderFrob]

lemma Wall.red [CoordAPI] [PtAPI]
    {z w : Patch E (valRing Kalg e)} {P : Dyad}
    (hz : Wall (dyadFrob E e P) z) (hw : Wall P w) :
    phi p (Air.map (residue _) z) = (Air.map (residue _) w)^p.val :=
  phi_wall (by rw [← orderFrob E e P]; exact hz.overC) hw.overC

abbrev dyOrd (P : Dyad) := addOrderOf (P : Pt)

private lemma wall_aux [CoordAPI] [PtAPI] [CubeAPI] [ThetaAPI] [MonomialAPI]
    [PMarkAPI] (P : Dyad) [Smooth E (valRing Kalg e)]
    (hmark : ∀ x : ℝ,
      pack x (pmarkPeriod P) (wall (dyOrd P) (ofPtAt E alg (-(P:Pt)))) =
        pmark E .E (tag x).row P (pmarkPeriod P))
    (q : Curve E (.of (valRing Kalg e))) (hq : dyOrd P • q = 0)
    (he : (Curve E).map (valRing.emb _ e) q = ofPt E (-(P:Pt))) :
    ∃ z : Patch E (valRing Kalg e), Wall P z := by
  let A := valRing Kalg e
  have hd : (Curve E).map A.subtype q = ofPtAt E alg (-(P:Pt)) := by
    conv => rhs; rw [← toPt_ofPt E (-(P:Pt)), ← he]
    erw [(Curve E).map_comp (S:=.of Kalg) (T:=.of ℂ) alg.val.toRingHom A.subtype q]
    exact (ofPtAt_toPt E alg _).symm
  let t := wall (dyOrd P) q
  have ht : On t (pmarkPeriod P) := on_wall hq
  refine ⟨poly t, ht.rep.wt ht, ?_, ?_⟩
  · rw [← he, ← extend_wall]
    exact ht.rep.extend _
  intro x r hr
  unfold Form
  dsimp only
  filter_upwards [eventually_powerNat_natCast_mul hr (pmarkPeriod P)] with D h
  rw [h, pmark_mul E _ _ dvd_rfl, Nat.mul_comm]
  refine ⟨_, ht.pow _, ht.rep.pow _,?_⟩
  have hm : extend A.subtype t = wall (dyOrd P) (ofPtAt E alg (-(P:Pt))) :=
    (extend_wall (B:=.of Kalg) ..).trans (congrArg _ hd)
  rw [wrap, map_pow, pack_pow, hm, hmark]


lemma lift_dyad [CoordAPI] [PtAPI] (hp : E.Good p) (e : Pad p) (P : Dyad) :
    ∃ q : Curve E (.of (valRing Kalg e)),
      (Curve E).map (valRing.emb _ e) q = ofPt E P := by
  rcases eq_or_ne (P : Pt) 0 with hz|hz
  · exact ⟨0, by rw [hz, map_zero, Space.map_zero]⟩
  let A := valRing Kalg e
  have := valRing.smooth Kalg e hp
  obtain ⟨hd₁,hd₂⟩ := mem_defined.mp
    (stage.defined_alg E (dyad_order P).addOrderOf_pos.ne' (addOrderOf_nsmul_eq_zero _))
  let X : A := ⟨⟨_,hd₁⟩,dyad_x_le_one hp e P⟩
  let Y : A := ⟨⟨_,hd₂⟩,dyad_y_le_one hp e P⟩
  let f := valRing.emb Kalg e
  have hr : HasRep (ofPt E P) (f 1) (f X) (f Y) := by
    have h := hasRep (ofPt E P)
    obtain ⟨ha,hb,hc⟩ := coords_ofPt E hz
    rw [ha,hb,hc] at h
    rw [map_one]
    exact h
  have ha : IsRaw E 1 X Y :=
    ⟨by
        apply valRing.emb_injective
        simp only [map_pow, map_mul, map_add, map_intCast]
        exact hr.raw.equation,
      .inl isUnit_one, fun h => absurd this h⟩
  obtain ⟨q,hq⟩ := exists_hasRep (R:=.of A) ha
  exact ⟨q,(hq.map (S:=.of ℂ) f).eq hr⟩

lemma pack_wall [DeckAPI] [PMarkAPI] [stage.GradeAPI] [CubeAPI] [ThetaAPI] [EncodeAPI]
    (E : Geo) (x : ℝ) (P : Dyad) :
    pack x (pmarkPeriod P) (wall (dyOrd P) (ofPtAt E alg (-(P:Pt)))) =
      pmark E .E (tag x).row P (pmarkPeriod P) := by
  let i := tag x
  let k := dyOrd P
  let W := (2:ℕ) • i.sq
  let T := Function.update (0:Axis → Pt) i (-(P:Pt))
  have hk : k ≠ 0 := (dyad_order P).addOrderOf_pos.ne'
  have hi : T i = -(P:Pt) := Function.update_self ..
  have ht : k • T = 0 := by
    funext j
    change k • T j = 0
    rcases eq_or_ne j i with rfl|h
    · rw [hi, smul_neg, addOrderOf_nsmul_eq_zero, neg_zero]
    · simp [T,h]
  have hw : RawWidth false W := i.rawWidth.nsmul _
  have hj : W.In {i} := (.smul (.sq (Finset.mem_singleton_self _)) _)
  have hψ := pack_shift E x k T (deck E (k^2 • W) T)
    (fun _ hs => deck_encode hw hj hk ht hs)
  have he : k^2 • W = pmarkPeriod P • FMat.outer i.row := by
    rw [show W = _ from rfl, ← mul_smul, Nat.mul_comm]
    rfl
  erw [hi] at hψ
  rw [he] at hψ
  exact hψ.trans (pmark_axis E i (dyad_order P) dvd_rfl).symm

lemma wall_exists [DeckAPI] [PMarkAPI] [stage.GradeAPI] [CubeAPI] [ThetaAPI] [EncodeAPI]
    [CoordAPI] [PtAPI] [MonomialAPI]
    (hp : E.Good p) (e : Pad p) (P : Dyad) :
    ∃ z : Patch E (valRing Kalg e), Wall P z := by
  have := valRing.smooth Kalg e hp
  obtain ⟨q,hq⟩ := lift_dyad hp e (-P)
  change _ = ofPt E (-(P:Pt)) at hq
  refine wall_aux P (fun x => pack_wall E x P) q ?_ hq
  apply Curve.map_injective (S:=.of ℂ) E (valRing.emb_injective (F:=Kalg) (e:=e))
  rw [Space.map_nsmul, Space.map_zero, hq, ← map_nsmul, dyOrd, smul_neg,
    addOrderOf_nsmul_eq_zero, neg_zero, map_zero]

end OAI.NumberTheory.BSD.C07.Frob
