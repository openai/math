module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Cadence.Stage
public import OAI.NumberTheory.Langlands.Provision
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Diagonal.Diagonal
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExistAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Flattening.Flatten
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.Mor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PassLaw
import OAI.NumberTheory.Langlands.WireSys.Sub.Intrinsic

/-! # Proof of limit motions -/

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Cadence

open ArithmeticIntersections Arith
open scoped Ac

/-! ## Scalar compatibility -/

section

open ED

variable {I : Type} {U : UFrame I}

public lemma send_scalar {G : Type} [Group G] [TopologicalSpace G]
    {R : Arith} [R.NeutralTensor] {P : PrimePlaces R}
    (m : PrimeMotion P G) (s : Scalar R) (close : Bool) (a) :
    (send m close).cT.mapUnit (m.scalar s close a) = s a := by
  refine ((m.horiz close).realize.mapUnit_base (s a)).trans ?_
  change aid _ ≫ₐ s a ≫ₐ aid _ = s a
  simp

public lemma move_scalar {G : Type} [Group G] [TopologicalSpace G]
    {R : Arith} [R.NeutralTensor] {P : PrimePlaces R}
    (m : PrimeMotion P G) (s : Scalar R) (close : Bool) (z a) :
    (move m close z).cT.mapUnit (m.scalar s close a) = m.scalar s close a :=
  (m.D.translate close z).mapUnit_base (s a)

section

variable {R T : Arith} {u : Power U R T}

public lemma diagonal_chime {φ : Map R T} (d : Diagonal u.pass φ) (s : Scalar R) (a) :
    φ.cT.mapUnit (s a) = chime u s a := by
  have h := d.mor R.unit R.unit (s a)
  rw [d.unit, Bridge.via_mor] at h
  change φ.cT.unit.inv ≫ₐ chime u s a ≫ₐ φ.cT.unit.hom = φ.cT.map (s a) at h
  simp [TFun.mapUnit, ← h]

end

section

variable {R S : I → Arith} {T T' : Arith}
variable {s : ∀ i, Scalar (R i)} {t : ∀ i, Scalar (S i)}
variable {u : Passage U R T} {v : Passage U S T'}

public lemma valid_chordUnit (u : Passage U R T) (hs : ∀ i, (s i).Valid) :
    (chordUnit u s).Valid where
  add a b := by
    simp only [chordUnit, fun i => (hs i).add]
    rw [Bridge.mor_add]
  mul a b := by
    simp only [chordUnit, fun i => (hs i).mul]
    rw [← Bridge.mor_seq]
  one := by
    simp only [chordUnit, fun i => (hs i).one]
    exact u.unit.mor_aid

variable {f : ∀ i, TMap (R i) (S i)} {c : ℝ} {m : TMap T T'}

public lemma ByTerms.map_chordUnit (k : ByTerms u v f m)
    (e : ∀ i a, (f i).cT.mapUnit (s i a) = t i a) (a) :
    m.cT.mapUnit (chordUnit u s a) = chordUnit v t a := by
  apply m.cT.unit.hom_isIso.cancel_right.mp
  rw [m.cT.mapUnit_unit]
  change m.tc.unit.hom ≫ₐ m.c.map (chordUnit u s a) = chordUnit v t a ≫ₐ m.tc.unit.hom
  unfold chordUnit
  rw [← k.unit, ← k.mor, ← Bridge.mor_seq, ← Bridge.mor_seq]
  refine congrArg _ (funext fun i => ?_)
  rw [← e i a]
  exact ((f i).cT.mapUnit_unit _).symm

public lemma Sweep.similarity (k : Sweep u v f c m)
    (hs : ∀ i, (s i).Valid) (ht : ∀ i, (t i).Valid)
    (e : ∀ i a, (f i).cT.mapUnit (s i a) = t i a) :
    (chordUnit u s).Similarity (chordUnit v t) m.bundleT c :=
  ⟨valid_chordUnit u hs, valid_chordUnit v ht,
    m.target_preserves (k.terms.some.map_chordUnit e),
    fun _ => k.rank _, fun _ => k.deg _, k.pos⟩

end

section
variable {J : I → Type} {L : ∀ i, UFrame (J i)}
variable {R : ∀ i, J i → Arith} {T : I → Arith} {V F : Arith}
variable {u : ∀ i, Passage (L i) (R i) (T i)}
variable {v : Passage U T V} {w : Passage (U.bind L) (rows R) F}
variable {m : Map V F}

public lemma flatten_chordUnit (d : Flattening u v w m)
    (s : ∀ i j, Scalar (R i j)) (a) :
    m.cT.mapUnit (chordUnit v (fun i => chordUnit (u i) (s i)) a) =
      chordUnit w (fun ij => s ij.1 ij.2) a := by
  have h := d.mor (fun i => (u i).unit) v.unit (fun i => (u i).unit) v.unit
    (fun i j => s i j a)
  rw [d.unit, Bridge.via_mor] at h
  change m.cT.unit.inv ≫ₐ chordUnit w (fun ij => s ij.1 ij.2) a ≫ₐ m.cT.unit.hom =
    m.cT.map (chordUnit v (fun i => chordUnit (u i) (s i)) a) at h
  simp [TFun.mapUnit, ← h]

end

end

/-! ## Moving in unrestricted limits -/

section

open ED Filter Topology

lemma exists_power {I : Type} [LimitsAPI] (U : UFrame I) [U.CI]
    (R : Arith) [R.Compatible] : ∃ T, Nonempty (Power U R T) := by
  obtain ⟨T,u,_⟩ := LimitsAPI.wide U (fun _ => R)
  exact ⟨_,⟨u⟩⟩

section

variable {I : Type} {U : UFrame I}
variable {G : Type} [Group G] [TopologicalSpace G]
variable {R : Arith} [R.NeutralTensor] {P : PrimePlaces R}
variable {m : PrimeMotion P G} {close : Bool} {s : Scalar R}
variable {T S : Arith}
variable {u : Power U (m.horiz close).R T} {v : Power U R S}

theorem play (law : SweepLaw) (sync : Synchrony)
    (d : DanceDeck m close) (hs : s.Valid) :
    Scene m close s u v := by
  let := d.ambient
  let := d.compatible
  have hh := m.D.sub.scalar_valid hs close
  have az : Zoom (send m close) 1 := law.of_strong _ d.horiz.strong
  have zoom z : Zoom (move m close z) z.scale := by
    have h := d.translate.seq_inv z⁻¹
    rw [inv_inv] at h
    refine law.of_equivalence _ _ z.scale_pos (d.translate.rank z) ?_ (move m close z⁻¹)
      ⟨(d.translate.seq_inv z).some.toIso⟩ ⟨h.some.toIso⟩
    intro X
    simpa using d.translate.affine z X
  refine {
    left := u.compatible
    right := v.compatible
    zoom := zoom
    az := az
    realize := law.sweep u v (fun _ => az) tendsto_const_nhds zero_lt_one
    isometric := fun r => r.similarity (fun _ => hh) (fun _ => hs)
      (fun _ => send_scalar m s close)
    translate := fun {z y} h => law.sweep u u (fun i => zoom (z i))
      ((TimeGroup.continuous_scale.tendsto _).comp h) y.scale_pos
    similarity := fun {z y f} r => r.similarity (fun _ => hh) (fun _ => hh)
      (fun i => move_scalar m s close (z i))
    one := fun r => sync.unit r.terms.some (fun _ => ⟨d.translate.one.some.toIso⟩)
    seq := fun {z _ _ z' _ _ _} r r' t => sync.seq r.terms.some r'.terms.some t.terms.some
      (fun i => ⟨(d.translate.seq (z i) (z' i)).some.toIso⟩)
  }

end

public theorem LimitMotions.complete [ProvisionAPI] [LimitsAPI]
    (law : SweepLaw) (sync : Synchrony) : LimitMotions := by
  intro G _ _ _ _ _ L I U R P t _ l m s close _ fair hs full
  have d := (ProvisionAPI.get fair close full).toDanceDeck
  let := d.ambient
  let := d.compatible
  exact ⟨exists_power ..,exists_power ..,fun _ _ => play law sync d hs⟩

end

end OAI.NumberTheory.Langlands.FundamentalCurve.Cadence
