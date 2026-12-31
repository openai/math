module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Raw.Raw
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Goes.Emulate
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Alit
import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Transfer.Boost
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Cover
import OAI.NumberTheory.Langlands.BlochKato.TP.DC.MVProd

/-!
# Migration theorem

Although migration goes from a standard-depth construction to a
nonstandard-depth one, wide twists have the same cohomology, and
this propagates back along CRT squares. Moreover, injectivity on
regular slots follows by padding and appealing to the H⁰ comparison.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

public section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open Function DC Scale Studio Filter
open scoped ENNReal

namespace Studio.Fabric.Goes

variable {R : Type} [Ring R]

lemma atW_zero {D : Type} [PartialOrder D] {F G : Fabric R D} {f : F.A ⟶d G.A}
    (hf : F.Goes G f) (hi : Injective f.f)
    (pos : G.Pos) (d) (hW : (F.W d).map f.f = G.W d) :
    Bijective ((hf.atW d).H 0) := by
  constructor
  · intro x y h
    obtain ⟨x,rfl⟩ := mkH_surjective _ _ x
    obtain ⟨y,rfl⟩ := mkH_surjective _ _ y
    rw [Hom.H_mkH, Hom.H_mkH] at h
    have e := (pos.w d).inj h
    apply congrArg
    exact Subtype.ext (Subtype.ext
      (hi (congrArg Subtype.val (congrArg Subtype.val e))))
  · intro y
    obtain ⟨y,rfl⟩ := mkH_surjective _ _ y
    obtain ⟨z,rfl⟩ := (G.Wcycles d).surjective y
    obtain ⟨x,hx,e⟩ := hW.ge z.property
    refine ⟨mkH _ _ (F.Wcycles d ⟨x,hx⟩), ?_⟩
    rw [Hom.H_mkH]
    exact congrArg _ (Subtype.ext (Subtype.ext e))

variable {P S B : Type}
  [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
  [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [Turn S]
  [AddCommGroup B] [Lattice B] [IsOrderedAddMonoid B]
  {F G : Fabric R (Twist P S)} {f : F.A ⟶d G.A} {t : Bed P S B}

lemma quasi_alit (hf : F.Goes G f) (hi : Injective f.f)
    (fa : F.Alit t) (ga : G.Alit t)
    (hW : ∀ d, (F.W d).map f.f = G.W d) :
    ∀ d, (hf.atW d).Quasi := by
  refine fa.ok.wider_induction (fun d => (hf.atW d).Quasi) ?_ ?_
  · intro d hd i
    by_cases h : i = 0
    · subst i
      exact hf.atW_zero hi ga.pos d (hW d)
    · have : Subsingleton ((F.w d).cx.H i) :=
        (fa.pos.w d).pure (fa.wide hd) i h
      have : Subsingleton ((G.w d).cx.H i) :=
        (ga.pos.w d).pure (ga.wide hd) i h
      exact ⟨fun _ _ _ => Subsingleton.elim .., fun _ => ⟨0, Subsingleton.elim ..⟩⟩
  · intro d i a b _ _ h fa' fb' fab'
    have cf := fa.covered i h
    have cg := ga.covered i h
    have p : d ≤ d + mark i a := le_add_of_nonneg_right cf.left
    have q : d ≤ d + mark i b := le_add_of_nonneg_right cf.right
    have r : d + mark i a ≤ d + mark i a + mark i b := le_add_of_nonneg_right cf.right
    have s : d + mark i b ≤ d + mark i a + mark i b := add_le_add_left p _
    exact (cf.mv_inc p q r s rfl rfl rfl).quasi_left (cg.mv_inc p q r s rfl rfl rfl)
      _ (hf.atW _) (hf.atW _) (hf.atW _)
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) fa' fb' fab'

end Studio.Fabric.Goes

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
variable {E : ℕ → Point} {s : ℕ → ℝ≥0∞} {κ : ℕ → Cardinal.{0}}
variable {P : Packets K} {b : ℕ → ℝ} {T : Point.Transfer E uf.ultra s κ} {I : ℕ → Type}

variable (T) in
lemma Point.Transfer.fleet_alit (F : ∀ n, I n → Fabric (E n).R (Paint K))
    (ok : (P.hbed I b).OK)
    (h : ∀ᶠ n in uf.f, ∀ i, (F n i).Alit (P.bed b)) :
    (T.fleet F).Alit (P.hbed I b) where
  ok := ok
  pos := T.fleet_pos F (h.mono fun _ h i => (h i).pos)
  covered := T.fleet_covered F (h.mono fun _ h i => (h i).covered)
  wide {d} hd j hj := by
    apply (T.wChart F (draw d)).van
    filter_upwards [h, (draw d).hot hd] with n h hd i
    exact (h i).wide (hd i) j hj

namespace Studio.Raw.OK

variable {U : Raw P b T} (h : U.OK)
  (lit : (U.F I).Alit (P.hbed I b))
  (rows : ∀ n, (U.base n).Alit (P.bed b))

include lit rows

theorem emulates : (h.migrate_goes I).Emulates := by
  have pool : (U.pool I).Alit (P.hbed I b) :=
    T.fleet_alit _ lit.ok (Eventually.of_forall fun n _ => rows n)
  have q := (h.migrate_goes I).quasi_alit (U.migrate_injective I) lit pool h.map_W
  refine (h.migrate_goes I).emulates q ?_
  intro c hc hr slot d
  have cart := Cart.drop hc (fun _ he => hr.nonneg he)
  exact (h.migrate_goes I).injective_of_den (h.reflect_den cart
    (fun e _ hw hd => (h.migrate_goes I).Wden_of_quasi lit.pos (slot e) hw hd) d)

variable {c : Set (HD I K)}

lemma migrate_quasi (hc : c.Finite) (hr : (U.pool I).Reg c) (d) :
    ((h.migrate_goes I).map c d).Quasi :=
  (h.emulates lit rows).quasi hc hr d

lemma migrate_slot_injective (hc : c.Finite) (hr : (U.pool I).Reg c) (d) :
    Injective ((h.migrate_goes I).map c d).f :=
  (h.emulates lit rows).strict hc hr d

end Studio.Raw.OK

end OAI.NumberTheory.Langlands.BlochKato.TP
