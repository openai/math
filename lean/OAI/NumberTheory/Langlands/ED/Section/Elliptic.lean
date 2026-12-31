module

public import OAI.NumberTheory.Langlands.ED.Section.Geo.Geometry
public import OAI.NumberTheory.Langlands.ED.Section.Lift
import OAI.NumberTheory.Langlands.ED.Section.Consequences
import OAI.NumberTheory.Langlands.ED.DomainBasic
import OAI.NumberTheory.Langlands.AG.HighTwist
import OAI.NumberTheory.Langlands.AG.ExtensionClosure
import OAI.NumberTheory.Langlands.ED.Width.WidthPSD
import OAI.NumberTheory.Langlands.AG.QC.DualIso

/-!
# The pencil theorem for elliptic families

Copresentation via global generation. Thus an actual geometric `Deck`.
Here we apply it to all-width pencils: full faithfulness and essential
surjectivity of the restriction from exact linear functors on all bundles.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ED.Section

namespace Geo

open scoped Ac
open AG _root_.CategoryTheory
open LineData Division Division.Laws


open QC

section

variable {k : Type} [CommRing k] {X : Space k}

@[instance_reducible] def send {E : Bund X} {M : QC X} (s : (homObj E M).Sec) :
    E.obj ⟶ M :=
  Hom.mk' (fun x => happL (s.eval x))
    (fun φ h _ => by rw [← s.naturality φ h]; exact happ_map φ h _ _)

lemma embed_dual (E F : Bund X) (i : E.obj ⟶ F.obj)
    (h : Surjective (dualMap E F i)) :
    ∃ (M : QC X) (p : F.obj ⟶ M), BShort i p := by
  obtain ⟨M,j,t⟩ := h.exists_bShort F.dual.property E.dual.property
  let e := bidualIso E
  let f := bidualIso F
  refine ⟨_, f.hom ≫ dualMap ⟨M, t.left⟩ F.dual j, ?_⟩
  apply t.dual.of_iso e.symm f.symm (.refl _)
  · change e.inv ≫ i = dualMap F.dual E.dual (dualMap E F i) ≫ f.inv
    rw [← cancel_epi e.hom, Iso.hom_inv_id_assoc,
      ← Category.assoc _ (dualMap _ _ _), ← bidualIso_natural E F i]
    simp [f]
  · simp; rfl

lemma embed_homs (E F : Bund X) (i : E.obj ⟶ F.obj) (L : QC.Line X)
    {I : Type*} (s : I → (homObj E L.sheaf).Sec)
    (gen : ∀ (A) (x : X A), Submodule.span A (Set.range fun j => (s j).eval x) = ⊤)
    (factors : ∀ j, ∃ f, i ≫ f = send (s j)) :
    ∃ (M : QC X) (p : F.obj ⟶ M), BShort i p := by
  apply embed_dual
  apply Surjective.of_field_obj E.dual.property.isFinite
  intro K _ _ x φ
  have : IsLocalRing (CommAlgCat.of k K) := inferInstanceAs (IsLocalRing K)
  obtain ⟨e⟩ := Line.Frame.nonempty L x
  let t : (homObj E L.sheaf).obj x := e.coeffL.symm.toLinearMap ∘ₗ happL φ
  let r := LinearMap.range ((homObjMap F E i (𝟙 L.sheaf)).appL x)
  have h : ⊤ ≤ r := by
    rw [← gen _ x, Submodule.span_le]
    rintro _ ⟨j,rfl⟩
    obtain ⟨f,h⟩ := factors j
    exact ⟨f.appL x, congrArg (·.appL x) h⟩
  obtain ⟨g,hg⟩ := h (Submodule.mem_top (x := t))
  refine ⟨e.coeffL.toLinearMap ∘ₗ happL g, ?_⟩
  apply happ_ext
  intro v
  have hv : happ g (i.app x v) = e.coeffL.symm (happ φ v) :=
    congrArg (fun a => happ a v) hg
  change e.coeffL (happ g (i.app x v)) = _
  rw [hv, LinearEquiv.apply_symm_apply]

end

def FinGen {k : Type} [CommRing k] {X : Space k} (M : QC X) : Prop :=
  ∃ (n : ℕ) (s : Fin n → M.Sec),
    ∀ (A) (x : X A), Submodule.span A (Set.range fun j => (s j).eval x) = ⊤

lemma packet {C : Ac} {U V : C} {n : ℕ} (f : Fin n → Mor U V) :
    ∃ i : Mor U (copies V n), ∀ j, ∃ p, i ≫ₐ p = f j := by
  induction n with
  | zero => exact ⟨0, fun j => Fin.elim0 j⟩
  | succ n ih =>
    obtain ⟨i,h⟩ := ih (fun j => f j.succ)
    rw [copies]
    refine ⟨bip.lift (f 0) i, Fin.cases ⟨_, bip.lift_fst ..⟩ (fun j => ?_)⟩
    obtain ⟨p,e⟩ := h j
    exact ⟨bip.snd ≫ₐ p, by rw [← Mor.seq_assoc, bip.lift_snd, e]⟩

variable [Curve] [OriginData] [LineData] [Division] [Realize]
variable {d : Type} [Fintype d] [IsScheme (TE d)]

lemma embeddings_of_fingen
    (gen : ∀ (E : Bund (TE d)) (W),
      ∃ n : ℕ, FinGen (homObj E (L (W + n • ample d)).sheaf)) :
    HasEmbeddings d := by
  intro M hm W
  let E : Bund (TE d) := ⟨q M, hm⟩
  obtain ⟨n,k,s,g⟩ := gen E W
  let V := W + n • ample d
  let f : Fin k → Mor M (line V) := fun j => send (s j)
  obtain ⟨i,h⟩ := packet f
  let F : Bund (TE d) := ⟨_, (closed _).copies (vb_line V) k⟩
  obtain ⟨N,p,b⟩ := embed_homs E F (m i) (L V) s g h
  exact ⟨n,k,i,N,p,b.right,short b⟩

omit [Division] [Realize] [IsScheme (TE d)] in
lemma pow_iso (W : Width d) (n : ℕ) :
    Nonempty (((L W).pow n).sheaf ≅ (L (n • W)).sheaf) := by
  induction n with
  | zero =>
    rw [zero_smul, Nat.cast_zero]
    exact ⟨unitIso d⟩
  | succ n ih =>
    rw [succ_nsmul, Nat.cast_succ]
    exact ⟨((L W).powAddIso n 1).symm ≪≫ tensorIso ih.some (.refl _) ≪≫ mulIso _ _⟩

lemma embeddings
    (gen : ∀ M : QC (TE d), M.IsBundle → ∃ n : ℕ,
      ∀ N, (M.tensor ((L (ample d)).pow n).sheaf ≅ N) → FinGen N) :
    HasEmbeddings d := by
  apply embeddings_of_fingen
  intro E W
  obtain ⟨n,h⟩ := gen _ (E.dual.property.tensor (L W).isLine.isBundle)
  let i := tensorIso (.refl (L W).sheaf) (pow_iso (ample d) n).some ≪≫ mulIso _ _
  exact ⟨n, h _ (tensorAssoc _ _ _ ≪≫ tensorIso (.refl _) i ≪≫ dualTensorIso E _)⟩

public theorem hasEmbeddings [Laws] [FiberLaw] [GeometryLaw] :
    HasEmbeddings d := by
  let := GeometryLaw.qcSep d
  apply embeddings
  intro M hm
  have h := SectionExtension.eventually_generated (sectionExtension (TE d))
    (GeometryLaw.ample (ample_positive d)) hm.isFinite
  obtain ⟨n,hn⟩ := (tendsto_natCast_atTop_atTop.eventually h).exists
  obtain ⟨k,s,g⟩ := hn.exists_finite (finite_twist hm.isFinite _ _)
  refine ⟨n, fun N i => ⟨k,fun j => (s j).map i.hom,fun _ => ?_⟩⟩
  exact fun x => g.map (Surjective.of_isIso i.hom) x

end Geo

public theorem splitSquares (d : Type) [Fintype d] : SplitSquares d :=
  fun _ h => h.mem_of_sq_mem _ fun x => AddSubmonoid.subset_closure ⟨x,rfl⟩

end OAI.NumberTheory.Langlands.ED.Section

@[expose] public section
namespace OAI.NumberTheory.Langlands.ED.Section.Geo

open scoped Ac
open AG _root_.CategoryTheory
open LineData Division Division.Laws

variable [Curve] [OriginData] [LineData] [Division] [Realize]
variable {d : Type} [Fintype d] [IsScheme (TE d)]

variable {R : Ac} {T : Target R}

abbrev Assignment (d : Type) [Fintype d] [IsScheme (TE d)] (R : Ac) :=
  Frag (vb (X := TE d)) R

/-- Elliptic family: linear exact assignment on all vector bundles. -/
structure Elliptic (T : Target R) (F : Assignment d R) : Prop where
  short {X Y Z : Cat (TE d)} {i : Mor X Y} {p : Mor Y Z} :
    QC.BShort (m i) (m p) → T.short (F.map i) (F.map p)
  linear (a : K0) {X} (hx : vb X) :
    F.map ((scalar (TE d) a).app X) = T.scalar a (F X)

def lines (F : Assignment d R) : Diagram d R where
  obj W := F (line W)
  map f := F.map (line.map f)

lemma lines_natural {F G : Assignment d R} {u} (hu : F.Natural G u) :
    (lines F).Natural (lines G) Set.univ (fun W => u (line W)) :=
  fun _ _ _ _ f => hu (vb_line _) (vb_line _) (line.map f)

/-- Restriction to lines full, faithful, essentially surjective. -/
structure EllipticEquivalence (d : Type) [Fintype d] [IsScheme (TE d)]
    (T : Target R) : Prop where
  lines_pencil {F : Assignment d R} :
    Elliptic T F → IsPencil T Set.univ (lines F)
  essential {A : Diagram d R} :
    IsPencil T Set.univ A → ∃ F, Elliptic T F ∧ A.IsoOn (lines F) Set.univ
  full {F G : Assignment d R} :
    Elliptic T G → ∀ {u}, (lines F).Natural (lines G) Set.univ u →
      ∃ v, F.Natural G v ∧ ∀ W, v (line W) = u W
  faithful {F G : Assignment d R} :
    Elliptic T G → ∀ {u v}, F.Natural G u → F.Natural G v →
      (∀ W, u (line W) = v (line W)) → ∀ X, vb X → u X = v X

variable [Laws] [FiberLaw] [GeometryLaw]

theorem ellipticEquivalence (ht : T.Effective) :
    EllipticEquivalence d T := by
  let J := deck (d := d) hasEmbeddings
  have pos : ∀ ⦃X⦄, vb X → J.Pos Set.univ X := by
    intro X hx
    rwa [pos_univ]
  let down (F : Assignment d R) : Frag (J.Pos Set.univ) R :=
    F.restrict fun _ => Deck.Pos.vb
  have sec {F : Assignment d R} (h : Elliptic T F) :
      LinearSection T (down F) := {
    short hx hz _ _ s := h.short (bshort hx.vb hz.vb s)
    scalar a _ hx := h.linear a hx.vb }
  have hd : IsDomain (Set.univ : Set (Width d)) := .univ
  constructor
  · intro F h
    exact isPencil_iff_isCore.mpr ⟨hd,(sec h).restrict (front hd) ht⟩
  · intro A ha
    obtain ⟨F,h,i⟩ := lift_section J (front hd) ht (isPencil_iff_isCore.mp ha).2
    exact ⟨F.restrict pos,
      ⟨fun s => h.short (pos s.left) (pos s.right) (short s),
        fun a _ hx => h.scalar a (pos hx)⟩, i⟩
  · intro F G h u hu
    obtain ⟨v,hv,he⟩ := (sec h).full (F := down F) (front hd) ht hu
    exact ⟨v, fun _ _ hx hy => hv (pos hx) (pos hy), fun W => he W trivial⟩
  · intro F G h u v hu hv g X hx
    exact (sec h).faithful (F := down F) (front hd) ht
      (fun _ _ hx hy => hu hx.vb hy.vb) (fun _ _ hx hy => hv hx.vb hy.vb)
      (fun W _ => g W) (pos hx)

end OAI.NumberTheory.Langlands.ED.Section.Geo
