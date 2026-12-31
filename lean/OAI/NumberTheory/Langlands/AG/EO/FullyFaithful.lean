module

public import OAI.NumberTheory.Langlands.AG.ZarCover
public import OAI.NumberTheory.Langlands.AG.GD.FF
public import OAI.NumberTheory.Langlands.AG.EO.Profile
public import OAI.NumberTheory.Langlands.AG.ChowModel
import OAI.NumberTheory.Langlands.AG.GD.Conjugate
import OAI.NumberTheory.Langlands.AG.EO.Focus
import OAI.NumberTheory.Langlands.AG.ChowHomotopy

/-!
# EO descent along fully faithful maps essentially surjective on perfect tests
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

namespace EO

open Space locus
variable {k : Type} [Field k]
variable {X Y Z : Space k}
variable {G : GD X} {H : GD Y} {I : GD Z}
variable {S T U : Space k}

variable {f : X ⟶ Y} {p : ℕ}

/-- Locally essentially surjective over perfect rings. -/
def Dense (p : ℕ) (H : GD Y) (f : X ⟶ Y) : Prop :=
  PerfectZarSurj p (pb.fst H.src f ≫ H.tgt)

lemma Dense.of_perfect (hf : PerfectEquiv p f) : Dense p H f := by
  intro A _ y
  apply Subsp.localMem_of_mem
  obtain ⟨x,rfl⟩ := (hf A).surjective y
  exact ⟨⟨(_,x),H.src_id _⟩, H.tgt_id _⟩

lemma Dense.of_zar (p : ℕ) (h : ZarSurj (pb.fst H.tgt f ≫ H.src)) : Dense p H f := by
  intro A _ y
  refine (h y).mono ?_
  rintro _ _ ⟨⟨⟨a,x⟩,e⟩,i⟩
  exact ⟨⟨(_,x), (H.src_inv a).trans e⟩, (H.tgt_inv a).trans i⟩

variable [ChowBM k] [Biv (Space k)]
variable [ChowModelAPI k]
variable [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]

/-- Apply Zariski image to all possible lift data. Over that
image (a perfect equivalence), choose one universal profile,
terminal among all lifted refinements up to `Over`. -/
private lemma solve (F : GD.Map G H f) (ff : F.FF) (hd : Dense p H f)
    (P : Profile H S) :
    ∃ (V : Space k) (r : V ⟶ S) (R : Profile G V),
      BHomotopy r ∧ (R.post F).Over P r ∧
      ∀ (T) (Q : Profile G T) (g), (Q.post F).Over P g →
        ∃ b, b ≫ r = g ∧ Q.Over R b := by
  let j := pb.fst H.src f ≫ H.tgt
  let n := pb.fst P.f j
  let i := n ≫ P.cover
  have hi : PerfectZarSurj p i :=
    (PerfectZarSurj.fst hd _).comp (P.surj.perfectZarSurj p)
  let r := (PerfectZarSurj.image i).ι
  let q := PerfectZarSurj.lift i
  let a := pb.snd P.f j ≫ pb.fst H.src f
  let u := pb.snd P.f j ≫ pb.snd H.src f
  have sq : n ≫ P.cover = q ≫ r := rfl
  obtain ⟨M,s,sa⟩ := ff.lift_conjugate ((GD.pairMap sq).trans P.map) u a
    (fun z => ⟨z.1.2.2,z.2.symm⟩)
  let R : Profile G _ := ⟨_,q,PerfectZarSurj.surj _,u,M⟩
  refine ⟨_,r,R,(hi.equiv.homotopy_rep (ChowModelAPI.perfect_rep hi.equiv
    (PerfectZarSurj.sat i).relZariski)).bhomotopy, ⟨n,sq,⟨s⟩⟩, ?_⟩
  rintro T Q g ⟨m,e,⟨t⟩⟩
  let b₀ := pb.lift (f := H.src) (g := f) t.obj Q.f (hom_ext fun _ z => (t.edge z).src)
  let b₁ := pb.lift (f := P.f) (g := j) m b₀ (hom_ext fun _ z => (t.edge z).tgt.symm)
  let b := (PerfectZarSurj.image i).lift g (PerfectZarSurj.mem i Q.cover g Q.surj b₁ e)
  have z : b₁ ≫ R.cover = Q.cover ≫ b := (cancel_mono r).mp e
  refine ⟨b,rfl,b₁,z,⟨.ofEq rfl ?_⟩⟩
  exact ff.transform_unique (M := (GD.pairMap e).trans P.map) (N := Q.map)
    (N' := (GD.pairMap z).trans R.map) t (s.pre (GD.pairMap z))
    (congrArg (b₁ ≫ ·) sa.symm)

variable {s : Set Y.Pt}
variable [BMLaws (Space k)] [CycleAPI k]

/-- Pull along a fully faithful functor with locally essentially surjective
object map on perfect tests. -/
lemma pull_ff (F : GD.Map G H f) (ff : F.FF) (hd : Dense p H f)
    (hs : Support H s) {t} (e : ptMap f ⁻¹' s = t) :
    Function.Bijective (pull F e) := by
  have ht := hs.pull F e
  let OK (x : EO G t) (P : Test H s) (a : SupOp P.locus) :=
    ∀ (T) (Q : Profile G T) (g), (Q.post F).Over P.profile g →
      ∀ {u} (d : Q.Cut t u) (h : ptMap g ⁻¹' P.locus = u),
        SupOp.pull g h a = Q.act d x
  have unique (x) (P : Test H s) : ∃! a, OK x P a := by
    obtain ⟨V,r,R,hr,o,l⟩ := solve F ff hd P.profile
    have d := R.cut ht.stable
    have h := o.cut hs.stable (d.post F e) P.cut
    have bij : Function.Bijective (SupOp.pull r h) :=
      hr.bijective (Carries.of_closed (P.cut.closed hs.closed)).rep (change r h)
    obtain ⟨a,ha⟩ := bij.surjective (R.act d x)
    refine ⟨a, ?_, fun _ ha' => bij.injective ((ha' _ _ _ o d h).trans ha.symm)⟩
    intro T Q g oq u c i
    obtain ⟨b,rfl,ob⟩ := l _ _ _ oq
    rw [← SupOp.pull_pull _ _ h (ob.cut ht.stable c d),ha,ob.act c d]
  have evalOK (y) (P : Test H s) : OK (pull F e y) P (eval P y) :=
    fun _ _ _ o _ d h => o.act (d.post F e) P.cut h y
  constructor
  · intro y z hyz
    refine ext fun P => (unique (pull F e y) P).unique (evalOK y P) ?_
    rw [hyz]
    exact evalOK z P
  intro x
  choose a ha using fun P => (unique x P).exists
  have c : Compatible a := by
    intro P Q g o b sq
    change P.profile.Over Q.profile g at o
    rw [← SupOp.pull_eq _ (o.cut hs.stable P.cut Q.cut) sq]
    refine (unique x P).unique ?_ (ha P)
    intro T R r hr u d h
    have i := hr.trans o
    rw [SupOp.pull_pull _ _ _ _ (i.cut hs.stable (d.post F e) Q.cut)]
    exact ha Q _ _ _ i d _
  refine ⟨mk a c, ext fun P => ?_⟩
  exact (SupOp.pull_id _).symm.trans
    (ha (P.post F e) _ P.profile _ (P.profile.post F).refl P.cut _)

end EO
end OAI.NumberTheory.Langlands.AG

