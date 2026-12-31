module

public import OAI.NumberTheory.Langlands.AG.Equiv
public import OAI.NumberTheory.Langlands.AG.ProjectiveDefs
public import OAI.NumberTheory.Langlands.AG.Units

/-!
# Geometry of good spaces in Chow theory: API
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

open Space

variable (k : Type) [Field k] [BM (Space k)]

/-- Model API. We spell out not only characterizations but also useful
specific consequences so the API doesn't have to depend on large parts
of scheme theory. -/
class ChowModelAPI : Prop where
  pt_good : Good (pt k)
  qp_good (X : Space k) [QP X] : Good X
  zariski (X : Space k) [Good X] : Zariski X
  good_iff (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p] (X : Space k) :
    Good X ↔ Zariski X ∧ ∃ (Y : Space k) (_ : QP Y)
      (m : Y.perfection p ⟶ X), PerfectEquiv p m

  proper_good {X Y : Space k} [Good X] [Good Y] (f : X ⟶ Y) :
    BProper f ↔ UniversallyClosed f
  proper_qp {X Y : Space k} [QP X] [QP Y] (f : X ⟶ Y) :
    BProper f ↔ Proper f
  proper_closed {X Y : Space k} {f : X ⟶ Y} : ClosedImm f → BProper f
  proper_uc {X Y : Space k} {f : X ⟶ Y} : BRep f → UniversallyClosed f → BProper f

  perfect_rep {p : ℕ} [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
      {X Y : Space k} {f : X ⟶ Y} :
    PerfectEquiv p f → RelZariski f → BRep f
  perfect_equiv {p : ℕ} [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
      {X Y : Space k} {f : X ⟶ Y} :
    PerfectEquiv p f → BRep f → BEquiv f
  perfect_zar {p : ℕ} [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
      {X Y : Space k} [Zariski X] [Zariski Y] {f : X ⟶ Y} :
    PerfectEquiv p f → BEquiv f
  perfect_good {p : ℕ} [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
      {X Y : Space k} [Zariski X] [Zariski Y] {f : X ⟶ Y} :
    PerfectEquiv p f → (Good X ↔ Good Y)
  proj_equiv (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
      (X : Space k) [Zariski X] :
    BEquiv (perfection.proj p X)
  good_perfection {p : ℕ} [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
      (X : Space k) [Good X] :
    Good (X.perfection p)

  rep_test (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
      {X Y : Space k} {f : X ⟶ Y} (hf : RelZariski f) :
    (∀ (T U : Space k) [QP T] (u : T.perfection p ⟶ Y) (v : U ⟶ X)
      (g : U ⟶ T.perfection p), IsPullback v g f u → Good U) → BRep f
  proper_test (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
      {X Y : Space k} {f : X ⟶ Y} (hf : BRep f) :
    (∀ (T U : Space k) [QP T] (u : T.perfection p ⟶ Y) (v : U ⟶ X)
      (g : U ⟶ T.perfection p), IsPullback v g f u → UniversallyClosed g) → BProper f

attribute [instance] ChowModelAPI.pt_good ChowModelAPI.good_perfection
attribute [instance 100] ChowModelAPI.qp_good

variable {k} [ChowModelAPI k] {X Y : Space k} {f : X ⟶ Y}

lemma Proper.bproper [QP X] [QP Y] (hf : Proper f) : BProper f :=
  (ChowModelAPI.proper_qp _).mpr hf

lemma BProper.proper [QP X] [QP Y] (hf : BProper f) : Proper f :=
  (ChowModelAPI.proper_qp _).mp hf

lemma BProper.uc [Good X] [Good Y] (hf : BProper f) : UniversallyClosed f :=
  (ChowModelAPI.proper_good _).mp hf

lemma UniversallyClosed.bproper (hf : UniversallyClosed f) (h : BRep f) : BProper f :=
  ChowModelAPI.proper_uc h hf

lemma ClosedImm.bproper (hf : ClosedImm f) : BProper f :=
  ChowModelAPI.proper_closed hf

variable {p : ℕ} [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]

lemma PerfectEquiv.bequiv [Zariski X] [Zariski Y] (hf : PerfectEquiv p f) : BEquiv f :=
  ChowModelAPI.perfect_zar hf

lemma PerfectEquiv.good_iff [Zariski X] [Zariski Y] (hf : PerfectEquiv p f) : Good X ↔ Good Y :=
  ChowModelAPI.perfect_good hf

variable (p)

lemma good_model (X : Space k) [Good X] :
    ∃ (Y : Space k) (_ : QP Y) (m : Y.perfection p ⟶ X), PerfectEquiv p m :=
  ((ChowModelAPI.good_iff p X).mp inferInstance).2

lemma bequiv_of_model {p : ℕ} [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
    [Good X] [Good Y] (hf : PerfectEquiv p f) : BEquiv f :=
  letI := ChowModelAPI.zariski X
  letI := ChowModelAPI.zariski Y
  hf.bequiv

/-- To check equality of bivariant operations, need only check their actions
on perfected quasi-projective spaces. -/
lemma Op.ext_perf [Biv (Space k)] {α β : Op f}
    (h : ∀ (T U : Space k) [QP T] (u : T.perfection p ⟶ Y)
      (v : U ⟶ X) (g : U ⟶ T.perfection p)
      (s : IsPullback v g f u) (x : CH (T.perfection p)),
      α.act s x = β.act s x) :
    α = β := by
  apply Op.ext
  intro T U _ u v g s x
  obtain ⟨T', _, m, hm⟩ := good_model p T
  have e := bequiv_of_model hm
  obtain ⟨x,rfl⟩ := (e.bijective (.id_horiz m)).2 x
  have t := pb.isPullback g m
  rw [α.natural (t.paste_horiz s) s e.proper rfl rfl t.w,
    β.natural (t.paste_horiz s) s e.proper rfl rfl t.w, h]

end OAI.NumberTheory.Langlands.AG
