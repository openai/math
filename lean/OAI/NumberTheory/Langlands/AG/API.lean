module

public import OAI.NumberTheory.Langlands.AG.ChartedDefs
public import OAI.NumberTheory.Langlands.AG.SpaceRed

/-! # Charted spaces: basic geometric interface -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.AG

open _root_.CategoryTheory Space

variable (k : Type) [Field k]

class ChartedAPI : Prop where
  -- A few general facts on morphisms used by the cycle API.
  etale_isIso {X Y : Space k} (f : X ⟶ Y) [IsIso f] : Etale f
  etale_comp {X Y Z : Space k} {f : X ⟶ Y} {g : Y ⟶ Z} :
    Etale f → Etale g → Etale (f ≫ g)
  etale_of_comp {X Y Z : Space k} {f : X ⟶ Y} {g : Y ⟶ Z} :
    Etale (f ≫ g) → Etale g → Etale f
  etale_base {X Y U V : Space k} {f : X ⟶ Y} {u : U ⟶ X} {v : V ⟶ Y} {g : U ⟶ V} :
    Etale f → IsPullback u g f v → Etale g
  closed_base {X Y U V : Space k} {f : X ⟶ Y} {u : U ⟶ X} {v : V ⟶ Y} {g : U ⟶ V} :
    ClosedImm f → IsPullback u g f v → ClosedImm g
  PerfectQP_qcSepScheme {X : Space k} (h : PerfectQP X) : QcSepScheme X
  PerfectQP_charted {X : Space k} (h : PerfectQP X) : Charted X
  PerfectQP_pt (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p] : PerfectQP (pt k)
  PerfectQP_prod {X Y : Space k} (hx : PerfectQP X) (hy : PerfectQP Y) : PerfectQP (X ×ₛ Y)
  PerfectQP_rep {X Y : Space k} (hx : PerfectQP X) (hy : Charted Y) (f : X ⟶ Y) : PQPRep f
  PerfectQP_openImm {X Y : Space k} {f : X ⟶ Y} (hy : PerfectQP Y) (hf : OpenImm f) :
    PerfectQP X
  PerfectQP_red {X : Space k} (h : PerfectQP X) {S : Set X.Pt} (hs : IsLocallyClosed S) :
    PerfectQP (X.red S).space
  Charted_of_iso {X Y : Space k} (e : X ≅ Y) (hy : Charted Y) : Charted X
  Charted_isPerfect {X : Space k} (h : Charted X) (p : ℕ) [Fact p.Prime]
    [CharP k p] [PerfectRing k p] : IsPerfect p X
  Charted_reduced {X : Space k} (h : Charted X) : Reduced X
  Charted_prod {X Y : Space k} (hx : Charted X) (hy : Charted Y) : Charted (X ×ₛ Y)
  Charted_pullback {X Y Z W : Space k} {f : X ⟶ Z} {g : Y ⟶ Z} {a : W ⟶ X} {b : W ⟶ Y}
    (hx : Charted X) (hy : Charted Y) (hz : Charted Z) (sq : IsPullback a b f g) : Charted W
  Charted_openImm {X Y : Space k} {f : X ⟶ Y} (hy : Charted Y) (hf : OpenImm f) : Charted X
  Charted_red {X : Space k} (h : Charted X) {S : Set X.Pt} (hs : IsLocallyClosed S) :
    Charted (X.red S).space
  Charted_red_immersion {X : Space k} (h : Charted X) {S : Set X.Pt} (hs : IsLocallyClosed S) :
    Immersion (X.red S).ι
  Charted_red_closed {X : Space k} (h : Charted X) {S : Set X.Pt} (hs : IsClosed S) :
    ClosedImm (X.red S).ι
  PQPRep_of_immersion {X Y : Space k} {f : X ⟶ Y} (hx : Charted X)
    (hy : Charted Y) (hf : Immersion f) : PQPRep f
  PQPRep_charted {X Y : Space k} {f : X ⟶ Y} (h : PQPRep f)
    (hy : Charted Y) (hs : Separated f) (hx : FpqcSheaf X) : Charted X
  PQPProper_of_isIso {X Y : Space k} (f : X ⟶ Y) [IsIso f] : PQPProper f
  PQPProper_of_closedImm {X Y : Space k} {f : X ⟶ Y} (hx : Charted X)
    (hy : Charted Y) (hf : ClosedImm f) : PQPProper f
  PQPProper_comp {X Y Z : Space k} {f : X ⟶ Y} {g : Y ⟶ Z} (hf : PQPProper f)
    (hg : PQPProper g) : PQPProper (f ≫ g)
  PQPProper_base {X Y U V : Space k} {f : X ⟶ Y} {u : U ⟶ X} {v : V ⟶ Y} {g : U ⟶ V}
    (hf : PQPProper f) (sq : IsPullback u g f v) : PQPProper g
  PerfectQP_exists_ample {X : Space k} (h : PerfectQP X) : ∃ L : QC.Line X, Ample L
  Charted_perfectQP {X : Space k} (h : Charted X) {L : QC.Line X} (ha : Ample L) :
    PerfectQP X
  ProjMap_pqpProper {X Y : Space k} {f : X ⟶ Y} (p : ℕ) [Fact p.Prime] [CharP k p]
    [PerfectRing k p] (hf : ProjMap f) : PQPProper (f.perfection p)
  ProjMap_charted {X Y : Space k} {f : X ⟶ Y} (p : ℕ) [Fact p.Prime] [CharP k p]
    [PerfectRing k p] (hf : ProjMap f) (hy : Charted (Y.perfection p)) :
    Charted (X.perfection p)

alias PerfectQP.qcSepScheme := ChartedAPI.PerfectQP_qcSepScheme
alias PerfectQP.charted := ChartedAPI.PerfectQP_charted
alias PerfectQP.pt := ChartedAPI.PerfectQP_pt
alias PerfectQP.prod := ChartedAPI.PerfectQP_prod
alias PerfectQP.rep := ChartedAPI.PerfectQP_rep
alias PerfectQP.openImm := ChartedAPI.PerfectQP_openImm
alias PerfectQP.red := ChartedAPI.PerfectQP_red
alias Charted.of_iso := ChartedAPI.Charted_of_iso
alias Charted.isPerfect := ChartedAPI.Charted_isPerfect
alias Charted.reduced := ChartedAPI.Charted_reduced
alias Charted.prod := ChartedAPI.Charted_prod
alias Charted.pullback := ChartedAPI.Charted_pullback
alias Charted.openImm := ChartedAPI.Charted_openImm
alias Charted.red := ChartedAPI.Charted_red
alias Charted.red_immersion := ChartedAPI.Charted_red_immersion
alias Charted.red_closed := ChartedAPI.Charted_red_closed
alias PQPRep.of_immersion := ChartedAPI.PQPRep_of_immersion
alias PQPRep.charted := ChartedAPI.PQPRep_charted
alias PQPProper.of_isIso := ChartedAPI.PQPProper_of_isIso
alias PQPProper.of_closedImm := ChartedAPI.PQPProper_of_closedImm
alias PQPProper.comp := ChartedAPI.PQPProper_comp
alias PQPProper.base := ChartedAPI.PQPProper_base
alias PerfectQP.exists_ample := ChartedAPI.PerfectQP_exists_ample
alias Charted.perfectQP := ChartedAPI.Charted_perfectQP
alias ProjMap.pqpProper := ChartedAPI.ProjMap_pqpProper
alias ProjMap.charted := ChartedAPI.ProjMap_charted

variable {k} [ChartedAPI k] {X Y Z W : Space k}

lemma Charted.pb (hx : Charted X) (hy : Charted Y) (hz : Charted Z)
    (f : X ⟶ Z) (g : Y ⟶ Z) : Charted (pb f g) :=
  hx.pullback hy hz (pb.isPullback ..)

lemma PerfectQP.pullback {f : X ⟶ Z} {g : Y ⟶ Z} {a : W ⟶ X} {b : W ⟶ Y}
    (hx : PerfectQP X) (hy : PerfectQP Y) (hz : Charted Z) (sq : IsPullback a b f g) :
    PerfectQP W :=
  hx.rep hz f sq hy

lemma PerfectQP.pb (hx : PerfectQP X) (hy : PerfectQP Y) (hz : Charted Z)
    (f : X ⟶ Z) (g : Y ⟶ Z) : PerfectQP (pb f g) :=
  hx.pullback hy hz (pb.isPullback ..)

lemma Charted.red_proper (h : Charted X) {S : Set X.Pt} (hs : IsClosed S) :
    PQPProper (X.red S).ι :=
  .of_closedImm (h.red hs.isLocallyClosed) h (h.red_closed hs)

lemma PerfectQP.chart (h : PerfectQP X) : PQPChart (𝟙 X) :=
  ⟨h, ChartedAPI.etale_isIso _⟩

lemma PQPChart.comp {u : X ⟶ Y} {f : Y ⟶ Z} (h : PQPChart u) (hf : Etale f) :
    PQPChart (u ≫ f) :=
  ⟨h.domain, ChartedAPI.etale_comp h.etale hf⟩

lemma PQPChart.etale_of {u : X ⟶ Z} {v : Y ⟶ Z} (hu : PQPChart u) (hv : PQPChart v)
    {a : X ⟶ Y} (h : a ≫ v = u) : Etale a :=
  ChartedAPI.etale_of_comp (h.symm ▸ hu.etale : Etale (a ≫ v)) hv.etale

lemma PQPChart.base {f : Y ⟶ X} {u : Z ⟶ X} {g : W ⟶ Z} {v : W ⟶ Y}
    (hu : PQPChart u) (hf : PQPRep f) (sq : IsPullback v g f u) : PQPChart v :=
  ⟨hf sq hu.domain, ChartedAPI.etale_base hu.etale sq.flip⟩

end OAI.NumberTheory.Langlands.AG
