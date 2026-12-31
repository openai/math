module

public import OAI.NumberTheory.Langlands.AG.ChowBuild.NicePB
public import OAI.NumberTheory.Langlands.AG.PerfectionPoint
public import OAI.NumberTheory.Langlands.AG.UniversallyClosed
public import OAI.NumberTheory.Langlands.AG.Cancel

/-!
# Geometry for building Chow BM
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

namespace ChowBuild

open Space

variable {k : Type} [Field k] [ChowField k]
local notation "p" => ringChar k

variable {X Y Z S T U : Space k}

variable {f : X ⟶ Y} {g : Y ⟶ Z}

variable (k) in
/-- Scheme theory inputs. -/
class Geometry : Prop extends Refinement k where
  proper {X Y : Space k} [QP X] [QP Y] {f : X ⟶ Y} :
    UniversallyClosed f → Proper f
  closed {X Y : Space k} {f : X ⟶ Y} : ClosedImm f → Nice Y → Nice X

lemma pe_uc (h : PerfectEquiv p f) : UniversallyClosed f :=
  fun _ _ _ _ _ s => (h.base s).isHomeomorph.isClosedMap

lemma uc_left (h : PerfectEquiv p f) :
    UniversallyClosed (f ≫ g) ↔ UniversallyClosed g :=
  ⟨fun t => t.of_surjective h.isHomeomorph.bijective.surjective, (pe_uc h).comp⟩

lemma uc_right (h : PerfectEquiv p g) :
    UniversallyClosed (f ≫ g) ↔ UniversallyClosed f := by
  have : PerfectEquiv p (diagonal g) :=
    PerfectEquiv.of_comp_right (.of_isIso _ (𝟙 _)) (h.base (pb.isPullback g g))
  exact ⟨fun t => Diag.cancel _ t (pe_uc this), fun t => t.comp (pe_uc h)⟩

lemma uc_perf (f : X ⟶ Y) :
    UniversallyClosed (f.perfection p) ↔ UniversallyClosed f :=
  (uc_right (.proj p Y)).symm.trans (uc_left (.proj p X))

lemma ModelArrow.uc {M : Model X} {N : Model Y} {a : M.S ⟶ N.S}
    (s : ModelArrow M N f a) : UniversallyClosed f ↔ UniversallyClosed a := by
  rw [← uc_left M.pe, s, uc_right N.pe, uc_perf]

lemma Roof.uc {M : Model X} {N : Model Y} {a : S ⟶ M.S} {b : S ⟶ N.S}
    (s : Roof M N f a b) : UniversallyClosed f ↔ UniversallyClosed b := by
  rw [← uc_left M.pe, ← uc_left ((PerfectEquiv.perfection_iff ..).mpr s.1),
    s.2, uc_right N.pe, uc_perf]

lemma Nice.uc_cancel [Refinement k] (hx : Nice X) (hy : Nice Y) (hz : Nice Z)
    (h : UniversallyClosed (f ≫ g)) : UniversallyClosed f := by
  have := hy.1
  have := hz.1
  obtain ⟨O⟩ := hz.2
  obtain ⟨N,b,s⟩ := ModelArrow.exists_lift hy O g
  obtain ⟨M,a,r⟩ := ModelArrow.exists_lift hx N f
  exact r.uc.mpr (((r.comp s).uc.mp h).of_comp (separated b))

/-- The bproper predicate. -/
def NProper (f : X ⟶ Y) : Prop :=
  ∀ ⦃T U : Space k⦄, Nice T → ∀ ⦃u : T ⟶ Y⦄ ⦃v : U ⟶ X⦄ ⦃r : U ⟶ T⦄,
    IsPullback v r f u → Nice U ∧ UniversallyClosed r

lemma NProper.uc (hf : NProper f) (hy : Nice Y) : UniversallyClosed f :=
  (hf hy (.id_horiz f)).2

lemma NProper.of_uc [Refinement k] (hx : Nice X) (hy : Nice Y) (hf : UniversallyClosed f) :
    NProper f :=
  fun _ _ ht _ _ _ s => ⟨hx.pullback ht hy s,hf.base s⟩

lemma NProper.base (hf : NProper f)
    {u : T ⟶ Y} {v : U ⟶ X} {r : U ⟶ T} (s : IsPullback v r f u) :
    NProper r :=
  fun _ _ ht _ _ _ t => hf ht (t.paste_horiz s)

lemma NProper.comp (hf : NProper f) (hg : NProper g) : NProper (f ≫ g) := by
  intro T U ht u v r s
  obtain ⟨V,w,r',t⟩ := obtain_pb g u
  obtain ⟨q,s',rfl⟩ := split_pb s t
  obtain ⟨hv,h⟩ := hg ht t
  obtain ⟨hu,h'⟩ := hf hv s'
  exact ⟨hu,h'.comp h⟩

lemma NProper.closed [Geometry k] (h : ClosedImm f) : NProper f :=
  fun _ _ ht _ _ _ s => ⟨Geometry.closed (h.base s) ht, (h.base s).universallyClosed⟩

variable [BM (Space k)]

variable (k) in
/-- Geometric BM specification. -/
class GeoBM : Prop where
  nice (X : Space k) : Good X ↔ Nice X
  proper {X Y : Space k} (f : X ⟶ Y) : BProper f ↔ NProper f

variable [GeoBM k]

lemma nice (X : Space k) [Good X] : Nice X := (GeoBM.nice X).mp inferInstance

lemma zar (X : Space k) [Good X] : Zariski X := (nice X).1

lemma Nice.good (h : Nice X) : Good X := (GeoBM.nice X).mpr h

lemma bp_uc [Good Y] (h : BProper f) : UniversallyClosed f :=
  ((GeoBM.proper _).mp h).uc (nice _)

lemma bp_of_uc (hr : BRep f) (h : UniversallyClosed f) : BProper f := by
  apply (GeoBM.proper _).mpr
  intro _ _ ht _ _ _ s
  have := ht.good
  have := hr s
  exact ⟨nice _, h.base s⟩

lemma NProper.rep (h : NProper f) : BRep f :=
  fun _ _ _ _ _ _ s => (h (nice _) s).1.good

lemma rep_good [Refinement k] [Good X] [Good Y] (f : X ⟶ Y) : BRep f :=
  fun _ _ _ _ _ _ s => ((nice X).pullback (nice _) (nice Y) s).good

lemma properCancel [Refinement k] : ProperCancel (Space k) := by
  constructor
  intro X Y Z f g h hg
  rw [GeoBM.proper] at h ⊢
  intro T U ht u v r s
  have := ht.good
  obtain ⟨A,i,a,t⟩ := obtain_pb g (u ≫ g)
  have := hg t
  obtain ⟨B,j,b,t'⟩ := obtain_pb f i
  obtain ⟨e,ei,-⟩ := t.exists_lift u (𝟙 T) (Category.id_comp _).symm
  obtain ⟨q,w,-⟩ := map_pb s t' ei
  obtain ⟨hb,h⟩ := h ht (t'.paste_vert t)
  exact ⟨hb.pullback ht (nice A) w, (hb.uc_cancel (nice A) ht h).base w⟩

lemma pe_good [Zariski X] [Zariski Y] (h : PerfectEquiv p f) :
    Good X ↔ Good Y := by
  rw [GeoBM.nice, GeoBM.nice]
  exact Nice.pe h

lemma pe_rep (h : PerfectEquiv p f) (hz : RelZariski f) : BRep f := by
  intro T U _ u v r s
  have := zar T
  have := (hz.base s).dom
  exact (pe_good (h.base s)).mpr inferInstance

lemma chowModelAPI [Geometry k]
    (pe : ∀ {X Y : Space k} [Good X] [Good Y] {f : X ⟶ Y}, PerfectEquiv p f →
      Function.Bijective (push f) ∧
      ∀ ⦃i : ℤ⦄ ⦃x : CH X⦄, push f x ∈ grade Y i → x ∈ grade X i) :
    ChowModelAPI k := by
  have e {X Y : Space k} {f : X ⟶ Y} (h : PerfectEquiv p f) (hr : BRep f) : BEquiv f :=
    ⟨bp_of_uc hr (pe_uc h),
      fun _ _ _ _ _ _ s => letI := hr s; (pe (h.base s)).1,
      fun _ _ _ _ _ _ s => letI := hr s; (pe (h.base s)).2⟩
  have ez {X Y : Space k} [Zariski X] [Zariski Y] {f : X ⟶ Y} (h : PerfectEquiv p f) :
      BEquiv f := e h (pe_rep h (relZariski f))
  refine
    { pt_good := (Nice.qp _).good
      qp_good := fun _ _ => (Nice.qp _).good
      zariski := zar
      good_iff := ?_
      proper_good := fun f => ⟨bp_uc,bp_of_uc (rep_good f)⟩
      proper_qp := ?_
      proper_closed := fun h => (GeoBM.proper _).mpr (.closed h)
      proper_uc := bp_of_uc
      perfect_rep := ?_
      perfect_equiv := ?_
      perfect_zar := ?_
      perfect_good := ?_
      proj_equiv := ?_
      good_perfection := ?_
      rep_test := ?_
      proper_test := ?_ }
  · intro q _ _ _
    obtain rfl := chow_char k q
    intro X
    rw [GeoBM.nice]
    constructor
    · rintro ⟨hz,⟨M⟩⟩
      exact ⟨hz,M.S,inferInstance,M.m,M.pe⟩
    · rintro ⟨hz,S,_,m,h⟩
      exact ⟨hz,⟨S,inferInstance,m,h⟩⟩
  · intro X Y _ _ f
    have := (Nice.qp X).good
    have := (Nice.qp Y).good
    exact ⟨fun h => Geometry.proper (bp_uc h),
      fun h => bp_of_uc (rep_good f) h.universallyClosed⟩
  · intro q _ _ _
    obtain rfl := chow_char k q
    exact fun h => pe_rep h
  · intro q _ _ _
    obtain rfl := chow_char k q
    exact fun h => e h
  · intro q _ _ _
    obtain rfl := chow_char k q
    intro _ _ _ _ _ h
    exact ez h
  · intro q _ _ _
    obtain rfl := chow_char k q
    intro _ _ _ _ _ h
    exact pe_good h
  · intro q _ _ _
    obtain rfl := chow_char k q
    intro _ _
    exact ez (.proj p _)
  · intro q _ _ _
    obtain rfl := chow_char k q
    intro X _
    exact (nice X).perf.good
  · intro q _ _ _
    obtain rfl := chow_char k q
    intro X Y f hz h T U _ u v r s
    have := zar T
    have := (hz.base s).dom
    obtain ⟨M⟩ := (nice T).2
    obtain ⟨V,a,b,t⟩ := obtain_pb r M.m
    have := h _ _ _ _ _ (t.paste_horiz s)
    have := zar V
    exact (pe_good (M.pe.base t.flip)).mp inferInstance
  · intro q _ _ _
    obtain rfl := chow_char k q
    intro X Y f hr h
    rw [GeoBM.proper]
    intro T U ht u v r s
    have := ht.good
    have := hr s
    obtain ⟨M⟩ := ht.2
    obtain ⟨V,a,b,t⟩ := obtain_pb r M.m
    refine ⟨nice U,(uc_left (M.pe.base t.flip)).mp ?_⟩
    rw [t.w]
    exact (h _ _ _ _ _ (t.paste_horiz s)).comp (pe_uc M.pe)

end ChowBuild
end OAI.NumberTheory.Langlands.AG
