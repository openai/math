module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Curve
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.PairPlace
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.pair.SmoothPair
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Profiles.Represent
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Profiles.Tools
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SmoothIntegral
public import OAI.NumberTheory.BirchSwinnertonDyer.Conversion

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII

open AlgebraicGeometry CategoryTheory BSD.Common BSDSpec.P8.VII

/-- A Jacobian over the base ring, with the identification on geometric points. -/
structure JModel (R : Type) [CommRing R] where
  G : GS R
  smooth : Smooth G.scheme.hom
  proper : IsProper G.scheme.hom
  α : curve R ⟶ G.space
  chart : pair R ⟶ G.space
  chart_open : IsOpenImmersion chart.scheme.left
  iso {K : Type} [Field K] [IsAlgClosed K] [Healthy K] (f : R →+* K) :
    G.pt f ≃+ Classes K
  α_iso {K : Type} [Field K] [IsAlgClosed K] [Healthy K] (f : R →+* K) (p : Cpt K) :
    iso f (α.app f p) = Classes.pt p
  chart_iso {K : Type} [Field K] [IsAlgClosed K] [Healthy K] (f : R →+* K) (p : PairPt K) :
    iso f (chart.app f p) = p.toClass
  natural {K L : Type} [Field K] [IsAlgClosed K] [Healthy K] [Field L] [IsAlgClosed L] [Healthy L]
      {f : R →+* K} {g : R →+* L} (i : K →+* L) (h : i.comp f = g) (x : G.pt f) :
    iso g (G.map i h x) = Classes.change i (iso f x)

namespace JModel

attribute [instance] smooth proper chart_open

open Profiles Classes Polynomial

section Construct

variable (R : Type) [CommRing R] [Healthy R]

local instance (s : Spark R) : Healthy s.K := Healthy.map s.ι

@[instance_reducible] def profile : Profile R where
  pt s := Classes s.K
  map i _ := change i
  injective i _ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hs := size_change i x
    rw [hx, size_zero, size, eq_comm, Multiset.card_eq_zero] at hs
    rw [← cl_rep x, hs, map_zero]
  sp b := Reduction.specialize b.π

def ptMark : Mark (profile R) (curve R) where
  app _ := pt
  natural _ _ _ := rfl
  specialize b := Reduction.specialize_pt b.π

def seed (n : ℤ) : Sec (profile R) where
  app s := n • pt (Cpt.seed s.K)
  natural i _ := by
    change change i _ = _
    rw [map_zsmul, change_pt, Cpt.map_seed]
  specialize b := by
    change Reduction.specialize b.π _ = _
    rw [map_zsmul, ← Cpt.map_seed b.O.subtype, Reduction.specialize_pt, Cpt.map_seed]

variable [IsNoetherianRing R]

def pairChart : Chart (profile R) where
  X := pair R
  aff := inferInstance
  smooth := inferInstance
  mark := {
    app _ := PairPt.toClass
    natural i _ := PairPt.toClass_map i
    specialize b := Reduction.specialize_pair b.π }
  injective _ := PairPt.toClass_injective
  reflect i _ z h := PairPt.range_toClass z |>.mpr <|
    (size_change i z).symm.trans ((PairPt.range_toClass _).mp h)
  lift b z h := Reduction.pair_lift b.π z ((PairPt.range_toClass _).mp h)

theorem hasCharts : HasCharts (profile R) := by
  refine ⟨Set.Icc (-1 : ℤ) 2, inferInstance, fun n => (pairChart R).shift (seed R n), ?_⟩
  intro s z
  obtain ⟨n, hn, e⟩ := shift_into_pairs z
  exact ⟨⟨n, hn⟩, (Chart.mem_shift ..).mpr ((PairPt.range_toClass _).mpr e)⟩

theorem exists_jModel [IsDomain R] [UniqueFactorizationMonoid R] [CharZero R] :
    Nonempty (JModel R) := by
  obtain ⟨m⟩ := exists_model (hasCharts R)
  obtain ⟨α, hα⟩ := m.represents (ptMark R)
  obtain ⟨chart, hc, ho⟩ := m.charts (pairChart R)
  exact ⟨{
    G := m.G
    smooth := m.smooth
    proper := m.proper
    α := α
    chart := chart
    chart_open := ho
    iso := fun f => m.iso ⟨_, f⟩
    α_iso := fun f => hα ⟨_, f⟩
    chart_iso := fun f => hc ⟨_, f⟩
    natural := fun {K L} _ _ _ _ _ _ {f g} => m.mark.natural (s := ⟨K, f⟩) (t := ⟨L, g⟩)
  }⟩

end Construct

variable {R S K : Type} [CommRing R] [CommRing S] [Field K]

variable (m : JModel R)

instance : m.G.IsSmooth := ⟨_, m.smooth⟩

@[instance_reducible] def bc (i : R →+* S) : JModel S where
  G := m.G.bc i
  smooth := inferInstance
  proper := MorphismProperty.of_isPullback (P := @IsProper) (m.G.space.isPullback_bc i) m.proper
  α := m.α.bc i
  chart := m.chart.bc i
  chart_open := Sch.prop_bc _ m.chart m.chart_open i
  iso f := m.iso (f.comp i)
  α_iso f := m.α_iso (f.comp i)
  chart_iso f := m.chart_iso (f.comp i)
  natural j h := m.natural j (by rw [← h]; rfl)

/-- Abel–Jacobi map (on the affine curve). -/
def abel : Abel m.G.spec where
  app := m.α.app
  naturality := m.α.naturality

theorem mum [IsAlgClosed K] [Healthy K] (f : R →+* K) {u v : K[X]} (h : u ∣ quintic K - v ^ 2) :
    m.iso f (m.abel.mum f u v) = cl (packet u v) := by
  rw [mum_packet h]
  erw [map_multiset_sum, Multiset.map_map, cl_sum]
  exact congrArg (fun g => ((packet u v).map g).sum) (funext (m.α_iso f))

theorem chart_app [Healthy R] [IsAlgClosed K] (f : R →+* K) (p : PairPt K) :
    m.chart.app f p = m.abel.mum f p.u p.v :=
  have := Healthy.map f
  (m.iso f).injective ((m.chart_iso f p).trans (m.mum f p.divides).symm)

theorem isJac [Healthy R] : m.abel.IsJac where
  vertical f p := by
    have := Healthy.map f
    apply (m.iso f).injective
    change m.iso f (m.α.app f _) = m.iso f (-(show m.G.pt f from m.α.app f _))
    rw [map_neg, α_iso, α_iso, pt_flip]
  graph f v := by
    have := Healthy.map f
    apply (m.iso f).injective
    exact ((m.mum f dvd_rfl).trans (graph v)).trans (map_zero (m.iso f)).symm
  canonical {K} _ _ f := by
    have := Healthy.map f
    apply ((m.iso f).bijective.of_comp_iff' _).mp
    rw [show _ ∘ _ = fun d : Mum K => cl (packet d.u d.v)
      from funext fun d => m.mum f d.dvd]
    exact mum_bijective

theorem generated [Healthy K] [IsAlgClosed K]
    {B : Type} [AddCommGroup B] (q : Classes K →+ B)
    (h : ∀ x y, q (pt x) = q (pt y)) (z : Classes K) :
    q z = 0 := by
  let p := Cpt.seed K
  let b := q (pt p)
  have val (D) : q (cl D) = D.card • b := by
    induction D using div_induction with
    | zero => simp
    | add x D ih =>
      rw [map_add, map_add, ih, Multiset.card_add, Multiset.card_singleton, add_nsmul, one_nsmul]
      exact congrArg (· + D.card • b) (h x p)
  have two : (2 : ℕ) • b = 0 := by
    unfold b
    rw [two_nsmul]
    nth_rw 2 [h p p.flip]
    rw [pt_flip, map_neg, add_neg_cancel]
  have zero : b = 0 := by
    have e := congrArg q (graph 0)
    rw [val, packet_card, zero_pow (by decide), sub_zero, quintic_natDegree,
      map_zero, show 5 = 2+2+1 from rfl, add_nsmul, add_nsmul, two] at e
    simpa using e
  rw [← cl_rep z, val, zero, smul_zero]

instance [Healthy K] (m : JModel K) : m.G.GeomConnected := by
  apply geomConnected m.α
  · intro s
    rw [curve.bc]
    infer_instance
  intro s B _ q h z
  have := Healthy.map s.ι
  have pre (p : Cpt s.K) : (m.iso s.ι).symm (pt p) = m.α.app _ p :=
    (m.iso s.ι).symm_apply_eq.mpr (m.α_iso s.ι p).symm
  rw [← (m.iso s.ι).symm_apply_apply z]
  apply generated (q.comp (m.iso s.ι).symm.toAddMonoidHom)
  intro x y
  change q ((m.iso _).symm _) = q ((m.iso _).symm _)
  rw [pre, pre]
  exact h x y

instance [Healthy K] (m : JModel K) : m.G.IsAV := m.G.isAV_of_proper

@[instance_reducible] def av [Healthy K] (m : JModel K) : AV K := ⟨m.G, inferInstance⟩

end JModel
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII
